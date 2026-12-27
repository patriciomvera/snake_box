import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s20232 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 8486484153190006341676) (lf 286731) (lf 286731)) (node (lf 105015911211163) (lf 118761215098916) (lf 105015911211163) (lf 105015911211163)) (lf 1958065) (lf 837769590141796363)) (node (node (lf 101165808427158) (lf 8486403093894271664182) (lf 101165808427158) (lf 101165808427158)) (node (lf 128657491869899) (lf 8781695136252470034526) (lf 128657491869899) (lf 128657491869899)) (lf 3293449) (lf 85765396955164)) (node (node (lf 2886000675) (lf 8634112164368642523208) (lf 2886000675) (lf 2886000675)) (lf 14564262040) (lf 3522875) (lf 8412670146501176623132)) (node (node (lf 1433647) (lf 108863999754248) (lf 1433647) (lf 1433647)) (lf 131407143526567) (lf 3359091) (lf 1053958868151468072))) (node (node (node (lf 9887652997286160605194) (lf 954865381221548084) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 5570650179) (lf 999903582021730342) (lf 5570650179) (lf 5570650179)) (lf 2023635) (lf 1053958868151468043)) (node (node (lf 15944730714125) (lf 8634103147273783115830) (lf 15944730714125) (lf 15944730714125)) (lf 6375989319) (lf 3227925) (lf 8043555121041219354652)) (node (node (lf 88859811120685952352403462) (lf 8634103159368411021388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1826911) (lf 3195211) (lf 8634112140179386712092)) (node (node (lf 1450033) (lf 101166210138124) (lf 1450033) (lf 1450033)) (lf 66527500738633) (lf 3416479) (lf 954857684640104492))) (node (node (node (lf 5435957261) (lf 981896874993221684) (lf 5435957261) (lf 5435957261)) (node (lf 98531217785703672605851654) (lf 14497071288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 974935) (lf 83566373699608)) (node (node (lf 6375596059) (lf 102262635151418) (lf 6375596059) (lf 6375596059)) (lf 5436448841) (lf 3522845) (lf 7527091322972686172188)) (node (node (lf 57727649128457) (lf 1035944470581657684) (lf 57727649128457) (lf 57727649128457)) (lf 193520355377184) (lf 3424599) (lf 125351036878888)) (node (node (lf 12483739827) (lf 118759605059606) (lf 12483739827) (lf 12483739827)) (lf 13355938164155175485482) (lf 981870486713761799) (lf 7527109346167288709164))) (node (node (node (lf 46732801155093) (lf 1026940568519524404) (lf 46732801155093) (lf 46732801155093)) (node (lf 119311039013063) (lf 1071984267011932264) (lf 119311039013063) (lf 119311039013063)) (lf 3162371) (lf 819738703118647320)) (node (node (lf 270367) (lf 8412670170690432434248) (lf 270367) (lf 270367)) (lf 6107586579) (lf 3178801) (lf 7822320292945868685340)) (node (node (lf 26941055131685) (lf 1053968764695822438) (lf 26941055131685) (lf 26941055131685)) (lf 107598678076773038304280612) (lf 3424613) (lf 109956934729768)) (node (node (lf 135802505322647) (lf 1044926379994693668) (lf 135802505322647) (lf 135802505322647)) (lf 61030076833839) (lf 981879282806915079) (lf 918828887755554860)))) (node (node (node (node (lf 73735) (lf 8634103141776224976940) (lf 73735) (lf 73735)) (node (lf 102816283967642) (lf 1071984262045827108) (lf 102816283967642) (lf 102816283967642)) (lf 15638077617) (lf 954865381221548043)) (node (node (lf 50031738724379) (lf 8412634131997808754742) (lf 50031738724379) (lf 50031738724379)) (lf 59928820162573) (lf 3244301) (lf 85767678656540)) (node (node (lf 29139809902627) (lf 8412670172889455689804) (lf 29139809902627) (lf 29139809902627)) (lf 52232909840411) (lf 3440961) (lf 981870486714236956)) (node (node (lf 3154468903) (lf 122058542137352) (lf 3154468903) (lf 3154468903)) (lf 9076870068535266394278) (lf 3252619) (lf 126450683002920))) (node (node (node (lf 81605370723245044590002182) (lf 1035930175722176564) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15369674953) (lf 999917875672891430) (lf 15369674953) (lf 15369674953)) (lf 1728691) (lf 1026940568519524363)) (node (node (lf 1279038238836817932) (lf 8043699252721969889338) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 14027448519) (lf 3227927) (lf 774704905868115996)) (node (node (lf 15436529831) (lf 1053954471044661324) (lf 15436529831) (lf 15436529831)) (lf 778319) (lf 3490125) (lf 900814488306286632)) (node (node (lf 3288670225) (lf 14497021964) (lf 3288670225) (lf 3288670225)) (lf 13282196222757233557544) (lf 3539325) (lf 1035922479140732972))) (node (node (node (lf 3288604689) (lf 112158239719476) (lf 3288604689) (lf 3288604689)) (node (lf 126457663258823) (lf 936857586492899398) (lf 126457663258823) (lf 126457663258823)) (lf 7986667575) (lf 8412490000317058220056)) (node (node (lf 12819112095) (lf 8486529196882861523002) (lf 12819112095) (lf 12819112095)) (lf 14027432137) (lf 3260711) (lf 8412535038512355262492)) (node (node (lf 90067113590792198824411146) (lf 119854821228630) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 7181475939) (lf 3440987) (lf 900819985864507432)) (node (node (lf 1387172460461588500) (lf 828753601236353050) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 130857656139946) (lf 85769960259595) (lf 8412553061706957799468))) (node (node (node (lf 84023517438318590189256710) (lf 1035953265466703924) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1044953874766045382) (lf 8191291226307494019142) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 3227907) (lf 900803496411463704)) (node (node (lf 2214830097) (lf 981894675970048072) (lf 2214830097) (lf 2214830097)) (lf 1531287650685304852) (lf 3391797) (lf 8486403079600620503068)) (node (node (lf 26941055082509) (lf 91262015537160) (lf 26941055082509) (lf 26941055082509)) (lf 15571132642) (lf 3424615) (lf 1053952271081603112)) (node (node (lf 9076626847213796245654) (lf 891809487940616228) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7449927727) (lf 94566053412875) (lf 918828890037256236)))) (node (node (node (node (lf 9740061028098951421958) (lf 1053936878858616876) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 105015844192414) (lf 104465954029606) (lf 105015844192414) (lf 105015844192414)) (lf 974947) (lf 1053944574500093963)) (node (node (lf 120409073885339) (lf 8486457137089800208438) (lf 120409073885339) (lf 120409073885339)) (lf 1495254455284244492) (lf 3162383) (lf 1053928081825529884)) (node (node (lf 55528894308389) (lf 981896874993303628) (lf 55528894308389) (lf 55528894308389)) (lf 1558295504352788506) (lf 3162439) (lf 85769960734748)) (node (node (lf 11879702695) (lf 999913472794427400) (lf 11879702695) (lf 11879702695)) (lf 9076870067985174806694) (lf 3449251) (lf 1035953265466703912))) (node (node (node (lf 1433759) (lf 109956934729780) (lf 1433759) (lf 1433759)) (node (lf 1745101) (lf 972874287944171562) (lf 1745101) (lf 1745101)) (lf 958549) (lf 1053967664244621323)) (node (node (lf 10738704538) (lf 954865381355978810) (lf 10738704538) (lf 10738704538)) (lf 14966972619) (lf 3244315) (lf 954848888547082268)) (node (node (lf 22542605918217) (lf 116556286312532) (lf 22542605918217) (lf 22542605918217)) (lf 14967062734) (lf 3375445) (lf 1026915279751708712)) (node (node (lf 97318457409680) (lf 101165807435796) (lf 97318457409680) (lf 97318457409680)) (lf 128108541542600) (lf 3441023) (lf 7527091331768779194412))) (node (node (node (lf 14027202705) (lf 1035944469373550644) (lf 14027202705) (lf 14027202705)) (node (lf 1646665) (lf 1071965575314260038) (lf 1646665) (lf 1646665)) (lf 206716307161204) (lf 918817891967991832)) (node (node (lf 14966579355) (lf 1053944575440011322) (lf 14966579355) (lf 14966579355)) (lf 1728595) (lf 3195179) (lf 7379535384781250838556)) (node (node (lf 129205167038635) (lf 126451891093590) (lf 129205167038635) (lf 129205167038635)) (lf 15772475619) (lf 3318163) (lf 918836583665713192)) (node (node (lf 1396180759362289686) (lf 8191246169420499304480) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 7315742797) (lf 125351036780555) (lf 7527172396562072010796))) (node (node (node (lf 1253401) (lf 126451891093556) (lf 1253401) (lf 1253401)) (node (lf 99740291233317385788735498) (lf 8781650087062056714310) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3449251) (lf 954846691940007960)) (node (node (lf 88521357631641) (lf 109959216545864) (lf 88521357631641) (lf 88521357631641)) (lf 52232641470487) (lf 3359031) (lf 918820091662532636)) (node (node (lf 11068262641749675245580) (lf 127550328438792) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 57731273252903) (lf 3391851) (lf 1026932871938015272)) (node (node (lf 12416630936) (lf 12752191524) (lf 12416630936) (lf 12416630936)) (lf 16040943791) (lf 112155286732807) (lf 8486457131592242069548)))) (node (node (node (node (lf 221195) (lf 981884780365135924) (lf 221195) (lf 221195)) (node (lf 2621472) (lf 118759605190694) (lf 2621472) (lf 2621472)) (lf 811059) (lf 1026932871938015243)) (node (node (lf 119859250970779) (lf 100063611895862) (lf 119859250970779) (lf 119859250970779)) (lf 6376005711) (lf 3293455) (lf 6862963500321660567580)) (node (node (lf 56628003282983) (lf 112158239801420) (lf 56628003282983) (lf 56628003282983)) (lf 122060489244874) (lf 3342663) (lf 981870488727535644)) (node (node (lf 16040452267) (lf 1071984262045827080) (lf 16040452267) (lf 16040452267)) (lf 57731273498665) (lf 3187075) (lf 128650914381864))) (node (node (node (lf 1187857) (lf 1053952271081603124) (lf 1187857) (lf 1187857)) (node (lf 1630279) (lf 118759605272624) (lf 1630279) (lf 1630279)) (lf 8121147495) (lf 702645108243398680)) (node (node (lf 2214846491) (lf 954865383637680186) (lf 2214846491) (lf 2214846491)) (lf 16040845519) (lf 3391773) (lf 1035913683047710748)) (node (node (lf 57727112241161) (lf 8486529211176512684116) (lf 57727112241161) (lf 57727112241161)) (lf 14966964382) (lf 3490133) (lf 100059182432296)) (node (node (lf 3959873587) (lf 122058139484180) (lf 3959873587) (lf 3959873587)) (lf 61030076604459) (lf 83566373568523) (lf 8412535047308448284716))) (node (node (node (lf 1812127763) (lf 125351037157428) (lf 1812127763) (lf 1812127763)) (node (lf 57729796874249) (lf 1044949475108126800) (lf 57729796874249) (lf 57729796874249)) (lf 210014640652382) (lf 1026904284635496472)) (node (node (lf 8191210140627843104918) (lf 8486421118188385828936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5704933395) (lf 3326251) (lf 8412553052910864777244)) (node (node (lf 1053944579064430763) (lf 1035947769116541018) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 57731139264549) (lf 3490145) (lf 1053944574500093992)) (node (node (lf 135802505339063) (lf 8560289137286418513952) (lf 135802505339063) (lf 135802505339063)) (lf 7315497005) (lf 837764092583575563) (lf 8486403088396713525292))) (node (node (node (lf 101715631349911) (lf 8486340043499488362550) (lf 101715631349911) (lf 101715631349911)) (node (lf 129207314800843) (lf 1044953874765250640) (lf 129207314800843) (lf 129207314800843)) (lf 3178761) (lf 83570937479192)) (node (node (lf 88521290481808) (lf 981894677983346760) (lf 88521290481808) (lf 88521290481808)) (lf 119311307448473) (lf 3359035) (lf 8633995046589074866204)) (node (node (lf 11812577450) (lf 1044926379994693640) (lf 11812577450) (lf 11812577450)) (lf 108203214755541699262988326) (lf 3285391) (lf 116554004594728)) (node (node (lf 172627285393434) (lf 14497071140) (lf 172627285393434) (lf 172627285393434)) (lf 1076488969238724782) (lf 119852807651339) (lf 1026915279752052780))))) (node (node (node (node (node (lf 286739) (lf 8634058105779951190060) (lf 286739) (lf 286739)) (node (lf 104466155454634) (lf 122060286967844) (lf 104466155454634) (lf 104466155454634)) (lf 16040730801) (lf 100061329932299)) (node (node (lf 118757994471574) (lf 900819989085880374) (lf 118757994471574) (lf 118757994471574)) (lf 1679437) (lf 3326217) (lf 837755296490520604)) (node (node (lf 3422871587) (lf 1035937873511891016) (lf 3422871587) (lf 3422871587)) (lf 119311240331416) (lf 3350935) (lf 8486457122796149047324)) (node (node (lf 3288719403) (lf 114361557975048) (lf 3288719403) (lf 3288719403)) (lf 127008828350631) (lf 3391859) (lf 116556286296104))) (node (node (node (lf 9887797112474236461066) (lf 102260353220660) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 14295867593) (lf 972886382303821862) (lf 14295867593) (lf 14295867593)) (lf 2023603) (lf 116556286296075)) (node (node (lf 18143888187405) (lf 1035927977907241014) (lf 18143888187405) (lf 18143888187405)) (lf 7449731143) (lf 3277077) (lf 8412490002516081475612)) (node (node (lf 127005875364007) (lf 1026932873280389196) (lf 127005875364007) (lf 127005875364007)) (lf 6376087639) (lf 3342667) (lf 1035913684256079900)) (node (node (lf 3288719401) (lf 118758664650764) (lf 3288719401) (lf 3288719401)) (lf 66527500738601) (lf 3441021) (lf 94563771777068))) (node (node (node (lf 2214731785) (lf 1026932871938015284) (lf 2214731785) (lf 2214731785)) (node (lf 98531217821735768159698950) (lf 122058542874718) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 974903) (lf 1026904284635398168)) (node (node (lf 6375596055) (lf 8412697184591615311930) (lf 6375596055) (lf 6375596055)) (lf 12396576851988690042896) (lf 3178789) (lf 7822239228152575868956)) (node (node (lf 10920940892388331929608) (lf 1053958869091172436) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 23622975520) (lf 3490135) (lf 126450682724392)) (node (node (lf 1387172460461703204) (lf 1044936278686892054) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 131407411765419) (lf 981870486713761803) (lf 7822257251347178405932))) (node (node (node (lf 46732801187861) (lf 1035947767908483124) (lf 46732801187861) (lf 46732801187861)) (node (lf 14564335817) (lf 999907981678854214) (lf 14564335817) (lf 14564335817)) (lf 3187075) (lf 837753099346460696)) (node (node (lf 2214830105) (lf 8486457146985404858440) (lf 2214830105) (lf 2214830105)) (lf 14698586323) (lf 3211569) (lf 900805693153017884)) (node (node (lf 26941055131661) (lf 87968782221324) (lf 26941055131661) (lf 26941055131661)) (lf 13134604255219359170596) (lf 3457381) (lf 981894675969933352)) (node (node (lf 7010591510958326464662) (lf 1071947978161569828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7449960527) (lf 981879282806915083) (lf 8043699245025388494892)))) (node (node (node (node (lf 188423) (lf 1026915281094344748) (lf 188423) (lf 188423)) (node (lf 105015911309487) (lf 828755801064947750) (lf 105015911309487) (lf 105015911309487)) (lf 1712305) (lf 981886979388424203)) (node (node (lf 85232590831888008332066826) (lf 918834387595395126) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1495254455284244554) (lf 3260685) (lf 981870486713860124)) (node (node (lf 55528894275619) (lf 8486457149184428113996) (lf 55528894275619) (lf 55528894275619)) (lf 1558297154224275530) (lf 3506497) (lf 1026906483659030556)) (node (node (lf 7449468971) (lf 118760543928328) (lf 7449468971) (lf 7449468971)) (lf 8781695141208057757862) (lf 3375481) (lf 8053768232))) (node (node (node (lf 1302673) (lf 102262634922036) (lf 1302673) (lf 1302673)) (node (lf 1745097) (lf 8560289140584953397286) (lf 1745097) (lf 1745097)) (lf 135255098540210) (lf 1035947767908483083)) (node (node (lf 1279039888305586188) (lf 8412634134196832010298) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 14966989007) (lf 3277079) (lf 819740897712701468)) (node (node (lf 126456052433063) (lf 981901273039814740) (lf 126456052433063) (lf 126456052433063)) (lf 778271) (lf 3178833) (lf 918828887084204072)) (node (node (lf 11215841098488869093392) (lf 1044946171204288524) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15638257893) (lf 3359103) (lf 1053936877918650412))) (node (node (node (lf 5436088337) (lf 116554004594740) (lf 5436088337) (lf 5436088337)) (node (lf 15436677319) (lf 118760544862278) (lf 15436677319) (lf 15436677319)) (lf 16577781943) (lf 774702706844860440)) (node (node (lf 14966595743) (lf 8634103149472806371386) (lf 14966595743) (lf 14966595743)) (lf 14027432081) (lf 3309863) (lf 8486322014807327686684)) (node (node (lf 90068884478223274941366282) (lf 1035953265466703958) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 7181492323) (lf 3473755) (lf 954863182198259752)) (node (node (lf 1499191) (lf 118759605092378) (lf 1499191) (lf 1499191)) (lf 130857655943338) (lf 3489988619) (lf 8486340038001930223660))) (node (node (node (lf 100615985504407) (lf 1053967664244621364) (lf 100615985504407) (lf 100615985504407)) (node (lf 1663051) (lf 999917877820375110) (lf 1663051) (lf 1663051)) (lf 3252619) (lf 918817892639277080)) (node (node (lf 270365) (lf 1026930672914841672) (lf 270365) (lf 270365)) (lf 186924762046484) (lf 3424565) (lf 8633977032190565351452)) (node (node (lf 59926672416805) (lf 96760244764680) (lf 59926672416805) (lf 59926672416805)) (lf 1892455) (lf 3457383) (lf 109959216431144)) (node (node (lf 9076653869361651826838) (lf 936845484885409828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 13503516619794991923246) (lf 102258474123275) (lf 954857684774584364)))) (node (node (node (node (lf 9740205143287027277830) (lf 918834384642424884) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 105015844126878) (lf 891813892429758502) (lf 105015844126878) (lf 105015844126878)) (lf 974931) (lf 102262634921995)) (node (node (lf 120409073901723) (lf 8634031089679745056822) (lf 120409073901723) (lf 120409073901723)) (lf 14027432139) (lf 3211535) (lf 85769960357916)) (node (node (lf 55528894341157) (lf 1026932871938097228) (lf 55528894341157) (lf 55528894341157)) (lf 122610245066955) (lf 3227975) (lf 8412697168098940895260)) (node (node (lf 12819243183) (lf 122060286967816) (lf 12819243183) (lf 12819243183)) (lf 1908841) (lf 3473785) (lf 125352379449384))) (node (node (node (lf 1695903) (lf 981894675969933364) (lf 1695903) (lf 1695903)) (node (lf 1876173) (lf 118759605223466) (lf 1876173) (lf 1876173)) (lf 958517) (lf 125352379449355)) (node (node (lf 1286298) (lf 8043735281518988918842) (lf 1286298) (lf 1286298)) (lf 16040714443) (lf 3277083) (lf 85767678754844)) (node (node (lf 57727112241189) (lf 8412697198885266473044) (lf 57727112241189) (lf 57727112241189)) (lf 122610177917086) (lf 3391829) (lf 1035922479140667432)) (node (node (lf 1466419) (lf 101166210138132) (lf 1466419) (lf 1466419)) (lf 1925227) (lf 3473791) (lf 7822239236948668891180))) (node (node (node (lf 1543675923) (lf 1053958868151468084) (lf 1543675923) (lf 1543675923)) (node (lf 57729796874311) (lf 118760813297738) (lf 57729796874311) (lf 57729796874311)) (lf 958573) (lf 954846689523826712)) (node (node (lf 12819095703) (lf 7822338331533634011208) (lf 12819095703) (lf 12819095703)) (lf 5839167571) (lf 3244331) (lf 7527109337371195686940)) (node (node (lf 129205167055019) (lf 128650914381910) (lf 129205167055019) (lf 129205167055019)) (lf 128658297356515) (lf 3375457) (lf 954865381221548072)) (node (node (lf 11437512780695877238806) (lf 8560181050895361425440) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 7315742765) (lf 8053391371) (lf 900814489246040108))) (node (node (node (lf 18143619768341) (lf 128650914381876) (lf 18143619768341) (lf 18143619768341)) (node (lf 120410416455883) (lf 8191291228506517274698) (lf 120410416455883) (lf 120410416455883)) (lf 3514795) (lf 981868287690981400)) (node (node (lf 88521223381137) (lf 8412697192288196706376) (lf 88521223381137) (lf 88521223381137)) (lf 52232641372183) (lf 3408183) (lf 8043699236229295472668)) (node (node (lf 11068532859376786292772) (lf 130849265975304) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 61029808365607) (lf 3441003) (lf 1035940071326973992)) (node (node (lf 1515672) (lf 14497021988) (lf 1515672) (lf 1515672)) (lf 16040911055) (lf 112155286732811) (lf 8634031084182186917932)))) (node (node (node (node (lf 352267) (lf 1026920777309929524) (lf 352267) (lf 352267)) (node (lf 21475229728) (lf 999900283486847014) (lf 21475229728) (lf 21475229728)) (lf 679987) (lf 1053954470104891403)) (node (node (lf 1286173) (lf 8412697182392592056374) (lf 1286173) (lf 1286173)) (lf 5302214727) (lf 3326223) (lf 7527046286976412385308)) (node (node (lf 56628540153895) (lf 8412697194487219961932) (lf 56628540153895) (lf 56628540153895)) (lf 122060489244826) (lf 3457353) (lf 8486529180390187106332)) (node (node (lf 12819226791) (lf 999887084514967564) (lf 12819226791) (lf 12819226791)) (lf 66527500755017) (lf 3219847) (lf 819749693805723692))) (node (node (node (lf 1140957193) (lf 109959216431156) (lf 1140957193) (lf 1140957193)) (node (lf 47834058006599) (lf 1044936280431722544) (lf 47834058006599) (lf 47834058006599)) (lf 8121147479) (lf 8412417942723020161048)) (node (node (lf 2214846487) (lf 981886979388653626) (lf 2214846487) (lf 2214846487)) (lf 8781650092566125297862) (lf 3440925) (lf 1053928081825628188)) (node (node (lf 26940786647049) (lf 8634103163766457532500) (lf 26940786647049) (lf 26940786647049)) (lf 6376005665) (lf 3539285) (lf 109955995041832)) (node (node (lf 3959840803) (lf 999907975236206612) (lf 3959840803) (lf 3959840803)) (lf 13355938164705535475786) (lf 774704900767711243) (lf 8633895976193365557292))) (node (node (node (lf 5570224147) (lf 126450683002932) (lf 5570224147) (lf 5570224147)) (node (lf 1477237857751474246) (lf 122060287705182) (lf 1477237857751474246) (lf 1477237857751474246)) (lf 25636552814) (lf 1035911484024455192)) (node (node (lf 1318945) (lf 8633995070778330677320) (lf 1318945) (lf 1318945)) (lf 6107619411) (lf 3391789) (lf 8486340029205837201436)) (node (node (lf 128655344107691) (lf 1053962167626055770) (lf 128655344107691) (lf 128655344107691)) (lf 59930162520101) (lf 3514795) (lf 102262634922024)) (node (node (lf 105015642841255) (lf 8781650066171335786528) (lf 105015642841255) (lf 105015642841255)) (lf 13429720636300764741676) (lf 918828887084204039) (lf 8633977040986658373676))) (node (node (node (lf 119307817394327) (lf 900819986804178998) (lf 119307817394327) (lf 119307817394327)) (node (lf 119860593524939) (lf 1071975472529522768) (lf 119860593524939) (lf 119860593524939)) (lf 3211529) (lf 981868289704280088)) (node (node (lf 88521156264080) (lf 8486529204579442917448) (lf 88521156264080) (lf 88521156264080)) (lf 14564360392) (lf 3391803) (lf 918820093944234012)) (node (node (lf 11812577450) (lf 1071947978161569800) (lf 11812577450) (lf 11812577450)) (lf 128108608643271) (lf 3309935) (lf 981901273039798312)) (node (node (lf 172627285327898) (lf 122058542137380) (lf 172627285327898) (lf 172627285327898)) (lf 1958121) (lf 125351036878855) (lf 1053936877918928940))))) (node (node (node (node (node (lf 548883) (lf 981879284820557868) (lf 548883) (lf 548883)) (node (lf 104466155454618) (lf 127557845188644) (lf 104466155454618) (lf 104466155454618)) (lf 1908945) (lf 100063611633675)) (node (node (lf 972878685320454294) (lf 7822338321638029361206) (lf 972878685320454294) (lf 972878685320454294)) (lf 59928820162635) (lf 3178765) (lf 900805692213231644)) (node (node (lf 3422904355) (lf 1053952272021405768) (lf 3422904355) (lf 3422904355)) (lf 1794139) (lf 3375425) (lf 8634031075386093895708)) (node (node (lf 3288719399) (lf 14497021960) (lf 3288719399) (lf 3288719399)) (lf 131407143297191) (lf 3424627) (lf 119852807929896))) (node (node (node (lf 9887797121270329483274) (lf 981886979388424244) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 15369609417) (lf 8191246172719034187814) (lf 15369609417) (lf 15369609417)) (lf 1859795) (lf 128649974693899)) (node (node (lf 1279039888305635348) (lf 900822185827434554) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 7449862223) (lf 3162391) (lf 8486276978811053899804)) (node (node (lf 12215238823) (lf 8634112166567665778764) (lf 12215238823) (lf 12215238823)) (lf 778331) (lf 3391821) (lf 1053928082765594652)) (node (node (lf 3288703017) (lf 999892582073188364) (lf 3288703017) (lf 3288703017)) (lf 57731139051561) (lf 3473789) (lf 981879282806980652))) (node (node (node (lf 3288473609) (lf 1035940071326974004) (lf 3288473609) (lf 3288473609)) (node (lf 127007486189767) (lf 127556101013608) (lf 127007486189767) (lf 127007486189767)) (lf 7986798679) (lf 83570937102360)) (node (node (lf 10805829787) (lf 8634058113476532584506) (lf 10805829787) (lf 10805829787)) (lf 14027448525) (lf 3309861) (lf 819740899860201500)) (node (node (lf 1400875) (lf 1026940568519524438) (lf 1400875) (lf 1400875)) (lf 1859683) (lf 3359067) (lf 128649974415400)) (node (node (lf 1387172460461703188) (lf 8191246163922941165590) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 129207851638955) (lf 1035913683047514123) (lf 837764094462738476))) (node (node (node (lf 10182981046451145187346) (lf 1053962166686400564) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15638143177) (lf 1071978769856446558) (lf 15638143177) (lf 15638143177)) (lf 3195139) (lf 837753101628162072)) (node (node (lf 2214830105) (lf 8634031099575349706824) (lf 2214830105) (lf 2214830105)) (lf 1744981) (lf 3244337) (lf 8043681221830785957916)) (node (node (lf 24741897609229) (lf 114357061681164) (lf 24741897609229) (lf 24741897609229)) (lf 13134604257418382426148) (lf 3506533) (lf 1026930672914726952)) (node (node (lf 9076653869361651925158) (lf 118758664650788) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449960495) (lf 1026915279751708679) (lf 8412634126500250615852)))) (node (node (node (node (lf 319495) (lf 8634112148975479734316) (lf 319495) (lf 319495)) (node (lf 105015911309471) (lf 828759099599880230) (lf 105015911309471) (lf 105015911309471)) (lf 130857454665904) (lf 1026922976333217803)) (node (node (lf 102815008792731) (lf 954863182332723254) (lf 102815008792731) (lf 102815008792731)) (lf 12249124497688531386380) (lf 3293453) (lf 1026906483658653724)) (node (node (lf 29140078370853) (lf 8634031101774372962380) (lf 29140078370853) (lf 29140078370853)) (lf 1558297154224275482) (lf 3522881) (lf 1035913683047989276)) (node (node (lf 7449468967) (lf 999907975236206600) (lf 7449468967) (lf 7449468967)) (lf 9076843046387410583718) (lf 3408249) (lf 1053962166686400552))) (node (node (node (lf 1433745) (lf 918844280247222324) (lf 1433745) (lf 1433745)) (node (lf 1876169) (lf 8781650069469870669862) (lf 1876169) (lf 1876169)) (lf 991349) (lf 1053962166686400523)) (node (node (lf 10738704538) (lf 8633995063081749282874) (lf 10738704538) (lf 10738704538)) (lf 16040730831) (lf 3162395) (lf 900805692213329948)) (node (node (lf 126456052433063) (lf 1026937269984608340) (lf 126456052433063) (lf 126456052433063)) (lf 6376087639) (lf 3244369) (lf 954857684640038952)) (node (node (lf 11879702701) (lf 122060286967820) (lf 11879702701) (lf 11879702701)) (lf 15638257865) (lf 3383707) (lf 94566053478444))) (node (node (node (lf 11879587985) (lf 981901273039798324) (lf 11879587985) (lf 11879587985)) (node (lf 126457663258823) (lf 999907981276201030) (lf 126457663258823) (lf 126457663258823)) (lf 1693419988264583272) (lf 837753097467363352)) (node (node (lf 10671579287) (lf 1026922977675739194) (lf 10671579287) (lf 10671579287)) (lf 14027399313) (lf 3326247) (lf 8633895967397272535068)) (node (node (lf 102816082665643) (lf 1053967664244621398) (lf 102816082665643) (lf 102816082665643)) (lf 15504023779) (lf 3490139) (lf 1026920777309929512)) (node (node (lf 30239992635415) (lf 828753601639006240) (lf 30239992635415) (lf 30239992635415)) (lf 129207784521898) (lf 102258474024971) (lf 8633913990591875072044))) (node (node (node (lf 10604445847) (lf 125352379449396) (lf 10604445847) (lf 10604445847)) (node (lf 58829979623499) (lf 1044953874094161990) (lf 58829979623499) (lf 58829979623499)) (lf 3318163) (lf 918817894920978456)) (node (node (lf 270361) (lf 1035937872303800392) (lf 270361) (lf 270361)) (lf 14564368595) (lf 3473717) (lf 900805695434719260)) (node (node (lf 59926672416781) (lf 12348325896) (lf 59926672416781) (lf 59926672416781)) (lf 61029942616135) (lf 3342697) (lf 954875276826345512)) (node (node (lf 9076653868811560468630) (lf 118759067353124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040943847) (lf 109955995041799) (lf 8043735273822407524396)))) (node (node (node (node (lf 9740205152083120300038) (lf 954863182198259764) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 105015575691422) (lf 909828290939273254) (lf 105015575691422) (lf 105015575691422)) (lf 974899) (lf 954875276826345483)) (node (node (lf 102265185861787) (lf 1026920777310191670) (lf 102265185861787) (lf 102265185861787)) (lf 13960323274) (lf 3244303) (lf 774704901304713244)) (node (node (lf 10773348923201055662114) (lf 1035940071327055948) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 122610245001371) (lf 3260743) (lf 8486484144393913319452)) (node (node (lf 11745452199) (lf 127557845188616) (lf 11745452199) (lf 11745452199)) (lf 66527500755045) (lf 3506553) (lf 1053968763756265512))) (node (node (node (lf 1695919) (lf 1026930672914726964) (lf 1695919) (lf 1695919)) (node (lf 1876181) (lf 118760007876650) (lf 1876181) (lf 1876181)) (lf 2023543) (lf 126451891093515)) (node (node (lf 1310877) (lf 8412670162993851039802) (lf 1310877) (lf 1310877)) (lf 14966972615) (lf 3293467) (lf 981870486713958428)) (node (node (lf 26940786663433) (lf 8634058127770183745620) (lf 26940786663433) (lf 26940786663433)) (lf 14967062686) (lf 3424597) (lf 1053936877918584872)) (node (node (lf 3691421747) (lf 1071947978161569812) (lf 3691421747) (lf 3691421747)) (lf 61030211084331) (lf 3506559) (lf 819749695953223724))) (node (node (node (lf 1812111379) (lf 116556286296116) (lf 1812111379) (lf 1812111379)) (node (lf 44535120453641) (lf 1044946176573243466) (lf 44535120453641) (lf 44535120453641)) (lf 25502318700) (lf 83568655499288)) (node (node (lf 14966579351) (lf 918844280918343752) (lf 14966579351) (lf 14966579351)) (lf 6107603027) (lf 3260715) (lf 837755298369716252)) (node (node (lf 102266259734699) (lf 8634103167064992415834) (lf 102266259734699) (lf 102266259734699)) (lf 1876069) (lf 3408225) (lf 1026922976333217832)) (node (node (lf 101717107957927) (lf 8191291205416773091360) (lf 101717107957927) (lf 101717107957927)) (lf 7315693645) (lf 94561490010119) (lf 8043681230626878980140))) (node (node (node (lf 13745439023113) (lf 7527109351664846848054) (lf 13745439023113) (lf 13745439023113)) (node (lf 129206509478091) (lf 1044953874362597450) (lf 129206509478091) (lf 129206509478091)) (lf 3547567) (lf 1026904284635775000)) (node (node (lf 88521290514584) (lf 8486484168583169130568) (lf 88521290514584) (lf 88521290514584)) (lf 12618104422856248672326) (lf 3424567) (lf 8412634117704157593628)) (node (node (lf 11068532857727317475340) (lf 792724797103849480) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 61029808136231) (lf 3457387) (lf 1053954470104891432)) (node (node (lf 1531963) (lf 127555697704996) (lf 1531963) (lf 1531963)) (lf 16040911023) (lf 116553870114827) (lf 954857687056285740)))) (node (node (node (node (lf 614411) (lf 1035927976698888244) (lf 614411) (lf 614411)) (node (lf 21475229728) (lf 1044936279760633894) (lf 21475229728) (lf 21475229728)) (lf 13651122103079349665842) (lf 112158239719435)) (node (node (lf 18143888236565) (lf 8486484158687564480566) (lf 18143888236565) (lf 18143888236565)) (lf 6375989323) (lf 3178773) (lf 7822194192156302082076)) (node (node (lf 56628540137507) (lf 8634058123372137234508) (lf 56628540137507) (lf 56628540137507)) (lf 122060489179290) (lf 3490121) (lf 8634103132980131954716)) (node (node (lf 16040452263) (lf 91262015537164) (lf 16040452263) (lf 16040452263)) (lf 66527500754985) (lf 3375485) (lf 900814488306352172))) (node (node (node (lf 2214731789) (lf 954875276826345524) (lf 2214731789) (lf 2214731789)) (node (lf 56630687899719) (lf 1044953872617766960) (lf 56630687899719) (lf 56630687899719)) (lf 8121147447) (lf 702645112806801432)) (node (node (lf 6375612447) (lf 1026922976333447226) (lf 6375612447) (lf 6375612447)) (lf 1712209) (lf 3473693) (lf 85769960456220)) (node (node (lf 57727649128485) (lf 1026937271326900308) (lf 57727649128485) (lf 57727649128485)) (lf 23623090256) (lf 3359063) (lf 5771788328)) (node (node (lf 3959840787) (lf 1071965570347876372) (lf 3959840787) (lf 3959840787)) (lf 13355938164705535279146) (lf 85765396856843) (lf 819749698234925100))) (node (node (node (lf 29139004497941) (lf 128649974693940) (lf 29139004497941) (lf 29139004497941)) (node (lf 14027399367) (lf 127557845844072) (lf 14027399367) (lf 14027399367)) (lf 25636552798) (lf 83570937200664)) (node (node (lf 2214846493) (lf 918844283200045128) (lf 2214846493) (lf 2214846493)) (lf 5839151171) (lf 3457325) (lf 8633913981795782049820)) (node (node (lf 128655344124075) (lf 1035953266674679908) (lf 128655344124075) (lf 128655344124075)) (lf 59930430971941) (lf 3539297) (lf 918844280247222312)) (node (node (lf 105015642742935) (lf 792724797103849508) (lf 105015642742935) (lf 105015642742935)) (lf 1957999) (lf 918828887084204043) (lf 900814491527741484))) (node (node (node (lf 119309428007063) (lf 8043681236124437119030) (lf 119309428007063) (lf 119309428007063)) (node (lf 128656686547147) (lf 8560289163674697580624) (lf 128656686547147) (lf 128656686547147)) (lf 3227913) (lf 1026904285978066968)) (node (node (lf 2617548835) (lf 8634103157169387765832) (lf 2617548835) (lf 2617548835)) (lf 14564360344) (lf 3440955) (lf 954848888681562140)) (node (node (lf 1417386) (lf 101166881308680) (lf 1417386) (lf 1417386)) (lf 131407277777063) (lf 3342703) (lf 1026937269984591912)) (node (node (lf 1414162721943142426) (lf 118760543928356) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 16040927441) (lf 125351036878859) (lf 94566053756972))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 8486529189186280128556) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 104466155389082) (lf 1044957166320730148) (lf 104466155389082) (lf 104466155389082)) (lf 1908913) (lf 918836583665713163)) (node (node (lf 1269787) (lf 918834385313693750) (lf 1269787) (lf 1269787)) (lf 44535388921869) (lf 3195149) (lf 954848888546983964)) (node (node (lf 24741763391523) (lf 954875276960628812) (lf 24741763391523) (lf 24741763391523)) (lf 52232909905947) (lf 3408193) (lf 954848890963263516)) (node (node (lf 7449485359) (lf 127555697704968) (lf 7449485359) (lf 7449485359)) (lf 9076870068535266394310) (lf 3539315) (lf 125351037157416))) (node (node (node (lf 253969) (lf 1026922976333217844) (lf 253969) (lf 253969)) (node (lf 1679561) (lf 972891879862042662) (lf 1679561) (lf 1679561)) (lf 1859763) (lf 8053768203)) (node (node (lf 1279039888305635340) (lf 900822188109135930) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 14027448523) (lf 3211543) (lf 8633850931400998748188)) (node (node (lf 15436464295) (lf 1035940072535146572) (lf 15436464295) (lf 15436464295)) (lf 778327) (lf 3457357) (lf 819749693805658152)) (node (node (lf 26941055115281) (lf 118759067353100) (lf 26941055115281) (lf 26941055115281)) (lf 66527500509225) (lf 3506557) (lf 1026915279751774252))) (node (node (node (lf 5435957257) (lf 1053954470104891444) (lf 5435957257) (lf 5435957257)) (node (lf 13826064583) (lf 130854635896942) (lf 13826064583) (lf 13826064583)) (lf 7986798647) (lf 774702702281457688)) (node (node (lf 10805829783) (lf 981886981401952314) (lf 10805829783) (lf 10805829783)) (lf 14027448521) (lf 3162407) (lf 8043600157037493141532)) (node (node (lf 58827831877675) (lf 1053962166686400598) (lf 58827831877675) (lf 58827831877675)) (lf 6913040483) (lf 3391835) (lf 8053489704)) (node (node (lf 11363716796102272647188) (lf 8191075029336124031002) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 130857656139978) (lf 1053928081825431563) (lf 8043618180232095678508))) (node (node (node (lf 84022336846697872777953286) (lf 119854821228596) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 128107668971721) (lf 972891882009526342) (lf 128107668971721) (lf 128107668971721)) (lf 3219847) (lf 900803494129762328)) (node (node (lf 2214830097) (lf 954873080219074632) (lf 2214830097) (lf 2214830097)) (lf 186924762046546) (lf 3375413) (lf 8412616103305648078876)) (node (node (lf 59926403964965) (lf 999887084514967560) (lf 59926403964965) (lf 59926403964965)) (lf 13134604257418583777316) (lf 3359079) (lf 1035937872303685672)) (node (node (lf 9076653869361651925142) (lf 101166881308708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7449927759) (lf 1026915279751708683) (lf 8633995055385167888428)))) (node (node (node (node (lf 581639) (lf 1035922480349102124) (lf 581639) (lf 581639)) (node (lf 105015844192430) (lf 8560081975002093977638) (lf 105015844192430) (lf 105015844192430)) (lf 958563) (lf 1035930175722176523)) (node (node (lf 120407194837147) (lf 8412670160794827784246) (lf 120407194837147) (lf 120407194837147)) (lf 1495254455082893324) (lf 3326221) (lf 1035913683047612444)) (node (node (lf 55528357437477) (lf 954875279242330188) (lf 55528357437477) (lf 55528357437477)) (lf 1558297154224209946) (lf 3547567) (lf 1053928081825906716)) (node (node (lf 11879702699) (lf 118761215098888) (lf 11879702699) (lf 11879702699)) (lf 9076870068535266164902) (lf 3424633) (lf 119854821228584))) (node (node (node (lf 1695889) (lf 954873077803057204) (lf 1695889) (lf 1695889)) (node (lf 15369674957) (lf 8781695105466144456742) (lf 15369674957) (lf 15369674957)) (lf 958565) (lf 119854821228555)) (node (node (lf 10738704538) (lf 918836586618650682) (lf 10738704538) (lf 10738704538)) (lf 13893198023) (lf 3195163) (lf 918820090991247388)) (node (node (lf 26940786663461) (lf 1053958868151484500) (lf 26940786663461) (lf 26940786663461)) (lf 6376054815) (lf 3342673) (lf 981879282806915112)) (node (node (lf 11879686289) (lf 127557845188620) (lf 11879686289) (lf 11879686289)) (lf 15638241481) (lf 3408255) (lf 7379517379178834346028))) (node (node (node (lf 14027071633) (lf 1026937269984591924) (lf 14027071633) (lf 14027071633)) (node (lf 15436726471) (lf 1044943977549987910) (lf 15436726471) (lf 15436726471)) (lf 1693419988264583272) (lf 900803493190074392)) (node (node (lf 12819095707) (lf 1035930176930496570) (lf 12819095707) (lf 12819095707)) (lf 941365585509941392) (lf 3457321) (lf 819740902141902876)) (node (node (lf 129204361732267) (lf 125352379449430) (lf 129204361732267) (lf 129204361732267)) (lf 15772459235) (lf 3539291) (lf 1035927976698888232)) (node (node (lf 1396180759362289702) (lf 118759605141536) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 7315742821) (lf 116553870016523) (lf 837764096744439852))) (node (node (node (lf 12215107735) (lf 1053968763756265524) (lf 12215107735) (lf 12215107735)) (node (lf 99739700883462732043010058) (lf 8560289158177139441734) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3326211) (lf 8412670144302153367576)) (node (node (lf 270353) (lf 1053952271081717832) (lf 270353) (lf 270353)) (lf 14497259730) (lf 3522869) (lf 7822338307344378200092)) (node (node (lf 59926403915789) (lf 14495809544) (lf 59926403915789) (lf 59926403915789)) (lf 61029942616103) (lf 3359083) (lf 112155958018088)) (node (node (lf 1515702) (lf 1044931877552914468) (lf 1515702) (lf 1515702)) (lf 16040943823) (lf 109955995041803) (lf 8412670155297269645356)))) (node (node (node (node (lf 106507) (lf 100061329932340) (lf 106507) (lf 106507)) (node (lf 2621488) (lf 936849888703545382) (lf 2621488) (lf 2621488)) (lf 811091) (lf 981896874993221643)) (node (node (lf 119857371906203) (lf 1053942375477067830) (lf 119857371906203) (lf 119857371906203)) (lf 1695823) (lf 3260687) (lf 6715389547731715719196)) (node (node (lf 1368103) (lf 1053954470104973388) (lf 1368103) (lf 1368103)) (lf 120410684874907) (lf 3293511) (lf 8634058096983858167836)) (node (node (lf 12819226795) (lf 1044957166320730120) (lf 12819226795) (lf 12819226795)) (lf 57731273498697) (lf 3539321) (lf 126451891093544))) (node (node (node (lf 113261375897744) (lf 1035937872303685684) (lf 113261375897744) (lf 113261375897744)) (node (lf 125358554317000) (lf 8560289142783976652842) (lf 125358554317000) (lf 125358554317000)) (lf 991351) (lf 128650914381835)) (node (node (lf 1302559) (lf 8634031091878768312378) (lf 1302559) (lf 1302559)) (lf 16040714439) (lf 3375389) (lf 1026906483658752028)) (node (node (lf 57727649128487) (lf 981901275053113428) (lf 57727649128487) (lf 57727649128487)) (lf 122610177917086) (lf 3473749) (lf 94566053412904)) (node (node (lf 3959857203) (lf 114361557975060) (lf 3959857203) (lf 3959857203)) (lf 59930565173323) (lf 3539327) (lf 8043600165833586163756))) (node (node (node (lf 5570207763) (lf 119852807929908) (lf 5570207763) (lf 5570207763)) (node (lf 57729259986953) (lf 118761215950928) (lf 57729259986953) (lf 57729259986953)) (lf 7986864223) (lf 981868287690702872)) (node (node (lf 14966841503) (lf 8412634141893413404744) (lf 14966841503) (lf 14966841503)) (lf 5704933443) (lf 3309867) (lf 8043618171436002656284)) (node (node (lf 128654538801323) (lf 1026940569861783642) (lf 128654538801323) (lf 128654538801323)) (lf 59930430972003) (lf 3440993) (lf 1035930175722176552)) (node (node (lf 105015777091751) (lf 1044953871544025120) (lf 105015777091751) (lf 105015777091751)) (lf 7315693613) (lf 94561490010123) (lf 8412616112101741101100))) (node (node (node (lf 18143619751945) (lf 8412553067204515938358) (lf 18143619751945) (lf 18143619751945)) (node (lf 129207314784459) (lf 8560289160376162697290) (lf 129207314784459) (lf 129207314784459)) (lf 3383707) (lf 1035911484024733720)) (node (node (lf 88521290514576) (lf 8634058121173113978952) (lf 88521290514576) (lf 88521290514576)) (lf 12618104419007622332438) (lf 3522871) (lf 8486421093999130017820)) (node (node (lf 11068532859376786243596) (lf 101166210138120) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 108203214782563847118798886) (lf 3342701) (lf 112158239719464)) (node (node (lf 172627285393450) (lf 114361960628260) (lf 172627285393450) (lf 172627285393450)) (lf 131407411994831) (lf 5771788299) (lf 981879282807259180)))) (node (node (node (node (lf 42334217805837) (lf 918836583665713204) (lf 42334217805837) (lf 42334217805837)) (node (lf 5033746499) (lf 1071957877524906022) (lf 5033746499) (lf 5033746499)) (lf 2023651) (lf 1026937269984591883)) (node (node (lf 18143888236557) (lf 8486529194683838267446) (lf 18143888236557) (lf 18143888236557)) (lf 7449731147) (lf 3195157) (lf 774704903586414620)) (node (node (lf 88859811084653856798556166) (lf 981896877006602316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 120410617757850) (lf 3162443) (lf 1026906485001322524)) (node (node (lf 16040583343) (lf 14495809548) (lf 16040583343) (lf 16040583343)) (lf 57731273269289) (lf 3391869) (lf 918828887084269612))) (node (node (node (lf 3288473613) (lf 112155958018100) (lf 3288473613) (lf 3288473613)) (node (lf 98530627489893313900199942) (lf 108864403341382) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 974951) (lf 774702701744554008)) (node (node (lf 2080595991) (lf 1053944574500323386) (lf 2080595991) (lf 2080595991)) (lf 5436465225) (lf 3490077) (lf 7379517370382741323804)) (node (node (lf 57727112224777) (lf 8634112170965712289876) (lf 57727112224777) (lf 57727112224777)) (lf 23623090208) (lf 3408215) (lf 119852807651368)) (node (node (lf 12550856883) (lf 828753600967917590) (lf 12550856883) (lf 12550856883)) (lf 13355929156955920744490) (lf 837755296490422283) (lf 7379535393577343860780))) (node (node (node (lf 46731190542357) (lf 8053768244) (lf 46731190542357) (lf 46731190542357)) (node (lf 14564270279) (lf 130856380727406) (lf 14564270279) (lf 14564270279)) (lf 25636487262) (lf 8412535036313332006936)) (node (node (lf 2214846493) (lf 954873077937373256) (lf 2214846493) (lf 2214846493)) (lf 6107586627) (lf 3522861) (lf 837755300651417628)) (node (node (lf 1417261) (lf 1053967665184194660) (lf 1417261) (lf 1417261)) (lf 13134604257418583777378) (lf 3391845) (lf 954873077803057192)) (node (node (lf 135802505322663) (lf 101166210138148) (lf 135802505322663) (lf 135802505322663)) (lf 7449960551) (lf 954857684640038923) (lf 7822338316140471222316))) (node (node (node (lf 119309428072601) (lf 8412616117599299239990) (lf 119309428072601) (lf 119309428072601)) (node (lf 128657491853515) (lf 1044957173837004894) (lf 128657491853515) (lf 128657491853515)) (lf 3260681) (lf 1053925883742339096)) (node (node (lf 2885984291) (lf 1026930674257133640) (lf 2885984291) (lf 2885984291)) (lf 119311240331416) (lf 3506491) (lf 8043735265026314502172)) (node (node (lf 1441965) (lf 1044931877552914440) (lf 1441965) (lf 1441965)) (lf 135805324288199) (lf 3482023) (lf 1035944469373550632)) (node (node (lf 105015911276715) (lf 1044943972181000228) (lf 105015911276715) (lf 105015911276715)) (lf 1958097) (lf 8053489675) (lf 8412697176895033917484))))))
set_option maxRecDepth 524288 in
private def p20232 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cf25a5c58f0ae52d265898450968f006400b8b4581d6029a5a1cb1f1683152459fc58f08a12cf61a483be96770b541884b3984be091a59bc351078d2cd60c981b096670aac19c44c7898e047a4d5c40913552b260c98ac89663034c01b4b2f9642008a199c0d70665132606984c88667067c1994b2d869e0f32595c1b703ed16b60e185a989d2141c10b45a785520b3a20ec50108391696024857e88d701a4235808a8b47123401045a1856e09322cccab106c915fe0c1857e8b07060c2c1459188aa162628682188b0f067c10a4585830605842c1c0ff0aff138c0a5457d8b3e156419e41eb8a52167a0f1c1e3084607aa233c0c108cd15e600b857888db00342364121831a048200ac009002900460048010802700240094363885e0d8a1b2c42f06c9009600b80248297006c0a5408b8032022a120c00f0481008600b8020847f003c11f4243801e090a08fc00d023d01a6005806880cf002c033426f803a09ba011c0170045071e21981c6838b10cc0e241c988660722175c43105d50ba621882e8838710cc0e14271803a09c2173c43105cd0d9e217836686bf10bc1af4361885e0d822bac5910b0915a62c885688a8316442a044f58b2213d22b0c5910ac1156e2d085868a4b168429244db8b42136a25cc5a1097111a62c4846889431624250451f8b32160a230c59908c1143e2cc851e8a1b143c28645018a1e1402277c50f09dd137e28784de8983143c26045598ab615622a6c55b0a99150e2ad85428a73156c29c45298ab614a228ec55b0a3912fe2ad84be8adf15fc2ba456b8afe15aa293c57f0a4d146e2bf851a8ac715fc2b1446f8b5a11ba2b3c5ad0add140e2d6856687b7140c1ed457b8a0615f22b6c5030ad915462a8857a898b154426244558b5211522cfc5a708a9161e2cf84548b03169422a45778b46115220ec587083911be2c0841c87b715dc1ed400788de001a234c469000d11862308006960710cc58144c9833e132226ec57f09b92ca609781aa8a5f032c19c44b38a5e12ca57dc3270fed148e2818522895b1664256403f802e00fc0b48020892f06641fc4029892e00a24a3c2db154915e657d8024894715e425144918a2211e2231c02908c612422cdc327128d14862cd8520964f002401484910b3211e400a4b25835e00da57cc02915f201a224dc49b005114b623e852c8b071244014446d88da047a272c5a10b061072258c47d09c911ae25484b088cb001c014846b08c9135e2a884d68a33140c28c4afb95f600a2249c49300512c8e58a821c964311f42444b1f85b60c8c1864b1d8326084a0a4c01b02912c3e2168b0e9637069410e4b198b5e13ee2d084fa8a5f15e426a448f8a5e140c2474b178552091a246c4d70aa2123258ac58f0a11113e2278b1388aa16342d0859e899f15fc267447388e614e2588cabb067d2c3e21b844e961b16bc2a3c5a10a8d2c2e196885c95b710f422781cf026e085a27ccadb09f1163e2c8858e8933126401445338b4214ca584c433036e0712583c21715c32b8427c4b0588820c9c22e4b03836e070a580c1b903f116ae2d685ab15d5132615680368243003424b84c900520f9c09044d1829600a423584d088fb162423e4aff8b5a13e2271c4d109c606aa243c59b090d2a7e20e8455153e160223bc47708b92bf6216847715d52bee24885990909125624a80288a27162428944e38b36138a57bcaf7005112a62c484a895f312a42c4849495ef125c255806695eb0f7c3d444a58b321292233c00b08cd2bce008802915e611e22b8c5790965131e2b884c6895f166c25745118b321442235c59b0925119e02c802909261254233846b095e12a4045832300d115c62cc8478893f166c24f44cb8b5e16842b8446d899600a4236849895e716642484af1886e116c577ca910899167621f84f788b611de2d584770423167422a420f842200c4107447588ea13da567cacf09f111ce239859481cb039419f4aed88720e6c2264aeb886e1172565cacb09f12ba62c684e98b4213a2238c58f08e2142410b452b8342085a231c4630a560b0a573c04f01ed2b96222823d05e92b8e01a833895ab11541a08ad50b3d2b8623b850495bf110c22e4add81da086256dc4770a0a086256cc50509e316b42784ad7867a14cc56ac5a10aa92b4e075821889d713ac10c84710a112b462d58acf8b5a139a566c1c5155f115455784ea88a310b422845858b0a107229ac5910a6914c629885458b5a1512565c5ad0b152b2602681b0958f11c427a81d08a7b16b429e4ac582ae081a561c59109d52b060cb8154957f06540ab4abd867a2aee2c785910aad2ae622181ce956f10c416982e6956b0abc140498f931e094c4c544ab8af212aa559c42f06ce2ac622a8561155f16442d14aad855e091a555c2b105010cce15c803681f7032c19940f581f600ac07a4335855e09ea198c33500660cc2554c293054e09ea553c455042e167c2d08506954b09b41e88aa386162a8622a8545153f16b42ce4a9d885a113c1b08a9b8b1a157e2d0855e953305cc54bc45509ba15fc2d24a958852108406680cf03cd2a4e22d8a918b162a3e2d685aa951b10b421d8450951710b421e8450951310b42288415038529960dc81f694c72994531837514412a1e0ca812c950b0c8c16d830a95070b04541444d885a1132541c23d04b5) (ReplayFast.packedGroup 6 0x225264cc71f189e253a449cc99128624bc6358892984b30945454c99992a32643878c6b0d9932660318b9305d2225c64bc53b09de2f9264ac725189e254a2d9c5b31609324e582885c96ab03ac4e3cb551515266e18d8429040a0534139814518fa266c6488c7d04e609ac6398037041a08cc436885918d6206a4cdc6bb10a621745d480eb17260c9c4e380a113353246216843110a9323e0628036991b06840bf4c8b886e0f7c1a58c55078132262c68b0e98f710dc54e409598f60252643c17f190b101c1b44c8385f626524dcc32710b926de4db89b1067626e263dc27318fa31ea052c0eb014931fe07589da84cf099c63f4c81832a057263fc261071502560ae8031012931f60d7817e98f70534049803698f3213c4298c77885e31ce1e78c7298eb0ba420d81c498e70d245c04b4b96962c3a054c43100c602a2638c437169131be5898b0e98db21b41e78872975703ac5d54c6b864e2e762218b9c97e70e745f942f788760bda634c3cf18012ed60c98bb4982f034460b4baf879e2eba633c03b004931960ca815498c7055c01a827c98c3024418e4c5f8122317618d84290411316e00c801b03f9066615c8199006d316615a8b388c4b00743128a850c5905d6089817498af02446264b9b8732043c1eb8b9a832306440954c5596961142629c427071930ae15c80d7066d0bde16982f69847112c1a68386931f308c4c74995932a308e6158c2298a31c6c4a5893910d2313e0318b92989b0b8c18d4aef886e2bbc22c4b2180762c840084c178562305a625c04d01f131260a8817886bf0f541af4c47836a2a7a622c44d09ca1632621c2d505cd31062998555068530fe16a8c38987b1164548845088db03f42364c3b88e22c3a5d5cbab06852eee05d804915f105260a484d7177530e629982e6986f036c1a14c358b2a036c2ac8342986708741a185590a152d9e06182f300d100f617a854316cd008e051803d004530c61e98b488a3b143410b425b961e147412d4c2f89de0722616c44d15d20712615c25504ae29e2614c14514c9309e5d98b0e88db04bc23649d593aa09544e84c258b1a13a45f24c2394ce0964536497f8b1a14cc175497992fe25e228ec51d0b290e3e27481c887170e3c20f838a98432af45874c1f961e11ce2398ab6983b106c20a82f4983710dc22c4c1984ee0f1a60bc315066d2f9e10f826e977b1634540c4e9038529c60888b02945b157c29f4a2b8a662ef24cbc25504a6265a2d6c1b50b5912c65f381c2835712c40d54a2594e228ac512836d145929c65408a6f06de29c2540c37106ea2a0260acadf1827085c608c50d0b6d25fe097897e981f02440574c0d97ae2c22605c1350262279a2a9c53d0aa50f161e183c5070d11b60c2846c8af70574266c1bf040912661fb8351070d11ae00580c30931069e05f8059013a01cc235411f803a0ee408081a7023e15ec26641a7834e13660a584d90af715ec1f541a7834e2f8e5f183ea981303b4603cb55161d3016135831c980716042b783ba8cdf300c337863b00c21c02337c05d00c619ba601c6590d6e017c4274bff87aa2ffa600c34906bd2f66209841517b12ffe1d0835e975303245d44bfd8776132c22c4bfb87b2007c148c5810a4e0a425fcc27505292fde192830a97eb0f5c08781a502ed2abe2198aae97e7046c50e4bf18aee2b0c0e144c7898e00525f7c42d16912fb61a3842f153d2fae5d5833e97d30f7422d4be78ac613b25f2c1b503892f8e2a88498815302a422a4aaf955e2c0a5f0c34906c12f7e136830a97bb0b541744bdb84da0efa5ecc2e9038a2f5e277853a97ab0b8c18f4bd38b02158c1af4bd185aa0c945524bcf887a2f3a563cac70b612f0e2778bc2979f07445e6c451179711d42cb4bc9864a0c325e3c5750b612f165c782e69787165c2264bc1832a049a0b7c43309d2156c0b781c88b3b0f4c1ef859c977f0f4c0a3821115fe07da5dec555067d2eee00d81830931118600680fd08c12ee600e829d0a3d2ede21f845a976b0134064803695130864283850909d2163c5444bb38b56162a5d8ca9b08992ebe1a48364975b2c4c5454523961a0c32003c523000d14b629682c296432c840104bab8ab2167a5d4c197006d2be60058af8974f03fc0b28148974b112c2154ba3830603fc0b0814a80df03340374ba1855e0922560c20115812e7e5618508973b2a2c548845c97370d1c1b04b9985a60ba25c9c2d317252e5e19f8b958ab216d25c9cb0505d214d42d84635832e08522e2c5c50c6902a626080a8972306d427781c2971f14e42cf4b4d864a0cfa315c2e305dd17162e2858d16c1183e1e78b4c8b8b151c5c7862b09f612e400c801b168e17145c4860e971f006400e8b6a971b14cc2af835f1717105c173460f83f6183a5c4c09101652e1e1a78368877b08442b383bc970b0c9c19f4b83836a07425c0c5810ade0efa5bfc42506d12df60488b7b84ee0c7a5bcc15104112dde5b482e896eb0d3c1e34b7384ee0c625b8c4bf0b3d2dbe048831a96db2aec2284b6b864a0c3a5b4c53916cf16542284b6585aa15245b1c53505d12d8621b845096bf065c1094b5d8b1a11425adc5550aae14cc2c782e9082611425acc2bd06792d5e1718318964b06b45924b55962a08625a9c06301512d460a883c8969f054410141fd836e07f25a6c01d0036)) (q (ReplayFast.packedGroup 6 0x163c576499b992220f434688508def24e466c8b890dee266c64589290e4a018c11680eb120a0b0462082ea991710dc22885970a1a2d6e295817e92ff018c21b897f08a1266e5c4899a922b03ac5a484510b1a165425c8559168a0a241a146f79272336464c8431028a2e241358c790dee0f4448a8b5b0d1a1c8a5adc3d112cf10c463849158862018c4b346f798f205145c4826b0dee1bec4938063078215cc29a8b9912311bde48a8c8b0ded24560318c8b01d62d6c19f8327122933960758b22993324e466c814504d632641e884310b3e14e45c58b80993309ac4248c8b108a31e61a683ab06d12e3e153827c927331e40a28cd904d624e45c78c77121a24bc1ea8c9588822ddc4a14b8f921224ec496844107a224f45bbc43316911a361e8868c94570c9c5158b98927331e40a28cd9171209ac49c8c7708662ddc03189b712520f545c782ea936f2f644db4b7788661c9438786f90876326249ccc7919b22e24135893912be25345bb871c9273051449c8063192a10cc5ec8b4908a20f442c6891318730b4c61c49398dea0f4449c4c9987aa2d2263cc26b19b205145c48c7919c63264674843119c933a643583a30e8933966728c730d6e21640758ce7864e2faa64ccce308623264435884707aa31ba64ccce518dd0ef667283bc992f0abc13e4c95992a24f463b8c96992b32542198c73193133961e88c771085338e4368c7710e516262c485b6999b02540be409799b2333404b4ce1836a0b6c54f4b65837e08341014097812a336404b8207041206fc5b28214812f336404b4cdf879e11da66ecbbd161d336e1a483cf15620d825dec1b51779336604a827318ba024c66c4c0386920f3c6014cd9964a05ea3c8c3a707361e4266bc55b0b5e2c1266ac0330429334e5fb841308b92aee19f8abb0899334619f8ccf864e251204bc097199b00cc1404ccb89fa10dc59f4cc9885a10bc4364cc7993e1142662cc9f161d32e62868ad2996b10ec5a44c9b819e084a622c08703f90766203817e812b02540ec8c45028a08cc64d8cb9198632d2591cb2308a1330e21b826b064a11442c685950a8e15645b58cc1867e021c65fc0db016132d6219826b196a31cc49e4b3d879e2cf265cc233028a32e421b8451197b165c0bf850d19770684657821c997310cc1358c7312ad326e04a81d9046609ac64d8cb5128624ec65c8c7516d532e62a4858f161e32de1d18780996b0b54135832517ee151c659c555067e32be06d80b4993708cc622893512aa256c21b8c9b18a311442c68c5109d232ae20d81c2993704443c64c838886116a63fc0f1006d31161198c4498eb021c0594c6b88221132628cc390b1931160a2826b18f210c40ef886518e621825f9c34b08723112567cacf16552e4e5878acb16552ba65748b0e83b3076404a815d16cb00d41404b63886e2d065a0866e95432b4422d49d5813a08624dec0cd012d26de22889b58b1a13a42998c74932b106c1744531950a14c45cc498f977a2c3a4b3cb810aee105c5b14939886631cc2ad8b810e3e163420884509257021c05248e196ca19ba41acaa10cdd1df6192832712551a361a58b8083b302540ec8cae871f0e3c2c6466f85aa2fda2bdc32507be31fa0ecc2b3058a00cc017817f01ee07621a9c98f132907fe21b8c6b042d07865478b0483bf0b545fb853105cd07660d0814d156a051413580970466089c41a8433080e259c2bd81ff042a0764639893d0e0224cc3be88e101d60c941d389d883b310cc63983530896077c0ec81e118a202041ef866f137a26d41b88cb286a710cc63983530716075c0ee808105f619bc659898f172623aa1a9c35308560b444ea457b886605340a2826b040a15ec2118427024a07bc1c3868d18e624e464d877d17e6223a346c43318e626dc34649679956085c28384e90a660b9c20d82d5038a018c38b4835828a32444b38407106a320c17d898e93ab0b9c28e853a906b31cc41a496790ca1aec41c832501d627544b34cb399322e4c6138325128932c61928c26995f02541404cad951e2b7a655c943126a24ec3c083250746309a4dbc063136d1a3638f868d0e362fcc3644c9d843a2c542264b7785a6327204ac095171222fe0ae818f02fd224e55d8b0e8a832aec1a1441d83fa2b3c5814095812a0c6c2128893083a05141358541117e321c2198c7316ee24f4654c43b194f0c9c650cbb308a12dde639892c917f051445b8ca3125d15060a2826b046631e220ec09511260c6c212842105a222fc20e8ca087830d2c1ef83c0883b321c2188273028a09ac6398b77086232040a283270a822e4c031841d07220e241d682468a8311041ee849707f611641c685b10472150417a4b778e16253c031843716ed32860a2826b190e10c463986b710b22e5e19380eb088b2e5c582441d8db21c6c0db8b2b0696111420e48bf812a224c18d82d1028a266c650870f117e13ec652c50715a532866508ca3965614042db8b0499431b7464e88d0917f2cac45f4c9d80c6327264fcb1515a5266e35d885d064e03ac5cb8c9291270c6c21482d1040a224c4cd4c9d88762dda449c14d028a224a64dc2331279325e3828943125e31f6569843b18d72cfc284489384e631f4219826b006e08cc106889318e6325c496893d18d6223a64bcc99192e1c2c63586c8992f018c5c982e9192e) (q (ReplayFast.packedGroup 6 0x2b0c2a284bf1a26044c0e381b312560822689c66f1009329e218880b12ae0f4c41a4c5d8226336a5f8c97f04352f46054827e95eb10c44918bd112ad086e04d80a9043609fc04b843104d62bd410885450cde219a2eac1b30411086e04d843101522ad41358bf1079e0d2413f809718e6300c2bb83dd0ac2175462e84371a2610c42cf84bf042215142ad85070436329a689c4310366108c2138575070e0b541d688328437051410480870435329e33787a498bb0f3c21882110ace151462e4bf1813610c4054826b04fe025c57a82110a8a159c5f88c7918bb3424337886297e3218416a8bf106152bd604d83d30a521e94140802f00660acc63c8af501ee03ac19289da97e30cb442c45a388662fc21f2c4311806160463983e50ac6149c5d7828f05162e9c02085a298ab00bc15381b10819140e281858a903b036c10c4701836a111c2374529879e0f4c3d3428d88722072054c0a904660a3429485b3928610dc653892e8a8307842c5452984d615041468d130b66315462e85290e0131563f787f30fea1a7421b8c5518bd16ce42986b1109e317c2d9884a9a270a342a08d1708663464689894307a603ac22a850d16361e0a689c5411a3210dc68980eb08a216542ac833f064e24ba1ddc43308aa143427781c308320eec68ec3dd1a3714ac2064d198fea10dc07584510b2a156419f83270fd5345e14685410f42214c42a8d1387a6342e21b8bee9a0f0f5c66c4cfd879e336267bcc0311a70f742cf855908aa14341a18c6f057a0e4c469840c99e714e455b4c95956e1c3a34fcab70d3d0a361468233015131a60df844b03d11d161c98c6f161e0f4c2cb87450a1a2c6a5e2c32708890f8e2188bc4851b0a34218854107c6257c4a9881108820c9c1eb847687c70a341f1854104d631a464a86bd0d52044c1e78cf1886230ba634c43112cf253c4058441064e0f4c23b428d87c6150414685ab18ba259a5decbbd1515259e35383d712cd16ae21b8451129a162c19385aa851b0f8c2a08c690519325662f814518ed31a61e78966851b0a3462ec09118be0c6c2148578851b10c414686a298ab051462a8b3c985f16042b18bae8b67051459e856f0b6515e6102819702ad0f8e054854107c615e44bf80630862257c4088b8b82260f5c61745798a8202a41f1843104d615e45c58c73028a10c41e78d069863044c5d74b8b80c610c440583d30aee14d45cc894e8af31504054897f07c70f8c2bc87aa96cb0684553457990d60f5c2bc46f781b608722bcc43118e221ca1f1c3e3086209ac37b83cf18e615dc22a81450b1e14342608c5d010e15e410d8a8b0f3517561d08c6887c710c4139826b0dee0f3c6398c0308aa051428684c118ba021c1f1857984361eb21f1c1bf028a080c1058b6503160f3c14183e3043703ac5a2816304350f8e2ea803707c62bf45a28039065615e237bc43110da1e9c146c437186102a667b8c5f0a8202a414686b108661c1434e83d304d616042b78d090e061bdc63c87008def1c14294c3d3086615dc2b0834902260d846788706851b1504054828d0fe6243442983d919290a360548cf70a8209ac1468c790a5210cc37b83d308aa1604260856f1a12242c00f8cfc8def1f7c68b87f08a5334144288c911a190a36054854104d61bdc42a843304d633e43fa859f0a52115426f893d0226300c66d83dd0726243c00f828d02ee0af45c546f799f2336437b4b8b8342103237bc42d19f21e84679883c815333dc62f85410152342c37b86f90d4e0f645c5871d18f21c84392843916ee1c925c5c3d9022610c42cf85770a7215845c583648def150467b8c5f0152342c218826b0dee31e468986fb0e46345e1e88d0c9a27344c68ac3d319b1344e677869a8def150467b8c5f01521bdc354826b0df633d438f46f798be1bda688c1131a1f06d40e14d0b886209ac35786950d760f446858c791a1a1ae2685c6bb04d61abc35b8cf587a210c42cf857718e614a42b0828f188305945d740a999ee15046208cf512fe24a440883d9015130be617845499eb09ac67a4c4199ee15046208d0b18f210c4135897f1a1e0f442c0856f015234244074d0f8fd2249c1e98d0d8b0215bc68440a9803e02a40438c5c9a17310467b8541086233e4683c4550982018c4958c5c99f30f3c67c4c418a8234142188d070b3e14a41358d031881341e68284310b3e15646834d0986960f7c1dd4d0781d60cfc19387a29a0b0f4c1e8879e9a07007c1474d01803e1eb267fc051036133f662e80871689325664a892e99f710ec5bb4b9197221152490c92107ae0f543f3492190120f644904cf987a60f443f24cf78a82318a67ac4310f56211c1ec8cf3803e167c294828e99e30e8c3434cef87a2336265cccb908a933b61e883cf108533ae392843708a2162c5478b050e1d33a6097821699b310dc5bb4c99886e11442c58a8f0d672c143594c8b88aa266e28680eb133531060758559067e0c9c41f4aed87aa259a2a0c54102f9266e469817a92730f441e7892291cb06840bc48d38342086a37bc68d12cd0d7e1af8a9b161d1a361e883cf0de915ce1938afc8a83336449c86f7028a2e2463c857312862434382893f01d608b447282c10a822bb22b9c26b133610cc2b9890f0d1a25022b9c43304d615cc1e88b8108222fba2b9c26b12160f04116857311a6) (ReplayFast.packedGroup 6 0xe6c1ce875e91c7238c1d3877e98c710f421c889098bb06d421e81ce98ab10dc2ea4a79834a085a4ebca7913ae0cec53f4c5180da078a620c32310bd30be158833890af0c9c1928856982703240574c03885a31ba600c3d9108d2fc64028b1f0ff92b362198acc97a30b8c62b8091158b0c7c1588ac506712dc61368b7097632ec41e883d30fd12ec640883d912512eae1608a72974f200c1ec891c974b304c22d4b91821a070a55fcabf040d2e2e1c6838917030adc1234ac58062035c5624b71842215141928bf7082611da5aec32715dd2d160868d0e968310f45bb4b3f8a0e0872591cc5f0466318a072c32701c92a760b481c8922b2c3c54e858d08322a0241ac41509610e3e1c78b0e83a30c9423b402583a2009413f40a5995a162a012c1d1004a02944398025012a315c35d884705c60c6c0438437085a2452052c433004a025462b81d105c60c6c0438235106a257c494872507aa167c25f80a500ba18ac33f82f917560b04482483598ae1b3c38e88350df12c2e2198b7093b30f5c4ec4af5864a333a55ac32515bd276608989d89563044c08887368af315e41044a9f806a3352549c2c106791cbe089872e93b72d8449fc58f13b5113e216844e90870f3c6854025804a074413f474581d63272246c4270405086e2b08364804b025411a8024814f0c9c3fe4097955a0e2a012c09518ae025c171831b0436029c2198843127e088c01286ed0e8a0e94349402584d60b8c18d8283010e07d41e784330aee167c6018c770ac212fc0c58b4517562ebc0208113174e1234012493f90860f3c04a8c57012e0b8c18d821b014e10cc49f86a9022630ba49fc09505c6315c18d8097043624fc0534843812a315c04b82e30636086c053880b07a6315c38f843301d6339c4a740a7810e09ac3d686bd10da31b466485770b3e338c0758561097e3104053421b812e086c367809518ae33641e783d30d451b3e21b8cc6843710b404b809518ae14a410d86b70aee163c21b86cf04461ab41d0844c8d9f025462b826b10861ae42168c0307ba15dc2b083490d5e1b3c5ff86ac908710b468646cf84fa0eb401a8c548437025c04a82e3063608c4294842d010e09ac2cf84bf01d62d1467b8843003e1e9a04bc09703a308c404a41c5837e082c10140a98b2e2d8204bc09518ae025c0548939086609ac2bb82110ab62b0c27a8a8f0a0e086c49f86cf0e3e172456f832b064e06d42218ab9069231dc1948a9f038a074410c818900ae01cc0778af8927f24e42198cb8843724e4171826b037e086c21982110ace31cc1e08b8112ba0d145d240a9812e02a404a48d385f20bba1dec2a7056610320e3c04908d902a621b843318ae02a43468b48815310dc075817f03422c8a04bc09518ae09ac6648ced012e338c35e81451915025e6648ced012a315c135809718ae084422a8c77151e05144cd86b2812f33b435b845501d6266c0a288d3077902560e380971286071c04b80a9012a31e449f8439126a2cfc4edc3250b622baa04ac1c7012e24ec04a88531286341c3f94095838e025c4a181c7012e10dc04a8cb7089902562cb850d012a2f424ecc43317211dee20d8bf68997069455344718866156a1f2c4710899025e05483e5038e132c0548097079e10cc135877b126e167c2a68a8512611dee3bd83cf064a2bf23bdc3cf0ef5213e1e78bb118011dee21b84330aee163c22683a30ef5025e05481c7099609fc499893d19b20f4c3f78cc3012d025604b8cbb01291bde0d086f6899702a40e3884d064a213c119826b107a0f4463c84cb10a1213e0e380a9109a0c9442a84371922337c42744cb9a12132c22b492b87ae156a470c2d3129121be5588c008a2f154428b486580c20ba20e3c1c70152238413581df100621943c6810d10dd14c6277853091c302a4666827e90df256c21b8c50906b0f5466c47458d52317438f45098ac21422337c087028a08222eaca9308a1115e1ef843f08b1071e0e380a907cb08cc13f43bb85aa0f8a1afc1b509ca2d720e3c1c7015209ac1af83e507760b542188b63194e0f3c1a48c0318ee08440a2854506162cec22b80870ba90eee13584310cde20146538113077519be67e8d150ffd0f96337852907c919be29484310af731c44334531882a070a1afc26b06be14c42bd45d58baa2a7a2bdccf919b220146538cf5123d0d7e1af853199f20f96218883486bf21844208cf50f49025604a817a838f071c054835f199a0f921ddc3cf0f1e336c1088393074a159c1dd82c911f10f960fa826b0a6224e40af843115ea20d41f2891e8a6310dc5a08cfd19de246a1afc0a9199a09ac1af886d10ce0b54298435f886e15ec1a48b4110820d7c1d1873e8af710dc5a088608a630b9c29b856f167a086e0a2817c838f02a40e3857b04360a041598ab518f200cc017809b04d603dc337806312fe256c29889528cdf10c443287ab10e621bc07583250e8a27444ec836d13b5086e0e380a90af619bc031826b043610c45c588e1100519be218826b10ca21ac3d582d507ae08442a28b0b061515ee04d80a9012e09fa10dc8e112a9071e04d8bd1012e10c4054826b17e2071c140802f00660acc63c80f704360f4c10885450ace342433789588437203c2bd8804838f2fc404d8bd1012e086c054826b00c610c465383cf18e615dc108859f028a)))) (q (q (ReplayFast.packedGroup 6 0x231c68f895a93132624192886711f21e3c48f810d058227da4c4c98913f6288453181310f2d31ce029806890870d3c4214c0597622b5c1928c0508ee105421f8bbf12c12b5e3f488050fea31cc56b4d1f836e2efa68cc867100a231c0a3895a95af2b5c3ee44eb89d6070a451c45d15be228a68bc80307be2002648c433192116ae22085aa87f3066c093419f833e0fe268ac2b50491344e0f681ee99f733ec3fa4b8388862e0a670c32519c1152e2a584dd02e1343653c8b9f1605341e39987289a0b0e743ec40f1811a0834078806b01b133f63b582c10eed33ee45c894310aa051e0a38ace99430c9c4604ae187b205da4f4c9e90f161d6c1938ca093d3069457088a713d220aa570ca7915c207ea28ec58d0a4a13ec28e81fb0ea233e61ec828e8a3b14742cb4c0b83de083c17d8a4092fb25f44b68c0b13bd33de08681a502e12ff61f182e707a614ec439879911a213bc53ec10d160527a608689e8805b00b4015821293d71f2c0868799028e1d6a4f4c9eb13d209544b547cb9056051c43947338f960e9c3994a6f94de265c53e498184a609644c0473387361cca541c7dd0f97203c1cf87368f8b0f341f881548a370c9c61e445f8b1a164c27d851b03f6117a3dfcc2719421f3a22fc7bf0f961f1454187c0850b0a14613881107be203a142caef10221fa4407845f17620d2c21f828517f92fce2168bf299eb0fec5ba4c73864a20124becc7312f9338e15582ce831b0674093411f831a047a61ec43718790a162da8559151e0cf4160828511ce10c4108434385820d0a670c3271291328622e8b1903f502be19880af067131fe46883df119d31ce09d812f12ed02be04780f1015d31464c38a3b026a2872618c2db065a2b92590c39b0e75020e03580829353261459089a8914710fc45146578cae0cb432a497d941a302c4be4c059172231c4578ad7114d13d627a85b0876f10dc1db40f381e631fa064c0c904252d8e5b18a0d027225f2567cacf16052b465688c82975b0e745874ae995d22c0a5d3c1f318a12d8e09b814112ed2d261a78151079210040bd4ac582a2210e1e683c9056609ea3dec11312291eae048831e8b5710fc4a8457b83e6078a291c26d123114760d2851c88b313bc655444998e608421dbc4410886226210dcc1108b506ce220832d05b6148c22c40958af602540d985ab12bd06ce0d980950af61eac56281bf043611241188cf8843710b4685821b07a61fbc3dc87f90ffe0b4c5b183b706bd1eae0d98ce31a160f4c21b8afb194111260df821b0ae62d0444a421b975a1e9a0d9c0950af6202c43684331861025604a84490f56086c5c481bf036610dc3de845107ae162c40187bb151e2ad23dec42f08aa13bc0e1811316911eae224842f10e630143d5444990862e9c1a483cf012a06fc2178cf50f7a1ff42248ac519c2201267acba706920f3c21781130b3120d641a836099df02441024bb3865a2eca649c1c3010e31c620d830c812b02544ed821a97a310bc6024b4996821eea59ec3d719d9118e0258462951310dc65047fb885e31c204ac21b167a10dc04a8bd115122cf41eb8cd90435025610d8437167a02543fd8a8990060f3c5bb47fb87ae2d2204ac21b0122025466c83cf0ff60c9c544835d184d2a2665f8a88812b0f5c0488437085e11dc1908094967b086c2178b3d0f4a30161eb8c70967b086c0488b3d0f462ebe65f8bc4967b0244104814507ae10bc2ad858115fa16bc2b783211926301459e44b189622eba676c42f199f044c5f8c57712cf158456181c308320d9210dc967060a337c2178ba70aee08442a283250166021c5f8830d0226105c10d4ba799be10bc66b885e92cf259c66f842f17a2335c4a44a9b879e2a6a4b3cba70af624f4218896712bd30c61e98cd7129d2e9e66f842f19da337c217845509de156c2d78cef186221cc4ad8325174d30c66678cdf19de10bc10885810ac615140598087179230c44334cef958a338a676c55b0b5e2c143fe4ac588522b12671c0910af1337e1eb83cf1021336e1928bc9161a2b7a66ac3250cf5333e5f0842f19ae24c25d6c42d07a62eb440d8cfb112905260c1814886bf10f41af4be187ae0f3c3f94a9b889a2a6c5f04b49885e2d22666c44105b60cb4291845c8e5f04443974cc3810e02ba65dc113034a05ca65bc577159a14d44ca4afb864a2bea656cadf15a32b446874673864a0c9c3394095812a0c72562c091158a2dba653c10f0c812f560488bd4924333e44904c9d885e336a5a1c43b1685322e01982ce98e715141864c4181da2faa56bc2c115ae310a31ac2090c6a0812470c43f11d915ee11988e10af52dc62ad85af08b1238604888e10af210a45b4c31f16470ac413e48e181222c8c18e457b846608d44708c91180215ec11a88e116d22154119884919220b544398c4115492da611988e1046a32446008c7091c308cc5b48bb116e208d449b88e107c531be0ce8124974f204422e8415038604343cc4b7196e22ec41dd4b71846a10cc5d88b7096d308cc5b48ba719b12da61198b69046a10cc4868c6d886e074229bc84910762154433887305aa09b416082e70516149c29b4b69886e2da46214abd957a1142486c90d07b20f443f9490d921a0f4c3ef4c019a0a30043d54b7192862dc44874ba7974e0f441e987e297930b545e448e391c6) (ReplayFast.packedGroup 6 0xce200ac047002925b60b08b2889b3062c26c428185620a02263c293171d000600084c692d729e45cf8b90817f01242c24069817e12ac2b880690646022a4b4c2b7049d123e4a883a30f110b0e24782c2847f0fb45a74005800a08fa099c13313ea28740988986826725a409c813312d925a64ef813f12ed06460c8851702c9050610480cf040504de099813912e504d609a8969028204dc09a8969028225aa4b4c135027a04fc0998974826f04dc4b44a6988662fea470c44111c126464c8825714d126560318995159902a658184ef0151051e0898146959710b455344f7885a13da4eeca8b1596299227bc43709ed16262c48ade8adb108c213838687530ea4623856d0905050609c8141027e27722d4c5a91605314e2118c5299d3105c1b24cc987a2156a10dc21b043127964f282189967157c655ca8108320d8a07dc31501f520d61ea8834820703f408181c298cb10640e1449189222a0a630c04d02fd3146012831890df0f3c4374c058cba044c33e40618e0e018435e4bcb82222ba2189c14511c90a061898280941f07944f7c1e901a601b24f0c42b0722066c0ed812492f309dc6304971887a0e746028bcb161d117e068845e826b04d44bc8970826b278409a813113dd27864f0813b141d1ef621b83d70f79306e1928c1a97bf0b6c5ef416586a20592625c3ed166d28fe51f83711421311e01d8014987b111c602c11b13112c1e5838a6496c72d8c6284bfd8f261d1c089873697f30434087886c8f371e6c40d810d0f711e6e088810f0f352f5e158827a978f097458b4bbf843e0a6c1204915864a1b9228bc195024912a6157824e85bb145c1f541d3801600340e9419d895211a416e8c72825706740954835922a104441a41ab808a06ac00a4bb786460cfa1afc43306bd0d66169843306be0d645de47e58fc21fa439583a3074e1f943e8822915ee1f7a18dc42516d20c6a5cacbc708b92d3e1a88388967f0f745784af788e62d8256dc37506de293a563c443158e2b7a56bc95f07aa24a2550c153029a025254ec055013a010c04580ad00252a0e14d821f047d28f602a80b9011528d61a783c893cb27942834a3196122f5c5cc4a0586a22d424f9cb610b2e143456e49ed87aa2fba4f5c3c9028a07f24f4c26b078d0f0e1e1827c93cb13ec14249af81122c7a4d4c06317c9269e1ee8c3c9347284c1798a1a933f06dc23749898372073a1c2c1bf169d06361c2818c82df01cc0b7492b8866332245fc433188d138e0c284e2905710b456d480180162bda233c01908cd05be05d8c7282db20040b6816f167d20062ad85770a0e2b0c54e821c8f9710bc49547c5867a2e5422e47bf80c62c22399c0eb067d16c61e48c65072115f653f8a6b04ae264a056c4af08f501be056806f0101159e21b85aa80f3112c1c6402d846a31e401680790acd0316062809880f301e4016817f016602d40468c4a8ad30b145fc4079805a01e42b3c1d906d20d3c29b4079805a0bec038815f013605f40bf8bc1080e0da4213841f016602d42b3820100f2344a2b3c98513e626a40988a188a6f22fc0be43bd864e15f2145caa116050a160db81f883d70434686417382c2085a0b2c3ed079105660fc841508b9029e0b08b2a805b08d463c802d077a0a2c04a8173012a3244053816502b2106c5fe40a7812a33ec05381eb04d60a541628bfd05a20c7c18c808f067105ce541817283d732440f588710b3a21ca0f5c1eb07a608442bb85671586342458188ce83d71e6468688d082e71f3c3d68737101e204421f834b07be116c2d785b10b6e13a42b4850d160633a41bb41658f06043442a415982ca04340ac41658eb62efc3cc415990562efc43940a799f62ff416a8d18805b00b45bf815905160ef463c8095014e0c641908bb11922056e2ad8cb2814f2ec46488536805b0ef41458c7907260254053815b05f605941c980a7176202540d0802d02e627ac17d8a3482e7324422a84df0aee2b0c67d817307c632ac3e54159877a32441458bb104d607ac13e8035012a27ec0ac87be83d71fa40f587dc814f029c142428b8e662e1a0f5c2c103d60a2a399c2330e651efe17d81648e671ccc60283ab069e0ef43e28ba10726101405983fb010e0f240a285ab13d2029c3df473387560d3c1de840507f60f245ba8ba1178202cc60b80910402262456b4337866e305c22fc0d704090ef663c8b610b162a3c21b83bd064211721dec1ff08be2edc399823316fe0c641de827c8e67117c0ff88010e66025417d899e900307fc22f8bb710020bec51e89af02d22812399c7331a0a341a4cfc15b02cb267c51889a702ca27b24cfc99f02c205a44d1499f933e058c4f24bb78726347a400cb0f0b162a3c61383251002345c5db4d1f961e165c2868d2088bf117c5c34cf5881a14761ee8c5488bf08cc67a8d1f04f60d3c1fd83c90756051421b826b07262c3c2cb850d016a02cc06d80870122087422f851d02da2fba68fc39304f2347a690c81d0169347e58785970a1a163421680b501b60bec68f821d0ab605b40b5899e9a3f16542ac8afb067d07fe0d081fe9917102c14a4c8586422a224fdc03513f530161a78c84966b0c0c0f88a4094c700ac6454a21819a01b2016c02d166927ee01781b08a472524291895293ef0c84613453795ae30144fb85368f8b2dd41a787c493ef)) (q (ReplayFast.packedGroup 6 0x13e413b8b7301da0a5415580af0cd1161655a83250b5e162460a8cad09f603bc088858514c9111e21786d0834f10bc36883d5079e2374482891511f209dc6258903088e0b4416981a716e5245666d8325010e32fc2c446d18886346447846bf864a06d421e842d156a074461385af06ba2a02233c9f308ce1afc5b08a890da2162c2cb8b370a1a2b4c48a446793e61afc21e84510b2e143459a80710da22b4c23346d196aa1b4259ac20f16691afe36786be93e731bc4f98b9c90e70c944394b9d995222924f9c09b13e6119e0dc8a8b173a2a4441c8bcf0b1a165c15284fb0a1a29940fc82170306119a0d3c321034d31be654887a966f2a3c57f8adf06422cdc58044f98b1213e41908b37810e3132233c04908cd126628b8096855f0fdc24c82af166d1c063808b36937b26f40f648fb873a23ea635c3cf1209304e609873a818b03140594c1382261ca237bc0b50dee05fa067c0cf182530b61918b1098432e3c18e4bed80c628c2380caad072113f61ea83cf11b5111e1a381b7088e1c045f6857509ce14141e784fd14e2343c05fc217043202fc0fb4b8d87ae0f3c3ed45b186a216c23b3c3a3072a1d9a55dcb8d191128a65bd8b7304ee08041e5833305960a52246c151091a0f3246fc87b10621b8c4d488de818b031405a4a0382fe06b40d780b50166323c162829504ea0ac401285368263280c4c98131145105ce0b98a6491d306d44744027804e004a1f1c2d307c5161e1e88c02873f30642128b72873305445bc8207084e06fc06b858716a10e5e1cb839912ba0e944814399873e0e6447f43978ed61e4c1cb87968adb0c9c55d438d884e108c1c68c6f0ad913960db84e5068a0da25ffc28718cd2f9e0448ccc927b10bc218893c96330c04315414b820206240a540ad93da02b458c43c3805e00ac19c42b385660f0a517c347022228ba548ca8b1522320a5d5c02516ad2c865fc875a9633010c03b801095b3006c0c184949537054451a4a778846109c1c4492394ee248c1ec880a94ef0f5c1ea87e892bf337c40583d312bd29ce1eb83d50fc928de13b8b36945f0e641b1415d887e0572489cad9043123de0a281fa90df10bc43744f989f22c02474c43d18591d0e4748837074e1d0a423c3a107aa211a345c71302221a2a479c6e9073a1a12030c32500c123a61ce8b2082b3153c2a685010b6a05622b1c3d50ac501860448a2e80bf23a4030805f00ba2152474c6710c7a018c32e48d596320a12419c0eb17d51f1662583c502c9150e1da814a8a8310fc075821a8683332c14242f581d61ada0d3c1b9034e2b7a144c0ab05120d020abc541089900f617c8aad0496312c0ab82f9046200f212dc2db06460bd20aec32508b900f65568247056a2d5c1258b170472057412d803d0a86235463c891307421d8e1e78c028a870c941e8826d14e60b0466c883084b7092c11c803d11de245c19282c118420e8463c894c807b10ec16d8323007905760ae852311e224646708baa82bb0c8c16d844105ea150c2da845c82af096c17c8247155a0ad45ab803504962e043e288e911f210ec62588f718f223cc0ab839315361d8c088883282af312c47b88f90ec60e8c577842708460e2453b83b9146e05740ab81bf01f91f1617c8aad048e0ad412d87c504622d5c5b0858b0b2a2a3c2ac8a93160a24423e2cb5712921104118891f05821f1212dc2f9048e2ab415a8b57047208c44398ce104b60e9c193878484b73384439825b10e60c9c1608910971b0f545c64a9d81722a725e5c3a317952c5614d8be68903031c2404a3d8076004a4f6c09d14790266066809889c704f4271433785620cda451caeb114526e61ea8cf082eb0f5c0ba411f801a047a3c8c3a10f2121ce19388e890d72ab458b829490bb10b421988668b4f09742d3416382c60082429c3151555211e2168577089e15842088bfe8aaf2a4c2aa85570abe163c6358bfe8d7726e435d483984322c545b046bb90ba21cc58886bb1a2e21ca35dc87310ba10ec35d886b10a620e411189ed108d214e19386bb10d621cc1d08c268d7703ac35d8d1310a6348e114802c9a27344c4394c3381d630ca690c3270f89347e1938d0c9a330c9c23b4b1196222a3268bc8531a272bdc42e48d385c6234a686c0eb0b113426220821718221172683c08908913416580809d138d2a1e0968a8704050bae03182ea952f02f46134177803e2a5c0bb4cfb86a20572638c3d90ab5134600d84d0825b066c0964ad995b2073a623c43d089d158e08883618866160422a856309de31941b04be9868a10445f483c8958f2d3c2128b7a834f2b1c2d785b709d213ec2868b090432069c0fc4c2f8b6e117254ec07715390df615f8329184104ae1be812a945f2bac2d78a0989f6151c63881f893c70ebc5c34497875e0da20cfc497033e080a4ccc15102f925ee1ea83cf123904fe2198aa6826f04dc5178a090262266209bc13712f604fc4f14c0d9896059419a83c4940b0fb45024bfb9442079a5dcc063181a0baa5cfc1bf0f552e46112802c8f572dbc3d5845f185d0f360a883cc969f09dc1e64b29884e107c0f2452f84ea2cda262c2ab0a5d120603d806c81fb145c0be4015826203f400a8115098a1202593c263059d2b3605e8bb881f70ac407d497585720ce2000c001164d0a7e102815c823f0a7c08f497381ae) (q (ReplayFast.packedGroup 6 0x33c3a1806b038e033c134822f03ba099c1e880fc84cf033c3b4839d120103f65a080fc80d7071c067811f045e0e6c1d380010f2a1d3c3b9843d00d502a62168451015216320e3c27f04ce033c0e3426784ce09fe0168269819e047a133c0cf0e86033c47180cf00020e9c1cd874f087a11442c684e913521a3a12ec7d3021a1d820e3c74311c625fc47940fd80021d241ce8880819f033c11a800104ba03f40e3827f1a1503f61c9817f0802102c07e80970529097663c825c84c309843e883d10fb509861e983d911b509760e3825d0002119c04a842d04c20e8c65c868484c332e4373425d971a1f5c1e988fc848b2f3462e41c798f20dac0e342379302260c12b8a48838f0e840e340cf98f2033a105c6c303b62232067c001076e033c10584510b162a3c223420b819e0dac0e3c20b074e071a067c3a307421d7c00083a107461d2423383b708a216342c584e9151e08dc56f80cf10e508de1d0800115ee237a0e3cb610b162a3c56f8a91054a165c28684f10b1a13a43a085d11a1e2e0c62e89c7042e02ec0e3420b80021d341d3887e83ff13a45a241ed81e602d20f4c34d171507763ae839d11b102a62ad8cc907a61f92000c001045a02a20c2c0eb068502a60ee80a9000200b421b8451030a16542ac81e3073a23b40ed86e883c71a140ed8760830b10dc1d3839b03c606143c441e7964600920f2ca6315cd078e1d3839b05821dca0eec2330001076e193873283af0b2c1628036815331e400040a796c2165c286858d09f602a4053821683630f541e78924832f0f542ad419387ae15da0aac35d09d5048e1ce871b01d6048c588815480d70f445f74001886e00041ee85d480030e4c000806a831b2af4091c123064e0552091c3270245000621b8001023e0b2415e818d03260e541d183d50ee5064e0c28154831b06342b98154831b15cc09141558f0e0e744a54123872a123a08fc7910ece1e4447d876481e305541e540858e5e1cfa03cc2e30855000611b822b190a000406a406b83fe1032000c001046e01e403581dd03ae048c225839305920b1c166804501e20d441f6808481e3326c15e839318aa047c1ee831b010b0214130838681b330e42d7406b81aa08dc000843708a216542ac82c9058e01e409182cd006e01ac22582bd01e2047c1c9818d06a20fb4625838704c229040ea842b062e30dc06c418d990210dc22885970a1a342c10b88e51241047e21b811f030b0c9c55e411f8faa2af457a83a30f0903c611b82c700f2048c166803705920af4000844b037e03c408f80930409047e1c98c0d040a021c21b84510b1a151c55e88570efa1a3466c407980f203561c981ff19e902de2cb850d0a55020e175873c80f314741c9844b047e08dc36882cd016e01141648001086e099c1c480d500f22ed40c981b101062c9206ac19719f502de11b82cd07261b44000844b016e0e2c62983f50c6a07b203cc17900f102de12e8236800308dc225839300020b1c1f982450da20e1c17e81848003035417e800103aa02da000c00112e6112c0f340d5800225cc19c80d50af5000611b844b07260bf400082c707e609143688185070d000617e81f3000208dc08f839303b6063413441db8726295c52d840d14822ed419d89ce830b0e0c134411f85fa07cc0008a5714b6112c1c9811f07120fd450781bf0676273c06481e3018e2e9a08fc44b084e27bc594407992422fba022c20b09f9000611b844b072600041a883ed0089000621b84510b1a14cc17e81f314b608dc16682c904a2112c263811f0002048c01b8079016f076c520407985fa07cc52d842b05a22a5461088570ce621943be404584ba0e1a000c2cd05920944225836b07260e2403c8a1907ea100c64b8037147226145b18a53016e01140c2829d0001047e1b58427171e294c14e811f19020e0c1c08a331496297c0c583b905ba2efa08fc44b06d607940f48a191442034c26489cb163a2d7c52f80c11472047c51944c78896131c091866709fb083401b44c7837e07940f4820b166108de28e823685ff0cc419c80d1063d08de642823684ff207427e88fc846f08dc225839313e60bfc26382af190227041188b610b2a15641c98a8111ae09fc5ac82ba95032d5c153840d02fa27ea4e0caad1501131e1c98b610b2e143411b844b048e0e1c1a889c107262d5c2638d1a95032d5c4e042ff96c2165c28682fe93e72a0411b839308960abc4f94a81846e112c1c98247070e0d444f9cbab1383235c54449158daa0cb436b41e783e6079c06a806c846f147411b48d790e60e8457a4667837e2fec10242ff87162c5c68d4237846e199c16282fe8ccf2d842cb850d0726346a17fc2ff0cce048c11b82cb006e0af417d88d70105199e1c9838b10d608da17fcc85072607cc17f8237122a29040ee89c110d607cc52d8b610b2e143452582f315ba199a48ac86b07151a364db80630d1a2f2438b45298a521aea46bcc3516c1207627e83d111ad1f5621b83251579199e33383a10ce91b461f98245071519a640e8c0e82ef0f640bb40858192021231ac06b006d16261938b1089f332a43854447960a23aa0d3c32518ae1f52067c58b151e024456f832116de10a467780cf0c6902be2338883015e1bb4686832711e102be23388a7110623fc41d81a711ce111c1ea83cf11ba24142c288f905c6) (ReplayFast.packedGroup 6 0x18d41e8883f12fe1bc231ac6bb0d1a1c3a2a1c59913320b9c55b841b0a8607dc0a286348d3f212c37e81731161150e36a868d1045020e2cc8b0f0b1a165c299850d1806020c5698542822b04543d0469190262e4c43a468f869e125a08dc11b13391a360318bd9136a11321c1c3830d4d19ce59b87508ccf034401b40838cce2adc04186888ccf1cb41ec876c840b26f41024497892e00b231acb3f1469175614983fd16e917461ea83d70f6116c61ea83d70e55168645583d90f9116661c98b8700d5161e39883d90ee115ee1f681651896145c19a838a8adb19ec136866c8aaf0d44380454394f21a7c34e4007843e001c58a451d92722b5a281c14504d62cb227ec0eb1859007e3fe801f123113ae1918aa2899324c44a0823d11cd130e2178598893303ac36c448f902221bc40541b983722f3a230c3d508a9111e1928d0c8437086410d850707ba13ec6148a34842b0c841ee839e8283080c0a08214878f2e842d083c6880703ac31e43f387b21bd21d7c99104b2265c4c6439b87360f541eb87de87371fbc1ec890886e30c9c4a84249849216845d0803501e10db619389528697007c57042f787da312c24c816485d70fb42d8412b8a2e04ac51a425584aa25da13fc27f06de0dc4528427f94260db450f42559426095450b426192de280412a89fc846f08dc4c38a5904aa293a122ca51143e0dc4530418d8a0611320b9c28513aa2c2200ac01502e60634366820b81d601ac603418d82e6005444b843b00d602d406d856c82e709140c68173002a01ac587858d0a66082c40a8ab7102d082e5c8820b111a25fc362420b97222c3c2ca85590b1a14cc55b820a848b05cc117818d802a01ac60183cf112a2c3c2ca8559031a076c364418d816a036c5c2417380d600540b98c0307a2221460f888682e701ac00a81731a46300c5878c9f04fd05ce00a817300d6123a0b9c3cf07a2222200ac245002a06340b986ba848b00540c682450d7610f4035844d0b1a13a468780950b2a15642238261168a05ac3a2869084c31a9c4bf80eb0fe608bc11482f704c1091600a818d0d7605cc035843d19ba0254122871d10121d140b58c46848b01ac3de8b550d4d05ce21e806b089a163427484fb0b1613c42cb850d02e50736226858f05d5063621e806b089a165c2868ad3002a0e6c0c681cd045e1c14035843d089a16342998c94839b00541cd86bb039a10f40358221993e11320e6c06b087a11342c684e90e3a10a4348418d80d6005435d843d089a1634274818d039a08844d4874518f206840f78781025225f2110c015073610f4035844d0b1a07342998c950e0907360c68015073608a421e806b089a163427486bb17ca16542ac84fb04421be448b80eb1a0a0734399422196aa01ac21e844d0b2a15642c584f10e1e1bac5498c7906420c8c34887210e2e30f45d586dc839b2edc19088ad175624720c6c39b002a063421e806b089a165c2868ad30df1063600a843d00d611342c58a8f18060f54582894c82af08b40164115956e1e8a00ac01508060d2c0ab843d00d611342c68533022a089417d81ef14ba0eac1258a4b039a2adc0c641cd909620bc11e8850822b31e411282fb03de092c5258115087a091208ac43d089a1634299811512fe2adc386811b0d1104565aa81038dfa1c0c11e86e0802b0d2c0ab806b0206073400a82fb03de29741d585870229073603583f2802b055c1d7806b02be07bc52e83af04a20d5463c89f502520052081c4030696055c21e806b089a16342998b7707a60f4463c810305f607bc0948a19039a25fc55b86f0839b242c08d876c820701ac66e8c79087a11342c684e917ca0d541d78497068a0d7c02b8103171e099a08ac43d089a162c29e85930ad620f441f882d039a2112081c1ef0252295450e801d0442040c23081330229100e0ab806b005a0ebc0f78a5d04c6099a0c6c18d10b50d2e11a8157887a01ac226858b151e0d2c1dc843d00d611342c584f10b1a13a40ab84030f0d055e21e806b02ad04562618114898f0b8c5b48c4c891f0edc227444780d6311a0b9cd0f00d6100c39a81730eb10e6e035839a8853044468743898b1e0e22201c43d1a1e0f940978c5c87eb2aac01243f39802311a00aca1d04c6261c00a8a5887732c1442c439b887a32f4226439780d61d8a1a5c06b087a213a17bc3430fcd0736169843d06962fcc11e8379039a0bda1c4c42d0aed0e1e1e9855a87070f4434d43818866332218dc433133d047e08f8396862f062c2a1425b8882096a17ec3a10aad058e01d8162833b10b449e405b80b606720b6c43302d90bae217857680d30024579405980b201a216ec18312d90b361eb8cba859701ac601418d87be2a42092c2db065a341a06ac43b087a2252054c12514ed01ae06a80a9045a01aa054c0a9057a10dc0c640a9881602a428e8001072605e428b8bc707150b1e04982c7063a10a422f42c781260c7a146c14d02f109a6012831c83bb10f414640cf819e1d541ca8756819f0e8c1ce88c8815309a421b81dd1a16033c1ce80a90eea0f6439a427f8d820f4436640cf819e02a4492426983ba31e44908d0a83bb00041c9806b044a0b2413381dd1a15099e54585970a1a347454841dd83ba1ee41e787ba83bb0f4c1eb88a0838f2f843f783d3127503f60758b1a819f0f641e8880c80d7))))) (q (q (q (ReplayFast.packedGroup 6 0x3943c5441182221e5a087c393023e112c0b2810f1895065e2178196822f0c9408b808902b106ce0db844101120b6c0d989af07ba15242a785750a020d144f543c58e4a018c4a142eb9282018c39142c98fea018c35441df852a09ac0ef410f955a0f12042c0850e5e043c3d2427584ea18fc0888646858b159c22e419985a60c9c57240d196e630645a78b7b078603440cc42758226329a078c27501e1099e1ac809482830bac625413b802a04ec1338c49035a10040a0842716a1099e10782670592119c1d0840508dd099e00a813b02fe101c14a827503de089c2338247046d04ee00a835504ce0b2409d839305ee047a09dc007002a099c27b8359057a111c20583ff058a07c44c38a3b03e227d409d87d501090b161ac82c51552104227bc2670592119c1d084470933083c237c1ef1489111e13382c906aa00541fe83b106a2312c60c8aa888230f2c55081ec84cf0054208839304ce089c17b426787460e541c982670e9d10462238007002a0d642088c26888f005408a81ef041e0cc4521841190ae1ef457d435996fa109413b8c1912f20b1c4ba424d96660a5210accc3050905563de87c2822f02245e4406195e20854613400780c2001c1c9801501ba05541f68351189628140b28c19028a045c164840d03420d64126885718290d6627b835907ca1edc27e87b487cb10bc1eb811315310d6635583d70d2d045e00a80dd06a23064003839507420e4c1d98097022e0d6421e83e5082206d4075891288231afc37243e58f3a1ab42f685ef07ae10421acc42f0f5e21f41eb8c6c82ab001c1d18395002a03741ac83e50e9e111c0aa86bf0e29111e35c844710c50f96164811486b3001c03083950742005406e883711020d6435f88f486b312344ec87d8849b16b41ae8aca80c3001c1ac824d00c205560da80eb02aa3362030c061000d0d66126800700c20e84233801501ba0e541c983b305920d641f283ed02ca10340a281a1160e245460a43e58e2a161436d4359872a09dc62582230e060d64386406181ba0e541d0846707ca0e4c00a82c908de09dc03083ed081a0edc0d08ce480c321e4030889c88df0e8c1ca801518961d3a1f2c0150d960fb41a88c1913b61b1a126c0dd000e13dc64c80150742119c126839507260b241f283ed081a215c0d08c1487cb218c0308828849b0e5413b8c4b0446214457b885a800f001c6628c2719520c94384400781ba005413b800713ee2d5a003c0dd044e037400a8007091a302a0a0c1510281001e06e8007086e11342c687cb049a11342ca855908de33141f2446f8d2e1edc1f9c3250e65093600a82e313ee2dca003c007086e11342cb850d0b2a15642c685470a66037424c824d07e62b4c1f2c6a10d7e1a52126c2c9002a045613b8294800f10dc22685970a1a16342998499000e0454569869c822b310c66286a0800f037400a8277052a005406e8277189610dc1828499058a101417d824d14da29d400e800f089a1634299858b01ba0a0c2178c03022a0f944748cdd036a0d6c085846f00ae001a24cc3d71805113e60d844f17ed123613b83cd091a109451443f38d2e1ecc3db809d97ba02745e443e58d2e1a343d9409d813a2d3206ec3e50002020c06e80d5198a1bd21f2c0d50106037437a8b55111103561f280d50ae50f9604180dd01aa10b465c870a81ab03541ec83d107ca020c06e8001161e165c28683f30a56082c38e43f381ba020c1f98c7d0ff10f9604180dd01aa0004587858b151e08842bf85b10932162445e4221960a1c2a06ac01507b20f4406e808301aa266428f83f281ab020c06e80d50442331c1f2457f99522162271cca911290f9606a86b70d921c2c36c8a8d138e27745de858b0b2e03bc278850d1312085c271814a8443020c06e80d5089a162c27883e501aa08821f2c0d50d6e1b2436c8cdd138e27744c480ef01fe0f94097857e8b6316342cb84e909f614340b9451f96aa1ee206ec6e101ba1b9c00083cf0a3e331437c451f8a3e0f5c06e86e7000226642d880eb0b121f8228fc0dd05ba0f5c1e786e701ba00045878c9f0a3d16c636186ae8a5714ac624458383420f9228fcb0f0b2e14342c684e90da61abc10b821917262f2c58180490b0513861ea8c0288530f5416ec0011805037636281ef0dce0e8c00a8437161e300c2c6858b0b2e16c427484fb151e13c428686cd08522b7c641821704321abc2f985f1054a06840d481a301ba312428f881f041e1384532898905ba27c2366c6c5002a204c5e586cc8dcf0f54370c6c50746300a368c14503ed1b163628ca90edd1b161ea86c5085a32e2362c5730d111aae2b986c489ef1aac0758589102d10462168591154e037407384f715fa061c1528be2839b10b40e6841117a51b364cc88748d871ef434d43f387e61a8a02dc3d707aa1e7a005c00b00b51a7e2208d208ba30c943f145b18b621a7c2e846c187aa11c219cc45f06710bae55682ea8d3f10f45e146358f7225c43e445b187ae17441ea84290f3d161e2d88586810708b401680828a87068461d444f87ba27a2041c235086e166422685950ab2163421685430106113c31a869f07a2076c377469f83b61c1231ac907199224ba041c543086e1664226858b151e020c4cc8b050b2e14342c684fb09d21a7a2a1c4370b3211342c6853309f6020c2a1844f156e) (ReplayFast.packedGroup 6 0x268a151c0a313410a661538039164d008e01189a084df102450641639416058c506421d943e061c5064201947a00ec59741ab866628420c1c40912f905a62488a3c80ef101450e407587fa287a036c25700a32f1c509404d943201344e6805112ee01d44d94051890226fa026c97700ee26ca01fc33b142d00e61e18039142600bc59c8a18807300fc50b8a1b067627344d08977009a28340288183142a00e40368a1f030e05a44be81aa82d305a45064039807e285c19d89cd134201345068169007e285c4d089770532014401c82c318cd060e01f8a17067627340268a0d134225dc14c8051043e0a1c0b48bff09121214289850f15060c8c137416982d2277a036c04d141a25dc00b803f142e0a640288039005e00ac14182011416060c13e83b3043a134c26b847d08d628f44df807100d908765d189de84030a0c1594051943201440178b3880a3095401fc03f07fe287a027c201141500fe5e38a130546014450681871342013c4e68039043a005c4bb80090926121c506897d13be00fc034421d809e273405e83c3143508262848b9a83fb02cc0a28c44836302440a881b0839f2c3c603858d0b2e036c27d850d0162085c0d0808711ee05ea0b6ccbd161d059e0008c26827f1efc273854515fe2cec28181fc81fb03f40b388cf133205b409f887105d61c8c07580fd1282059c46781cf0a7615745ee82e9067e2564168832118a1073e075850d191a08720e0c3cf197105b60b6895d085e07020b6c22f02d907064ae8167119e03f40b6813f0e4603ac0e083cf12c212344ac82190a0a2a3c16441c1827e32e4391416d827e1c8c49381c102da25741ea8cb882db070409f872301d6249c07e8167119e2664114896112060f44160837115a903f6438880f027e1c8c07e82eb039e02ae0b680ab097612fc5858ac30a1607240b5821c839f04fc075872281fb1e5c407813f0e4603f44078871021a069409f87230a0e136c1a589270f9608bc4ae41b18732317a09fc871041206c409f880f039e05144f1895d07ca06943cb41cf827e203c0e78959064a10cc0d8833712ba0f5c0898335042211541ee854509de0f2c0e1826b0ef50cde5c88842866b10cc1eb811308aa14c45b8413f82ce233c0d88b4912ba0544104822702f2249c0d083d5027d0c46615833707950826016895d0412203c59e8870841306c40b38999119d06c60d8815712b906c64b08311124e06c44a089b9082221c20d8c9610622249c691895d032e16bc19a8c77028a059c4678d2312ba06c44ac80911756082419081bf11450cd60b388cf04d609b45ea8958862325845c8895d079e21c417bc433195e1642164c951065a0b12145cc610169097621984550a0204fc1898b2a82cf21c40b38b0309de09720b3c1671656140412e416782ce06840a2816102f2203a0b3c2170a1a059a13dc0db0429059e21982170b52141c27d8b2b028a11540b3817d101d09762db8371058907c65ad850709f631d414241b1924e0c94438843312c206c4552841303a1073e4388951175e021c04888cf11aa2c120e6c431196d07062198870835f0c14198418f85921eb20a4cbfd02922fe455887ac82931e4c5fc880a81cf039c0a441718886073c27a8ade812f20c40c788eb012e23b40d788a503820f741ef88ef146a2a6c0a287d311e200b43718761021a2eb40d2858d0b2e136c274850d02e207240518b1a83830704568887b0aea23c20e0c09711c22e940d0817f04b906be04b88e1036e06bc145845b0b5e16dc27d850d03ee085c0a281a102c205e43e941af831e23ac04b88ed07ba0f7c477834f146a05141b48393172623c20c7c09711da23c41ca88e1089a16342af8a2f0ec1025e04b83dd07da23c40358af0812f06bc6258165155a063c1d580971846145a0c7c18f035f1d84477883118f223ac1a483cf022223c40358c7a831f1d8447888eb0746063c3e9843710622f2c45281510b0605e20c7c3a30f7a20c20b9c0eb13c9056e28684ef0a0205ca0a0c3271a11038e48183df12090216007801d0536125201fc0e3007d01be1aa806f072601ac00083a1010a050409d8c0c828308ac5c480ae810b01bc035839300020e842168085028228141188a73045621cc0ad414188ce088c2bd408588420bbc1f68c4b02ca09e459c8517071501be0378015046202140a082e3173e14da0a0c06f046202cc0438c03079e0f544bd8b43122d02161aa8921180501be0b2814106a201bc22581bf08560b440a88079189609ac17680b3010e2b04587858d0a8e0c4404289f8828301bc1158c4b02ca05040a780c502fe02d40598279035e323a0a0c44b028101be037816507da0bdc28b813b071615ec46981f104be2972037c3ad02ca145c1aa813b03de312c037827b018a05444fd897d0b0e0732037cc4b07da0d440b285170aae070421a844d0b2a15642c581ef028a2e2413c80af163201bc06d80f30686063c348897d0ce507061c8842b066a2e240e045578842155a1e6cb79084e0f322d6c4190da22fa2150c58d0b16151c547844e800b129428882f3054200145b34589829e05f22c2cc050c9515d60008af08ae72d7c58e817a8a931bb43ee8177834a05da1fccbc107f2080a28fc3df0d7513f60eb829489ef0f6416083bc875f0ebc537446f845e020a223c3dd069e3062072c6450d26)) (q (ReplayFast.packedGroup 6 0x2c4c06940fb8ed6035c0418437015e2814624811f0b0503e639d876b01ae1d7407c88350106033207cc76b00022ef43a440d78e761dac07d822f01ae2c3c2ca855901f2078a07dc76b01ae1d7c4bf8685005a03e606687bd02da1ca206bc0010276166406640d5972e1bb2069c001161d033647f80cb9952025a063c3d117b5030e0d6828c803f007c388407b90ce01ec42f40ad82221e3a03dc07b109101b61d984330cf601b416d84ea81030be404082290cfa02b41ea82230cd902b617c8081045219f402080a98142028e0888644814310cc5f840998692130a049c28301a90206040822900020be404983b708a2162c5478099072a01bc582867681332c1433a4093810208a400082f9000e18ec33a8d1f0cbd020604082f9161e08a42c581e10ce9021601083f48103088c587858b151e0be42c68197160a19aa020c08501261944040865d008208a432c40938cba010411786588103020432c802d0cba193c21b8b6d030a18e2042c6530cba2bdc32a40818cba01060428041184e195c0408b0f184e0f742c68321073e065c32840858cba0e5c35d404187260e54020865a81032bc432e407b97be1aea03bc7ad0fea063c0e64045808a005203ac063039901b62b6867e80d306fc102404f91221dfc4288b450fe101361ec8576804f26b42be83a88047022409f402184620084013823900d208cc0ce8227009a008c01288530af206fc1c68015023e01b2011c04d00420674163829519160ffc0eb8075038a005402781ef12be066c5b1802280eb067411c8195026a0e2c08f807506320b4403b807a809b09dc02682c7052a054c0eb407b81fa1e2c11e876a80d31014034829480ef10dc226858d0a66156c17381c680d30fec0138239004209dc11982270762009442982810af2108c213839113c22afa013c02104ce01a41c9840707f61014119822707620a5451b80250642214c2bc81bf002a009c0f78149091e06944f34075858e0932034c0210466089c435806880db257c24784cb004501a617d89fd149629b40a4800103dd009e00a87990e6e1d1c1e9802680a31e6c39c872702261d32027c01503de05244f8403784ea00da026c277158e0f2c04983f109f900860268273009e0c5413b817f080206b4592840701ae117c2668207015207bc28b80150952001401080fc809f1234012804d858e0a54645828d03ad012e1128082808f0b54150404183e6190421b8165028a0fb42dc8c790cb20e8c2268a6113ea16342c5859704ea13ec547850d140a053c32681fb15d6085c10c81f7037a299452280b9054a06a40c382131002034c4e1403f8e2208f4376403d83fa05f201dc439031a0dda01cc3b50ae900de3248659021a190a013c693086620ca011c09519721a4a009c01301f9008656d8244802728fc52240059432001412f8012800b286400982471702092c00289cd0902004c15a8a1b12ee2f1c50b8047143e0a5c0208a15003a01344df80c3004228340c3897d00d1008600289cd142200cc564857318d22a7a009c005139a01ec4df8a13008228544d9804d12ee004c0108023150500864bb8a13007a0952009c977004226fc5098005139a0bcc50d80cb00262ccc12a401380822854509829b009a009c50b80470a5a004a013c005098a2732011c5150a3212ac241802718e500864df8023142e0a0c50989a112ee286401d89b300a6010450a829b003a013401c826319c60a9c50d81690186095c0108af88047010450a8287134100160118005007d008650e840907fa0872002c02301b626cc026804b000a094401089bf00a600dc0b784a7093e2864040806505ca0c0a01bc2f300a100860028041142a008c14e80bd003a01344bb804300422724066806d143a01d41828099006e060c03440378072060401b82ad143e062c0278a1080eb008c5e38a13064e00144bb806d143a00844e480770082285410f800512ee01b450e80430012008c14e80bd003a021424985130a42090c13883df00e901de0668039030200dc1568a1f030e09ba010c977008626cc004804b00822854011829d017a007418480ad13da15c424580290302068c5068cff02be00844d0400580ee272400280cd12ee010450a8023053a013401c80090086004c23c85110a1e2b340c08037055a0aa450f8a13043e2a0c5df832307c209c2002c023009a26fc4bb8043002611e4002805080ef008c0208a1513660c2454e897680970a8c4d940239432286c62c802304aa286c0118c59142625dc01ec25700ed008e50d804b1366013401c89770086004c23d8487007a0aac1678283004500f64d089b3014600f2025c2510082285462c8a13043e0a6c026803904c6099450b8977143a012c00984790a2209040d5827e808328644d9804d1342058c50980f9142e00f402080a3014227344e4897704aa004c23c8481137e001406340f981f22862063c0fb143500f650c8a17136601344bb803d147a080423c8283050e12b450a81631426096450d8c1717ae272418289ed018e273212cc04d067600144e6807b137d058e12f8aac807b285c4bb825104aa096450e824b06fe0dec17d830105da00f421540f985260a62063c9b30142015423c847b095a121c04589b3014200e40608a1b14220ac45d48bb502c501ee063807b1431031e063803901f10a9e01c85a719c6) (q (ReplayFast.packedGroup 6 0x125400d884d089e0b7c17084688037005c17382d905ae119200ccb0f0b162a3c2c6853302320fa401d8c1b082e0b9c426401780de005c2c680d300de005c2c68018802f005c03780d3002e01bc00cc16d08a1005e00d8017003212e42eb806f17a206ac69185fc8037006c00b8547097202d403781ab036217dc07885f8803703cc00bc01d002e006427d801b045e04d200dc019002e007405284fb18b6006a052c28309f6316c03782e509d2157c0e18d0f08321804080800106c604d200ec01709f6316c03784e90c0e00746878601000220d40418134803b13ec62d801700de020c09a801b8222173200bc0b9014a01bc29284db003a005c00d8083018a05d42ee83d5051d0316292801d002e179c67c8618817308c400c40a5933202d200cc4fb016a062406280190c2a052c304848d031203142cb850d017100660c480c50b2e1434052801d0032151c59d84fb016a01bc0d380dd0c2e06c43038c5b0be5069e0d380b9816a14ac05c41a789f602d4037801d002e09dc2468135027605fc14a8001135503ce27d8019003606b2052c0c509f608cc05a85f318b60292062c0c509b6005c0d380f30bbe2fd42e740f3834e136c00b801b01e605d45fa85ca81e717742eb801d0032151c59d85e309f612e405a801718b62d4c2ec83590b75031625c806f0032005c04180c509b6005c00d80f30bea33dc2e740f3803213ec00d81fb003a00642a38b3b00de020c05a834f0972125c0798021168e170a079c0f30bd5069e2a384fb0032007400d861f0c322cec314802103f618320c4c06f085a0a0c0c481a7010631c42f341a7803a00642a381a716760a0c27d80b500de020c06e8629036204d20d6c1fb0bd5069e141806f0106187a0c4c06f07aa0e2205ac189035a069c30d806f002a01ac55d8621161e163425c84fb0a8e2d1c31285c705c62e7c05a41a7831201bc03581a6835b0624037806b035a069e5a5860e8313069c0c481ad8032006c037801501a6163427d81fb0c22151c00e802116d618b20d3c06f0312020c318418980de01ac5a5806f002a06242e2842d034e31e430c80d307a22c4a0d3c06f002a06242e28c79034e163406941a78032007400d84fb0a8e07ec306802116d618a20c4c01d00360f020b6c06f087a10ec301414b98b617d2079c4fb0972006400b8c5b01e504d62fe8c5b0c1902e62a384fb0032007405c814b18b604d20a5c54709f6182462d80b8826b2cec30540b98032007405c41018c0e08bc30440f396a616fa062c5d70bbe2d4c5c885ba817317d459d85f8816b1aec62d8610815f10bc23040a59332181a037c06f0b9200645a384b70a8a0294062862e814b01bc2e48b47096e2bfc0578613097a15bc260801d0036008430e80a50c6e0f4405a40a58c3a12dc57f80af0c2612f4293806f0b9200744cc81350bd101be2ff806f0c5e03cc2a78501014a316c30940a5820218dc037862f017217a40528605002e006c0df832502a20e1418889a4820317fc037862f086603cc2a6859f079e0f443198b910c3903ce00c80c5963e189a037c5ff086602e42f480c50c2601bc079855b0a0d03ce06286690c2503162ff80b90bd2316c27d85070ded02e62ff80b90c5e006400e80170036174c5b581a5021a152a05cc019003617fc05c8613083a04342e940b98bfe10cc0af82670c3a0f6426585d2814b17fc05285e9003a006c05c863718ee055c31940b9818a184c0d880b90c5d031600d8c8d160d0296052861303d6174a052c15f012a006400e8017003603cc1ac862f014a13b427384dd0a8a05d406240f38866006400e861d07b22e2431785770b3e2b0c2a68d11018b2cec3198d230c4502e600c801d16d62c3455a40b5877e103c22a40af98b617fa052cb450ba501be010861d07a2266431b405986aa00540e3805900de266442380ae80df01645e881ad038e001c05282fd00de1f641ca8c26814b0c840038847034e119a02ccbd1000e00540d681c70766026c09d80b50fa21ec43f2843d089a16342c584fb09e20164052832118ae1742052cbd1027602d43d887e5087a02942264059887a176c3f287c113ba262458089c7037204040a581890172302407784d509a2016415f8abc816b071c00a8355133202bc0038015027606b40eb81c7018a0bbc2c4817f016a0a2c18080f300fe09e45ab816d1a2a338c203823682db05b40d641d7884a0b8c56280c4839b207c3cf81b1108103c65a180f11509071e11581ad827606b41d181c70ede2a342c6853302760e8c55b876c838f0e8c21683d5196a2bb43bc41ad89c204ec58785970a1a2f442c58a8f16b606b20e2cb05107d06b658287e081e3021c13583cc806b00d407841ab968e16f20d4c0eb0df5068e3768d0d1105017e02f89b081db03b4201413994da288c09c898a8337299c53d8375144d05c640d80630d9104be0da8cad182a04bc0b8419589de31920c6c663195219920c1c081060106061048a7882df157c0888caa82db01bc0034169887611342ca8559170a2d741938a9707d20f9c231833c82c714ec29c85330982167c2aa828882a703b45e2413f80c628aa042c08503cd04d61ec8d0281f70fdc29740f98886086a06cc0d91609035e06b875d01f21dac00a80830852033207cc0d70ed603e404180cd1826035c3ae876b010603341ea842d01f6) (ReplayFast.packedGroup 6 0x301c07c80011031029e0db80a7160613bc2cb80ef01a603dc2cc898e81df029c58184e90a0e2b4c38c40a7814e031638c80eb178a2522053c09301ba03fc1aa822518f216640198b0f06fa165c0ad8c071a16029c62a850d0b821c5410b80e101de0f7c0c383db018903fe07b868b0b62034a07bc0e3000e226a072c3b300d6300c1e887e31152006c48d40e383962d5400384f881af10dc5d285a9160e305415280ff09b103360b8888e81970b8c3d5406d864a01b2052c55b08aa16bc0764057885e1154277855b0b5e13cc21f8347117e320c5f28b8315be1644553805707d20f9c03982f101c900ce0658032812f09ec6034069800232c2022c0011989010604884c6806720ec2198041006623e402286ed00d2025c0668325014a070448240a5940a16ac0524097808200cc47c801b140a159c19280a480d31f7402286ed01d620ec2198b3d019a035c0868b1b0a92141c46e84e90392018c11788e6808b00cc47c883b086601143ee802d019a0f5c08985a3082a0742022c041133220ec0208905003603341e782f6800b26640024041914e00cc47c883b00821bb40448172808300b402087dd0066033402280690dd9011641d8433114e23e404b8125036631aa020c83b114e07ac06b4033907601045c480330fba01140668113114e2c0c274850714f2035a022c02d008300cc3ee80d7021a1bb421981a502ee16a446e8021114d00ce41d804511ba0104071802d019a0f5401940e381c603dc080c1d9170d03de020804511ba1bb445380cd02b602ba071c041008a237437688a7086624141e880d582b61152019c8a700662aba020c9990866241406a809104d20c8402288dd07a2156c2d78adf110606fc02040d5920a011446e83d108661bb42bb8535132a239c5d58321008206fc0d14069907607c445340458042229c04b80d503e220ea020c0410f560402020c09706620b8c06c88e68067044406b402f887a10e463181dd0d1a1b2a015c893067d009e36e83d30d31004e0418235003631e464880fd087e0464020801311a231fc65083d116e1004e12e83d112a61c946278942800b006c0f7801503b231e4094800501fa083c0098a4512d20dbc523401b8036009c2138c86804f31e41fc401b845a076400d80270056314c1c582b9067100ae00d833100420f0c67181d9004e00ac15c8083046a03f417d819b06a633f4071813680572dfc13e82fe804f076415a8339084608b40f4824a803707641b4822d02ae109c00d8203029a0d3420f8127004e005403480210105009e12581d906aa03f411a82fb02fe0684013802b06a60af46198693007e04e2015c327012d009e53f89930262009a00dc01b153e00cc0178425004a076418c802b055a0adc116802d01ee011467083af02010116000804508de0bea022c1d913ad00ae21280250632006c54f834d03b200ac154840d034201140008c3a808b338410b8505151e0b12015c2bb081605fa00dc427069a109401281d9049e0c6400d8b2502fd006e0cf802b041a0114543801a82870f7c2ba41358ab2076a090c3270da9046635e851f0a81043e11782fa82031bb45cb809681db320c56f82a5036a14342778475042e08646878ab9009202f407640a38226028a07ac6a70d1a1fca079c233010503c645a81551041005e00b81688017005c00540ed802e11b2072c0171775031600b849a8053005c01440b9802e124a05ac017092902a600b812081470f5c1b0406f8fda2f44499405f8e2e25fc49a40418df624644878bed115d00ee155866680470104011867f007619f41e780a8807700ec3368b91045e017a01dc03b0cf6008c33f804108660f44136859f0a9a2a1433c402380460634037866d008210cc0518165140a051432583d908aa137c63c867d059a1912051c023031a01bc33680fd01460f644cc864a814710fc02084330076074433d402380de19b402080230cfa0f540518aae804700ec33d8041016a19c4011868f0c7901be037818d007619ec02080b9044a00b431e822f004619c205cc06f031a00ec33d80b90c7a02246668678817301bc0c6867d008207c4325858507ae2aba037c06f172219f405c81510c9616141eb803b0cf601042198cd508aa167c277854d192602ca05cc67d02fa192c0b280fd03021912037c0b90ce200ec33d8041086601bc325822f0cfa16141eb836108aa13bc6888223021e1982037ca0501fa01bc608815c817318f40208063007619ec5ee853b0a1a13bc0e4852b0172192a02fc1f300bd02e60868644807702e40c6804108660084336803b018a192c1ec84550a1a037c0768b1b0c89037e3478094818b02e40c6803b02ae008433689990cfe0f440208433197218f201dc0b9031a00843368041086619f41ea80c50c9600ec2ad85770aaa259c08880e48077008402081b10075031633e80b9031a0084336804102260f542198967009902e63228041036e25ac32581f10c7a056c2db8b050cf1017e07a80ed00bd02d669180ed178a19e2052c151133630ba037c0ed043101b661f81df0aaa2d6201dc66d0cfa19fc036803b0ce101b633e867f079e19fc33c81830c5601b201dc0a3137100764248d010d79006e6708a2501f90066587858b151e16342a38533003a006400d401d86520f9c577400d81be0cac19f4009801a00240a1401b802e)))) (q (q (ReplayFast.packedGroup 6 0x296052822f007102960418039841601ac01c8b0f0b162a3c0038220813f001c04b8a790f4d00e601c806b0a8605fa01cc015012a034c003802f071214a401c88cb07a61f2201cc0d30b1a13ec274800714fa06dc404803903ed02760018325134e2a6a046cb610b2a15642c685470a660272017c08d013e276c017409f8106001c04f408d800e023404fc09f0b162a3c5828786813f001c069800a811b11bc0568b610b2a02343438cf30d11023604680ad013e16c45b0409f811a1a0c4bf8752811b001c3a080830d9e2e443404085844a001202cc68f0029001e003805880af24fc00140078002300c04280d30b162a3c1ea83cf000e015c0e24007800e021406e808d079e0f54182815f014a027c0e686ba814b1dd40d88750813f034c2c6800102dd02364ed8002810b001c0bf813b016e034a034c24b155a312a02dc319000500666268002800f001c1aa801909d20164069805b17a21fec1e7852900d21f3202dc08d17a20064003805b032e1f0202dc08d076601640698019010a016c685408d80b2022e00089db00c30184001405781a6006427481b716062f2c02b408589d201a60db8b0314e2015a003c06901ba00845e88131000d01a6042806906aa01645e8800101a6300c1cd826700062ecc3f54085971208c402c80d30b1e000c5e8842d0aee0f545d987e080d301a4003800117a22aec042800700bf034c2c685330042017a042c69b12fe1e7a034c05901a6165c28680690cd2000a034c06900b1017e6218002809f013c38f8b97129d013e4a78b050b6e14342d784fb10da086406d804f042a2332027c94f160a16dc286821901b6013c001894f19863332027c94f160a16dc2868668808b10cc108402f8042000a016c0d3000900662c680d300b1003622b86da800b005402f800d03b200140f7820f008a2912006c05f011600b41a780a507260eac017844d0b26133c2ca8559011a16342998003188613a4027842d0b1e15dc2a3858b151e02f40068009016a0f745ba826b02562dac1508b4d0836263c3588085013e046a006cab50f650026001816b021a041c00486b1169a00340748018817b000c6218ab50e95023602f80a5011a02e62ea8114816b306c00140a5970e017a046c08300bd022e237805e810b205460f881680e7085c0b081f680bf0164005c4e300be06d45b089c7184a2f3c2c5859700e62a3c278800a80df038c271405f9516162c54783b8801730940da843d03a614344e38a9115122f3c076821715720a940c380bd06e6047402480b500160d7a026c04d115501161c98b86805710cc022400380be00ac0528003002a1a3c07c405f814a0164001c00300be0f4c093405f80060294015808500de017c4618b9101c9017e077805e810b017c0158003076602940fa8127079e039404280c3037e322c27e817b011a083414f406f80060ecc1cb80a480bf04c405240298b162a3c57d8aea8007029406985970a1a162c54785930ad6163427d8001039610dc015809b0182017c03785e10f8e301c10b857515d602f40c38049054a00a405c84d1095e000c082808b03f101be05280d30182017c015806f0d1e2f4408c406f8182029406985970a1a049202fc0c10056025401580ff0182029406985950d1e01bc02f8bd119e6251202fc02b0d1e1ffc1aa80a515ee017a07fc0c1014a03fc5e8813195f6059a093c2dd014904964018a790f1904662c684e90ffe230c4308a7d160606dc02b40ff8056348c05280f99952251207bc1f10d7503060608a030055030607780c1014a034c2c680f701fe03e448e86c10d7503fe41286c1115103e605280a9800202a207bc0a50002255446180a982a2150c0bc402983ee07ec20c81bd0376022c25a85710aa202a401483eb001e0de2077c0a50002073c01540c1814a00ac056cb910105029e58785970a1a162c547858d09f60a145c98c0715d6085c2ba80c10316012415284d0807b13ec01e40a590ce029c4ab80ad014902fe1ea84c3032a02ba052c867014a247c053895707aa2abc46380bf12b6029c4ab8349014a247c1ea84c2817f02fc052891f014e255c1ea842f02a203165b28178817f219c052891f014e255c1ea8ced1009029e05380bf1692006a05fc0a7014a247c05f83d10202256a05fc8c710ce0974053c0a718f203f2053c8050056348c49b84310b3a1a3c4ad40a5814a231c01580a7100a07c443340a790ce029446381eb0f1d02960158b9112ae10bc0528999100a0f5c6678866814b00ac501809480af165c286858d09f602fa022c057014900ae062802b01ee034c2c58a8f008a2c14384405f928a2f443fb402b814e00ac36b80eb16c216542ac8b85117500ae015885d00be08a40198b610b2a15644cc822f01de03ac0c28b85122103be37986a109ee1c2202fcb610b2e14345698b610b2a1bfc6798708805703bc053885d002a034c2c6802b01f2006c2ad8119045e017c07f83d30d41046600a80d30b1a217408c80ff100631c448e41198e2e0f4437940ff86aa0054069858d10ba25fc1c387ed045e039207cc01501a6163436b88c512fe0e04459822f115100ae00a80d30b1a21742ad806b01f20f3c38b80eb0b3600aa07cc01501a616542ac871301d63342077c6b501d603e440c88571a19029e05386b510ce03ac10580ef01ee03e60008c0681df) (q (ReplayFast.packedGroup 6 0x335c02f404583c2011202fc057010a025c2c080450ade151412e809d037e032c00180b50152031c337830e80b308bc691801280af015c67580eb178a017a02bc0591a46015a02cc059010608c402b40598002017c22083d5085e02f423b405781c6015c02c80b080af02e407180dd0006055c05b802101ee015a071c5b307c6017a06ec5b3077616cc06e806d016d02e62d98ceb01d602e4515805e817302e435d40dd8d7601642d9801b00ae045c0f88cea80b3016405386bb172233ac05c80db81d602aa027c5af08b90006000804e81af0004590401d80020072069c0011941008e000802281a300040d4407b800201ea00fc001003d01de0008076819f00040c7403f800200fa066c00101f9032600081488187000467e40c18002132205ec00106d902e600083c4816f000428e40b580023382058c00112bd02b600089228153000429140a780022ec2052c0011261027e0008898813b000446040978002217a049c001121d023e000888a811b00043f4408b80022122042c0011231020e000892880f30004349406f80021bea035c0010d510186000885480bf00044a9405d80021fd202cc0011021015e00088d080a30004457404d80021f3a025c0011171011e00086de807300043ad403780021dda017c0010ff900b6000878a805300043d6401780021cda00ac0010d790036000874680170004388400980021e0a003c0010e0d00161718002800303cc00480070002001419388bc800b002400580cf184d0006003857f005e06dc00084f30a0e1634069882b00290006002801702be002c00683b3005e001c27484fb1606025c09e8001073a035c44f4017805a00a4004800b005e001c00b88c903d621a200bc017005a00a4004802f000e2eb44b8858d03fe209a00bc029002e0024005802f000e206c43b8051113e0e74574402d8052005c004800b005e001c31a88068053005c02c8004802f0014006868f0052001c00b8001001203c445e847301a500a606985970a1a16342748001001a0ecc017800714f21e9c2f28036802f00146918231000e002406985970a1a163427d858f00020014017842d013e01343e44009801a0024347800480130024005802f002e07bc0148bc112f900a600b8009001a07bc005802f0052109c09483c907f62d8a014c203025a25f200bc00d0012064401781ef080e04ca004c0051712001c57a8166800b03740048225000a07640178033074e0034004822f00162c3c2cb850d0b1a14cc1a783c700720bec5368ad30205002600b802901a600b4004403796060424053402d8b162a3c00382210b2a156400385b101d62e1445e4029801a005c0548004802f001c0374015801600bc0038bad113d0026003801510b2005400480d30b2a156400382f51709002606e800500160034017800700120214434881b091a25c44134009801a000c004834f015a002c01780170d721ac40238bac802f00240568003000a003404e808d001600bc40a882112e22142004c007002d001600380290012001400bc0e31035001600480930052001c00588690bf6001442c802d04a2005a016c007001200a442c80d30b1614f4005886901ba0014006803318620182004c005001a00a4005802f069e2c3c2c685930b2a14cc2678559010611bc01b8c03005a00e442588510012111c28d403998860b9c00182d101a100de006804b01060d3c0198b870baa002c1e3810f04c100b6014804b006611bc002800b161e162c29e87a90f4206643d140058052002c017800700020e74002804b10d100a6005802f000e0054091802f005a0434014801501ba001c0068cdd071e022c066402d80520054005802f000e201c35187ef073a1a32014c00d002a03740058007044600cc08f83b1005a16342748039100e1a8c01487c904922c24581805d006e1fe411e8a4f14da01fc07589d28053037401080dd044600a40164039802a0374111802d0b1a13a400583b1023e001c006802f021a29f401c802115ea0cc45034039844600cc12488c913fe08f445e4027800602e45c3401581ba0214045800c801731e4003800b01a6005400683ed146e015a00ac015037e034c2cb850d0b1a13ec0008c79005e001c216802701ba156c04f85a0804f003400a8039004e06fc0b2814f019200040ec8a44804f003462583ed002a112c1a881d5004d00e6225817f001a101c06e82af181a02c40478b24804f08fc1c883ad155900560068c79002a059c0068351089610ac16880d30b1a14cc63c8007064e0b9c496401586a2112c21582d101a616342a3800700f2000c625826b15ea0c2a006c015016a034c006858b151e082c359400d8072020c1178039016a017c00a80d30b162a3c013806b0dba31e4090800c80d7017c013801501a616542ac897f01d62e14458402780720b2c05a805f01060054069858d09d22c0c017802703b20da41a2810902be162c03584370636034c2c684e9161220e454483410aea2e4c18389ed09660c5a013c01501a61634274806b045e009c53e80f518f216c40a186a4804f01ac013868d0f860f4c45b405f816a0b2c01c801b014a017c60089b700c60e0c1e983d90df1017e02f8014814b00e400d80b50596005406985950ab20294010822f00060fcc34e83d30e09029601c801b0596029448640b582ae00e2056c2230009) (ReplayFast.packedGroup 6 0x1fc03e898d13a2271402180bb00a6019424e84a3094a11fc033812f0021004e00780030446002443585890ad200f40f681af064a0c04535400f8006015c0158001079e0d240308009001e027402680d701a612c41b28a2d1839003e1e7842f028e335c01740098012027c00781f10012018404f800100260024030801700a200961188002802f027c05f8000801f000404f8b3d0012018404f809b0002013401781b7001e000c1728bc502822c14651815301c201242d784e909f6065c5848285004a015411180650066128456c4009802e027c00d8009000200a4037804707aa0972014c09f001200a4000815b0b6e02bc58280848053005c04f801b00120004217805107aa15dc01c80cb12cd005e0048017015a000421784cb005a00042178cd6802f02b4000842f197201aa004c0090002005c02e8063007e155401480c91965018e00083d701920d9a02ec0090aca15642b08001085e064c01fc02f03b601aa00bc0090006088c06380010006088c062842f002e00b41eb83bc8013000c1118009018e000c1118001018a1a7c01640098036000c111800f007e027402380bd00660334004809e807f00fc04f840702f205145958ca309f63294005403f8036000c111800f007e033404f805d013a011c019800980360274220815f00120cb422e81350b690026001809d08820004217801900c600c4004805704d60f3c64e8c7708ee2a9c2c8810b065e039a031c09d088200042178321182e11dc1e7808e8033000c002842f003202e419080b508ee017e1e7805680bb08e401f80cd00361264225809f000209741e787c500ad00fe00d8003044602f401f809d012e000c1b58001085e056c2db8455058a0f3c1908057064a00c202dc0fb0079007e1de801f0521012e1de8084807b001405a82ff006302d4004400d801a005c0168037018610cc1ec83bc8013001402d400780622b8a001c0ab000e00f4648800304222bfc2388507036e2abc004807300b900260018aaf1922167c29c821115fe11c428381b7156e01cc01740078006001c040805f0095001e01e8c91000601dc0318009000d018e03a80b2807b000c031803d0036017a031c01b007a012a02fc3e3013900262ad850701d62c6c004403d80060972009c1110071000e0018013015a00f41ec805d014e114c347806b019e00bc5cc8327008a058a01ec0030026029c056834f092e008c0018013011a026403d4013800600f405b8157002500f6001810100020f5401e8092809f008c56783130b5100f606c8084804f0224027400380be008c0db802700020f3c02b8003019a0594625814504d602d40fb832509fe14042a685b719a5000e21f80230152017c0fa802700020f3c02b83d700c6000c22e85af0b6e13a427d803d0a1a024459582170432042c08885a48007021c19083250005018e02f8023036e02a40fa81f90a0216dc5018b050149017e013800107ae017c02e80630099017e0138001079e015c00d804b00da02d402f40a9804e00041eb805d01b200ba031c02f00020f5c04080c0804f2e4406f802700ae0f4c0118063014a076405440a5813a002c5dc80a4815302a45cb800681530b4c627804708822c1405485ae80c7008c02e802f00c601aa06fc081004e015c1e9801b00ba00bc060c06b008a04fc0114027844a0bec5c8810100d2009c06d8c790046033406080bd01bd036e19281af14d5018e0318a3101b6013206fc02f0016018c06d4091960602440e440dd81d6011a059c3e30015028601083bc8133024c031806e812b026402b4079818601e2041c0c91565013e19280831412104c0274091808e018c025408f9896015a040c01b01be0186030801b0002024406483d7085e15dc2b08ce9064a167c2ac8cc10891009604580250385018600d80950d1e0004050823100360204030808f01210286014801b06aa02b406480a080c3006c02e8009012a1a3c030800103020332030c01b00ba024404a868f189600040ce826b064a0f5c030811308aa11645514091812202ca065c0010222027a03cc037002e00345348078802b10cc00a801d01d6258a051c08b01460232001c0b5000500ce11d8032818f094c01940c5874a00ca05ec23d0065000e18e800281730c7c00140b584ee000a048c091000502a621984e4813f027c49580a8813f027c055cc910153008c66b8096813f348c04f80148047008c04fc0eb178a025a011c015013e008c02b409f87a20f3c0458b910001008e00a809f00020f5c1ea8029011616242b481ed0046054c04b409f8d1e0052047cc3f0b5d020e0ac830c81032c14017407b811601bc06880aa808b03ac03540258116044c046401b80362664012401b9332006a010c2c10065006e02b801b00020f3c64880c50042054400d80b702fe06844958aa680430544010402580b224ac02b8001079e00ac010807b008a0094019407b86422eac05a404580ae01644958001079e00ac010807b0c56011203dcc41010101162cf854d016a01ec0228cb9001500962cf855917d62a4c068402180420cc4012805f991605fa015c23100ae016400083cf125600ac66b80970083097404e402b80be015c02c8001079e0104045802b011d010602f805700b200041e7892b0082020c04b802b013d020e02b8003016a251a02fc0591256015c00083cf0692))) (q (ReplayFast.packedGroup 4 0x2542618501151e16b404e4007800e00040628005001a000400380c5000a00dc00083d5001d002e0038001018a00140058036801f0184000842f013e0284020400b8002001c1ae80c5085e02840164007800a0004003801b00c2028c004c001000a02b42178021003d001e0038005015a020c0004007813e002400380388013027c002800104ba0f5401b80cb009d001e00280010ac60142002c007001e0014005801300d500160038005064a0024000801103b6154c12d4013813e00141928009000210bc1eb857715861f2c29f8113183a070a008c42f005e0f5c41940078036003c0028325000e0044013809c80232f9c00b4007800e006c007809f000a0c94000842f0016011c16d8441036e2c145ca85af06ae0d6c65940078036003c04f8001085e004466b800a800b006400180130036001405880b5006202e41e1800700760a5200cc0130036027c000842f0032339c59e802e8033000400780130036027c59e80448027027c007801301a6027400bc0dd0889004e0078001085e000c00984410ace002c02d805f1971004e21780030032021c14285010b6e115422e83cf064200c402b40118b22035406e400f813e004c00780610006004401e83ef006900460018223001e01a400481af064a293406d809b00060b9418080711376) (q (ReplayFast.packedGroup 2 0x260128005001a002c004400d80420232005c025000e00141ec808501a201bc0ed855d0a1a2c6c03c40098866001c2ad8555007e0094003843308aa1434002807916360084068400782ae0002002c22b00050006001822b000a001c000808501a22f12000c0070016000421783d50012006c22a82110142) (ReplayFast.packedGroup 1 0x14000800303b22e1c02c4005804a001c00280090046025c045801d0042028400a81e512c90026012800708660024006800b0d3e00ba006c01f0095))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20232 : (runProg 6 (evenMask 217) (s20232,get4 s20232 0) p20232).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h32 h44 h46 h48 h63 h64 h66 h84 h90 h98 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s20232 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z5287,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1487,(R (R Z7557 u44 44) u82 82),Z1487,Z1487⟩,(R u128 (R u120 Z2913 120) 128),Z4315⟩,⟨⟨(R (R Z593 u68 68) u74 74),Z5449,(R (R Z593 u68 68) u74 74),(R (R Z593 u68 68) u74 74)⟩,⟨(R (R Z1923 u69 69) u97 97),Z7852,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z3357,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u1 Z823 1),Z5698,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R (R Z2293 u107 107) u112 112) u124 124),Z3596,Z5015⟩,⟨⟨Z1129,(R (R Z6841 u28 28) u68 68),Z1129,Z1129⟩,Z2652,Z3833,(R Z5153 u84 84)⟩⟩,⟨⟨⟨(R Z268 u2 2),(R Z5330 u90 90),(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u1 Z1677 1),(R Z7602 u31 31),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u121 Z2956 121),Z4575⟩,⟨⟨Z657,Z5495,Z657,Z657⟩,(R u7 Z1995 7),Z3415,Z4929⟩,⟨⟨Z943,Z5739,Z943,Z943⟩,Z2401,Z3663,Z5047⟩,⟨⟨Z1182,(R (R Z6961 u28 28) u70 70),Z1182,Z1182⟩,Z2680,Z3875,(R Z5198 u90 90)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5365 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1788,(R (R (R Z7737 u28 28) u31 31) u44 44),Z1788,Z1788⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4752 u84 84) u90 90)⟩,⟨⟨(R u7 Z720 7),(R (R Z5557 u107 107) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u48 Z2041 48),Z3458,Z4955⟩,⟨⟨Z989,(R Z5781 u124 124),Z989,Z989⟩,(R (R u48 (R Z2478 u46 46) 48) u64 64),Z3719,(R (R Z5082 u84 84) u90 90)⟩,⟨⟨(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R Z7253 u28 28) u44 44),(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R (R Z1282 u73 73) u81 81) u90 90)⟩,(R Z2745 u61 61),Z4089,Z5224⟩⟩,⟨⟨⟨Z456,(R Z5391 u90 90),Z456,Z456⟩,⟨Z1849,(R Z7768 u28 28),Z1849,Z1849⟩,Z3317,(R Z4811 u124 124)⟩,⟨⟨(R u48 (R u32 Z768 32) 48),Z5666,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,(R u57 Z2102 57),Z3545,Z4992⟩,⟨⟨Z1077,(R Z5864 u124 124),Z1077,Z1077⟩,Z2582,Z3778,(R (R Z5129 u84 84) u107 107)⟩,⟨⟨Z1386,(R Z7499 u82 82),Z1386,Z1386⟩,Z2838,Z4221,(R Z5259 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5299,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7566 u82 82),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u120 Z2923 120),Z4383⟩,⟨⟨Z609,Z5458,Z609,Z609⟩,Z1940,Z3375,(R (R Z4912 u84 84) u107 107)⟩,⟨⟨Z866,Z5711,Z866,Z866⟩,Z2310,Z3616,(R Z5021 u107 107)⟩,⟨⟨(R u7 Z1141 7),(R (R Z6853 u31 31) u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2661,Z3854,(R (R Z5160 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5335 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u98 Z1752 98),(R Z7627 u44 44),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u121 Z2963 121),Z4627⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5534,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u71 Z2010 71),Z3425,(R Z4935 u124 124)⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R Z5748 u124 124),(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,(R u63 (R u48 Z2409 48) 63),Z3677,(R Z5061 u84 84)⟩,⟨⟨(R u32 Z1199 32),(R (R (R Z6997 u28 28) u44 44) u70 70),(R u32 Z1199 32),(R u32 Z1199 32)⟩,(R Z2692 u56 56),Z3879,(R Z5203 u90 90)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5371 u90 90) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z7749 u28 28),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,(R u57 Z3034 57),Z4778⟩,⟨⟨(R u71 Z739 71),Z5572,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u120 Z2068 120),Z3503,Z4960⟩,⟨⟨Z1044,(R (R Z5794 u107 107) u124 124),Z1044,Z1044⟩,(R u57 Z2512 57),Z3737,(R Z5090 u84 84)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),(R Z7322 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R (R Z2767 u118 118) u125 125),(R Z4115 u124 124),Z5229⟩⟩,⟨⟨⟨Z515,(R Z5403 u90 90),Z515,Z515⟩,⟨(R Z1869 u68 68),Z7824,(R Z1869 u68 68),(R Z1869 u68 68)⟩,Z3321,(R Z4847 u124 124)⟩,⟨⟨(R u48 Z773 48),(R Z5672 u107 107),(R u48 Z773 48),(R u48 Z773 48)⟩,(R (R Z2159 u44 44) u46 46),Z3564,Z4997⟩,⟨⟨Z1088,(R (R Z6793 u68 68) u82 82),Z1088,Z1088⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),Z3787,(R Z5134 u84 84)⟩,⟨⟨Z1391,(R Z7515 u82 82),Z1391,Z1391⟩,(R u63 Z2843 63),(R Z4247 u124 124),(R Z5266 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R Z162 u2 2),(R Z5308 u124 124),(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z7588 u28 28) u31 31),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u57 Z2939 57),Z4407⟩,⟨⟨Z635,Z5468,Z635,Z635⟩,(R (R Z1950 u34 34) u46 46),Z3382,(R Z4917 u84 84)⟩,⟨⟨Z879,(R Z5717 u107 107),Z879,Z879⟩,(R (R Z2320 u46 46) u61 61),Z3642,(R (R Z5027 u107 107) u124 124)⟩,⟨⟨(R u71 Z1161 71),(R Z6875 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2665,Z3861,(R Z5178 u84 84)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5354 u90 90) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u98 (R u66 Z1756 66) 98),(R Z7639 u44 44),(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,(R u62 (R u57 Z2971 57) 62),Z4679⟩,⟨⟨(R (R (R Z702 u70 70) u94 94) u110 110),(R Z5542 u107 107),(R (R (R Z702 u70 70) u94 94) u110 110),(R (R (R Z702 u70 70) u94 94) u110 110)⟩,(R u71 Z2018 71),Z3445,(R Z4942 u90 90)⟩,⟨⟨Z973,(R (R Z5759 u107 107) u124 124),Z973,Z973⟩,(R (R (R Z2448 u107 107) u112 112) u127 127),Z3707,(R Z5067 u84 84)⟩,⟨⟨(R (R Z1229 u84 84) u96 96),(R (R Z7072 u28 28) u74 74),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R (R Z2716 u84 84) u124 124),Z3883,Z5211⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z5377 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1818,(R Z7753 u28 28),Z1818,Z1818⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4788 u90 90)⟩,⟨⟨(R u71 Z746 71),(R Z5582 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2083,Z3519,Z4967⟩,⟨⟨Z1058,(R (R Z5809 u107 107) u124 124),Z1058,Z1058⟩,(R u121 Z2544 121),Z3756,(R Z5104 u84 84)⟩,⟨⟨(R (R Z1364 u28 28) u31 31),Z7471,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R u62 Z2780 62),(R Z4167 u84 84),Z5247⟩⟩,⟨⟨⟨Z546,(R (R Z5410 u90 90) u124 124),Z546,Z546⟩,⟨Z1897,Z7831,Z1897,Z1897⟩,Z3333,(R Z4866 u124 124)⟩,⟨⟨Z785,(R (R Z5678 u107 107) u124 124),Z785,Z785⟩,Z2202,Z3572,(R Z5003 u107 107)⟩,⟨⟨(R Z1097 u30 30),(R (R Z6804 u68 68) u82 82),(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z2623,Z3803,(R Z5142 u84 84)⟩,⟨⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z7522 u28 28) u31 31) u82 82),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,(R u120 Z2855 120),(R Z4269 u90 90),Z5272⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5319 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R (R Z7593 u28 28) u44 44),(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64)⟩,(R u57 Z2946 57),Z4531⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R (R Z5479 u107 107) u124 124),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u7 Z1986 7),Z3388,Z4923⟩,⟨⟨Z924,(R (R Z5723 u107 107) u124 124),Z924,Z924⟩,(R (R Z2342 u110 110) u125 125),Z3651,(R Z5034 u124 124)⟩,⟨⟨(R u71 Z1171 71),(R Z6883 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2670,Z3866,(R (R Z5188 u84 84) u124 124)⟩⟩,⟨⟨⟨Z334,(R Z5359 u90 90),Z334,Z334⟩,⟨Z1765,(R (R Z7693 u28 28) u44 44),Z1765,Z1765⟩,(R u57 Z3020 57),(R Z4735 u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z5549 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u71 Z2023 71),Z3452,(R Z4947 u90 90)⟩,⟨⟨Z980,Z5774,Z980,Z980⟩,(R (R (R Z2452 u107 107) u112 112) u127 127),Z3713,(R (R Z5073 u84 84) u90 90)⟩,⟨⟨(R u57 Z1248 57),(R (R Z7134 u28 28) u74 74),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2735,(R Z3987 u90 90),Z5216⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z5384 u90 90) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1837,(R Z7761 u28 28),Z1837,Z1837⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4793 u90 90)⟩,⟨⟨Z754,Z5658,Z754,Z754⟩,(R u57 Z2093 57),Z3525,Z4973⟩,⟨⟨(R Z1073 u69 69),(R Z5830 u124 124),(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2564,Z3762,(R Z5111 u84 84)⟩,⟨⟨Z1374,Z7486,Z1374,Z1374⟩,(R u62 Z2792 62),Z4199,Z5253⟩⟩,⟨⟨⟨Z578,Z5426,Z578,Z578⟩,⟨Z1911,(R Z7844 u44 44),Z1911,Z1911⟩,Z3351,(R (R Z4874 u107 107) u124 124)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5685 u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,Z2283,Z3589,Z5008⟩,⟨⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R Z6816 u68 68),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,Z2637,Z3823,(R (R Z5148 u84 84) u107 107)⟩,⟨⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z7535 u31 31) u44 44) u82 82),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,(R Z2877 u127 127),(R Z4283 u90 90),(R Z5279 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5288,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z7561 u44 44) u82 82),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u120 Z2914 120),(R Z4335 u107 107)⟩,⟨⟨(R (R Z594 u68 68) u74 74),(R Z5452 u124 124),(R (R Z594 u68 68) u74 74),(R (R Z594 u68 68) u74 74)⟩,Z1924,Z3359,(R Z4907 u84 84)⟩,⟨⟨(R u1 Z825 1),(R Z5700 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,(R (R Z2294 u112 112) u124 124),Z3613,Z5016⟩,⟨⟨(R u7 Z1132 7),(R (R Z6843 u28 28) u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2655,Z3835,(R (R Z5155 u84 84) u124 124)⟩⟩,⟨⟨⟨(R Z269 u2 2),(R (R Z5331 u90 90) u107 107),(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u98 Z1749 98),(R Z7614 u44 44),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u121 Z2957 121),(R Z4583 u124 124)⟩,⟨⟨Z663,(R Z5501 u124 124),Z663,Z663⟩,(R u7 Z1996 7),Z3417,Z4931⟩,⟨⟨Z961,(R Z5741 u124 124),Z961,Z961⟩,(R u48 Z2402 48),Z3670,(R Z5049 u124 124)⟩,⟨⟨(R u32 Z1187 32),(R (R Z6978 u44 44) u70 70),(R u32 Z1187 32),(R u32 Z1187 32)⟩,Z2681,Z3876,(R (R Z5199 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5367 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1791,(R (R Z7738 u28 28) u31 31),Z1791,Z1791⟩,(R u63 (R u57 Z3031 57) 63),(R Z4762 u84 84)⟩,⟨⟨(R u7 Z723 7),Z5560,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z2053 u56 56),Z3488,Z4956⟩,⟨⟨(R Z995 u28 28),(R Z5784 u124 124),(R Z995 u28 28),(R Z995 u28 28)⟩,(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),Z3722,(R (R Z5083 u84 84) u90 90)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R Z7255 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2761,Z4091,Z5225⟩⟩,⟨⟨⟨Z459,(R Z5392 u90 90),Z459,Z459⟩,⟨(R u98 Z1855 98),(R Z7779 u31 31),(R u98 Z1855 98),(R u98 Z1855 98)⟩,Z3318,(R Z4817 u107 107)⟩,⟨⟨(R u32 Z770 32),Z5667,(R u32 Z770 32),(R u32 Z770 32)⟩,(R u121 Z2115 121),Z3546,(R Z4993 u107 107)⟩,⟨⟨Z1079,(R Z6041 u70 70),Z1079,Z1079⟩,(R Z2584 u34 34),Z3780,(R Z5130 u84 84)⟩,⟨⟨Z1388,(R Z7500 u82 82),Z1388,Z1388⟩,(R u63 Z2839 63),Z4223,Z5260⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5301 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1590,(R Z7568 u28 28),Z1590,Z1590⟩,(R u128 (R u120 Z2924 120) 128),Z4391⟩,⟨⟨Z621,(R Z5462 u124 124),Z621,Z621⟩,(R (R Z1945 u34 34) u46 46),Z3376,(R Z4913 u84 84)⟩,⟨⟨Z873,Z5712,Z873,Z873⟩,(R (R Z2316 u46 46) u61 61),Z3618,(R Z5023 u107 107)⟩,⟨⟨(R u7 Z1145 7),(R (R Z6865 u44 44) u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2662,Z3858,(R (R (R Z5163 u84 84) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5338 u90 90) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u98 (R u66 Z1753 66) 98),Z7630,(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4631⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5536,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u71 Z2012 71),Z3427,(R Z4937 u90 90)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5753 u107 107),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u63 (R u48 Z2411 48) 63),Z3689,(R Z5062 u84 84)⟩,⟨⟨(R Z1205 u56 56),(R Z7025 u70 70),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u120 Z2693 120),Z3880,(R Z5204 u90 90)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z5373 u90 90) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u107 107),(R (R Z7750 u28 28) u44 44),(R (R (R Z1815 u67 67) u97 97) u107 107),(R (R (R Z1815 u67 67) u97 97) u107 107)⟩,(R u121 Z3059 121),(R Z4782 u124 124)⟩,⟨⟨(R u71 Z740 71),Z5573,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u120 Z2072 120),Z3505,Z4961⟩,⟨⟨Z1046,(R Z5802 u107 107),Z1046,Z1046⟩,(R u57 Z2518 57),Z3738,(R Z5092 u84 84)⟩,⟨⟨Z1341,(R (R Z7358 u28 28) u44 44),Z1341,Z1341⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4127 u84 84) u90 90),Z5230⟩⟩,⟨⟨⟨Z525,(R Z5404 u90 90),Z525,Z525⟩,⟨Z1871,(R Z7827 u44 44),Z1871,Z1871⟩,Z3322,(R Z4850 u107 107)⟩,⟨⟨(R u48 (R u32 Z774 32) 48),(R Z5674 u107 107),(R u48 (R u32 Z774 32) 48),(R u48 (R u32 Z774 32) 48)⟩,(R (R (R Z2162 u34 34) u44 44) u46 46),Z3566,Z4998⟩,⟨⟨Z1089,(R (R Z6795 u68 68) u82 82),Z1089,Z1089⟩,Z2613,Z3789,(R (R Z5136 u84 84) u124 124)⟩,⟨⟨Z1392,(R Z7517 u82 82),Z1392,Z1392⟩,(R Z2848 u56 56),(R Z4259 u90 90),(R Z5268 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u2 2),(R Z5316 u90 90),(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z7590 u28 28),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u57 Z2940 57),(R Z4415 u124 124)⟩,⟨⟨Z641,Z5469,Z641,Z641⟩,(R u98 Z1951 98),Z3384,(R (R Z4919 u84 84) u124 124)⟩,⟨⟨Z882,(R Z5719 u107 107),Z882,Z882⟩,Z2332,Z3645,Z5030⟩,⟨⟨(R u71 Z1163 71),(R (R Z6878 u44 44) u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2666,Z3862,(R (R Z5181 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5355 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u98 (R u66 Z1757 66) 98),(R (R Z7648 u28 28) u44 44),(R u98 (R u66 Z1757 66) 98),(R u98 (R u66 Z1757 66) 98)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4687 u124 124)⟩,⟨⟨(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110),Z5543,(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110),(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110)⟩,(R u71 Z2019 71),Z3446,(R (R Z4943 u90 90) u107 107)⟩,⟨⟨Z974,Z5762,Z974,Z974⟩,(R (R Z2449 u107 107) u112 112),Z3708,(R Z5068 u84 84)⟩,⟨⟨Z1235,(R (R Z7097 u28 28) u74 74),Z1235,Z1235⟩,Z2719,Z3884,Z5212⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5378 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1824,(R (R Z7755 u28 28) u44 44),Z1824,Z1824⟩,(R u62 Z3188 62),(R Z4789 u90 90)⟩,⟨⟨(R u71 Z748 71),Z5653,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u57 Z2086 57),Z3521,Z4968⟩,⟨⟨Z1064,(R (R Z5812 u107 107) u124 124),Z1064,Z1064⟩,(R (R Z2556 u81 81) u97 97),Z3758,(R Z5105 u84 84)⟩,⟨⟨(R Z1365 u28 28),Z7472,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u62 Z2781 62),(R (R Z4183 u84 84) u124 124),(R Z5249 u107 107)⟩⟩,⟨⟨⟨Z547,(R (R Z5413 u90 90) u124 124),Z547,Z547⟩,⟨Z1899,Z7834,Z1899,Z1899⟩,Z3337,(R Z4868 u107 107)⟩,⟨⟨Z795,Z5681,Z795,Z795⟩,Z2207,Z3574,Z5004⟩,⟨⟨(R Z1098 u30 30),(R (R Z6805 u68 68) u82 82),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2626,Z3805,(R Z5143 u84 84)⟩,⟨⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R Z7527 u28 28) u44 44) u82 82),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,(R u120 Z2857 120),(R Z4271 u90 90),Z5273⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5321 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R Z7594 u28 28),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,(R u57 Z2947 57),Z4539⟩,⟨⟨Z652,Z5482,Z652,Z652⟩,(R u7 Z1990 7),Z3390,Z4926⟩,⟨⟨Z926,Z5726,Z926,Z926⟩,(R (R Z2344 u110 110) u125 125),Z3656,Z5042⟩,⟨⟨(R u71 Z1172 71),(R Z6943 u70 70),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2674,Z3868,(R Z5193 u90 90)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5361 u90 90) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1770,(R Z7695 u28 28),Z1770,Z1770⟩,(R u57 Z3021 57),Z4745⟩,⟨⟨(R u7 Z710 7),(R Z5551 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2024,Z3454,(R Z4948 u90 90)⟩,⟨⟨Z982,Z5775,Z982,Z982⟩,(R u48 Z2463 48),Z3715,(R (R Z5076 u84 84) u90 90)⟩,⟨⟨(R u57 Z1253 57),(R Z7155 u74 74),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R Z2740 u61 61),Z4055,Z5218⟩⟩,⟨⟨⟨(R u1 Z402 1),(R (R Z5385 u90 90) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1839 u34 34) u44 44),(R (R Z7763 u28 28) u44 44),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z4794 u90 90)⟩,⟨⟨Z758,Z5659,Z758,Z758⟩,(R u57 Z2095 57),Z3528,Z4974⟩,⟨⟨(R (R Z1074 u69 69) u81 81),(R Z5833 u124 124),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,Z2567,Z3763,(R (R Z5113 u84 84) u124 124)⟩,⟨⟨Z1378,Z7487,Z1378,Z1378⟩,(R Z2795 u56 56),Z4209,Z5254⟩⟩,⟨⟨⟨Z579,(R Z5445 u107 107),Z579,Z579⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7845 u44 44),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z3352,(R Z4881 u124 124)⟩,⟨⟨(R (R Z810 u96 96) u112 112),Z5693,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,(R (R (R Z2289 u107 107) u112 112) u124 124),Z3591,(R Z5010 u124 124)⟩,⟨⟨(R (R (R Z1126 u70 70) u94 94) u118 118),(R Z6817 u68 68),(R (R (R Z1126 u70 70) u94 94) u118 118),(R (R (R Z1126 u70 70) u94 94) u118 118)⟩,Z2642,Z3824,(R Z5149 u84 84)⟩,⟨⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z7536 u31 31) u82 82),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,(R u128 (R u120 Z2909 120) 128),(R Z4289 u90 90),(R Z5281 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5290 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z7562 u44 44) u82 82),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u128 (R u120 Z2921 120) 128),(R Z4363 u124 124)⟩,⟨⟨(R Z597 u68 68),Z5454,(R Z597 u68 68),(R Z597 u68 68)⟩,Z1927,Z3372,(R Z4909 u84 84)⟩,⟨⟨(R u1 Z828 1),(R Z5703 u124 124),(R u1 Z828 1),(R u1 Z828 1)⟩,Z2295,Z3614,Z5017⟩,⟨⟨(R u7 Z1135 7),(R (R (R Z6844 u28 28) u44 44) u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2658,Z3837,(R (R Z5157 u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z5332 u90 90),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u98 Z1750 98),Z7615,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u121 Z2961 121),(R Z4607 u107 107)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5523 u107 107),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u7 Z1997 7),Z3422,Z4932⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),Z5743,(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,(R u63 (R u48 Z2404 48) 63),Z3672,(R Z5052 u124 124)⟩,⟨⟨(R u32 Z1193 32),(R Z6979 u70 70),(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2682,Z3877,(R Z5200 u90 90)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5368 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1797,(R (R Z7739 u28 28) u31 31),Z1797,Z1797⟩,(R u57 Z3032 57),(R (R Z4766 u84 84) u124 124)⟩,⟨⟨(R u71 Z733 71),Z5562,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u120 Z2059 120),Z3495,(R Z4957 u107 107)⟩,⟨⟨Z1023,(R Z5790 u107 107),Z1023,Z1023⟩,Z2507,Z3733,(R (R Z5084 u84 84) u90 90)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),Z7275,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2764,Z4103,(R Z5226 u107 107)⟩⟩,⟨⟨⟨(R Z462 u2 2),(R Z5393 u90 90),(R Z462 u2 2),(R Z462 u2 2)⟩,⟨(R u98 Z1858 98),(R Z7795 u31 31),(R u98 Z1858 98),(R u98 Z1858 98)⟩,Z3319,(R Z4824 u124 124)⟩,⟨⟨(R u48 Z771 48),Z5668,(R u48 Z771 48),(R u48 Z771 48)⟩,Z2136,Z3547,Z4994⟩,⟨⟨Z1082,(R Z6081 u70 70),Z1082,Z1082⟩,(R Z2585 u34 34),Z3782,(R Z5132 u84 84)⟩,⟨⟨Z1389,(R (R Z7508 u44 44) u82 82),Z1389,Z1389⟩,(R u63 Z2840 63),Z4229,Z5262⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5303,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1591,(R Z7578 u28 28),Z1591,Z1591⟩,(R u120 (R Z2927 u118 118) 120),Z4399⟩,⟨⟨Z628,(R Z5464 u107 107),Z628,Z628⟩,(R Z1948 u46 46),Z3378,(R Z4915 u84 84)⟩,⟨⟨Z875,Z5713,Z875,Z875⟩,(R (R Z2318 u46 46) u61 61),Z3619,(R Z5024 u107 107)⟩,⟨⟨(R u7 Z1148 7),(R Z6866 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2663,Z3859,(R Z5168 u84 84)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5352 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u98 (R u66 Z1754 66) 98),Z7631,(R u98 (R u66 Z1754 66) 98),(R u98 (R u66 Z1754 66) 98)⟩,(R u62 (R u57 Z2966 57) 62),Z4635⟩,⟨⟨(R (R (R Z700 u70 70) u74 74) u110 110),Z5538,(R (R (R Z700 u70 70) u74 74) u110 110),(R (R (R Z700 u70 70) u74 74) u110 110)⟩,(R u71 Z2013 71),Z3441,(R Z4940 u90 90)⟩,⟨⟨(R (R Z969 u67 67) u81 81),(R Z5755 u107 107),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,(R u63 Z2413 63),Z3691,(R Z5063 u84 84)⟩,⟨⟨(R u120 Z1212 120),(R (R Z7031 u44 44) u70 70),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u120 Z2698 120),Z3881,(R (R Z5206 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z5374 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z7751 u28 28),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R (R Z3092 u44 44) u64 64),(R Z4785 u90 90)⟩,⟨⟨(R u71 Z742 71),(R Z5575 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u120 Z2075 120),Z3506,Z4962⟩,⟨⟨Z1051,(R Z5803 u107 107),Z1051,Z1051⟩,(R u121 Z2535 121),Z3739,(R Z5096 u84 84)⟩,⟨⟨Z1355,(R Z7413 u28 28),Z1355,Z1355⟩,(R (R Z2770 u118 118) u125 125),(R Z4135 u84 84),Z5231⟩⟩,⟨⟨⟨(R (R (R Z541 u67 67) u73 73) u107 107),(R (R Z5406 u90 90) u124 124),(R (R (R Z541 u67 67) u73 73) u107 107),(R (R (R Z541 u67 67) u73 73) u107 107)⟩,⟨Z1879,(R Z7828 u44 44),Z1879,Z1879⟩,Z3326,(R Z4857 u124 124)⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z5675 u107 107),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,(R u98 Z2164 98),Z3568,(R Z5000 u124 124)⟩,⟨⟨Z1092,(R (R (R Z6796 u28 28) u68 68) u82 82),Z1092,Z1092⟩,Z2619,Z3800,(R Z5138 u84 84)⟩,⟨⟨Z1393,(R (R Z7518 u44 44) u82 82),Z1393,Z1393⟩,(R u120 Z2852 120),(R Z4265 u90 90),Z5269⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),(R Z5317 u90 90),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z7591 u28 28),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u57 Z2941 57),Z4515⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R Z5475 u107 107),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R (R (R Z1974 u70 70) u110 110) u118 118),Z3385,(R Z4921 u90 90)⟩,⟨⟨(R Z887 u2 2),(R Z5720 u107 107),(R Z887 u2 2),(R Z887 u2 2)⟩,Z2336,Z3647,Z5031⟩,⟨⟨(R u71 Z1167 71),(R (R Z6879 u44 44) u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2668,Z3863,(R Z5183 u84 84)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5357 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u98 (R u66 Z1758 66) 98),(R (R Z7656 u31 31) u44 44),(R u98 (R u66 Z1758 66) 98),(R u98 (R u66 Z1758 66) 98)⟩,Z3018,(R Z4703 u124 124)⟩,⟨⟨(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110),Z5545,(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110),(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110)⟩,(R u71 Z2021 71),Z3447,(R Z4944 u90 90)⟩,⟨⟨Z976,Z5764,Z976,Z976⟩,(R (R (R Z2450 u107 107) u112 112) u127 127),Z3710,(R Z5069 u84 84)⟩,⟨⟨(R u57 Z1239 57),(R Z7106 u74 74),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2723,Z3885,(R Z5213 u107 107)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5380 u90 90) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1825,(R Z7757 u28 28),Z1825,Z1825⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z4790 u90 90) u107 107)⟩,⟨⟨(R u71 Z749 71),(R Z5654 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u57 Z2089 57),Z3522,(R Z4970 u107 107)⟩,⟨⟨(R (R Z1070 u69 69) u81 81),Z5824,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,Z2560,Z3759,(R Z5109 u84 84)⟩,⟨⟨Z1369,Z7480,Z1369,Z1369⟩,(R u62 Z2789 62),(R Z4189 u90 90),Z5250⟩⟩,⟨⟨⟨Z548,Z5420,Z548,Z548⟩,⟨Z1900,(R Z7838 u44 44),Z1900,Z1900⟩,Z3339,(R Z4870 u107 107)⟩,⟨⟨(R (R Z807 u96 96) u112 112),Z5682,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,(R Z2210 u44 44),Z3575,Z5006⟩,⟨⟨(R Z1101 u30 30),(R Z6807 u68 68),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2632,Z3806,(R Z5144 u84 84)⟩,⟨⟨Z1447,(R (R Z7529 u28 28) u82 82),Z1447,Z1447⟩,(R u120 Z2858 120),(R Z4275 u90 90),(R Z5275 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5322 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z7595 u28 28),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,(R (R u57 Z2948 57) u61 61),(R Z4547 u124 124)⟩,⟨⟨Z653,Z5483,Z653,Z653⟩,(R u7 Z1992 7),Z3412,Z4927⟩,⟨⟨Z932,Z5728,Z932,Z932⟩,(R (R Z2345 u110 110) u125 125),Z3658,Z5043⟩,⟨⟨(R u71 Z1174 71),(R (R Z6946 u70 70) u82 82),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2675,Z3873,(R Z5196 u90 90)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5363 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1773,(R Z7728 u44 44),Z1773,Z1773⟩,(R u57 Z3022 57),(R Z4749 u124 124)⟩,⟨⟨(R u7 Z714 7),(R Z5553 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2030,Z3455,(R (R Z4950 u90 90) u124 124)⟩,⟨⟨Z983,(R Z5777 u124 124),Z983,Z983⟩,(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),Z3716,(R (R (R Z5079 u84 84) u90 90) u107 107)⟩,⟨⟨(R u57 Z1254 57),(R Z7157 u74 74),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R Z2743 u61 61),(R Z4059 u90 90),(R Z5220 u124 124)⟩⟩,⟨⟨⟨Z452,(R (R Z5386 u90 90) u107 107),Z452,Z452⟩,⟨(R u98 Z1845 98),(R (R Z7764 u28 28) u44 44),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z4797 u90 90) u124 124)⟩,⟨⟨(R u32 Z761 32),(R Z5661 u124 124),(R u32 Z761 32),(R u32 Z761 32)⟩,(R u57 Z2097 57),Z3531,Z4975⟩,⟨⟨(R (R Z1075 u69 69) u81 81),(R Z5855 u124 124),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,Z2573,Z3764,(R Z5127 u84 84)⟩,⟨⟨Z1384,(R Z7490 u82 82),Z1384,Z1384⟩,Z2825,Z4211,(R Z5256 u124 124)⟩⟩,⟨⟨⟨Z582,Z5446,Z582,Z582⟩,⟨(R (R Z1920 u69 69) u97 97),Z7846,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z3353,(R Z4892 u124 124)⟩,⟨⟨(R u1 Z814 1),Z5694,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R (R Z2291 u107 107) u112 112) u124 124),Z3593,(R Z5012 u107 107)⟩,⟨⟨(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),(R (R Z6829 u28 28) u68 68),(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118)⟩,Z2646,Z3825,(R Z5151 u84 84)⟩,⟨⟨(R (R Z1472 u30 30) u61 61),(R (R Z7548 u44 44) u82 82),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u120 Z2910 120),(R Z4291 u90 90),(R (R Z5283 u107 107) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z5298,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7564 u82 82),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u128 (R u120 Z2922 120) 128),Z4379⟩,⟨⟨Z599,(R Z5455 u107 107),Z599,Z599⟩,Z1928,Z3373,(R Z4911 u84 84)⟩,⟨⟨Z865,(R Z5708 u107 107),Z865,Z865⟩,Z2308,Z3615,(R Z5019 u124 124)⟩,⟨⟨(R u7 Z1139 7),(R (R Z6846 u28 28) u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2660,Z3841,(R (R Z5159 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5334 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u98 (R u66 Z1751 66) 98),(R Z7623 u44 44),(R u98 (R u66 Z1751 66) 98),(R u98 (R u66 Z1751 66) 98)⟩,(R u121 Z2962 121),(R (R Z4615 u107 107) u124 124)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5530 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u71 Z2007 71),Z3424,Z4933⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R Z5745 u124 124),(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,(R u63 (R u48 Z2407 48) 63),Z3675,(R Z5058 u84 84)⟩,⟨⟨Z1194,(R (R Z6988 u44 44) u70 70),Z1194,Z1194⟩,Z2686,Z3878,(R Z5202 u90 90)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5369 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u107 107),(R (R Z7740 u28 28) u31 31),(R (R (R Z1813 u67 67) u97 97) u107 107),(R (R (R Z1813 u67 67) u97 97) u107 107)⟩,(R u57 Z3033 57),(R Z4768 u90 90)⟩,⟨⟨(R u71 Z736 71),(R Z5564 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u120 Z2062 120),Z3498,Z4958⟩,⟨⟨Z1032,(R Z5792 u107 107),Z1032,Z1032⟩,(R u57 Z2509 57),Z3735,(R (R (R Z5086 u84 84) u90 90) u124 124)⟩,⟨⟨(R Z1312 u28 28),Z7304,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R (R Z2766 u118 118) u125 125),Z4107,Z5227⟩⟩,⟨⟨⟨Z514,(R (R Z5395 u90 90) u124 124),Z514,Z514⟩,⟨Z1861,(R Z7823 u44 44),Z1861,Z1861⟩,Z3320,(R Z4840 u107 107)⟩,⟨⟨(R u32 Z772 32),(R Z5670 u124 124),(R u32 Z772 32),(R u32 Z772 32)⟩,(R (R (R Z2157 u34 34) u44 44) u46 46),Z3563,Z4996⟩,⟨⟨Z1083,(R Z6790 u68 68),Z1083,Z1083⟩,(R Z2586 u34 34),Z3784,(R Z5133 u84 84)⟩,⟨⟨Z1390,(R (R Z7512 u28 28) u82 82),Z1390,Z1390⟩,(R u63 Z2842 63),Z4231,Z5264⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5305 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1601 u96 96) u127 127),Z7586,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u57 Z2935 57),Z4403⟩,⟨⟨Z629,Z5467,Z629,Z629⟩,(R (R Z1949 u34 34) u46 46),Z3380,(R Z4916 u84 84)⟩,⟨⟨Z877,(R Z5715 u124 124),Z877,Z877⟩,(R (R Z2319 u46 46) u61 61),Z3620,(R Z5025 u107 107)⟩,⟨⟨(R u71 Z1158 71),(R (R Z6874 u44 44) u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2664,Z3860,(R (R Z5170 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5353 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u98 Z1755 98),Z7632,(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4643 u124 124)⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z5540 u124 124),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,(R u71 Z2016 71),Z3443,(R Z4941 u90 90)⟩,⟨⟨Z971,(R Z5757 u107 107),Z971,Z971⟩,(R u63 Z2420 63),Z3696,(R Z5065 u84 84)⟩,⟨⟨(R u120 Z1224 120),(R (R Z7032 u44 44) u70 70),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u120 Z2704 120),Z3882,Z5210⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z5376 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u107 107),(R Z7752 u28 28),(R (R (R Z1817 u67 67) u97 97) u107 107),(R (R (R Z1817 u67 67) u97 97) u107 107)⟩,(R (R Z3093 u28 28) u64 64),(R Z4787 u90 90)⟩,⟨⟨(R u71 Z745 71),(R Z5579 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z2078 u112 112),Z3512,(R Z4964 u124 124)⟩,⟨⟨Z1053,(R (R Z5805 u107 107) u124 124),Z1053,Z1053⟩,(R u121 Z2538 121),Z3741,(R Z5097 u84 84)⟩,⟨⟨(R (R Z1363 u28 28) u31 31),(R (R Z7449 u28 28) u44 44),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,(R u62 Z2777 62),(R Z4151 u84 84),(R Z5233 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z545 u67 67) u73 73) u107 107),(R Z5408 u90 90),(R (R (R Z545 u67 67) u73 73) u107 107),(R (R (R Z545 u67 67) u73 73) u107 107)⟩,⟨Z1893,Z7830,Z1893,Z1893⟩,Z3327,Z4862⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z5676 u107 107),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,(R (R (R Z2185 u74 74) u110 110) u122 122),Z3570,Z5002⟩,⟨⟨Z1095,(R (R (R Z6802 u44 44) u68 68) u82 82),Z1095,Z1095⟩,Z2620,Z3801,(R (R Z5139 u84 84) u107 107)⟩,⟨⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R Z7520 u82 82),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,(R u120 Z2854 120),(R Z4267 u90 90),Z5271⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5318 u90 90) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R Z7592 u28 28),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64)⟩,(R u57 Z2945 57),Z4523⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R Z5477 u107 107),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1977,Z3386,Z4922⟩,⟨⟨Z917,(R Z5721 u107 107),Z917,Z917⟩,Z2339,Z3649,Z5032⟩,⟨⟨(R u71 Z1169 71),(R Z6881 u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2669,Z3864,(R (R Z5185 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z5358 u90 90),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z7685,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4715 u124 124)⟩,⟨⟨Z705,Z5547,Z705,Z705⟩,(R u71 Z2022 71),Z3451,(R Z4946 u90 90)⟩,⟨⟨Z977,(R Z5766 u124 124),Z977,Z977⟩,(R (R Z2451 u112 112) u127 127),Z3712,(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R u57 Z1242 57),(R (R Z7132 u28 28) u74 74),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2725,Z3886,Z5214⟩⟩,⟨⟨⟨(R u1 Z396 1),(R (R Z5382 u90 90) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1828,(R (R Z7759 u28 28) u44 44),Z1828,Z1828⟩,(R u63 Z3228 63),(R Z4791 u90 90)⟩,⟨⟨(R u71 Z751 71),Z5657,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u57 Z2091 57),Z3524,Z4971⟩,⟨⟨(R (R Z1072 u69 69) u81 81),(R Z5826 u124 124),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,Z2561,Z3760,(R Z5110 u84 84)⟩,⟨⟨Z1372,(R Z7484 u44 44),Z1372,Z1372⟩,(R u62 Z2790 62),(R Z4191 u90 90),Z5252⟩⟩,⟨⟨⟨Z557,Z5425,Z557,Z557⟩,⟨Z1905,Z7840,Z1905,Z1905⟩,Z3341,(R Z4871 u107 107)⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z5683,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,(R Z2213 u44 44),Z3579,Z5007⟩,⟨⟨(R Z1102 u30 30),(R (R Z6808 u28 28) u68 68),(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2635,Z3817,(R (R Z5146 u84 84) u124 124)⟩,⟨⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z7534 u31 31) u82 82),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,Z2863,(R (R Z4279 u90 90) u107 107),(R Z5277 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z267,(R Z5329 u90 90),Z267,Z267⟩,⟨(R u1 Z1672 1),(R Z7596 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2955 121),Z4567⟩,⟨⟨Z654,Z5494,Z654,Z654⟩,(R u7 Z1993 7),Z3413,(R Z4928 u107 107)⟩,⟨⟨Z940,(R Z5730 u124 124),Z940,Z940⟩,(R (R Z2346 u110 110) u125 125),Z3661,(R Z5045 u124 124)⟩,⟨⟨(R u71 Z1175 71),(R (R (R Z6955 u44 44) u70 70) u82 82),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2676,Z3874,(R Z5197 u90 90)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5364 u90 90) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1787,(R (R Z7734 u28 28) u31 31),Z1787,Z1787⟩,(R u63 (R u57 Z3029 57) 63),(R Z4751 u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z5555 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u48 Z2035 48),Z3456,Z4954⟩,⟨⟨Z986,Z5779,Z986,Z986⟩,(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),Z3718,(R (R Z5080 u84 84) u90 90)⟩,⟨⟨(R u121 Z1274 121),(R Z7217 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2744 u61 61),Z4067,Z5223⟩⟩,⟨⟨⟨Z453,(R (R (R Z5388 u90 90) u107 107) u124 124),Z453,Z453⟩,⟨(R u98 Z1846 98),(R (R Z7765 u28 28) u44 44),(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z4807⟩,⟨⟨(R u48 Z762 48),(R Z5663 u107 107),(R u48 Z762 48),(R u48 Z762 48)⟩,(R u57 Z2100 57),Z3534,(R Z4977 u124 124)⟩,⟨⟨Z1076,(R Z5858 u124 124),Z1076,Z1076⟩,(R Z2581 u34 34),Z3776,(R Z5128 u84 84)⟩,⟨⟨Z1385,(R (R Z7491 u28 28) u82 82),Z1385,Z1385⟩,(R u63 Z2836 63),Z4215,Z5258⟩⟩,⟨⟨⟨Z591,Z5448,Z591,Z591⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7849 u44 44),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z3355,(R Z4899 u124 124)⟩,⟨⟨(R u1 Z817 1),(R Z5696 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2292 u107 107) u124 124),Z3595,Z5013⟩,⟨⟨(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118),(R Z6837 u68 68),(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118)⟩,Z2647,Z3830,(R Z5152 u84 84)⟩,⟨⟨Z1484,(R Z7550 u82 82),Z1484,Z1484⟩,(R u128 (R u120 Z2912 120) 128),(R (R Z4307 u90 90) u124 124),Z5286⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20232 ok20232)
