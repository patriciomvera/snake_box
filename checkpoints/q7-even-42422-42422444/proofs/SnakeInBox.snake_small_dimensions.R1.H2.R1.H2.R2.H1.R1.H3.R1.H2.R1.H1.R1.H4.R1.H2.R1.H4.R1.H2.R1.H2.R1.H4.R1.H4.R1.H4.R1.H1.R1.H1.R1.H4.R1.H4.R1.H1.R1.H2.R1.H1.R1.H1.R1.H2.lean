import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s31842 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16106995723) (lf 57349) (lf 57349)) (node (lf 3288719403) (lf 1080976072969388086) (lf 3288719403) (lf 3288719403)) (node (lf 48933972369429) (lf 1103500665357533196) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260687) (lf 76972793659404) (lf 3260687) (lf 3260687))) (node (node (lf 614411) (lf 16107880472) (lf 614411) (lf 614411)) (node (lf 135801968320663) (lf 1035930175990972474) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364451359) (lf 1130494776941264932) (lf 69825364451359) (lf 69825364451359)) (node (lf 3490125) (lf 8781587010278994346006) (lf 3490125) (lf 3490125))) (node (node (lf 117657878806662) (lf 918828889097732140) (lf 117657878806662) (lf 117657878806662)) (node (lf 11953940565910645915652) (lf 1117009264277127252) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1630363545428901930) (lf 134703730999344) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3473791) (lf 909820590197129258) (lf 3473791) (lf 3473791))) (node (node (lf 12148056197) (lf 837768493851426868) (lf 12148056197) (lf 12148056197)) (node (lf 44535388921925) (lf 1117018060370149476) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130743) (lf 138002266046538) (lf 16712130743) (lf 16712130743)) (node (lf 1116992772206690358) (lf 972888577166475338) (lf 1116992772206690358) (lf 1116992772206690358)))) (node (node (node (lf 1597573) (lf 1035922479140667416) (lf 1597573) (lf 1597573)) (node (lf 1071961176664260774) (lf 100062672453686) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748167) (lf 1103486372243030036) (lf 119311441748167) (lf 119311441748167)) (node (lf 3522841) (lf 972854491634925580) (lf 3522841) (lf 3522841))) (node (node (lf 647179) (lf 1117018059967332376) (lf 647179) (lf 647179)) (node (lf 4228341787) (lf 131955758301260) (lf 4228341787) (lf 4228341787)) (node (lf 15369789635) (lf 134701181108260) (lf 15369789635) (lf 15369789635)) (node (lf 3490139) (lf 765702103586127908) (lf 3490139) (lf 3490139))) (node (node (lf 10404369013426501148682) (lf 1035945573582946348) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 125907840311429) (lf 125358687895652) (lf 125907840311429) (lf 125907840311429)) (node (lf 131957436235950) (lf 134703731900490) (lf 131957436235950) (lf 131957436235950)) (node (lf 819749699241558060) (lf 1071975465952673840) (lf 819749699241558060) (lf 819749699241558060))) (node (node (lf 15503581351) (lf 8412670159695316156468) (lf 15503581351) (lf 15503581351)) (node (lf 8117504253868195217548) (lf 1130493675550572552) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056379) (lf 138004682096734) (lf 2056379) (lf 2056379)) (lf 1026932871938015243))) (node (node (node (lf 2483200005) (lf 1026920777309929496) (lf 2483200005) (lf 2483200005)) (node (lf 12550856883) (lf 918836587021303866) (lf 12550856883) (lf 12550856883)) (node (lf 66526426865689) (lf 1130494776001740822) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260715) (lf 972858889278455828) (lf 3260715) (lf 3260715))) (node (node (lf 1543675923) (lf 810742497369554988) (lf 1543675923) (lf 1543675923)) (node (lf 96114251522628260181950494) (lf 1117024662674407500) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9003074083391570215076) (lf 1130522264866586662) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457383) (lf 891803990382477350) (lf 3457383) (lf 3457383))) (node (node (lf 2080595991) (lf 94566456492076) (lf 2080595991) (lf 2080595991)) (node (lf 127008023109831) (lf 9150612001129799385178) (lf 127008023109831) (lf 127008023109831)) (node (lf 811059) (lf 1130514569895690302) (lf 811059) (lf 811059)) (node (lf 94565113888779) (lf 111063023288394) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 58827831861283) (lf 8486484157588052852788) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027448523) (lf 1103496267042521096) (lf 14027448523) (lf 14027448523)) (node (lf 1720444884026638398) (lf 6124985642184786214924) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 119861129461771))) (node (node (node (lf 319495) (lf 131955086163992) (lf 319495) (lf 319495)) (node (lf 1098977826827436180) (lf 981886979791339578) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558295504352788506) (lf 1130534358420930582) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3547567) (lf 891795194289455126) (lf 3547567) (lf 3547567))) (node (node (lf 10182836929063844724740) (lf 9150404810258172526636) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 13624713411) (lf 116555346870356) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 1103496269324222506) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506547) (lf 972868785286086694) (lf 3506547) (lf 3506547))) (node (node (lf 15235080355) (lf 7527091336166825705524) (lf 15235080355) (lf 15235080355)) (node (lf 118761216049288) (lf 126450951569504) (lf 118761216049288) (lf 118761216049288)) (node (lf 1859763) (lf 134703328591940) (lf 1859763) (lf 1859763)) (node (lf 1026919677798285323) (lf 7674755369545411149892) (lf 1026919677798285323) (lf 1026919677798285323))) (node (node (lf 26941055131661) (lf 1035926877456089140) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1103473177566429196) (lf 6107603027) (lf 6107603027)) (node (lf 3383707) (lf 6125012663782550487052) (lf 3383707) (lf 3383707)) (lf 126452897726560)))) (node (node (node (node (lf 548869) (lf 136355549077624) (lf 548869) (lf 548869)) (node (lf 3154468903) (lf 1080980471015964726) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522515988) (lf 1103512759985618956) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195157) (lf 101164465848332) (lf 3195157) (lf 3195157))) (node (node (lf 81000834017446539126980612) (lf 1026940568519524376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076626847213796245654) (lf 131953878450234) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457315920) (lf 137999715532836) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3342673) (lf 7969759136447480545306) (lf 3342673) (lf 3342673))) (node (node (lf 48929945346069) (lf 963886880033243180) (lf 48929945346069) (lf 48929945346069)) (node (lf 15369543875) (lf 131956026818650) (lf 15369543875) (lf 15369543875)) (node (lf 16175177901) (lf 134704670638128) (lf 16175177901) (lf 16175177901)) (node (lf 100064618266648) (lf 8781623050071129653290) (lf 100064618266648) (lf 100064618266648))) (node (node (lf 125906229436549) (lf 7822338320538517733428) (lf 125906229436549) (lf 125906229436549)) (node (lf 1495239061920104516) (lf 136355548954730) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1117028512710705334) (lf 1130534361910591562) (lf 1117028512710705334) (lf 1117028512710705334)) (node (lf 117660227526714) (lf 8781623070961850581072) (lf 117660227526714) (lf 117660227526714)))) (node (node (node (lf 1335443) (lf 837768490630152216) (lf 1335443) (lf 1335443)) (node (lf 1369121227842879504) (lf 1080989267109118006) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 135804250415255) (lf 1130512368053829652) (lf 135804250415255) (lf 135804250415255)) (node (lf 3277083) (lf 828744804740546580) (lf 3277083) (lf 3277083))) (node (node (lf 81605370723245044590002182) (lf 126452293746712) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015911211163) (lf 1080983771027292236) (lf 105015911211163) (lf 105015911211163)) (node (lf 1035953273856082082) (lf 134701314867238) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342687) (lf 936849888569327652) (lf 3342687) (lf 3342687))) (node (node (lf 14698373275) (lf 981879283209945132) (lf 14698373275) (lf 14698373275)) (node (lf 1468216364241534982) (lf 16107880554) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 131407076245678) (lf 134704671424600) (lf 131407076245678) (lf 131407076245678)) (node (lf 954857688062918700) (lf 936856486981271620) (lf 954857688062918700) (lf 954857688062918700))) (node (node (lf 11208532105) (lf 9150539922645040398388) (lf 11208532105) (lf 11208532105)) (node (lf 8707854109071898083468) (lf 1130496974085505032) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2105589) (lf 7453115184498247565320) (lf 2105589) (lf 2105589)) (lf 117661972357204))) (node (node (node (lf 10000343173) (lf 981886979388424216) (lf 10000343173) (lf 10000343173)) (node (lf 12550824083) (lf 8412670162993851039802) (lf 12550824083) (lf 12550824083)) (node (lf 12691900407449987481624) (lf 134702523662358) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3244337) (lf 101165002719252) (lf 3244337) (lf 3244337))) (node (node (lf 10403094675) (lf 1080962878158569516) (lf 10403094675) (lf 10403094675)) (node (lf 105015844192430) (lf 1026938377012543572) (lf 105015844192430) (lf 105015844192430)) (node (lf 61029942616103) (lf 137999850209318) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342697) (lf 909828290939273254) (lf 3342697) (lf 3342697))) (node (node (lf 6375596055) (lf 1026915281496997932) (lf 6375596055) (lf 6375596055)) (node (lf 13356277897) (lf 9150621008329054142554) (lf 13356277897) (lf 13356277897)) (node (lf 2056437) (lf 138001460740158) (lf 2056437) (lf 2056437)) (node (lf 94566456066059) (lf 118759604600920) (lf 94566456066059) (lf 94566456066059))) (node (node (lf 90068884532267569981440010) (lf 981883683269722164) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 137997836861448) (lf 16040714443) (lf 16040714443)) (node (lf 3162371) (lf 7010429357724455305228) (lf 3162371) (lf 3162371)) (lf 16107880459))) (node (node (node (lf 1368199) (lf 981901273039798296) (lf 1368199) (lf 1368199)) (node (lf 34638307581975) (lf 1080983769819332666) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126020867820175514) (lf 134700509560858) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3342661) (lf 972878684648833046) (lf 3342661) (lf 3342661))) (node (node (lf 117110136283283) (lf 963872586381869100) (lf 117110136283283) (lf 117110136283283)) (node (lf 14161600707) (lf 8486529211176512684116) (lf 14161600707) (lf 14161600707)) (node (lf 1108012517094375590) (lf 138000118562858) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424633) (lf 891813892698193962) (lf 3424633) (lf 3424633))) (node (node (lf 55528894341157) (lf 819754094670823476) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 16106995808) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007269) (lf 1103496271203270726) (lf 2007269) (lf 2007269)) (node (lf 131953475354635) (lf 909835983359918150) (lf 131953475354635) (lf 131953475354635))) (node (node (lf 3288703013) (lf 131953475797044) (lf 3288703013) (lf 3288703013)) (node (lf 6107586579) (lf 134699570036748) (lf 6107586579) (lf 6107586579)) (node (lf 3260681) (lf 7453223273088327909388) (lf 3260681) (lf 3260681)) (lf 136347495694347)))) (node (node (node (node (lf 548875) (lf 810742494416699416) (lf 548875) (lf 548875)) (node (lf 7449468967) (lf 131955758121014) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530389) (lf 1103472078591655956) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227927) (lf 7674737324360576057356) (lf 3227927) (lf 3227927))) (node (node (lf 13758472325) (lf 125351037239320) (lf 13758472325) (lf 13758472325)) (node (lf 12416639157) (lf 131953878614074) (lf 12416639157) (lf 12416639157)) (node (lf 6913040483) (lf 1103489671851704356) (lf 6913040483) (lf 6913040483)) (node (lf 3473749) (lf 7453376403172240179226) (lf 3473749) (lf 3473749))) (node (node (lf 1261056275853262856) (lf 8486457131592242069548) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 14295867589) (lf 126458199326816) (lf 14295867589) (lf 14295867589)) (node (lf 1957999) (lf 16442523696) (lf 1957999) (lf 1957999)) (node (lf 119855827861528) (lf 12348801072) (lf 119855827861528) (lf 119855827861528))) (node (node (lf 10847144907794593103878) (lf 8486421107193269551156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082829) (lf 1103458883646619656) (lf 114912724082829) (lf 114912724082829)) (node (lf 206716307161176) (lf 1130534362313244752) (lf 206716307161176) (lf 206716307161176)) (lf 102263641948218))) (node (node (node (lf 1089541) (lf 981883680853491736) (lf 1089541) (lf 1089541)) (node (lf 3691421747) (lf 1035927978309894198) (lf 3691421747) (lf 3691421747)) (node (lf 972895731106496662) (lf 1103500665894404116) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3211559) (lf 738671705970737172) (lf 3211559) (lf 3211559))) (node (node (lf 13825851526) (lf 16107159576) (lf 13825851526) (lf 13825851526)) (node (lf 1126002723126591642) (lf 131955086327884) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1603338648727339044) (lf 1103486373450989606) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3490145) (lf 7674737337554715590692) (lf 3490145) (lf 3490145))) (node (node (lf 1269901) (lf 1080983768879808556) (lf 1269901) (lf 1269901)) (node (lf 12027736546106338197510) (lf 136353804173432) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140753663541484) (lf 16443179112) (lf 140753663541484) (lf 140753663541484)) (node (lf 981879285827190828) (lf 909835988728627270) (lf 981879285827190828) (lf 981879285827190828))) (node (node (lf 12349391012) (lf 1026938374865059892) (lf 12349391012) (lf 12349391012)) (node (lf 6376005711) (lf 138001058430984) (lf 6376005711) (lf 6376005711)) (node (lf 2007261) (lf 891813890416492552) (lf 2007261) (lf 2007261)) (lf 116557293027412))) (node (node (node (lf 11074117765) (lf 102261695397912) (lf 11074117765) (lf 11074117765)) (node (lf 3557072917) (lf 954865384040333370) (lf 3557072917) (lf 3557072917)) (node (lf 16711885013) (lf 1103490770423824406) (lf 16711885013) (lf 16711885013)) (node (lf 3506485) (lf 7305649325995941199894) (lf 3506485) (lf 3506485))) (node (node (lf 12013723795) (lf 7527091331768779194412) (lf 12013723795) (lf 12013723795)) (node (lf 2105529) (lf 117661972283476) (lf 2105529) (lf 2105529)) (node (lf 108203214782563847118798918) (lf 138000118186026) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457387) (lf 101166210678822) (lf 3457387) (lf 3457387))) (node (node (lf 2885984291) (lf 1035922480751755308) (lf 2885984291) (lf 2885984291)) (node (lf 14564335813) (lf 119855224012890) (lf 14564335813) (lf 14564335813)) (node (lf 2056439) (lf 1103490773510832196) (lf 2056439) (lf 2056439)) (node (lf 918833285130780683) (lf 130854232637534) (lf 918833285130780683) (lf 918833285130780683))) (node (node (lf 837765199746654370) (lf 131953475715124) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12396644407632502292496) (lf 1130534357481406472) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3227907) (lf 7674512144379207122956) (lf 3227907) (lf 3227907)) (lf 1026940570868416602))) (node (node (node (lf 9739988966106397196292) (lf 131955623100440) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 105015777091735) (lf 1035930175722487866) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810651) (lf 1103489671180615706) (lf 1810651) (lf 1810651)) (node (lf 3260743) (lf 7453376400973216923670) (lf 3260743) (lf 3260743))) (node (node (lf 117110136283269) (lf 8486340038001930223660) (lf 117110136283269) (lf 117110136283269)) (node (lf 8338874188302428700867) (lf 1026937271729553492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 197919140266084) (lf 16443179056) (lf 197919140266084) (lf 197919140266084)) (node (lf 3539321) (lf 101166479114282) (lf 3539321) (lf 3539321))) (node (node (lf 11611185315) (lf 819754096684089396) (lf 11611185315) (lf 11611185315)) (node (lf 120410282221763) (lf 16107159648) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523817079) (lf 138001997611078) (lf 8523817079) (lf 8523817079)) (node (lf 98965107228724) (lf 8781587036667273412678) (lf 98965107228724) (lf 98965107228724))) (node (node (lf 130303739125925) (lf 131953475960884) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916691) (lf 1103486371706159116) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 7305658327697637818380) (lf 3195149) (lf 3195149)) (lf 1117018060974129252)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117659287257112) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040452267) (lf 981884781439172662) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834406036) (lf 134700106907668) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3375385) (lf 909804096851623948) (lf 3375385) (lf 3375385))) (node (node (lf 139271) (lf 136347495694360) (lf 139271) (lf 139271)) (node (lf 1515701) (lf 1080980472492359756) (lf 1515701) (lf 1515701)) (node (lf 7181492323) (lf 1103496268921569316) (lf 7181492323) (lf 7181492323)) (node (lf 3359067) (lf 1071941381092343834) (lf 3359067) (lf 3359067))) (node (node (lf 50031738740763) (lf 954857687458938924) (lf 50031738740763) (lf 50031738740763)) (node (lf 14295801989) (lf 14362329184) (lf 14295801989) (lf 14295801989)) (node (lf 13503516619794991923246) (lf 138001461477438) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 9060565016) (lf 1071965570347876400) (lf 9060565016) (lf 9060565016))) (node (node (lf 11745419427) (lf 918833288486420532) (lf 11745419427) (lf 11745419427)) (node (lf 114912724033677) (lf 1103464381204840456) (lf 114912724033677) (lf 114912724033677)) (node (lf 9445854497302812229816) (lf 138003205652568) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1116994971229945914))) (node (node (node (lf 4630585349) (lf 98963160465432) (lf 4630585349) (lf 4630585349)) (node (lf 12282405043) (lf 131953610178614) (lf 12282405043) (lf 12282405043)) (node (lf 1108003719927611542) (lf 137998642249748) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326247) (lf 765693303735009300) (lf 3326247) (lf 3326247))) (node (node (lf 3288473609) (lf 7527082324569524437036) (lf 3288473609) (lf 3288473609)) (node (lf 1564735) (lf 1026932873683042380) (lf 1564735) (lf 1564735)) (node (lf 125909316706469) (lf 1130512369261789222) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424613) (lf 972867686445547556) (lf 3424613) (lf 3424613))) (node (node (lf 1810581) (lf 1035922479141093420) (lf 1810581) (lf 1810581)) (node (lf 14430101703) (lf 119855223930970) (lf 14430101703) (lf 14430101703)) (node (lf 140753663525072) (lf 1103489673596534846) (lf 140753663525072) (lf 140753663525072)) (node (lf 94564442800139) (lf 1071965575314260038) (lf 94564442800139) (lf 94564442800139))) (node (node (lf 12349374600) (lf 1117010367412633652) (lf 12349374600) (lf 12349374600)) (node (lf 7449731147) (lf 1103490769484300296) (lf 7449731147) (lf 7449731147)) (node (lf 69826438225983) (lf 972852292611670024) (lf 69826438225983) (lf 69826438225983)) (lf 1117009264881107028))) (node (node (node (lf 13221798021) (lf 117661435002904) (lf 13221798021) (lf 13221798021)) (node (lf 99517816152213) (lf 1035945574522470458) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909840411) (lf 1130517865746268182) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244351) (lf 7674593214670058078230) (lf 3244351) (lf 3244351))) (node (node (lf 7748434236364146507923) (lf 819749696624312364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033730115) (lf 9150566961834990714964) (lf 5033730115) (lf 5033730115)) (node (lf 127008828350631) (lf 1130511270018580522) (lf 127008828350631) (lf 127008828350631)) (node (lf 3482023) (lf 7674755353052736733222) (lf 3482023) (lf 3482023))) (node (node (lf 12013838499) (lf 1117024660526923820) (lf 12013838499) (lf 12013838499)) (node (lf 118761216065732) (lf 1035953265466703968) (lf 118761216065732) (lf 118761216065732)) (node (lf 2056419) (lf 1103500669115629636) (lf 2056419) (lf 2056419)) (node (lf 117659824193547) (lf 891817186803892286) (lf 117659824193547) (lf 117659824193547))) (node (node (lf 102266259726498) (lf 1026919678201331764) (lf 102266259726498) (lf 102266259726498)) (node (lf 16174948559) (lf 1130485979237498892) (lf 16174948559) (lf 16174948559)) (node (lf 3318163) (lf 8781316788803793485836) (lf 3318163) (lf 3318163)) (lf 131956025802763))) (node (node (node (lf 1122437) (lf 14362083352) (lf 1122437) (lf 1122437)) (node (lf 105015642841239) (lf 1026922976736215098) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701915) (lf 1130517866014703642) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260747) (lf 7969903249436533407766) (lf 3260747) (lf 3260747))) (node (node (lf 10256524826167014998022) (lf 837764097147093036) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 55531042086981) (lf 1117009263874359380) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 134703328297008) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359103) (lf 7674737340853250474026) (lf 3359103) (lf 3359103))) (node (node (lf 125906229436579) (lf 8043618184630142189620) (lf 125906229436579) (lf 125906229436579)) (node (lf 119860593524939) (lf 1117018059967381604) (lf 119860593524939) (lf 119860593524939)) (node (lf 8523800631) (lf 1130534361642156102) (lf 8523800631) (lf 8523800631)) (node (lf 100064618610742) (lf 7969930299621600002122) (lf 100064618610742) (lf 100064618610742))) (node (node (lf 129753983303844) (lf 837769593363054646) (lf 129753983303844) (lf 129753983303844)) (node (lf 14698569923) (lf 1130512367516958732) (lf 14698569923) (lf 14698569923)) (node (lf 3326221) (lf 7969759128750899150860) (lf 3326221) (lf 3326221)) (lf 1117019160485757030))))) (node (node (node (node (node (lf 90117) (lf 136348502524010) (lf 90117) (lf 90117)) (node (lf 3288719399) (lf 918834387998048310) (lf 3288719399) (lf 3288719399)) (node (lf 46734814781461) (lf 137998105296908) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293455) (lf 891813890684928012) (lf 3293455) (lf 3293455))) (node (node (lf 1155085) (lf 136353804124184) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 1080990366889197626) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913153249393756454942) (lf 1103475378200330276) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178833) (lf 972859989193064470) (lf 3178833) (lf 3178833))) (node (node (lf 963870385950048390) (lf 1080976072298299436) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11953940565911115702276) (lf 119861129511002) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1630361895557480490) (lf 138002265882672) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506559) (lf 7969930282029413957674) (lf 3506559) (lf 3506559))) (node (node (lf 15369412773) (lf 1080966177230372916) (lf 15369412773) (lf 15369412773)) (node (lf 44535388921869) (lf 131956831240294) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781975) (lf 134703731245130) (lf 16577781975) (lf 16577781975)) (node (lf 100064014286859) (lf 8781623067663315697738) (lf 100064014286859) (lf 100064014286859)))) (node (node (node (lf 1204359) (lf 131952938418200) (lf 1204359) (lf 1204359)) (node (lf 1369121227842879504) (lf 131953609932854) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 119311441748119) (lf 1130507970007253012) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162395) (lf 972854492306014220) (lf 3162395) (lf 3162395))) (node (node (lf 385055) (lf 125352782102552) (lf 385055) (lf 385055)) (node (lf 3959775259) (lf 1117010369023246412) (lf 3959775259) (lf 3959775259)) (node (lf 15369789603) (lf 1103512761596231716) (lf 15369789603) (lf 15369789603)) (node (lf 3211615) (lf 972867685371478052) (lf 3211615) (lf 3211615))) (node (node (lf 85232590957989897410068490) (lf 131955758039084) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377182341) (lf 131956832125030) (lf 125908377182341) (lf 125908377182341)) (node (lf 1080995317645164718) (lf 138002266783818) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 837764092583575559) (lf 130849266532400) (lf 837764092583575559) (lf 837764092583575559))) (node (node (lf 15503646887) (lf 8486457135990288580660) (lf 15503646887) (lf 15503646887)) (node (lf 8707800064226900869260) (lf 1103473177297993736) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2105595) (lf 134706147213416) (lf 2105595) (lf 2105595)) (lf 1035940071326973963))) (node (node (node (lf 4630683653) (lf 131953609588760) (lf 4630683653) (lf 4630683653)) (node (lf 12282388643) (lf 963886880972767290) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769369) (lf 1130496975025029142) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309867) (lf 936849887495585812) (lf 3309867) (lf 3309867))) (node (node (lf 1812111379) (lf 8412526040109193527340) (lf 1812111379) (lf 1812111379)) (node (lf 12819325111) (lf 1117004866230616140) (lf 12819325111) (lf 12819325111)) (node (lf 1099008066820014244) (lf 134701315244070) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3178857) (lf 855785095410728998) (lf 3178857) (lf 3178857))) (node (node (lf 4228112411) (lf 1026915280154820652) (lf 4228112411) (lf 4228112411)) (node (lf 8486466157489704943750) (lf 1026940570264436826) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 679987) (lf 1130517868430622782) (lf 679987) (lf 679987)) (node (lf 131952938418187) (lf 972891881070067792) (lf 131952938418187) (lf 131952938418187))) (node (node (lf 90067113590792198824411146) (lf 981883681927544884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 1130517864806744072) (lf 14027448519) (lf 14027448519)) (node (lf 17249018097) (lf 6272559594774731063308) (lf 17249018097) (lf 17249018097)) (lf 14362402912))) (node (node (node (lf 581639) (lf 1117004865827602456) (lf 581639) (lf 581639)) (node (lf 1098979476296204436) (lf 8412697184591615311930) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 121510733373595) (lf 1130493676758532122) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178821) (lf 936831191234248726) (lf 3178821) (lf 3178821))) (node (node (lf 10182981044251920580612) (lf 819749698637578284) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14161584323) (lf 131955623198804) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846534) (lf 1130517867088445482) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3252619) (lf 891806189405732906) (lf 3252619) (lf 3252619))) (node (node (lf 12013887651) (lf 7822239241346715402292) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 131956831207520) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 1130534361507938372) (lf 1728691) (lf 1728691)) (node (lf 1035926879402246196) (lf 7674755370644922777670) (lf 1035926879402246196) (lf 1035926879402246196))) (node (node (lf 3020251173) (lf 1080990366486544436) (lf 3020251173) (lf 3020251173)) (node (lf 5704933443) (lf 1130494775330652172) (lf 5704933443) (lf 5704933443)) (node (lf 3178761) (lf 7305604284502109274124) (lf 3178761) (lf 3178761)) (lf 126450683084811)))) (node (node (node (node (lf 286727) (lf 136355548954635) (lf 286727) (lf 286727)) (node (lf 4228243499) (lf 9150539923744552026166) (lf 4228243499) (lf 4228243499)) (node (lf 1531270608053633044) (lf 1130534357749841932) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227925) (lf 7453340366678639755276) (lf 3227925) (lf 3227925))) (node (node (lf 9887797121270329483274) (lf 1035947767908483096) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 9076653869361651826838) (lf 1116994970223198266) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520556818520) (lf 134702523777060) (lf 193520556818520) (lf 193520556818520)) (node (lf 3375445) (lf 765696606027989018) (lf 3375445) (lf 3375445))) (node (node (lf 48929945346057) (lf 8043735273822407524396) (lf 48929945346057) (lf 48929945346057)) (node (lf 117111747289283) (lf 1117012568717590618) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676941) (lf 138003205521456) (lf 15906676941) (lf 15906676941)) (node (lf 102263641554968) (lf 1071950177185366058) (lf 102263641554968) (lf 102263641554968))) (node (node (lf 8412526040113556504708) (lf 963882482523537460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1495237412451287052) (lf 16107159658) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2039929) (lf 1103500669920936016) (lf 2039929) (lf 2039929)) (node (lf 981886982408585274) (lf 118754235891800) (lf 981886982408585274) (lf 981886982408585274)))) (node (node (node (lf 1597587) (lf 918833285130780696) (lf 1597587) (lf 1597587)) (node (lf 167129056133136) (lf 9150611981338590085174) (lf 167129056133136) (lf 167129056133136)) (node (lf 118211661586583) (lf 1130514567077117972) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293467) (lf 7674521155976508391444) (lf 3293467) (lf 3293467))) (node (node (lf 1433735) (lf 16106995736) (lf 1433735) (lf 1433735)) (node (lf 1126004372998078634) (lf 9150566957436944203852) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876069) (lf 137999849750566) (lf 1876069) (lf 1876069)) (node (lf 3375457) (lf 972878685588357156) (lf 3375457) (lf 3375457))) (node (node (lf 120409073868947) (lf 8412697176895033917484) (lf 120409073868947) (lf 120409073868947)) (node (lf 12027736546106338197510) (lf 136353804124266) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507192107217) (lf 138003206307928) (lf 132507192107217) (lf 132507192107217)) (node (lf 954857684640038923) (lf 972885284000301124) (lf 954857684640038923) (lf 954857684640038923))) (node (node (lf 12416508041) (lf 954862085505450036) (lf 12416508041) (lf 12416508041)) (node (lf 1695823) (lf 134699301601288) (lf 1695823) (lf 1695823)) (node (lf 2105581) (lf 828743704423596040) (lf 2105581) (lf 2105581)) (lf 117661971939339))) (node (node (node (lf 11074084997) (lf 102261024309272) (lf 11074084997) (lf 11074084997)) (node (lf 6863008549520194945170) (lf 954865382698156090) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14564384981) (lf 138001058545686) (lf 14564384981) (lf 14564384981)) (node (lf 3309873) (lf 891794096388620308) (lf 3309873) (lf 3309873))) (node (node (lf 12013707411) (lf 9150395803058917769260) (lf 12013707411) (lf 12013707411)) (node (lf 1564857) (lf 1035945576267300948) (lf 1564857) (lf 1564857)) (node (lf 57731273252903) (lf 1103512761730449446) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359083) (lf 936849888703545382) (lf 3359083) (lf 3359083))) (node (node (lf 6375858207) (lf 1035922479409578028) (lf 6375858207) (lf 6375858207)) (node (lf 14564335815) (lf 1035947769519194202) (lf 14564335815) (lf 14564335815)) (node (lf 2007267) (lf 134702925938750) (lf 2007267) (lf 2007267)) (node (lf 819754097288069172) (lf 118759604682840) (lf 819754097288069172) (lf 819754097288069172))) (node (node (lf 102816082665643) (lf 1026919677798645812) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714439) (lf 134699302060040) (lf 16040714439) (lf 16040714439)) (node (lf 3187075) (lf 7231790286609372577804) (lf 3187075) (lf 3187075)) (lf 136353804247160))) (node (node (node (lf 1630343) (lf 116554675683352) (lf 1630343) (lf 1630343)) (node (lf 11437512784544503578662) (lf 9150566947541339553850) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224362949183415074970) (lf 137999044444186) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162439) (lf 101165136855062) (lf 3162439) (lf 3162439))) (node (node (lf 12147925125) (lf 8043618180232095678508) (lf 12147925125) (lf 12147925125)) (node (lf 15235342531) (lf 1026937270387376212) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720617126) (lf 134701583761450) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3449251) (lf 936849888971980842) (lf 3449251) (lf 3449251))) (node (node (lf 55528894275589) (lf 819754095341912116) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385855918090) (lf 136347495776352) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007253) (lf 1130517868967493702) (lf 2007253) (lf 2007253)) (node (lf 1116991672695062580) (lf 8781560015069509140550) (lf 1116991672695062580) (lf 1116991672695062580))) (node (node (lf 26941055082509) (lf 1116991671688314932) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 137998104920076) (lf 14430150867) (lf 14430150867)) (node (lf 3293449) (lf 7969732107153134878732) (lf 3293449) (lf 3293449)) (lf 1035953265466703883)))) (node (node (node (node (lf 286739) (lf 819749693805658136) (lf 286739) (lf 286739)) (node (lf 7449600047) (lf 1117010367546851382) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 1103473178103300116) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277079) (lf 7969885229540465754124) (lf 3277079) (lf 3277079))) (node (node (lf 13758734477) (lf 126450683084824) (lf 13758734477) (lf 13758734477)) (node (lf 1515703) (lf 963886882180726860) (lf 1515703) (lf 1515703)) (node (lf 7181475939) (lf 1103490771363348516) (lf 7181475939) (lf 7181475939)) (node (lf 3490133) (lf 7674737332057157451802) (lf 3490133) (lf 3490133))) (node (node (lf 1261056275853246472) (lf 954857686116761644) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 15369609413) (lf 14362165344) (lf 15369609413) (lf 15369609413)) (node (lf 69826438324327) (lf 16845176880) (lf 69826438324327) (lf 69826438324327)) (node (lf 9060483096) (lf 12348882992) (lf 9060483096) (lf 9060483096))) (node (node (lf 10847144912192639614982) (lf 918833287144243252) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130305886871749) (lf 1130480481410842632) (lf 130305886871749) (lf 130305886871749)) (node (lf 206716307046488) (lf 134704670687320) (lf 206716307046488) (lf 206716307046488)) (lf 102261695397899))) (node (node (node (lf 872488965) (lf 98962489376792) (lf 872488965) (lf 872488965)) (node (lf 3959873587) (lf 131953610014774) (lf 3959873587) (lf 3959873587)) (node (lf 1108004270019068054) (lf 134700107284500) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3227943) (lf 828752501322055700) (lf 3227943) (lf 3227943))) (node (node (lf 1140957193) (lf 136347898544152) (lf 1140957193) (lf 1140957193)) (node (lf 483381) (lf 1117004865827766348) (lf 483381) (lf 483381)) (node (lf 1603336999258325028) (lf 1130507971215212582) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3514795) (lf 7969885242734605287460) (lf 3514795) (lf 3514795))) (node (node (lf 1810587) (lf 9150566939844758159404) (lf 1810587) (lf 1810587)) (node (lf 13893165251) (lf 1026940568519573594) (lf 13893165251) (lf 13893165251)) (node (lf 132507124990160) (lf 16845832296) (lf 132507124990160) (lf 132507124990160)) (node (lf 981879282806915083) (lf 936857586492899398) (lf 981879282806915083) (lf 981879282806915083))) (node (node (lf 11141415048) (lf 1035945574119817268) (lf 11141415048) (lf 11141415048)) (node (lf 7449747535) (lf 1103486371437723656) (lf 7449747535) (lf 7449747535)) (node (lf 1941725) (lf 972878683709308936) (lf 1941725) (lf 1941725)) (lf 1026937269984591883))) (node (node (node (lf 13221601413) (lf 131953878056984) (lf 13221601413) (lf 13221601413)) (node (lf 1387137825643986964) (lf 981902378993926202) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136354006221012) (lf 1130512368188047382) (lf 136354006221012) (lf 136354006221012)) (node (lf 3522869) (lf 7674584207470803320854) (lf 3522869) (lf 3522869))) (node (node (lf 14161207443) (lf 7822239236948668891180) (lf 14161207443) (lf 14161207443)) (node (lf 17181425848) (lf 8412697198885266473044) (lf 17181425848) (lf 17181425848)) (node (lf 108203214782563847118798886) (lf 138001058709546) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506539) (lf 1071957877524906022) (lf 3506539) (lf 3506539))) (node (node (lf 2886000675) (lf 131952938926124) (lf 2886000675) (lf 2886000675)) (node (lf 14027366537) (lf 1117024663613931610) (lf 14027366537) (lf 14027366537)) (node (lf 2023651) (lf 1103492972534120516) (lf 2023651) (lf 2023651)) (node (lf 954862086109429812) (lf 130854232637544) (lf 954862086109429812) (lf 954862086109429812))) (node (node (lf 95669055742114) (lf 1116991671688233012) (lf 95669055742114) (lf 95669055742114)) (node (lf 1513254010252525584) (lf 1103463281961631756) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3252619) (lf 7969660049559096819724) (lf 3252619) (lf 3252619)) (lf 1026940568519524363))) (node (node (node (lf 1188959098322862084) (lf 1117009263874179096) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 101717107859607) (lf 102261695709242) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804045) (lf 1130511268944838682) (lf 14832804045) (lf 14832804045)) (node (lf 3293511) (lf 7674737329858134196246) (lf 3293511) (lf 3293511))) (node (node (lf 954862087049461892) (lf 837764095804915756) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1613893) (lf 1035944469642133588) (lf 1613893) (lf 1613893)) (node (lf 197920146923622) (lf 16845832240) (lf 197920146923622) (lf 197920146923622)) (node (lf 3187075) (lf 7305793452179133595690) (lf 3187075) (lf 3187075))) (node (node (lf 12148056227) (lf 7527109350565335220276) (lf 12148056227) (lf 12148056227)) (node (lf 120410416439491) (lf 136347898544224) (lf 120410416439491) (lf 120410416439491)) (node (lf 8121147495) (lf 134703462809670) (lf 8121147495) (lf 8121147495)) (node (lf 98964502642699) (lf 972886377472131142) (lf 98964502642699) (lf 98964502642699))) (node (node (lf 130303739125901) (lf 1116991672091082804) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698602707) (lf 1130507969470382092) (lf 14698602707) (lf 14698602707)) (node (lf 3244301) (lf 7453232280287582666764) (lf 3244301) (lf 3244301)) (lf 125352782102539)))) (node (node (node (node (lf 1106053) (lf 981879282806915096) (lf 1106053) (lf 1106053)) (node (lf 12819226791) (lf 1080983769550897206) (lf 12819226791) (lf 12819226791)) (node (lf 9002984002601856041108) (lf 137998641790996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3408153) (lf 909804097522712588) (lf 3408153) (lf 3408153))) (node (node (lf 253969) (lf 8456503320) (lf 253969) (lf 253969)) (node (lf 16711622837) (lf 9150539935839179931724) (lf 16711622837) (lf 16711622837)) (node (lf 7181459523) (lf 1103500666968145956) (lf 7181459523) (lf 7181459523)) (node (lf 3391835) (lf 828753601907441700) (lf 3391835) (lf 3391835))) (node (node (lf 50031738707987) (lf 981902378054402092) (lf 50031738707987) (lf 50031738707987)) (node (lf 15369543813) (lf 1035953272982913124) (lf 15369543813) (lf 15369543813)) (node (lf 132507192058063) (lf 134703329247300) (lf 132507192058063) (lf 132507192058063)) (node (lf 136348502523928) (lf 972888576092618800) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 12282290339) (lf 963886880570114100) (lf 12282290339) (lf 12282290339)) (node (lf 130306155323533) (lf 1130485978969063432) (lf 130306155323533) (lf 130306155323533)) (node (lf 1121531563521802424) (lf 1103512765085892696) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1116994970222805003))) (node (node (node (lf 1409392645) (lf 131953475354648) (lf 1409392645) (lf 1409392645)) (node (lf 12550840499) (lf 8043699252721969889338) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 1103512760522489876) (lf 1777753) (lf 1777753)) (node (lf 3162411) (lf 828755799856988180) (lf 3162411) (lf 3162411))) (node (node (lf 5435957257) (lf 7822230229749414133804) (lf 5435957257) (lf 5435957257)) (node (lf 69823216705591) (lf 1080990368097157196) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099008066820260036) (lf 1130514568285077542) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3457381) (lf 828755801064947750) (lf 3457381) (lf 3457381))) (node (node (lf 1810573) (lf 94565114314796) (lf 1810573) (lf 1810573)) (node (lf 15503843527) (lf 8486529214475047567450) (lf 15503843527) (lf 15503843527)) (node (lf 974947) (lf 1130511271360757822) (lf 974947) (lf 974947)) (node (lf 1026915279751708683) (lf 936859785516154954) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 1400875) (lf 117659824799796) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 1130512367248523272) (lf 6375989319) (lf 6375989319)) (node (lf 1720444884563640414) (lf 5534689831825006821388) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1117009263874179083))) (node (node (node (lf 7231862348606289805445) (lf 112156629106712) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716973625493) (lf 131955758153786) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558297154224275530) (lf 1103500666028621846) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277119) (lf 7305676347593705472022) (lf 3277119) (lf 3277119))) (node (node (lf 1220629) (lf 8412535047308448284716) (lf 1220629) (lf 1220629)) (node (lf 6644342851) (lf 981901275455766612) (lf 6644342851) (lf 6644342851)) (node (lf 135805726941383) (lf 1103490771766001706) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359091) (lf 909818391173873702) (lf 3359091) (lf 3359091))) (node (node (lf 15235063971) (lf 131952939089964) (lf 15235063971) (lf 15235063971)) (node (lf 114362498449544) (lf 131956696973408) (lf 114362498449544) (lf 114362498449544)) (node (lf 2056403) (lf 1130522266879852612) (lf 2056403) (lf 2056403)) (node (lf 981883683873701940) (lf 7969930293024530235454) (lf 981883683873701940) (lf 981883683873701940))) (node (node (lf 1417261) (lf 1080989266974900276) (lf 1417261) (lf 1417261)) (node (lf 16174948557) (lf 1130488178260787212) (lf 16174948557) (lf 16174948557)) (node (lf 3326211) (lf 7305586270103599759372) (lf 3326211) (lf 3326211)) (lf 1117012563415990362))) (node (node (node (lf 106507) (lf 125358687682584) (lf 106507) (lf 106507)) (node (lf 100617327796375) (lf 1080989267377553466) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034719) (lf 137999044821018) (lf 53332690034719) (lf 53332690034719)) (node (lf 3375437) (lf 909809594409762838) (lf 3375437) (lf 3375437))) (node (node (lf 10256632915856606773254) (lf 7822338316140471222316) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 46734412128261) (lf 116556689129556) (lf 46734412128261) (lf 46734412128261)) (node (lf 58830516477995) (lf 138001863180336) (lf 58830516477995) (lf 58830516477995)) (node (lf 3383707) (lf 7969885246033140170794) (lf 3383707) (lf 3383707))) (node (node (lf 12148121765) (lf 837768493180338228) (lf 12148121765) (lf 12148121765)) (node (lf 119860459299010) (lf 125352782151780) (lf 119860459299010) (lf 119860459299010)) (node (lf 7986798647) (lf 1103496271471706186) (lf 7986798647) (lf 7986798647)) (node (lf 100064618692662) (lf 936859779476357194) (lf 100064618692662) (lf 100064618692662))) (node (node (lf 129753983303820) (lf 1080966177364590646) (lf 129753983303820) (lf 129753983303820)) (node (lf 14698569875) (lf 1103492968776024076) (lf 14698569875) (lf 14698569875)) (node (lf 3162383) (lf 765688909446594572) (lf 3162383) (lf 3162383)) (lf 1117019159478976523))))) (node (node (node (node (node (lf 155653) (lf 9060728938) (lf 155653) (lf 155653)) (node (lf 4228259887) (lf 8412670160794827784246) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 134699570495500) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326223) (lf 972878683977744396) (lf 3326223) (lf 3326223))) (node (node (lf 9887652990688889487364) (lf 14362329112) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9076653869361651925158) (lf 9150620990736868098106) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913288357382577569822) (lf 1130496975964553252) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211601) (lf 8781623039076013375510) (lf 3211601) (lf 3211601))) (node (node (lf 117659959222406) (lf 9150503889449974857772) (lf 117659959222406) (lf 117659959222406)) (node (lf 13758931139) (lf 1026940576170016858) (lf 13758931139) (lf 13758931139)) (node (lf 16175177957) (lf 134704133701680) (lf 16175177957) (lf 16175177957)) (node (lf 94567060045848) (lf 972870984309342250) (lf 94567060045848) (lf 94567060045848))) (node (node (lf 15369281669) (lf 9150422829054728552500) (lf 15369281669) (lf 15369281669)) (node (lf 42336231399437) (lf 1117024664419237990) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781943) (lf 138002266128458) (lf 16577781943) (lf 16577781943)) (node (lf 954865384644313146) (lf 1071967769371328586) (lf 954865384644313146) (lf 954865384644313146)))) (node (node (node (lf 1335431) (lf 1116987273641295896) (lf 1335431) (lf 1335431)) (node (lf 167129056133164) (lf 100064014630966) (lf 167129056133164) (lf 167129056133164)) (node (lf 135804250415303) (lf 1103489670777962516) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195163) (lf 8781623033578455236620) (lf 3195163) (lf 3195163))) (node (node (lf 647199) (lf 126450951569432) (lf 647199) (lf 647199)) (node (lf 34638576050203) (lf 8412697194487219961932) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 1130534359360454692) (lf 15504007363) (lf 15504007363)) (node (lf 3277151) (lf 90166933192740) (lf 3277151) (lf 3277151))) (node (node (lf 12550627475) (lf 1117010366875762732) (lf 12550627475) (lf 12550627475)) (node (lf 8412670172895966150788) (lf 1117019165787357286) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131957436039342) (lf 134704134553680) (lf 131957436039342) (lf 131957436039342)) (node (lf 837764092583575563) (lf 972881985465417790) (lf 837764092583575563) (lf 837764092583575563))) (node (node (lf 8486322024707295297670) (lf 954862084163272756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854109071898132620) (lf 1130494775062216712) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056429) (lf 138004682096744) (lf 2056429) (lf 2056429)) (lf 131955086163979))) (node (node (node (lf 4630814725) (lf 954865381221548056) (lf 4630814725) (lf 4630814725)) (node (lf 12282388627) (lf 8043735281518988918842) (lf 12282388627) (lf 12282388627)) (node (lf 1549304248486494232) (lf 134700241125398) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 3178801) (lf 972878684514615316) (lf 3178801) (lf 3178801))) (node (node (lf 1812127763) (lf 8486313016404165951532) (lf 1812127763) (lf 1812127763)) (node (lf 12819325103) (lf 981902380738756692) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 137999850127398) (lf 1892455) (lf 1892455)) (node (lf 3228009) (lf 882806693175001126) (lf 3228009) (lf 3228009))) (node (node (lf 6375596059) (lf 1080989266438029356) (lf 6375596059) (lf 6375596059)) (node (lf 14027382981) (lf 1035947768177016922) (lf 14027382981) (lf 14027382981)) (node (lf 1666396739890462770) (lf 1103500668712976446) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1116987274648551468) (lf 114361558171728) (lf 1116987274648551468) (lf 1116987274648551468))) (node (node (lf 90068884478223274941366282) (lf 1080983769416679476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 1103500665089097736) (lf 16040730831) (lf 16040730831)) (node (lf 2105593) (lf 666609713886167052) (lf 2105593) (lf 2105593)) (lf 14362083339))) (node (node (node (lf 1122439) (lf 112158642372632) (lf 1122439) (lf 1122439)) (node (lf 1499191) (lf 8486484160886587736122) (lf 1499191) (lf 1499191)) (node (lf 1126020867820241098) (lf 1130494776270176282) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3195205) (lf 972859988790083606) (lf 3195205) (lf 3195205))) (node (node (lf 12147925139) (lf 7527109346167288709164) (lf 12147925139) (lf 12147925139)) (node (lf 15235326147) (lf 1117009263874277460) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846502) (lf 1103500667370799146) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375481) (lf 972870983906361386) (lf 3375481) (lf 3375481))) (node (node (lf 15235113123) (lf 963870387895451700) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 1117019159478976608) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224480056518695862450) (lf 1103492972668338246) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 98965107064884) (lf 7969903275824812474438) (lf 98965107064884) (lf 98965107064884))) (node (node (lf 24741897609229) (lf 9150620987438333214772) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933395) (lf 1103475376589717516) (lf 5704933395) (lf 5704933395)) (node (lf 3211529) (lf 7453178237092054122508) (lf 3211529) (lf 3211529)) (lf 16106913803)))) (node (node (node (node (lf 548871) (lf 16107159563) (lf 548871) (lf 548871)) (node (lf 7449468971) (lf 954863185017077814) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522401300) (lf 1103464382010146836) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3277077) (lf 7305793435686459179020) (lf 3277077) (lf 3277077))) (node (node (lf 9887797121270128132100) (lf 131956025802776) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653868811560468630) (lf 102263037968442) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556769360) (lf 138001058660388) (lf 193520556769360) (lf 193520556769360)) (node (lf 3391829) (lf 972878684917268506) (lf 3391829) (lf 3391829))) (node (node (lf 48929945329673) (lf 954857685445673004) (lf 48929945329673) (lf 48929945329673)) (node (lf 125907840311491) (lf 119861129756762) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676909) (lf 16442441776) (lf 15906676909) (lf 15906676909)) (node (lf 14362402840) (lf 108863999754288) (lf 14362402840) (lf 14362402840))) (node (node (lf 1368103) (lf 8043699249423435006004) (lf 1368103) (lf 1368103)) (node (lf 1495239061920055308) (lf 136347898544234) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1693419988264484952) (lf 138002668699728) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 981886979388424203) (lf 1071975465952723032) (lf 981886979388424203) (lf 981886979388424203)))) (node (node (node (lf 1597603) (lf 954862082686615576) (lf 1597603) (lf 1597603)) (node (lf 167129056116752) (lf 1026920779055136822) (lf 167129056116752) (lf 167129056116752)) (node (lf 135804116066455) (lf 1103496267847827476) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195173) (lf 828747003763834900) (lf 3195173) (lf 3195173))) (node (node (lf 1695879) (lf 136347495776280) (lf 1695879) (lf 1695879)) (node (lf 1126004372998078618) (lf 981896877409255500) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 57731139018789) (lf 134702523793446) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408225) (lf 101166076461092) (lf 3408225) (lf 3408225))) (node (node (lf 119859250946194) (lf 8486484153190006341676) (lf 119859250946194) (lf 119859250946194)) (node (lf 1468229558381068294) (lf 136355549724792) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 141303419363537) (lf 16443179102) (lf 141303419363537) (lf 141303419363537)) (node (lf 117659287257099) (lf 107764488323140) (lf 117659287257099) (lf 117659287257099))) (node (node (lf 12416491657) (lf 981902378591273012) (lf 12416491657) (lf 12416491657)) (node (lf 5436465227) (lf 137997836484616) (lf 5436465227) (lf 5436465227)) (node (lf 2105565) (lf 828744803935240200) (lf 2105565) (lf 2105565)) (lf 981901276059746388))) (node (node (node (lf 13221568645) (lf 1026922976333217816) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 1080980471284400186) (lf 1482805) (lf 1482805)) (node (lf 136903762043093) (lf 1130507970141470742) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326257) (lf 7969930269934786052116) (lf 3326257) (lf 3326257))) (node (node (lf 14161191059) (lf 810742499382820908) (lf 14161191059) (lf 14161191059)) (node (lf 17248542905) (lf 131955758366804) (lf 17248542905) (lf 17248542905)) (node (lf 56631493189671) (lf 1130534359494672422) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391851) (lf 972878685722574886) (lf 3391851) (lf 3391851))) (node (node (lf 1335331) (lf 1080990365949673516) (lf 1335331) (lf 1335331)) (node (lf 14027382921) (lf 131956025933914) (lf 14027382921) (lf 14027382921)) (node (lf 2007251) (lf 138001460822078) (lf 2007251) (lf 2007251)) (node (lf 837768495797583924) (lf 1071975470918910040) (lf 837768495797583924) (lf 837768495797583924))) (node (node (lf 102815948431523) (lf 1035926877187604532) (lf 102815948431523) (lf 102815948431523)) (node (lf 1071971074416656582) (lf 137997836943368) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 3195139) (lf 7305577262904345001996) (lf 3195139) (lf 3195139)) (lf 14362402942))) (node (node (node (lf 1122313) (lf 1026937269984591896) (lf 1122313) (lf 1122313)) (node (lf 101717107957911) (lf 981886981804605498) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853205) (lf 138001058578458) (lf 14832853205) (lf 14832853205)) (node (lf 3211591) (lf 101165136936982) (lf 3211591) (lf 3211591))) (node (node (lf 14295408773) (lf 837764095133827116) (lf 14295408773) (lf 14295408773)) (node (lf 14161633475) (lf 1080989269122383956) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 1103512761998884906) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473785) (lf 972878685991010346) (lf 3473785) (lf 3473785))) (node (node (lf 10773132750418740527108) (lf 1080963978207084596) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291233317385788735498) (lf 8456585312) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007221) (lf 1103500669249847366) (lf 2007221) (lf 2007221)) (node (lf 1116991671687872523) (lf 7969930297422576746566) (lf 1116991671687872523) (lf 1116991671687872523))) (node (node (lf 3020201997) (lf 98964503085108) (lf 3020201997) (lf 3020201997)) (node (lf 14698586323) (lf 134702523580428) (lf 14698586323) (lf 14698586323)) (node (lf 3326217) (lf 738667311682322444) (lf 3326217) (lf 3326217)) (lf 125351439925259)))) (node (node (node (node (lf 548883) (lf 837764092583575576) (lf 548883) (lf 548883)) (node (lf 11745452199) (lf 117659959017526) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 1130494775867523092) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293463) (lf 8781541968785162420236) (lf 3293463) (lf 3293463))) (node (node (lf 112161729912964) (lf 7114326040) (lf 112161729912964) (lf 112161729912964)) (node (lf 16711622839) (lf 8043735291414593568844) (lf 16711622839) (lf 16711622839)) (node (lf 6778806339) (lf 1103492970386636836) (lf 6778806339) (lf 6778806339)) (node (lf 3227993) (lf 7969930273233320935450) (lf 3227993) (lf 3227993))) (node (node (lf 1269787) (lf 1080980470344876076) (lf 1269787) (lf 1269787)) (node (lf 13758931077) (lf 16107880544) (lf 13758931077) (lf 13758931077)) (node (lf 69826438324303) (lf 134706147213360) (lf 69826438324303) (lf 69826438324303)) (node (lf 6442647563) (lf 909835981346619440) (lf 6442647563) (lf 6442647563))) (node (node (lf 10847144912193109417990) (lf 1080976072835170356) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112713566560397) (lf 1103463281693196296) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153058410315284696) (lf 138003205570648) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 131953878687802))) (node (node (node (lf 1409359877) (lf 1026919677798285336) (lf 1409359877) (lf 1409359877)) (node (lf 3691405347) (lf 100064014712886) (lf 3691405347) (lf 3691405347)) (node (lf 9076770979996205891734) (lf 137998642167828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260711) (lf 828753600833699860) (lf 3260711) (lf 3260711))) (node (node (lf 3288473613) (lf 6715425585324827770924) (lf 3288473613) (lf 3288473613)) (node (lf 483373) (lf 112158642536524) (lf 483373) (lf 483373)) (node (lf 1603338648727093284) (lf 1103489671985922086) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3375461) (lf 7969903257133114802212) (lf 3375461) (lf 3375461))) (node (node (lf 10403094669) (lf 981879285223211052) (lf 10403094669) (lf 10403094669)) (node (lf 14430036163) (lf 1035947767908532314) (lf 14430036163) (lf 14430036163)) (node (lf 1153054011731837136) (lf 134706147819630) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 94564442800135) (lf 972886383511928902) (lf 94564442800135) (lf 94564442800135))) (node (node (lf 101166211170440) (lf 117659824635956) (lf 101166211170440) (lf 101166211170440)) (node (lf 5302214727) (lf 1130507969201946632) (lf 5302214727) (lf 5302214727)) (node (lf 1153058959936815324) (lf 101164197330952) (lf 1153058959936815324) (lf 1153058959936815324)) (lf 1035944469373550603))) (node (node (node (lf 11074183301) (lf 1116994970222805016) (lf 11074183301) (lf 11074183301)) (node (lf 101716973740197) (lf 117660227207226) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794139) (lf 1130514567211335702) (lf 1794139) (lf 1794139)) (node (lf 3359031) (lf 7969732112650693017622) (lf 3359031) (lf 3359031))) (node (node (lf 12013756563) (lf 963870387358580780) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 981901274113589332) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 1130507971483648042) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244399) (lf 7453376409769309945894) (lf 3244399) (lf 3244399))) (node (node (lf 11208532131) (lf 1116987273641803820) (lf 11208532131) (lf 11208532131)) (node (lf 14564237449) (lf 131956026097754) (lf 14564237449) (lf 14564237449)) (node (lf 2023635) (lf 1130514570298343492) (lf 2023635) (lf 2023635)) (node (lf 954862082686615563) (lf 7453376422963449479230) (lf 954862082686615563) (lf 954862082686615563))) (node (node (lf 102266259734699) (lf 98964503003188) (lf 102266259734699) (lf 102266259734699)) (node (lf 1513262256791076880) (lf 1130484879725854732) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 3260675) (lf 666609716973174796) (lf 3260675) (lf 3260675)) (lf 1035947767908483083))) (node (node (node (lf 1188963496369373188) (lf 116556688949272) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 135802102669463) (lf 131953878368314) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810645) (lf 1130512368456482842) (lf 1810645) (lf 1810645)) (node (lf 3342663) (lf 8781541974282720559126) (lf 3342663) (lf 3342663))) (node (node (lf 1237015) (lf 1080966176693501996) (lf 1237015) (lf 1237015)) (node (lf 46734412128323) (lf 1080990368634028116) (lf 46734412128323) (lf 46734412128323)) (node (lf 197920146923620) (lf 134702925594672) (lf 197920146923620) (lf 197920146923620)) (node (lf 3219847) (lf 7969876238833885413418) (lf 3219847) (lf 3219847))) (node (node (lf 15369281699) (lf 7822257255745224917044) (lf 15369281699) (lf 15369281699)) (node (lf 981897982156300482) (lf 1080990369707769956) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8121147447) (lf 138001997692998) (lf 8121147447) (lf 8121147447)) (node (lf 954863185621057590) (lf 8781623065464292442182) (lf 954863185621057590) (lf 954863185621057590))) (node (node (lf 130303739076749) (lf 8043618185729653817398) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134467) (lf 1130511268005314572) (lf 14430134467) (lf 14430134467)) (node (lf 3260685) (lf 7305676342096147333132) (lf 3260685) (lf 3260685)) (lf 126450951569419)))) (node (node (node (node (lf 1204357) (lf 94564442800152) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 9150566945342316298294) (lf 16040452263) (lf 16040452263)) (node (lf 9003002017000365523092) (lf 134702523645972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3424537) (lf 8781559983183671934988) (lf 3424537) (lf 3424537))) (node (node (lf 647185) (lf 125351439925272) (lf 647185) (lf 647185)) (node (lf 2039993) (lf 954875279644983372) (lf 2039993) (lf 2039993)) (node (lf 7181459491) (lf 1130522264732368932) (lf 7181459491) (lf 7181459491)) (node (lf 3440987) (lf 7453250307880231714852) (lf 3440987) (lf 3440987))) (node (node (lf 10404224882845061103626) (lf 117659287683116) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 125908377247941) (lf 131956697907300) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507192058031) (lf 134703463465030) (lf 132507192058031) (lf 132507192058031)) (node (lf 136347495104523) (lf 118753564753968) (lf 136347495104523) (lf 136347495104523))) (node (node (lf 15503515811) (lf 8043735278220454035508) (lf 15503515811) (lf 15503515811)) (node (lf 130305886822541) (lf 1130488177992351752) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153058410180837560) (lf 16442523742) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 102263037575179))) (node (node (node (lf 2483134469) (lf 1116991671687872536) (lf 2483134469) (lf 2483134469)) (node (lf 12148170915) (lf 918836585679126586) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 1130534358286712852) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195179) (lf 7969759133148945661972) (lf 3195179) (lf 3195179))) (node (node (lf 5436219409) (lf 963869287846936620) (lf 5436219409) (lf 5436219409)) (node (lf 11732412989545260630046) (lf 131955086409804) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1099008066820260004) (lf 1130517866820010022) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3506533) (lf 7305676356389798494246) (lf 3506533) (lf 3506533))) (node (node (lf 14832279693) (lf 131952938844204) (lf 14832279693) (lf 14832279693)) (node (lf 15503909063) (lf 1026940568922259546) (lf 15503909063) (lf 15503909063)) (node (lf 974931) (lf 1103490773108179006) (lf 974931) (lf 974931)) (node (lf 94565113888775) (lf 972888582535184458) (lf 94565113888775) (lf 94565113888775))) (node (node (lf 58827831877675) (lf 981883681256456244) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 1103492968507588616) (lf 7449731143) (lf 7449731143)) (node (lf 1720444884563640382) (lf 5682263784414951669772) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 116557293273172))) (node (node (node (lf 73735) (lf 1026932871938015256) (lf 73735) (lf 73735)) (node (lf 1098979476296319140) (lf 1117010367815286842) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1558297154224275482) (lf 137998776385558) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309887) (lf 7674611229068567592982) (lf 3309887) (lf 3309887))) (node (node (lf 46732801122323) (lf 819749697295401004) (lf 46732801122323) (lf 46732801122323)) (node (lf 5033746499) (lf 1026937269984690260) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941351) (lf 1130512369530224682) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391859) (lf 8781559997477323096102) (lf 3391859) (lf 3391859))) (node (node (lf 11476983971) (lf 1116987274044571692) (lf 11476983971) (lf 11476983971)) (node (lf 118760544960648) (lf 1117018059967332448) (lf 118760544960648) (lf 118760544960648)) (node (lf 2056371) (lf 134703328510020) (lf 2056371) (lf 2056371)) (node (lf 981883680853491723) (lf 1071961172301643838) (lf 981883680853491723) (lf 981883680853491723))) (node (node (lf 26941055131685) (lf 9150611980239078457396) (lf 26941055131685) (lf 26941055131685)) (node (lf 131955422773452) (lf 1103472078054785036) (lf 131955422773452) (lf 131955422773452)) (node (lf 3350935) (lf 7674521151578461880332) (lf 3350935) (lf 3350935)) (lf 1117012562409111563))) (node (node (node (lf 221195) (lf 126458199326744) (lf 221195) (lf 221195)) (node (lf 105015642742935) (lf 9150611983537613340730) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701903) (lf 137999044902938) (lf 69825498701903) (lf 69825498701903)) (node (lf 3391821) (lf 7969930271034297679894) (lf 3391821) (lf 3391821))) (node (node (lf 118209782145171) (lf 8043699245025388494892) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042021381) (lf 1117024663211278420) (lf 55531042021381) (lf 55531042021381)) (node (lf 1630363545429098570) (lf 134703462531120) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408255) (lf 8781541985277836836906) (lf 3408255) (lf 3408255))) (node (node (lf 11611185285) (lf 8412553066105004310580) (lf 11611185285) (lf 11611185285)) (node (lf 119860593516738) (lf 1117024664285020260) (lf 119860593516738) (lf 119860593516738)) (node (lf 16712130791) (lf 1130517869235929162) (lf 16712130791) (lf 16712130791)) (node (lf 100062672109579) (lf 8781587038866296668234) (lf 100062672109579) (lf 100062672109579))) (node (node (lf 129753983254668) (lf 8043699250522946633782) (lf 129753983254668) (lf 129753983254668)) (node (lf 8043744303020015894674) (lf 1130514566540247052) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3211535) (lf 909804095509233676) (lf 3211535) (lf 3211535)) (lf 126452293746699))))) (node (node (node (node (node (lf 286725) (lf 136355548954631) (lf 286725) (lf 286725)) (node (lf 7449485359) (lf 954863183674900534) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522516036) (lf 137998105378828) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178773) (lf 101164465766412) (lf 3178773) (lf 3178773))) (node (node (lf 9887797105876965343236) (lf 119853210615832) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9076653869361651925142) (lf 1035930177333149754) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690018385) (lf 134701180649508) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244369) (lf 828753601236353050) (lf 3244369) (lf 3244369))) (node (node (lf 13745439023113) (lf 918828890439909420) (lf 13745439023113) (lf 13745439023113)) (node (lf 14295802051) (lf 119861129592922) (lf 14295802051) (lf 14295802051)) (node (lf 16175177933) (lf 138002668585008) (lf 16175177933) (lf 16175177933)) (node (lf 98965106622488) (lf 972870984980430890) (lf 98965106622488) (lf 98965106622488))) (node (node (lf 125905692565637) (lf 837768495193604148) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 131956831404134) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577650871) (lf 1103512764146368586) (lf 16577650871) (lf 16577650871)) (node (lf 954865381221548043) (lf 1071967769371410506) (lf 954865381221548043) (lf 954865381221548043)))) (node (node (node (lf 1597575) (lf 94566456066072) (lf 1597575) (lf 1597575)) (node (lf 1369121227842879504) (lf 1026920777712959542) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 119311441649815) (lf 1103490770289606676) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244315) (lf 1071933684510949388) (lf 3244315) (lf 3244315))) (node (node (lf 647215) (lf 131956831207448) (lf 647215) (lf 647215)) (node (lf 105015911276715) (lf 981896876067078220) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504007331) (lf 1130496976098770982) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 891813892295540772) (lf 3318163) (lf 3318163))) (node (node (lf 14698111123) (lf 117659287928876) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 126458199523430) (lf 1630279) (lf 1630279)) (node (lf 1080995317645164718) (lf 138002669437008) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 918828887084204043) (lf 104465953439806) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 12416508069) (lf 1080980470881746996) (lf 12416508069) (lf 12416508069)) (node (lf 8707854107422429315212) (lf 1103475376321282056) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056413) (lf 5460866824533992112136) (lf 2056413) (lf 2056413)) (lf 112158642372615))) (node (node (node (lf 9463472261) (lf 117660226895896) (lf 9463472261) (lf 9463472261)) (node (lf 12550824099) (lf 954865382027067450) (lf 12550824099) (lf 12550824099)) (node (lf 1549304248956297240) (lf 137998776008726) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3211569) (lf 101165002637332) (lf 3211569) (lf 3211569))) (node (node (lf 10134659219) (lf 810742498040643628) (lf 10134659219) (lf 10134659219)) (node (lf 12819292335) (lf 117661972037716) (lf 12819292335) (lf 12819292335)) (node (lf 61029942616135) (lf 134701315325990) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309929) (lf 891813892429758502) (lf 3309929) (lf 3309929))) (node (node (lf 4228112407) (lf 9150611975841031946284) (lf 4228112407) (lf 4228112407)) (node (lf 14564253893) (lf 1080990369036681306) (lf 14564253893) (lf 14564253893)) (node (lf 2023669) (lf 134702925856830) (lf 2023669) (lf 2023669)) (node (lf 94566456066055) (lf 1071971072872398928) (lf 94566456066055) (lf 94566456066055))) (node (node (lf 90068884532267570048622602) (lf 9150566944242804670516) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 134699301978120) (lf 13893198023) (lf 13893198023)) (node (lf 2105585) (lf 828743704692031500) (lf 2105585) (lf 2105585)) (lf 126458199326731))) (node (node (node (lf 1237127) (lf 117661971939352) (lf 1237127) (lf 1237127)) (node (lf 34638307680295) (lf 981886980462428218) (lf 34638307680295) (lf 34638307680295)) (node (lf 1126020867820241050) (lf 1130496975293464602) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3260741) (lf 936849887629803542) (lf 3260741) (lf 3260741))) (node (node (lf 14295408787) (lf 7822257251347178405932) (lf 14295408787) (lf 14295408787)) (node (lf 13624729795) (lf 116556689047636) (lf 13624729795) (lf 13624729795)) (node (lf 1071983720075411622) (lf 1130522265135022122) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3408249) (lf 93465468076074) (lf 3408249) (lf 3408249))) (node (node (lf 1351717) (lf 8043600170231632674868) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 126452293746784) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040053) (lf 1130514570432561222) (lf 2040053) (lf 2040053)) (node (lf 98963160465419) (lf 909835982688829510) (lf 98963160465419) (lf 98963160465419))) (node (node (lf 3020251149) (lf 1035926878798266420) (lf 3020251149) (lf 3020251149)) (node (lf 6107586627) (lf 1130496974353940492) (lf 6107586627) (lf 6107586627)) (node (lf 3227913) (lf 8781343810401557757964) (lf 3227913) (lf 3227913)) (lf 136348502524000)))) (node (node (node (node (lf 286731) (lf 136348502573176) (lf 286731) (lf 286731)) (node (lf 4228243495) (lf 1035945574254034998) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530437) (lf 1130485979774369812) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162391) (lf 7453376395475658784780) (lf 3162391) (lf 3162391))) (node (node (lf 11610988677) (lf 1117012562409111576) (lf 11610988677) (lf 11610988677)) (node (lf 12416639157) (lf 1117024661466447930) (lf 12416639157) (lf 12416639157)) (node (lf 1859683) (lf 1130507971080994852) (lf 1859683) (lf 1859683)) (node (lf 3424597) (lf 101165405290522) (lf 3424597) (lf 3424597))) (node (node (lf 10330573011789929414664) (lf 8412670155297269645356) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 125908377182403) (lf 125358687682656) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906480301) (lf 16845094960) (lf 15906480301) (lf 15906480301)) (node (lf 14361493515) (lf 118759604551728) (lf 14361493515) (lf 14361493515))) (node (node (lf 10846928735012479320070) (lf 918833286473154612) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724082885) (lf 136355549003896) (lf 114912724082885) (lf 114912724082885)) (node (lf 206716307161192) (lf 134704133898320) (lf 206716307161192) (lf 206716307161192)) (node (lf 1026922976333217803) (lf 1071975465952804952) (lf 1026922976333217803) (lf 1026922976333217803)))) (node (node (node (lf 873787397950718084) (lf 117659824193560) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1466419) (lf 1080990366620762166) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068102) (lf 1130517865612050452) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3162407) (lf 6272631656766815633428) (lf 3162407) (lf 3162407))) (node (node (lf 1695919) (lf 136355548954648) (lf 1695919) (lf 1695919)) (node (lf 1126004372998013082) (lf 112157300359244) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1603338648727339076) (lf 138001058676774) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3440993) (lf 7453376408669798318116) (lf 3440993) (lf 3440993))) (node (node (lf 1269909) (lf 981879283881033772) (lf 1269909) (lf 1269909)) (node (lf 1468229558850871302) (lf 16107880574) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1153054011731837136) (lf 16845832286) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 981879282806915079) (lf 107764488405060) (lf 981879282806915079) (lf 981879282806915079))) (node (node (lf 101166211170440) (lf 117659824554036) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465223) (lf 134702523547656) (lf 5436465223) (lf 5436465223)) (node (lf 2007277) (lf 828753600028393480) (lf 2007277) (lf 2007277)) (lf 116554675683335))) (node (node (node (lf 10000375941) (lf 1035930175722176536) (lf 10000375941) (lf 10000375941)) (node (lf 3557187621) (lf 9150539925943575281722) (lf 3557187621) (lf 3557187621)) (node (lf 16711885015) (lf 1103489670912180246) (lf 16711885015) (lf 16711885015)) (node (lf 3391797) (lf 972858889681436692) (lf 3391797) (lf 3391797))) (node (node (lf 10403111059) (lf 6863008545114027376684) (lf 10403111059) (lf 10403111059)) (node (lf 2105535) (lf 1117010369560117332) (lf 2105535) (lf 2105535)) (node (lf 61029808136231) (lf 134701583302698) (lf 61029808136231) (lf 61029808136231)) (node (lf 3441003) (lf 101166210596902) (lf 3441003) (lf 3441003))) (node (node (lf 2617548835) (lf 9150620983040286703660) (lf 2617548835) (lf 2617548835)) (node (lf 14564253833) (lf 1117012562409242714) (lf 14564253833) (lf 14564253833)) (node (lf 2007219) (lf 1130534361105285182) (lf 2007219) (lf 2007219)) (node (lf 918833289090400308) (lf 12348883038) (lf 918833289090400308) (lf 918833289090400308))) (node (node (lf 102816082649251) (lf 98963160825908) (lf 102816082649251) (lf 102816082649251)) (node (lf 1712209) (lf 1103512759717183496) (lf 1712209) (lf 1712209)) (node (lf 3219847) (lf 7453151215494289850380) (lf 3219847) (lf 3219847)) (lf 119853210615819))) (node (node (node (lf 9739988966106397196292) (lf 1035944469373550616) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 105015777091751) (lf 1026922976333529146) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853197) (lf 1130507970409906202) (lf 14832853197) (lf 14832853197)) (node (lf 3227975) (lf 7674728322658879438870) (lf 3227975) (lf 3227975))) (node (node (lf 14295670933) (lf 8412553061706957799468) (lf 14295670933) (lf 14295670933)) (node (lf 15235375299) (lf 9150611997831264501844) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 1130534359763107882) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506553) (lf 101166479032362) (lf 3506553) (lf 3506553))) (node (node (lf 10773348923200854310916) (lf 9150404814656219037748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410416455883) (lf 136355548954720) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023543) (lf 134703462727750) (lf 2023543) (lf 2023543)) (node (lf 98964502642695) (lf 936857580453101638) (lf 98964502642695) (lf 98964502642695))) (node (node (lf 95119232770189) (lf 1117024661063794740) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 138001058463756) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 828753600296828940) (lf 3178765) (lf 3178765)) (lf 131956696973323)))) (node (node (node (node (lf 548899) (lf 954857684640038936) (lf 548899) (lf 548899)) (node (lf 12819226795) (lf 8412697182392592056374) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834406084) (lf 1130496974890811412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326231) (lf 7969903243938975268876) (lf 3326231) (lf 3326231))) (node (node (lf 139275) (lf 16106913816) (lf 139275) (lf 139275)) (node (lf 16711622839) (lf 8412670172889455689804) (lf 16711622839) (lf 16711622839)) (node (lf 6778806307) (lf 1130514568150859812) (lf 6778806307) (lf 6778806307)) (node (lf 3277145) (lf 972862188216320026) (lf 3277145) (lf 3277145))) (node (node (lf 50029859659795) (lf 9150539918246993887276) (lf 50029859659795) (lf 50029859659795)) (node (lf 15369674949) (lf 136353804124256) (lf 15369674949) (lf 15369674949)) (node (lf 69826438291535) (lf 138004682096688) (lf 69826438291535) (lf 69826438291535)) (node (lf 126450682494987) (lf 972886377069330480) (lf 126450682494987) (lf 126450682494987))) (node (node (lf 88859811120685952352403462) (lf 9150503893848021368884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871693) (lf 1130484879457419272) (lf 130305886871693) (lf 130305886871693)) (node (lf 1153058410315284664) (lf 134704670769240) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 131953878056971))) (node (node (node (lf 2483101701) (lf 1035926877187244056) (lf 2483101701) (lf 2483101701)) (node (lf 3691405331) (lf 1117024661198012470) (lf 3691405331) (lf 3691405331)) (node (lf 1108004270018969750) (lf 134700107366420) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3309863) (lf 747678908312502292) (lf 3309863) (lf 3309863))) (node (node (lf 5435957261) (lf 6862999537914772619308) (lf 5435957261) (lf 5435957261)) (node (lf 434221) (lf 1080989268585513036) (lf 434221) (lf 434221)) (node (lf 130307497681061) (lf 1103490771497566246) (lf 130307497681061) (lf 130307497681061)) (node (lf 3391845) (lf 7969930278730879074340) (lf 3391845) (lf 3391845))) (node (node (lf 1220749) (lf 1026915279752134700) (lf 1220749) (lf 1220749)) (node (lf 15503777987) (lf 119853881753690) (lf 15503777987) (lf 15503777987)) (node (lf 140753663541456) (lf 138004682702958) (lf 140753663541456) (lf 140753663541456)) (node (lf 94567060471852) (lf 108864000032838) (lf 94567060471852) (lf 94567060471852))) (node (node (lf 12349390984) (lf 131955758104628) (lf 12349390984) (lf 12349390984)) (node (lf 6375989323) (lf 1103489669972656136) (lf 6375989323) (lf 6375989323)) (node (lf 69826975096895) (lf 101164197412872) (lf 69826975096895) (lf 69826975096895)) (lf 131955623100427))) (node (node (node (lf 13221666949) (lf 102263037575192) (lf 13221666949) (lf 13221666949)) (node (lf 101716973740181) (lf 1026938375267713082) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232909905995) (lf 1103496267982045206) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211583) (lf 828753600967917590) (lf 3211583) (lf 3211583))) (node (node (lf 14161240211) (lf 8043600165833586163756) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 1080983771564163156) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526567) (lf 1103489672254357546) (lf 131407143526567) (lf 131407143526567)) (node (lf 3285391) (lf 7674737338654227218470) (lf 3285391) (lf 3285391))) (node (node (lf 11476967587) (lf 94566456573996) (lf 11476967587) (lf 11476967587)) (node (lf 14564335753) (lf 1117012562812010586) (lf 14564335753) (lf 14564335753)) (node (lf 2023603) (lf 1130517868833275972) (lf 2023603) (lf 2023603)) (node (lf 117659824873524) (lf 7674737351848366751806) (lf 117659824873524) (lf 117659824873524))) (node (node (lf 102266125508770) (lf 8486529193584326639668) (lf 102266125508770) (lf 102266125508770)) (node (lf 14027448525) (lf 1103464381473275916) (lf 14027448525) (lf 14027448525)) (node (lf 3285391) (lf 666609717644263436) (lf 3285391) (lf 3285391)) (lf 131956026171482))) (node (node (node (lf 1188963496839159814) (lf 119861129461784) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 105015642841255) (lf 1116994970223116346) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810637) (lf 1130514567479771162) (lf 1810637) (lf 1810637)) (node (lf 3195211) (lf 7674755344256643710998) (lf 3195211) (lf 3195211))) (node (node (lf 84022336846697872777953286) (lf 9150422824656682041388) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 55531042021443) (lf 131955623280724) (lf 55531042021443) (lf 55531042021443)) (node (lf 61030076801099) (lf 138001460478000) (lf 61030076801099) (lf 61030076801099)) (node (lf 3416479) (lf 7453376411968333201450) (lf 3416479) (lf 3416479))) (node (node (lf 125905692565667) (lf 963872586918740020) (lf 125905692565667) (lf 125905692565667)) (node (lf 113263389532354) (lf 131956697022564) (lf 113263389532354) (lf 113263389532354)) (node (lf 8523800679) (lf 1103512763877933126) (lf 8523800679) (lf 8523800679)) (node (lf 117659959091254) (lf 1071965570348073030) (lf 117659959091254) (lf 117659959091254))) (node (node (lf 95119165653132) (lf 8412553067204515938358) (lf 95119165653132) (lf 95119165653132)) (node (lf 14430134419) (lf 1103490769752735756) (lf 14430134419) (lf 14430134419)) (node (lf 3293453) (lf 7453250294686092181516) (lf 3293453) (lf 3293453)) (lf 131956831207435)))) (node (node (node (node (lf 1335429) (lf 1026915279751708696) (lf 1335429) (lf 1335429)) (node (lf 16040583343) (lf 981884782781349942) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834291348) (lf 138001058529300) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3490073) (lf 7969930265536739541004) (lf 3490073) (lf 3490073))) (node (node (lf 385035) (lf 131956696973336) (lf 385035) (lf 385035)) (node (lf 1531963) (lf 117661435166796) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 137999715909668) (lf 15504023779) (lf 15504023779)) (node (lf 3473755) (lf 7969759141945038684196) (lf 3473755) (lf 3473755))) (node (node (lf 10404368998033136959498) (lf 1026938374328188972) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 117111747289221) (lf 1117018066275729508) (lf 117111747289221) (lf 117111747289221)) (node (lf 131957436235982) (lf 138001998348358) (lf 131957436235982) (lf 131957436235982)) (node (lf 9060728856) (lf 118754235842608) (lf 9060728856) (lf 9060728856))) (node (node (lf 12282355879) (lf 954862083492184116) (lf 12282355879) (lf 12282355879)) (node (lf 8707854109071898132676) (lf 1103472077786349576) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056411) (lf 16845176926) (lf 2056411) (lf 2056411)) (lf 981896878013235276))) (node (node (node (lf 4630618117) (lf 98964502642712) (lf 4630618117) (lf 4630618117)) (node (lf 12148170899) (lf 1080976073237823546) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332377) (lf 1130488178931875862) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244331) (lf 101165002260500) (lf 3244331) (lf 3244331))) (node (node (lf 1204243) (lf 8043591158634331406380) (lf 1204243) (lf 1204243)) (node (lf 11732696719070832476190) (lf 112158642618444) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1099004218327990436) (lf 1103500667102363686) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539301) (lf 101166210220070) (lf 3539301) (lf 3539301))) (node (node (lf 120956615032972) (lf 1116987273641721900) (lf 120956615032972) (lf 120956615032972)) (node (lf 127008023044291) (lf 1080989269525037146) (lf 127008023044291) (lf 127008023044291)) (node (lf 811091) (lf 1130512370872401982) (lf 811091) (lf 811091)) (node (lf 94567060553772) (lf 111063023206474) (lf 94567060553772) (lf 94567060553772))) (node (node (lf 58827831894059) (lf 8412697181293080428596) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 1130514566271811592) (lf 7449862223) (lf 7449862223)) (node (lf 1720444884563509310) (lf 6051198665889813790732) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 119861129830490))) (node (node (node (lf 188423) (lf 1035940071326973976) (lf 188423) (lf 188423)) (node (lf 1098979476296319124) (lf 117660227452986) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1558297154224209946) (lf 134700241584150) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3350935) (lf 7969759134248457289750) (lf 3350935) (lf 3350935))) (node (node (lf 46732801155093) (lf 1080963977670213676) (lf 46732801155093) (lf 46732801155093)) (node (lf 13356277955) (lf 1035944469373648980) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 1130514568553513002) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424627) (lf 7969930279830390702118) (lf 3424627) (lf 3424627))) (node (node (lf 12013854883) (lf 6863008549512073887796) (lf 12013854883) (lf 12013854883)) (node (lf 118761216065672) (lf 125352782102624) (lf 118761216065672) (lf 118761216065672)) (node (lf 1859795) (lf 138001863393348) (lf 1859795) (lf 1859795)) (node (lf 98965106982964) (lf 7453376426261984362564) (lf 98965106982964) (lf 98965106982964))) (node (node (lf 3288703019) (lf 1026919679543509044) (lf 3288703019) (lf 3288703019)) (node (lf 1728595) (lf 1130493675819008012) (lf 1728595) (lf 1728595)) (node (lf 3514795) (lf 7969669056758351577100) (lf 3514795) (lf 3514795)) (lf 125353386082400))) (node (node (node (lf 352267) (lf 14362165272) (lf 352267) (lf 352267)) (node (lf 135802505322663) (lf 1026922978078392378) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364451407) (lf 1130534358689366042) (lf 69825364451407) (lf 69825364451407)) (node (lf 3457357) (lf 936831192845123606) (lf 3457357) (lf 3457357))) (node (node (lf 100065692762246) (lf 918828888426643500) (lf 100065692762246) (lf 100065692762246)) (node (lf 11953868503918561476612) (lf 131955623444564) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1630363545429098538) (lf 138001997414448) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3441023) (lf 7969903260431649685546) (lf 3441023) (lf 3441023))) (node (node (lf 15369347237) (lf 8486340042399976734772) (lf 15369347237) (lf 15369347237)) (node (lf 1679437) (lf 131956697186404) (lf 1679437) (lf 1679437)) (node (lf 16712130775) (lf 1103500669518282826) (lf 16712130775) (lf 16712130775)) (node (lf 131953610252342) (lf 972888576495386698) (lf 131953610252342) (lf 131953610252342))) (node (node (lf 1433647) (lf 918834386655871030) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1130517865075179532) (lf 1744981) (lf 1744981)) (node (lf 3244303) (lf 972854491231944716) (lf 3244303) (lf 3244303)) (lf 16106995719))))))
set_option maxRecDepth 524288 in
private def p31842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36640d88cd3042e07bc0ea4d9980ce156c2a88271085e041264ec5a50b460d4c1ab85311939356e13881b0993b15442d185490b2a169c2ad84170b4a156425d85a1114e2dd457a8b850882339c6cc8d5b042e075425681ef1939330685485510ab213b410385a70b4a168c2ad854904520d4c1ab8531082e165445390ab15ea2e1432284410b96330431790a0a15f428419590ad8c6e1a9c3394229a15215442ac84ed040e16942d185350452428431785cb0c8a42ae2d08b83150606f4113422980fe081c2d08cbd18ca33141d9814517062a0c05481bd045142a603080631971427e08c8c6481330c3469b908f017a026410385a1214a427c8548ce3197a085c0c8814d03b142a602380670b4a15742ad85590aa215241a98357097610bc082810104ca09c401480c7032a06c412f8ca703de062a853c2cb1a5d429604c8207213e4284851c2cb195d42860a98190a13f027404c86370bb219cc19782cb1a3d40be2cf902ea13b0b74198509b83b2334284cc2930361425e267832aa12b00a40ec509380c216840c7901d029a3344848c21703b1344e2648d12a11f0b2c67950879a063f2c67f507385260a22186cd370b42086c186904d210e423c164829304fa068c679809b041a01fc0348bef03c2088c32286470b96173c31d85f1212241cc058812f07820214003803b038a13e461550918b4a168c29a908b929a422c4a9508f9a6e421c186904d2042086c03485a105960b2413e8cf317de002c846c3ab0161422e289895a801701fc0f080b5001542267e58d70a10f0c34826902104361684669826f0591421605f80c5200e319a841cc751f9631da840c06f000a03da83fc085044617c483ec6f50c8d32361e080b0861b32340d3830ca0f71b8c30850798c2241de37185fea0db3f0c07b430d8436323482e80691a6e168416480b104fa04c418681db20d908a6301822920eb1764325506da0da41ce8388c7b029230fa838c141028a3172836d06d19e541be004832aa0db41a41d5800b20da0f0c0d4905ea0db02e42d285a30b3e06a40d18b9d1776417c2988bcd07823ecc2638b468017081c2cf822320321914005805f00c6172c6218c530c763f2c0e284f918a941a603e807f18cd417e05e80b917850c360aa80510b4a15742ad85590a92025409b825f01b2062c7df830d0975323610d905d00d234dc2d285a10aba156c0fc905f059209bc13e80b1026204dc06c8c8d19a6312c6798c6d041a0504834506b8a262312834c07d0756156c2ac805f203202f405c8d271762011c1e083c3012a3efc1cc82f0991b33cc64681dd19a5183e379860ea0cf01bc832c0a9202f405c2f15063840e08aa830c6d70c51417e10d85a103360b2282ec5a102ba076282dc26520a5416610180612031415605485fb0b96415282bc1db044540de81b862ea0ab076c3228222a0a7088c7e3818ea0a31bcc317504f8dea1892826c5a50b4207ec0fe82172097055c0ec50498b3e3f2c1ca83911af2358c6c882d7208a3682823c6f30cd541161d78063028a410e05485ff0ba619bc19450418152175e31286f50bf9003608f86250c52173c2eb85fd0cf202a40068368a01f15742a8806700d20a24807503f815217fc2e9861101f140f606380fea07703dc03790398c1e40de37985e2a06b1bd43045033820a0d3421750318df61b6a817c39106f140b60988c0aa05718540a9818f2053176431b50278dfa1b3637b86cca04b18dc05485d90c05408e2d0859f203540862d0901f842e075269bc2cb1a6d40760a9818ea037033c0965019844602a432290178de617ea80ac59f017a088c32285cb0bf602a41d683af2021404e2cf83bb076e40466bc8fcb1b11403e2d080ab059140362b885bd1f373e6c2c6500b8b4e156c2a48317082d40260c18abaa00f16842cf812c9f3f15c47cf500588761642801c5a50b460b1c2988539078a14a2800c56b062211cc20b4fff82be05842b24ffd8ace11442ca4ffb8812177e34985910bbe1bba2f0c5e10df13fe62b885be9fef1b9c327c6f70c9d3fd62b68ff48bc3178437285909feb08e412f4ff3848600ba2ccc5810ace171414a85989fe315c42c84fef9f7a00ba7f6c68f08113fae2bc85be8cab1bec32a4fe989121a3437b86ac9fcf15fc22785c51fc51b7e36f85448d1f1bac347461f8bbe187a7f2c68b0d331bec34c4fe38ace16527f0c5450d3a1bac36f4fdf805200ac2544fdd82ca08640e94fdb8ab2152c7d54fd9842e07427ebc21503a53f562448fd38dd21bac3574fd18ad212ec2d9841682b305640ab82b09f9f0ab415881571f9b085c0e94fbb875e3eea21bc2e7086d3f2e1e382e706f92aee2b6829904b92ade55b8ac109de2aea000c0070002080c0c88fc9844e3f1e31786f30c890ac62d082b09f8b19c47e1c6d70c253f0611d825c9f7f02b40174fbd82b2056c2b24fbb801200041948fb507a516762e2859c9f73159c2ce4fb78b422a327dac66b0de61a0a21bc3c706e910c621b855508613ece5df845917913ec6170838f07820dd27d7c18902f200ba7d6c575088616427d5c4770b693ea610c81d49f4f05740e8450186ca14027d2c58f09623e8e37386b78dee1ada7d0c36508c13e7e2c78f9d8b7a3e6e3728f998df61be27cbcb15087a2b327cac5750b213e4e1f783f1005d3e460ae82150349) (ReplayFast.packedGroup 6 0x319410180610016431c2d0906d201e0b24058826507920f1463b8c79010202f4859822318ce19240ec86e3029a18cc0c750e792ae0aec46e50e1856a438487285a105320adc4c050e58b460b4a871c1c90c7a1bd4323822aa1c318d41658c6ca1bf16840eb8029200d437601c8072a1b713bc7d250d9806600d45f981351845431e10f800a8c6b408c2ae85510b42002c10f86350592431c14450d78732025237cc6fb0df23fe2304c6090dea179286acc6709f231da7d9cfb3173912061d583c9078a120480c80bd1b1a35f422c8c78a1a715642a890d189d214a2867c2010406329a866c00700e5432e1e280b0a193002c10f85a10592431e0d190030a41421602f8ce9210a052407d50c585ba006228cc3bb076e1462861c5a104e20b22860c0c9200d42fe85790bd876e33a228bc0670a2d42d629483ab203141b6005821f0c6b168485a451784e203fa0cbd06d00c2180431a80a90a2e065a664c6f30c752eee5dd8cc917cd42be2cf8cdf1f96337282cc2170b4207540ed9058a11f02a483cc6d52039349e3718632990b041c07b4bef817202d45c94bbb83d6078464247ff8dc6179a2e9c59f177e3f2c5dd406f80c201ba28cccbb1f9632e204cc05f015241e407d400b8ffe026469b908f040e0c342cf80610596172c05782170a323f2c1be802b05aa401c0058c5318860ef426790ae801741a42cf8fcb00c2081c6698d1f18da054c1de84cf02820644005863317de174c81785ff1a4e02f4054451985961464691505f817202d482f902f172542d614982c8a167054c851c5cf0389146616585188b9f18f483e82268a3302646258519029234ba28cc30d0132172c10b85510ffe34dc1dc8081211e081c2cf855b19a613e40058bef026231b406285191a5e11642e780b917620d5c2198b068b9f018405485fd0b9e189408f45199a6e0c3404c85cb042e334c27c87ff0772020484782070b4a168c29a8d27017a1462664c1dd17bd1ffe18690a280df00d403745cb8b4215742a882cb05120b2204cc30d0ffe0262112ccbb099e359a04cc099061a08942e58cc9197535d637a85f099930c3469b859f1f9632e42638cc88b9734dc04c82250b3e13242e58fcb1b09172e69b84cf099235d228cc15300c2167c5a685190b9542ae132901c9ab7167c6328c77099e3f2c63a4225a04602641868d37044a31942648c7c844b34dc6ad830d044a13e466285a50b46167c22c85311699089669b8d5b204641a484781df0449172e2fd863b015204640e4422582a613e410381c50c76172c3228224a063151481886b49ab7408c83480991a6e423c103830d0b3e329c6338061099e33747e58d5b19be33a41dc90a9828a429605485fb0a33172c322822a8133408c69b908f040e0c342cf80991f9614643ff8ca719d2319c66f83bf19cf33a422c81450102018467380a91ab702f405c8ce3069a2ea2673c08100c217f42ff85cf0ba6189431981910026047a3ffc5a1042e07540ec82c902e2356a28cc099204634dc8478207061a14643ff84f9213e31946738cc4a13f01fc03081532142071431890778dea18f2673cd37061a423c04c85190ffe13e42cf85590aa211642728b448fff01fc2cf8fcb204631dc65d8d81028a0efc82c80bd017235f41a68bbe8dab41dc3194519a046081c67383b909f2146436a85d30c661ffc662904d80c242823ffc5a50b4614c42cf87ff169a428422c8c6499cf078403f859f1f96081c5fe8cbb1b02018485083bf0c6218cc2e785d30c4a1b5428c81bd0b3e3f2c8118c771b020514660c11d018604dc61544818232120463d45d98bf61bcc2f7422980a6025204cc30d215215442ac84ed204634dc84782070b4a168c2d0859f01324134810906904522f9c6538cdd016a0ef42ec8ba9198214d45a38a83213e0b2c8554cc18b4e16942d1855b0aa215241a983570a621654673841715ea229c2208b848bb300cc64e80730322178c00b85cb0cd60caa114d023013241348109069061a15442ac84ed1a6e423c103859f0452429466085d907820de41ed90b303c22532859d0a917c62fe45c990a1077a3272114c229017a02d45ff4099861a15442ac84ed2046423c69b8099216641a485a90bd20be08a285ec5d9205f0f0481745d9840e167c85d85d901722e745df8fb309f22d1285dc3b9077a359a2ecd0a90b42167c2ec8cb918ea359c85084f90c662a045a285d3023242da2ecd0bb214218dc64e85d9177e19cc84e50bb8b42167c6328cbb09f20b745408b45065604642eec675015217743024c9d8c5e18dc2e585d90bc619cc64e50b5861a42cc85485510ab213b48118d37211e081c6538cdd17520ef405c90b5217602bc8178cdf05ba0cac33586730b9617642f1863700e6001c0c850bba046319c83485a1059209940ca8ce90c66051485cc5d3216f17fc05450b58b4a168c29a906ea167168410b81d5059207bc13881aea0df417c10385a10b3e41a46338cdd17520ef45a38a830232366605485fb0bfe172c2e985e30cde3276837807281330c3485485510ab213b48118d37211e081c2d285a30b42167c04c8cc1193a14d43fb8b83168e2a0c5c385151b320d5484f821718ce337466c811905ae02a419585ff21631b8c33750ab842e334a84fd0230b420b24132822b0c8a172c2fd862f0152065484f4d998b42)) (q (ReplayFast.packedGroup 6 0x426e1e280b100d201ac86945d98b42076401280b08baf167c8b8811b0416426c22c8145023201f402e91491afa031405d83b10bad046e22c814500fa167c08d85d90792009c1be509b80ce432c03381190bb2082c8b68459028a01f402e8d7d01760ec405485ff0dc619bc319909b0a5213148538d672202428465d50a787620174197509b80fa11646be80bb028a01741d880a90bfe1b8c33785fd0dea18941e58d67023a348e00a83288bb311640a2807d0236459484d90ae823735f41d891588233046408d85d91a4602ac10f90c51a91348e6919045a14e3522691c5a1054a4314674802503b1176608c807d00ba44bc69183cf22ea07fc10f82192246335488e8cf7016600cc0f085d90109348e897807d0b4e167c2d28d2307920de41be82d505c20ea4041917503fe087c8919045228545d669191738b3e45c61e4915f86fa009c0584d23a25e11646a082cb1a4544be22c859f0b420a948af8025004e02ac05681d9225d45be8618d2ea11f363403e83ad22de33a4104908ea2df36341d6807d20b2343a862c07d0b420a94674909f043245940ec8cc51b0205340ab820f193e00dc86290cb1b19431602e80bb075a409405484c50bfa14a437a83cb0b9a43146b8516d879202c28b5c5390a49458e6a0821f22c545a610f80b0a2c7430c691515f88b2046403e85a1054a457c8a0909f043207640a691651ace458c8b3c3c3016145962d0821903b200b42cf83c906f9458e02e8d671afa32ec1e580bb0762083c2949161898a40928afc2a508b2046403e805d0b3e0c9c1dd909b079e0f148688cdf229a0de4059803301620dfc04381ff0bb1426e1dd845900fa167c8ac83c906fa00b416a909b22b602c410c8ce2a2b301742d08cdf1afa427c10c80bb22b143461e285590aa2427c10c90d0a2bb08640ec515b80fa411605d9044a13716840ff8205213545660ec8cbb02ae083c8abcc97222b02a401b9114a2ab440467f515388b2343a8a8cc03205e36328a7cc0b205e3642891cd491a862fcc22c9122a29b33a45f38ce308b240bc66f514b80ba002403846058c0a02a28a4cc5d08b2315289fd081227d451e02e9116a28b16e415f50118b3e40428a1c59f1a7e35247e584591a814506857845919d144fe66a820d1a9d44f62dc8484a2770dfc1bc5139820e01c289bc10701f1435624090d518fd0db627c836ca103082c8405135815244ce2fd86f30bc6017486e51318bc643746af512f86fa337a896c05d1b3144ae0ee8222a17742ec6bc83b51b1144a62fd80a8a24f179c37191258c9208aa891d02f1a814486881820519a9447e0a99024a107167c1db83bb210544762cf83b7077635047e58d3ea237446c10882131965446e666820f1a9d42268448d80a23319bc1955117815244562fd86f30bc601ca889c2a114d944462cf8cd519be16e422c8b4aa21f133c850510d89f2299a812d02503213f1e7e3822aa217002403946dd8dee1b742a25109854a0af2883c7ff0c9101de02e8076a20b017483351038416080467b4ffb80ba3fea880c4df0a5143fe019803517c604d460a50fd80ba00e403845198b3e1462840c21319dd40ee02e86150d4e18dc0c78013000e40ea30ac05d0bd618548405013877e404a36ac6d5032943ee67b8269188d41ee83d8626a1f3180c0e186438d4e190a825c5a11912412c66850f798fe0a9467750f3828601f487950f582ae07ea33ac65f0ce943ce15e811d0cba43c6353862a8bb3176405450ef8bfa02a2876c2a50baf02a42eb811ca1d733441528cf6a1d328bc15d8b86a1cf041c60f50e18ffe17ca864c2a5038542ce03f81c2a13f168480b506d8d12197c2fc505d8c861a9c2fb501782ba08540ec4ffba02e01c27dbc33d087131361f084411ff5312e2b8858e94e71bf434dc6f70d351ba637586e89433180c054479198de408c626477b9896408c636468d8dee1a32240d0e120da12043bd9023189a017c67b859f0b4204b40988029005603245f98c2300f602d401d80850be217bc37a86f30bfa18ec3c881d9015e07fc10c837d1a9e35041dc80a913f305246a4479197e601ec67b8cd5040207140a981511966323c0d38d188efb33dc2cf85a1025a04c401480c917e6308c03d80b5007602142f886f50c8e088c0ff820103b233523bdd0230b3e15642a885a30b4a16843be877b05a60a7414c812d026200a40fd81fd03b2069c0bf821909ca14c43c8905d0f220aec51947918b3e16847db8a67151629cc53c8a8108f213bc6cf477d8aba15442e7c293050d1206870906d18de28643bd8c6b040a168c2d282d30902319c834877d03f231940d68153173a071405c85ce8903168c8368c6f05a60a64240821918fe1e444fc905d856627b250cc48120da15742a8819f100b0a4c142479198fe27e47db4481a0da43843c8848118c91e462d1905d0efa0a4c169477d98de16943bd81f9034e31b23bdc5a121ce23ca240d06d0b460b4c149829d00c231ac8368c6f040a43842cf8791100a1dec51a877d143202c42408c7f13f316e463d48058f2231ac8368c6f040a43842d285a1057609a44ab8805171a30fc07f802903b2319c0fc909f02fe31f42778b7a8f2331ac8368c6f040a43842d285a111e61e444fc8a8b04d230fc07f802903b2319c0fc909f02fe31f42778a78a0db438431a8c6b2192) (ReplayFast.packedGroup 6 0x17405485ff0dc619bc2fd86f30d0617bc2cf8fcb0b4616942d08d791a2e33641e783d11f6933662cf914f1b22302e0f083c117f344ec7e34a5f8232196c08b81190582297c5fc859f015e0df416a81ff2026051403e805d015217fc371866f0016045c64f805d2286425c6594bf983760ae41104a5f8232196c160811714be167c08c8fcb17f2404c03e8145193e083402e80a90bfe1b8c319910f001632ca5fcc00b1a7d297e08b85510b3e04647e5855909da0b040a2807d0b420a941058a5f0b722a1c5fc8c0b0176353a605c5b9202601746af4bf98782431252fca5f016602ec8a74a5f999a054c105859f2026017405485fb0bfa1bcc37a85e30c7a070c68b8cd903c20b84605839506f50f4602e859f08f20ca41e882d506fe0dea160c1170582297c84f830d19a9297e08b82c1193e404c0a2807d14be2fe40ff8217228632cc67b84cf1aaf02e48964bf994be045c1608c9f0232355c5fc8d55840e08446554bf98b3e16840ec802d06f60dfc0ea81db1f96404c0a2807d17f1353e65e84cf1ad5327e69b8d4e94bf0b0408c81172026051403e805d19de329c66a8211193e355c85c8a5e993f045c6778ca70422450408c859f015e0df416a915b1aa9297e30885a1059209948428c432186334a160c119193e02bc0ff80ab0582196e05c80bb223240bc68342c1822e15442cf81191f960df4170802b2026051403e805d0b42156c05485fb0c021bcc36b85e30cb633642dc82a10582099452f80ff0871358e04983a899b3017486e8d62993f046408b9013028a01f402e859f1aae327c84f9081015241247d8913319b1412684f8cef0b72168c2d285a105423ed629a8a909aaf168405c80b3017645340ec802501620f046834c9f822e0ae488d859f02323f2c809814500fa01742d080a90bf61bcc2f78c9f1aae07540ec802d1f6a0dea7e3c03301113ed61bf81db17f3017405485fb0de617bc045809317c62fe4267912c9aaf16e408b85510b3e04647e5855909da16848a08ca7099e0a845434c9f80fa167c2d08cef03aa07640ed802d02ae0dec652837f209200dc0448c0a8233116408c8d5708b2327c66f811903fe045c6c49013028a01f402e82a50b72340c05c8d5f8152180415fc6d70cb60afa64fc11903fe045c22c8d892026051403e805d042e350468185b9017202a430086d70cb60afc08c8459042e0a846a04119822e11646c48c9f19be0834809814500fa017408c8d5f0151046608b84591b12327c66f820d0b4217fc371863302323504164826502360c3465d41198c021b5c32d8118993f045c22c8d892026051403e8c9f1abf02e46814d57a18e350264fc05d0b42427c0ec8cbb02ae08448ab411b80ba407208ccd89054a05141069144822f01f402e859f0232046c08b8fcb07920de48b2837d1ae20dfc67482d505c2357c01c8c9f1b1a40bc60180b322e607fc10e8d0f198a07840a981c300e61ffc31f4c9f80fa017405d83af193e07fc10f8d490286445a64fc3af017614a426283d31f6a071a08bc11b023201f402e8d81022e327c0ff821d043e08646878cc51a9233a405c81530286355c6b88fc706ce438a7e3c05d015217ec37983452261355e1da90250996367a64fc117078a046c6c0811900fa01b42d08d0f0bb233a464f814320e2352486182c904fa06da64fc201017214a4262805d0bae35c48808cc502a64284812863306ce1b8c31f81c88baf02e41da912c822f046c6c0807d00ba363405d83ad022e07fc10f82191a1e352467481430c05045e08b90a686570eb402e909c838f01741954117823636046c683cb1ae20b742eb8d49022e33a40e3916f20e1192e7e3901c838f046c6c080bb023201f402e864b075a071a325c2011a1d045e2d082c904ca363405d807d00ba427c0ec8cc5029a055c64f803700e6178c37985c90032045c84745d782360eb405d811900fa01740a185d719d2082c0e3c0a90bf617f437986f50d0618f41e9837f06ca0e041c181c71abe300c31dc1db0451175e02e85a1213e07646628157041e445464f411b80fa05142eb81ff043a087c08d914319ee32cc6ab8d4c8237046c1e785d7043208740ff80af08b2051408c807d0b3e18ec7e58379205e0df416a8d5522320f6c02e851f098a42bc3258cb8a15f01741dd90b9215d446605c80b317d542be02e91189aab11640a2807d00ba453485780b300660eec88b463b843208740ff805d19be340c65d80b902a636146ab8d67068a355401c80730bc61bcc31d913583be070a6abc0b90776132c896464b82a6147c2628191204a18cc23f86e30cb20afa08dc5d7043e07fc05784590b3e046c8a18d411a860df416a915a8237175c0ff80af08b2051403e805d0b3e046c3258fcb06f20df41bf82e122be341c6b58d5701720eec89a515f828a01f402e80bb076244be05485fb0de61a0c1e9464b80ba35f468180bb0762180e05485fb0de619140ef82268baf11640a2807d00ba175c1e28529098a17648628cdf1a0602e4100822b0c92192c37186a70c66180c85080a919760eec8808d66a18b167c8af45d78bae429e29285a30b4a14e22ebc5d7214e11640a2807d0b420eac1e48d4122c635f416491490176099406280990402340a853c459028a168c2d2916b00fa0eac1e48d411afa337c05d909f1976416468145d78bae))) (q (q (ReplayFast.packedGroup 6 0x1f402e81bf06d6427c69191210796445c69f8cdd01520a942fe86f50c4a18f4091801322690dae88b8119079e06fc69b811700fa01742cf8fb11a7e32cc7e582130406350466a80a90bfa1bd431286772032076c0f081dd17e6323c028809506fe0dac0de81209f630f3c08c81bf040a04641e782a3037d34de03e805d0796445c65c8d3f041e42920dfc07d0b46169467b8cff02860f2c1098d5f19a232ac15f81531a9e14e428f4119879e045c2ac85510b4616941938fb10a6a04641868d3709da320208cd1171f623ed484f913f022e046403e805d0b3e02a42fd85fd0de61bd43418677037e327c66a913307a644ec6a041bf9f623ed484f913f00fa017405485fd0dea18942fd86f30bc6045c1e785a30b4a14d40df82a520e106fe2cf81be9f6b0f3c2d185a51f6214d408c8327022e01f402e85590aa2446c27690851f6a02a2842c5ff0dc619bc85c4fb182320f3c2d185a5211e0f3c08c8d23222e046a691c5a30b4a3ec208dc07d00ba046c881906e969b01f402e9103015217fc371866f0bfa1bd431281bb022e43ac69181228237046c5a682bf040632ca5a6c11b054701f402e90a4823733dc6689165214d046608d8119061a445c1514b079a8213e45a642a3822e046c84f8119061a44fc03e805d015217ec2fe86f30dea178c3128b07054641c608b807d00ba447a583c3cf0b46169429a859f19aa06fe6778b550b7233a208cc11b015e168408c9117209241c208cc3c90236427c0578327022e01742cf85510b42156c08c82c904ca09f421c863b210a2c1c0df8a52a10b01f402e80a90bfe1b8c3378611226118ee66f8c4305ba421430b8675065104661e480af079e01f402e85a30b4a18ec88180a902321314825c5390a4118ee1e4811b213e453208dc327079e045c2ac85510b46169408d853509da18ec7dac143193e32062cf8b55169a144c5a3463b8236002c08d8c810c7606ec8258fb51989412e0dd8c81022e3ed4659914519993ed603e805d015217f437a86250bf61bcc2f18117022a437403984cf000a327c87b81229aab33dc8a28d169903446c6aa8d368c7702bc2d08115079e046c31d81d9005a0c9c03e805d015217ec3798683079a167c1bd866b86fe0f4a31dc3270aa2156427685a30b4a14d47da8cee823702bc02e85a10236028c0a29117198a343c16482650c76192c674463b815e16840ec81d5029a076c829411b8cd606ec08d90cf041232aa08dc66b015e168431d82c904ca0f2403e805d015217fc37186331902046c65d4c8180fa017405485ff0dc619bc16e83288cd71684057863b079201f402e911503b207540ab81db212619ac1018c81006e01cc2f3c5e70dc61924116466b815e0174681904b05ba00dc03985e30de619ac1945093815e168488a81d503b6017405485ff0dc618cc80c80af0b420b2413290931955445602e8cd1194e080c852463b879202bc03e805d0b4218ec8a781d902ae429c6598cf7191e080c88a50a780fa017415f91428c770f2403e805d220602a42fd86f30d060f4c853837f1a8233dc1c1838120322fcc31d8d3aa29f0f248a6c07d00ba334466a82052287429c0544d79a282450c6bc914d228a44328a6cd43078634fa8a2c59f0b420a942dc8a6c9af345046c883c31af1450e67183c319b945061e283cb1ad544362cf85a11ae233a46d08fcb054a44346c04a5f822e01f46d08ce914be44cc6c04d1f8796347a899c2dd06d944c6194801505ba03ec62a51238b3e168452950c58b3e1684862511f824600140395117828605146a441198bfe1b8c33785fd0dea189419581c702323502871c3af21c51b5636a80a8a227082480e510f9b1a0edc6be510b8cda1bd433b50b980ba42e2871c59f07620eb484450dd80ba02a42fd86f30bc601cc0039024a18b16e488950c3854a048285cc32706520cbc16a82dd208a08946c450af802a047a853c05d0bfa17fc37a86e30c4a19bc19481198286045c03e801505ba048c1528118a12f168c2d2908f843e45aa837c0a90bf617fc37986e30bc619bc8858328a09309f416450458b3e0df2807d00f01613f1e2d08a829f6b01740368cd1194e133c8374fb1843a45aa6afc21d2201353e02e916099b3089488f4c0ba0ae075a5fcc26920750afe102820f1955084e10c85d882330c9c66f90d122b1045e08b811904260afc8228a5f97f201f40a182a514bd2fe605980bb22a1297e6d0820d0b3e3f2c6b883bd00ba02a42fd86f30bde343c8968a5f1b1a40bc1e0865b1805297e2d185a50b420f3c29a8a910a262a2215fc117023236842cf82131f9635c41de807d19d2427c6628211099e297c15f8d4902862fe252fc11914bd2fe62cf8fcb225a35c2109c1190426297e05c8d0e858333146d085590aa216846b884ed099e2a02109c1191b02084c6a4811700150afe02e85a1213e085c8108cc503b20b240ed8211029a09940c7862f0de619141118d0e8427046408b8da1077201f40a1805d1a1e084c8524119822e04641608a5f057e2fe405980bb061a448a5fcc2c1022e046452f82bf193e0834809814500fa01742cf80a90bf617fc37986e30bde1a0c337830d19ee450c1e88d431816448a32dc1e117f10f4602e859f07a60dfc19482d506f50afe0a2807d054a196c105901300ba02a41e886010b720afa1e8d0130416) (ReplayFast.packedGroup 6 0x348e6918ce31afa341c03f85d697b7168c2d2904a8a2b041c0374119822e19dc1e2811b07960eac057805d18d631dc63c8c75040a020428a811906fe0e041c184c518e62f6c029809503b642d269bc05d18c233bc666814704d240ac69b46138b3e168409680c9017e408c08b848100ba02041dc84f9194e305c621810704d203dc30986d70c0202a40598d7182622f9a6b5c1170cee167c2d0812d019202fc811805d19de368469b807f2026184c36b8601015202cc8164d55822e43525f9c5510ab20c9c2768ce919ce2fca69bc05d18c230f46178ccc9a4702ec1d580af00ba04644fa8c55185601fc67fc035020e419a679c14718c23154642c4f9188530be1348c84832f408c2ae8551051a0c9c2d080af0b3e04b401481d9019202fc05d83cf0756045c33b83cd185e045c33b83270aa21564276908100ba36846748cc518ba30d403f84cf02a609a40838197146130be84080bb00ba30bc673807f015217ec2ff86f30dc61a0c33783d099cf33bc2678ca6985f0c9c2a8855909da420405d805d17e601fc6cc4bf399de329c62185b904d228c25a5c20f194d2c1e89b8c2e94c300d489c4a5fa08e178a402c1170b3e1684637880519a927d608b859f0b4231dc66f8805a12a04b233bc147029631748118c7a8a2b020402e912e8233017404085dd0655045e08c80b90176045c683800b0243087c1e282cb201d045e08c80b9022e048428a8d551a1d18ee6598c9f0b3e15642a884ed1a7e133c5a24515822e046405c81210b3e33dc68b8cd11a1e427c2dc8cab0a2a344c5a54515823202e40908cd1213e2c1a090c1190172045c2cf85a10a2a0f140908cf7054a1e2c058821d195619dc67f863b13ea43ec082884901fe109c0638d0b021a306a33bc515078a046405c91190b42167c08b812119ee0a943c580b1043a32ac8178d03013a026c03e805d05ba18ec4fa90fb01fe02fc19481230c97413c336463b8a2a0f1408c80b9024233dc15285a1022e167c3c580b1043a201228ac119023702ec05c8d0682330464005811902360eac2d0821f059214a4132851522e6068c053863b06da1464662463b94be340a28ac21f0c7645cc85e8cde8233046c08b859f0b42192c08c90130cee0a945338a6d0a2a368233bc11b0232404c6a44119823219dc10e909a8cef046c33b911d1a9119de53085a10b3e045c32582a50f1619dc6628d71100a27d41348c5d020a212407f8427018e36540868c3494c3192c15285a1022e167c536811b08fa2982402c55d0aa2201233bc1190cee192c08d83bb1a92046c1dd83b5022e0a940dd859f0b4a16846c0902f03f6300c5aac1e111d5046608d81190b3e2d546b58fcb221d2d5608d81190776363233bc11b0cee06fc52fc3b71a1d19de08d83bb1a1d192e08d864b202636841de83b90cb7167c844464b823618ec85f83bb19d118ee1d582128243084c668411b8236048400542a39f9613b2090c11b024204642d0821f05920a8c100863b0c960f1429481a302420a8c100863b00fa01748548cc48c97099403e8cbd04fa31640628141013118ee09082a30402046c2d085d9843e0b24132836d80ba192a151c11b0b42087c16482650242046402e82a3078a45cc2ec836d220209f431d8cdc86db048408c811b043e0a8c1e285d90a5213148b98cdf0ab2154465384e9219e339a151c5a10592099402e8ce3213e40840ec8cbd03b6053410190528237048408b807d00ba167c88b811b213e448405485fd0dea189433b8cf314be0a8c32d8c9f1a7e3f2c6a090af06d9196e88b8d228547297c6798119222e01f402e81210236427c89080a90bfa1bd433b85fb0de617bc08b859f0546350c64f91331a8240bc1e0865b17e5297e679811b213e045c2cf85a30b4a33bc66a8a5f221a16e42988b5494bf046c84f8cd519e633bc88b807d00ba048489080a90c021b5c35285fd0dea19dc08b913d14bd33ce08c911700fa0174090811b213e448405485fd0dea189410e8cf31a6e350c1e285291abe13148968d3e9a6f045c691c07d218533ce10e909f19c60f142948d5f098a44b466e4b078ab21544272411ba22e046c69146d5a0aa075a08dd11700fa017408d9103160d046e08c911702364504151821319a90a8e88b8121040a0a8a090c1210daa002a2ecc2170bb11b5609081191a0e01f402e85a1078a087c2ec82c90a52334413284c519e6455465582091a1e051436a4cf3843e0f1429485a1059215642a8832709d209bc6794121824233dc68b81170b46169468785b90a62167c5aa4b4d89ca2d2a090ccf70286046468383c50242427c10e8b4d22a9048608c8d07078a33dc0a1811700fa017415f80a90bfa1bd4312821321d604825a6cb4d19a10466871811886d70a9413489f4837f167c8434119837e002c1e785a30b4a06fc29a8119022e0dac88b81bf1a47446c03e805d160f02a42fd86f30bc601cc03e805d015217f437a8625022e001408f436ba13e44fc583814306d52c1e2cf8c9f1a7e33547e58b0686d701f402e80a90bfa1bd431285fb0de6178c84f81bf0232045c08a910d218a0daa68fc05d20310dae87b9070837f04641e785a1037e087c164836b1a4609bc68f436b86d6425c2d0821f0592099403e805d079632e46b88203028a4164054907919b90dae67f83cb212d06fe08c83cf022e)) (q (ReplayFast.packedGroup 6 0x1be037863500de0f44037859f0b42026c08b9023025a00ac1be80af0b95045e08d809b8136084c03740a38dae183204dc1190136028c037811700ba16846328c6b032e408410b81d903b60b240a6905a832f045c08c809b014601bc2d08d550bb2319a08cc06f0232065c0df830c832f04642cf85a1044a04b4015837d015e065a112c119023701bc08b8c6518d6080c08d800a823308940378119213e145431a811718ce0804635451580de04642d0821b00d201742cf8515025a430405f80b107561464054807f010227d228cc06f0b42086c164826f04ca01742ff86e30c22146487380f68a3301bc2d0821b059209bc08b877a8a2b01bc08c83d18b42086c164826f022e31b208cc119044b33fc05c811718d50466037811903fe089481185ca844b045c632820318d5046603781190427431c0cbd0230b9601ba08cc11718d631dc6328119076e31ea08cc11718ee0204037805d0b4202a482c85ff1aaa319c371821f0c6642ac164406f822e01742cf85a1023231bc3c89023025a33fc014802b017e03240378d4106fa0dec05783ab07920f041bf880503b244fc6a4807f02920f44054406f822e04643c88c6f0b3e168409680c91846041c67f90d9090202040378cb3213e33546ca84f9193e065c4fc9104832f0eac1da8d5f1a7d01be08b81190f2227e408c8cf7022e1e44637859f0b4204b40648c23020e33fc03785e30de617ec101808100ba02a41db8d488233045c08c8197213e36540df86770b3e3f2c1b181170aa2168c2d285a10ab6084c8088c75204604b4015837d078214d432d84390b722cba109c59f00ba16841128213025a33fc01580bf01920df41bd83ab07820dfc1e880a900fe01ec6b843d180ba17ec2ff86f30dc61a0c30883d3160e3162109c11700ba084a112c11700ba408c109cc6b20d231fc05c83bd015217ec2ff86f30dc61a0c3378213208a0b541944213822e31fc1de8c6b01720f041e88c78837f01a41e48d66832f045c33b82bf0b3e04647e58363022e16840cb81bf18ea32e405c9023025a03245ed419782320afc08d859f1f9615742a885a10ab6084c811812d051a00ac1be81970782316465e8d911b1a10e413485b91429084e15f811b06c6045c02e8c7f18d631946ad83bd0172437464e800f0321046e2cf8fcb022e01741e49165208a00ac170900718e631ac63a8c6518ce00e405c80730bc61bcc31790a1099631f208cc1170902046408d909f1aaa408c67981190236427c6aa859f0b4204b40648cff2046420402e821318aa30ac66f8035020e01fc7fd80a920263602109c1190236427c6aa859f0b4204b40648cff2046420402e80810426180c0544213822e120484f822500ba17ec37985e3042613e45308c16842717ec37985e300ba298461e411b822e19dc08c811b2236084c2cf85a1025a032467f90231f6a046488d811b0426145428c8603876e0ee46d04519a1be02042cf85a1025a032405f8cff2046017405485ff0dc6184430180810a31180e02e8c47183630bc65545158b3e168409680c9017e408c3098d368427045c63f8d5518d631dc63a8c6501020ee433b80b9022e01742d080a90bf617fc37986e30bc619143198213187e09a40c7814d0da9084e05c85a1042600a4605421380d6017407f8265219a063a08dc119022e120408d909f1aaa408c67f8cf3210235542cf85a1025a032405f9023064e42ec08b848100ba084c04080a90bfe1b8c30882250a2a13e489b8c3c8a2b017489b8c16844b3214630421380ba337c62a8c2b00fe041c81f411b822e19dc08c911b0236408c67f859f0b4204b405f80c9064e42ec02e8225015217fc37186111a46046488d811b204608942cf85a1025a02fc2ae8551051a33fc19390bb0426145486f851983b6347a112c55b0aa20c9c21c855909da02046c482250f8d145668190fb188e020404c42138236408c67f83272176017428a8bf31ad601fc66c411b864e42ec08b8c7f18ee319433b84cf0102045c6ab8c6a8233046408d80691acd046e08b86770232084c8118cff0b3e16840968023019202c410c82bf00ba046c65390ff18823054662807f020e1464833411b8232046c109902319fe167c2d0812d00460324058821900560afc3018bdb185218547d84c298a3e15442d185a50ab60d0c219834b0a7118560a9807f00ba13146a790a1076e18dc62e8c350d4e09a4083861497b7314c6cc8c288c07305c6cc8c4284270afc08b8c77022e084c633808118d602e402e867718f6420c301411b8232167c2d08bdb025a008c08d8d67843a02c208dc11917b6408c6b38cff0b3e168409680c9057e046c10c85151f6b32ec7d8cc551856366613481072075359e08b867699ff04c488c451585ba0ed404082bf0b3e168409680c9017e408c02e80a90bf617f42ff86f30dea1b8c2f185cd0c2218cc28a8cff1a47310489b8c1499ff167c2d0812d019202fc811805d02a6006401a8c0f04d2407228ac59f0b4204b40649023182e310c28a8ca697b7045c63b811718d6045c1da8081040a02e402e86772149046e19390d28233045c02e859f0b4202bc1d583c50796046c33b8119204604b401480c903b236545ed8d6718a630a40408cfe97b71684057859f023204b401481d91b2a032481181170cee0f145ed84c51a453656881912119a1) (ReplayFast.packedGroup 6 0x63c31b86a70bee04c45fe809b80f602d40f5803d0109023608a8481204615742a885a5010202a40d581ad051a0b0409881fd025e437c04d85cb011a2eec3be80810b3e051c2a49019076e0d9c662826911ad15262ac85490b4a12f405e80b517c62ffc6038bdf04d20d4c46d84ad17e9023604d85a503fa0b042ae8551051a02042cf8cab18362fac6448cd121f601040f2814f031e235c31b83650d4e17dc04645cb988e2f646078bbb016a00ec83f40a980de2ed4040812f0262408c0378bad17362fbc5c98b97040a017c0a3803b0b9602142f886f50bfa02a41db8bc88b9701bc0ed81e121be2ea2242c02b06490dae0378bb08583017c0308c40822f01bc08b82c1173a06ac63642c1822e01bc16081170b460dac0d582d286d70dac1528117213e01bc23f8485034e2ec2242c06f175a167c2d285a1174207e4242451580d209cc07f447f80de3eca1b5c117213e01bc5d481ab19a50c36016832485832ed40d58d1884270cf421a4117822e31dc040821318ca01bc5ce85490ab215442d185a50ab60b4c0d6835318c631cc260835718fa0d342568c75085e13a42658b1a842731bc63282bf18f231bc33b8c6b00c231ec23f85fb0de6191408cc0bd0455045e08b8d41042632cc03e91171a920edc22c8d1900de2ed42a485590b4a06b416083531a76130408c8c8f19ee167c2d28cd503f2077449584ad1a990b0667b806f176a06b4647814f040601842d185a51a8602f481284c50582086482542c199ee02f46478cd5044b077480c42139a92116464f85590aa2168c2d2853109ca320208dc2190a5104661a690d0822f046c2ac85510b46169408b8cbb1b1236042dc853109ca36142648b86822f168c169811b0ab215442d2811702320894662853109ca084a112c1190ab215442d185a5052614c427282131b3e13248748fc684271164640411982320afc0a1807d0b3e168c2d28ccd1b42018422c82930a62286c1348c6100de2f4403285510b42156c07f81050052075c0ed90151b220d341ab842e8233345c68784590b72345c655859f0ab215446898b4c822f168c169811b00de0dac2ec8117174a329c66285ff0b960b048a2411782360dac2ec82210aba154408c828d061a019428a80b1079e0f0c112811682330ee408c811b0442167c2d080670162045c10982a509f214541608a66822f01bc5d481170786145208cc06106d6046c15f814300fa172c5f380b5023202a22ecc06f0b3e16942d08bd119de43dc6d081ad08b207e4652848583ba23aa1b5c06f175a32ac668860d0a29070e2568b74832301840c8411b823608642d081d9004a02c40cbc3cb078a15642a885a30b4a14e40cb411b857e050c03e811b1976337c0308153054a070c1528cbb00c2340c15f814300fa36041b586f50bfa195c23f8d7d00de2efc1ab8065028615442ad910904ca09a48198c5488ff02f41d880a886d701f43128cc08387337c681859f0b4a16840fd8bfd03c202d447581c311f218f437a85fd015211fc6c0411b8ab215442d28485078a180430685cb0236011c30190e485830a940a1845905821bd432b835700ca0afc0a185510ab64424132903306d50b0603e85d882370afc0a1807d00de2e941608fb31792054c872811b0dea195c03382a5028601f403785490ab21694884826501fe00a400e80bf024618a436b86410386076c0ee809517420e6414c84bb0315172e15282bf028601f42cf85a50b4207ec30885cb03c202d4475872311e611641b38cc50152054c87c461180de167c2d08fb316aa2e4a306c2a50b3e01bc2d285a10ab62eb4687845921ca06b40fc8c8911d607945f58047012a04dc1a983572002306c67d8d0b080a2912300c3c5057e050c03785590aa216945d48cd1194e33a403083b708b2439430080470c0706b41a681f909d202541ed851e8c0301bc5d4807d17ce02d405485fb0bfa1bcc37a85ef0c4a02d403e811f035a00145dd80848a3318040544485890a14642ffcca7054a180c6624519890a145603082bf0286145428c82a50c0636341d685fe8c07145402385a70aa216942ad845921ca06b40fc8095073e0d541a4842f224517fe03e8d0f017a02a42fe86f50bb3189409b83d11869146602382bf028601f42d28cd119d2338c05e83b7015243942fd81ad0de607e4341866b012914562d3859f0b4a16840fd83a50a2a0a942e585191a0e36340f0845911d5172e2d281fb0b3e16845f58c0308b223ac5dd81ad21c914662cf85a10706239451d81e122a514562d281fb0b3e15742a885a119a22f9c6748ce308b20e0c47e8a3b155a2eec15d81ad050a27f2242c2bf028601f40378ba517862ea45d68061017a0eb41528153015217f437a86250c7a070c0f08b93026e2e5c1e8c0c302390c36037859f174a2e6c5e88fb3179209a41864117822e33a21b5c459229209a4662430d8b72287a160c55d0aa20a34037859f0b422e945cd8bb51f660daa112c2251a92368415284f9058108962a8855909da11646bc82250c7613e464f42258b3e1684152914514ca33342658da4842701bc2cf85a1176a2efc5e882a509f23ecc533419789d2148208dc62508b201bc8618bb48233180436b86a519d2337c67783b918ce33542dc84590909045e67785590aa233742768ce72221026e04d820b041232ca04dcb4b19a9)))) (q (q (q (ReplayFast.packedGroup 6 0x1fec3e385c30fed1f1e24087fb0b2a1f1a63ec41718eb157c25d4c2b87da400260bc3ed082d1ff633f86008feb17142da47eb895e19dc36747e38b8616d23eac5050a711e8e23c848a8e2f11b41f6841889031fd43ea87eb010201ec60a86d30cb612043d18c750faa1fac24087a3182a1b4c32f865b182e1b9c38b87fd0ae230ac802808100f6106c3dac2f30715120663e87b5182e1bf437387fd0ae21fdc28383db0a6614443f185bb0b7a10f42404c7d8faa1fac60a86d30cbe1c5c61584730622107260bc7d50fd61b3460b4c778d1a1adc257853f080d31d63da82f90715310634684068fab1f543f14c3f87da10723eacc750dce1b343ea82f318ee12ec2478c3e8fab020463a86e70d361c5c3ea87b5087a1b34346807f1882101a3eac7fd00fa02046158c5d0faa11b418b841c98f7161c21c4c798b8e14c263ac7fd0ae2401463a4c778a0a1fda63ac7e30e2e1ff42b88591087a1ed43e3831707d6106a639c18304c531be32c850298db0fac20c4c6b863a130238bc7170fc5319e2b685b48cf711c462146378c6e19ea621c12908cd1c5e62184430e2d318e18b8fd09887310c3da8c630faa11b41f68c65825e119a631c7fd0ae201f404084791816117a630c475082d317623c845e985701f404083df07da30aa62cc07d01022ff462ac3e118a73fb434e4c3f810201fc61f4c438ffa10f42b88c43188f1b9c2c84c4381b6020403f868d0d9a1024620c53f187f140c3fa4c3d8b8e16d261ac0ed083930be25184a1005d30ae23087d4985303bc1304c2384760aaa60dc21902ae074a60bc7f5182b020403f8bfe981f1ba43674c0b98061a72603c4710b69300e374859097ff124c2814bfd87c211825fac0610ce642c481490b7001e06425f9cd750cd92fbe16e8beb86622f9e52f807297c7017c3448fc501f52f7e01c8bdb817201ca5ecce1d099e383a5e8c0cf01fd2f3628783a6979302dc01f838701112f0e73c8e7b07760d2c7384bbf977e0ec41dd8f62977f3dec1d78f66977700ac06580cd06862ed626a84db0ac92ec623a85b4975b09b413a82eb85d60ba42b24ba980fe082c8764ba5a06e06425d0c67d0d3a116a5cec23904b92e6e0198387172f01c45c9d0e1010d2d562f6862f07a92d3603380b0969702cc0198070960f0a940a1811c94cb112c1f5900094c30b5c1944a1f80ce17624fec017066127e67c183bf1efd27d61c3808691b707d42da4805840613247e481908a4f087c29347918052062a3bec40501c5028e05185d48ef70b7c1a14723853e047237dc2cd0b691bde7de818a8deb01cc379d0370c251bae01b80728dc70f0c1a146e189223e9236fc3db0a711b6e189850b1fb612ea36cc5e300ed1ac60f0820100fe1aa400386b08daf01fc0ee81510d610b8e17282e30ac91ace02881f5073a02520e2c0b9040200dc0ee8151038a1acc31f46d58b863ee2368c2cf0b691b2e33284888d9302d401e81eb0d510a2e14581008d8f088c35986488d8b0654360d0290bd601ca145c58705090a0e141855705151aee0ca86b9a15a0cc2359c7ff00e50036040800c8d63080485146a980f641fa353c06120491a9605e83d28baf02042eb436d84060db2350c06319391a5e03f90c88d2b08141154693810244ca344c3b721391a0605e8fba8cff16847e74197815e065a0e3c3af038d01ce02e807280eb017403a407180ba01c208ec07d0239063e030818e811301ec04441c580fe071208fc07d023d048e03e8122865b018c196408580f60212194c06306510cc60318330865f018c197419380c2064a0cac061032903ee02f80fa81f3017c07c40f780be03da1b4c08106d1021e03d8086811701ec04541c980fe07222cac5670b2919f637586de8c3b1bac30e46778dd61ae2337c6f70cf9174637185d08cd71b8c36246698dc61a52305c6e30c15198637991288b931bcc2e446538cc2194a310c6610c41199635986b08cbf1acc350465d8d661a4a32dc6b30d01196636c86d08caf1b64360463d8db219fa31dc6d90d75176e37d85da8c6f1bec36546358cbe1b22319c65f0d5118be32f86888c5b197c33446298d4e1b1a312c6d70d2d173637a85cc8c471bd433246158dea18b22a2c6e10a89176e36d85448033176c00c45d58baa00622e8c5d1003117362e680188b93172400c42bd854a050c10582bc8c27018488946118afa3ff2306c5c31fc516762b3859c897b15a425e42618ada09820d2c06903490ab62d082ac883315ac20c44678b3e119a234c59f08d111ae2cf846a88cb167c232410580ce0412081c067020504060338100897715a425d44c38ad2130a25fc569097d13062b484c0883f15ac20f441b8ad6106a20bc56b082d10762b5841c84bf15b412f42638ada098a12ec56d04b9165e2b385968b37159c2cd42af8b420aba155c5a10555180e0a186768ba701bc2e946018ada3f022ffc0691f2117f60378bc88bf701bc5d645f780de2ed22f8c06f1799176610f90ca8b97019c81e43d180fa0f4207fc06701fd16de28781f88b2b113c2bf85948a9341f431e434380d60d0a240c5b70b210e7e353865c857f083c030814322120afc80e4367a1e218da160c5ad05a50afe31986e30cb1045e1ed839e81531bcc311408da1ca045c811806f011a2efc6a08d0318aa06ac0d682bf00be32ec64b8269029e) (ReplayFast.packedGroup 6 0x5a43a4409f80f6020404f8e0f00d616ac3968536813f01ec03f80811bee14247eb83271be6020403d809f1b5201943968bd909ce1202396c07b010201fc6fb80a1843202c204fc0970142027c040807b0d42132c70d445f8ea2117c857872d0fb30f041e485328e5b11842d987510e4e0dfc22f872d0fb20de2396c07d00f63f5c3f280af07920f1c0e981d5005a05941bd812908ce37846f38de30aaa1cb23f2c37906ee00b41768c4303ad1cee00f80210e57074c05783768e4b133c35044618ea21f943a1880d215e1c9c1bf8095009e08a42d9807d0102141415b87250e763a7460a87330da6197c2308bfd07be10743954e9d825211a2406c7270b6616bc2d585a5010201ec03f850d0a12236c0f987ef1d3a3054369865b071612b478047e58ea21c9c1bf845f012a007c010837b06ee02bc0e987d98e4a1f262d987b78252119c2b182b088bf1d0c39385b3010201ec28685090fde3054369865b07160be43db87e50566117c3cb87a50fb211e44064743856e42d2396c4cf09da120222fc2b7216a1c9c2d9807d010201ec3e487430a0a1cec60a86d30cb6197c1c5845f05e60be4399872b07da105c225872c8f931c9c2d9807d010201ec28685090fde3054369865b0cbe0e2c22f82f305f21f643db83ed082e112c3e450b5900214243a0472585660adc39247a58252425a393c7a50e4e141c857c2b70e851c9e3d282b70e4d1e96284850f0f491da612082848ea31d443b447679b32172a3a8c5b300fa020403d85070a0a1d9c3a88761182a1b4c32d865f07160bcc17c8755216a1d7423083df215d42e62258416a16b16cc3b385050ec23054369865b010201ec283875107160be43aa82f307da42be20b844b0eb142b62be8da4a15714ec28150a9981e1642853c56109d1429611d82ac865b0b5c19650a38792428610c85228d432fac3504f419e823d4c27c8ef0a13b0be4683509b829e083c0c7509787da119a84ac56505c6424e253802ea11f0acc53e4f9b8ae23e6c2dd508985620b227ebc15d1fad421e0b181d899a700d4669452182aa069228fc51f015e14827dac57309223ed42c74cdf899e337a842c54d0a8e10e2841c3e1080d31061f08c408bc317842dd4df380f602046f95081829203e283fc07f02a6173283ec47518d941e601d80e2a08b157c20e500780d601a42c184e888ff02b4035806700ca009c011855b0aa2167c8229007087211fc3df507183d60222834c14f031d419e03580670abe154c21c505d8ac6155c21c505b82a61a9a826c2092099416637c8c4aa0ab1854323479985661e62829c5db0dc9412e24f84bc89d7171c7d944e789d6154c27350498066419a81fc011066140f677481e11e1940ee7da8592a07315c42dd4d638a1e358a7f6c14f1fd940b62da80ad004e40b21b4c2dd06d140ce23685b4a05f1bbc332848aa05b141c1bb4beb802e001c5f5502b892212ba812c5e32047411c194502197e6021a80ec581052a35c280ac0df0819404e035806506bd40468838226a01f01ac03383eb0869401614e8c8f80d201940db4785991e1aaa365c6cb0e051c2e3c2874d01be1c2a7fec06b00d23fee24f84e89fef17a4338914b06513fb610186a68d431a840c84fe383b209041564fdb829e337e108819098c33184079469784364122321c3950c570b841ba45f58186047a009c2a503c217d408e80050026337a2fac62b20c2190c2fa8697000e02127e8c4590245337e1008cde9f9f050406280fa9f930b2c1554fc785de15927e0c057064a10541af45338a6616ac29b4fbb81a610ac0814fb987920bbc1bb4fb58dce1adc2574fb38b4216d27d8c5730b193e461f58f838b0e1592371c35d0dc60d822a0c54104a53dee24984ae9ec73fdc1294e7b89fa409c2dd4e798ae21632738c53f080612ca6d2c29d1ae1368624f84ba9b3f196c35e4d998b0e10ba6cac4930fd613f26c8c47908b53636287809303f53626184831b005d121600e84849b0b15f46b84d8182f607da6bec17b04c52e965d280729af33bc470481e11e2535c62e285968a8b15146b5c65d080d0e9623b83a49abf16cc0fd42138b06084a6adc2bb1f3d355e24984b09aab15841304d4f887e35361f084089a930d942814d4380662fbe1da8bee9a8319743778f949a7f11e422e4d3b8cfa1bfa07bd03901ed058e0b181650ac934de2b281650561348e1bb837d08de1fda174c42b05d20d0a68fc5770b7907460ab81d09a33382401d8e488df31be43724d1787c21172689cfa30b1d343e19a802e99ef019c67b4d0b87e6310a683c4930965340e1c183811b9533fe373868d081133ee6e9810b1b7533de035843099e715fc7f14cef83ba42ca674c4f90dad339e0198383010d337e0f08cde99c701540794cdf810a41748594cdd89be069266cc141018a04723bec0430ef9335610b80b099a702e40384cd18bd201c2304c40500e218240714b5596aa01c2666c5cd0bc9331601a80709983017c81f4cbd80b200ba65dc4a5197316142b245498402088c2a490b299670ef426383309957033c0814ca785523f62652c4ff057206ec1554c9f8a7616ea64ec2c304820aaa64bc3810911323e7cc85ba930f261c15b88f8991325ec15b88ec990b12442584c81891619943814c7f853a16723fdc17b04b91fde1f984668f8f0c4c25d44818902)) (q (ReplayFast.packedGroup 6 0x454463a837b005a008487f844b1235454639380ad1f9611d41b1847912b215c48a88d6b129a127c8d7837b005a00ac01082ed21fe10ec2c880ff0dd246042ab8439124546be285831d097546b63ec91ab856e24f28a8cc9d23560de48a8837aa1e3157c87851ab863a142c64e8e0b015e0df417784baa26f0b0c64e8587226d46a623887b7228a07528d3c5a1005e091c84a5139993a0b0c89c51a585c20dea861c3eb218528d62b885751469468e3ec91a1856e254a63ac50b063a31d425d90f188e60c7420e850b015a158425182ef1f9a0df406483c121e131d6285831d18e9467e07f84388de31bc47ca518d8b4246328cec2b712352c1623c8b04a337141c7d550c3889a430a8ccc115057216fc5398c5ca32f11e458b5195889626ea8c9cfd705551fae249872b09de1faa8bbd1771f9943c623990f1005e0b841d4918b826a10727e6c2b11f9a0ab23ecd18b0f92463c3ec51918aae46028c7c56b0a0e11cc275518d84821fca8c5c7270f91462625181750979461e2828da0a30b11b41f680592307015420e518188f21a7437f8c5d20e341c47fc517f8a261cac8138d1ea2fb0adc48c4e0b9c16074a4d1c99d1356267c4d184791ad545ee27e90272071344e6898f7a981f1cac2778c0e9ad71cac81391628d7b35ac35e5149856e24723e4c7c92292141c3ecc7d906f145e624988ff11b20be411885db0b021a2c20551778aae138a8bac0df0811382e2518e0aa2e715c47e88479087a197c34d87030d5a16ec88c848892770adc49d5171925e0adc4e1516f93da45b615b8956a2d70adc4aa4fab8b423eaa8b2c70322c7144c2bb85baa2931f248a45161856e24ca623c2310dba311a8afc2b71251456e17c8c7692570adc495511d834644728a4d14922b3171c36f5157892639e437386b70d9a12c40f18bfea2ab0adc4ae5153856e24d28a8c0af005a074a8a7c9331fa224fa8a6c43b06bd452e2a3854b09c545262e39111a2220de288bc5110a6537de1e785328f9337dc28485070f9140c60dd8bfe9ce3445c35e458185f2124c1288e71213a10048184295848232741618581052a3f5c14247c98b6607543e450db892215cc86d514588de0dbc09487b708ce158c156821703a6009466a51438ac219fa8a0c585051144fe24f8585223544f64aa913b856e27aa14bc5c3052d44e67eb8768a26f3f5c1498768a26b27cc28989e4a267160c835c33d085d14be1ed852e852f160414b4597a0d6233214bc2970b2d367e1c58d9f096544362b9910ca263244c15b89a49b4b155c6d247b788e21eda7e3c2ed1f8d1cee21e8b0e8e57126428984fc83ab1cac39d81d5025203cc09f5129856e244a891c47102523ecc2a68466a2433f74274511f84820b0c156511d8b0a1da2395c02900561caa88dc1a309d1446628883cf0a5d445e32e840ca22b0bbc254511386ee44461e083c90a6939c62c886e70d6e1a347388406a21f0f041bb510d89de163a884c2e7078e0dda6fbc5a108e237da883c17f03f1441617680d71f7e0df2881c473071e0f0420b83ef07da0df2880c03f0d511d9e3b38430a1ff3e4c20b841905c243ee073802ea1f320fc7d68970a1ef0df41e083a89fa7122c7e9858ca1e311cc18f8c34a1db0a4c14150eb805200ac0ec80af06f943a6015802101e5439e2898b3a94db0acc53650e58462094a6f1c0931bc5438e2b890d2815b009c05650df8abe138a86cc3f5005d43562e58438a1a7037c6264e1d93ba27cc70e89d2a19f068c27350cd8b4230f62b48c3c815b02b41be50c985de0df2862c583085d430e2bf842ea183197435e416582ca055c25e50bf8ae210f46058fd0a17b157c2a9842ea1770c4c6d050b58a861022857c3c90a4941fe373858e98a73f441f0843d18a5387670e8fd0a0f31b9c2c9507185720454156457d893e15f262acc551fa115f62be84e2958b11e45624ff788f22d1a7f2c69b1b213f461f08d909f6b0fdc2b24fa787c22ff47f284069f370fdc07e8c7a9f2331dc3734f01817a44ba3f1c5670fc53a7662e8e1d892631be637869e8bbf177c2064e1b887a103270cc0df10a11fd62b387f49bef04a46fb46f98df21642705c157098137f618984c0862b0c541d44df788ce153461e4df389963e6a607cc0f1f6137a60bf84c29bcf15c47d24de58dce16326f1c17f03f937861a584e69b530acc52e4d63869206ca691c2190a49342e21e89b899bb10f421f883c802708140094ba982862ea2354c0b50d5131ce1e48d22988713bc7da4be381763fda5ecc14917c52eee1e58bba8d6302d435846a587661a921b6c0b906d92e6e061907893eb00f4838480d80c241fa402c1451fa11fce2b58f908fcb052407d47a5816e27d236fc5070dbd1d0e05b8b9a8d270ed4349468980c61a22396c4711d391c9e23687a48a6f11dc6b14461843a337222fc4711a150aa614c8c7283e308547d341d58e76025204fc0510315025e3a8874308c2117c04b90af00f601fc0408df70e4e14340f887ef1bd23054369865b071612b470d409788c201f403d808108be379403f8df71c321d4428485051fae37cc04b80af03a607540ab82a91bd2382c04f85371c39027e040807b0a360f2c70d84810996383a04bc46108be01ec03f80811bee14247eb8df30ea2025c007809f0a56387470d8dfd056e201229bc5b90fe6) (ReplayFast.packedGroup 6 0x5e60bc87c6823b0adc126811d0b8a165449185a102eb1f8c099817485eb1a743479082846f471411ac053027d073e0d384e882f3197c8b241758a0a36947c240e182f2038208ec179014603860948471235211a2051c11d014627143ad856901c1028e08e80a30ed615a44f780e18a0a16ec09984ea8147073c08e817902ea1cbc39980a3132a45144f840a3887a0f842b485050b8e13ac1f1874f06ca45cc3b8876f0ee625c42dd8575022a471c7d3869d05e60bec17a86e90d1e126c7d68409046e08d405180e08e9f10f43a78961133216ec23c81151a82471c841865f05e61c0c8c3916313211cce0bc89890ea626ac1b284791346269c8c385050b760c6c184811522f631d462e82ab0cbe0ae43818ff88e5f26943b2899313da46dc4f4843d0a0a171c2dd9173022a471c34e869b0d1e1ab464b908282eb05e44cf83e1139e263c1b289d513a2273c3af85050b76045409290f10d3e196439589cd230e412c0ba8d888c7b037c6a745bb8a0a3e148a182470492362224dd143097604542478fe11f410f8e099911e823b073c08e916102f20adc48b893f120a0f8c4ae447b867a0d7a1f1c95506ca3f9423c8fd10a0a171c6b5869f129e18f46d082f307120f3c29c4159833a13a208ec179039e04748af82b7121624bc23d88d7046215d421e85910dca3e6437386cd0d1a193c397873311fa0a7c49a85bb0a7e0f8c1f281591c36094c17982fb1882144c24d4c4189fe16f410585d582a2174431f90b28b771a3436e840709320bcc24dc92d230e24c223dc179056e242c21e892f0b42090464e8935037615c423d83df0a7e32e44968513215213fa23dc571087a164415b86e70d1a10240acc0df103504760e7815922520adc21e83e1053e42ac2dd8c4106ca42fc3a388e3046215d460185910dce1a3436e84070812126c24e87490d3a0bec06e85d51a7e116c830847b0239310615b843d146a255c60185910d5e1b9c8cc8c409a7f0adc1f08d3f1f42255a855c2b7087a0f8488f8c9d022a06ec69f8957120e0d947d0869d0d3e300c32c90aaa33310f423c8c97217d44a615b89410ae2434c40e48fb8b0a23ea488c5052095240628284c291f70cf4274415991f624040bc912906ca45f42b884791ad60adc48a89110e5214148c3904b06360c248d0917b18ea05648cc82aa91f705e415b88fa920305e48df48d18c7a1a422ddc3e1087a0adc4688907120208c42ba90bf08f2300c2c886ff0dce16ec27b86dca393047483085d49fab3f542c851c78f8e2ff44cc836513d9471604a813e9a7f10f469f51c387c23e8269fc5711a7d470602681b29f0b3e1433f84bc997315a424f8cb8a28b0d9485f4d3f98161f1e1f08d3e8643061426141cf8a16073c7c287c6839f142c0e78129064245143e3432188ee142c0108091064243da8dfc2b7121946f6573844310e946ee118857504d5451625184a120ce46827c2c56109463f320e7c1cf228a1cb20e7c313039d31d60b28c74994b45ec1554c759f0a46821fec2b71249073e23b850b02f231d465290f70122073c64e84530b120ff403286e2994b128425d43fd88ee142c87b83fd012232948d04a318ae215d42b98a309c170b0c0808282839f382c05581cf23410ff62af856307fa1304092867e82f30c5c0bc51b98ebe46828dbc9ed08f2270a8dac57512c905e63938178a36713a427181a10a49462e4dd8479135905e623a8f3f02f13e1605581d28afb44144d7417982f215f47c280ef136d4416221882e82f311d420e856307de0fc4882826104be3ebc0bc80ab03a63f22882c57d1f0a26da878c9bd131e3e844e74f858afa11d4282918721e212ec2af84a3094210741bd80e701da03bc0178fbf01561d6c3b8874f0eca1d7c3b1852908f2144c1b28f84a1e3141423a918b21e21f64635823b02f20624077867f220a10728d8d17b055946868bd802f232304947e6517b848e092401751519f96467a42cc87f06ca216287bd0f7074d43fe0c284bea1870bc4017457d8e4e15f285dc505097542e617083769fcb0adc4ac4ca58ad2168412384a30ac9240e1f584752171237e15b893e8afb15f418b8475056e3cfc493457d862e15f23fac583234d1b2e36585ba8c2312642898ca51a3d15f62be84750c220adc49990c3123518462be90ff21760adc46f87f5120625641b285c50c2245423fac4750b42142c3fa895891bf0adc4aa873f88a231fa2bec57d21fe42ec23a873f11be0adc48d8f3f87d642e246fd1a1056e11e4481836522a2127c8d88f3f11be144481c917b0dfa14fc7f248df91be127c41184bf1f5a069c374919109c93cb679f8f2d070a381a8d8d11f193a16148c681251fae46b28d1c5850346127c272473f8afa43fc85d84750a160e9c39f8c7d856e24c239fc50b0ae211d423c873f056e31f43728f9922c631d44a6473f8122142c15b873f234612ea8c5c50508ea0e9c25d84c30abe15848c5867e8fc714143f151ad85860904080828ca34711d42af84a3094243ec20e51438976450c26150ffa17646aa7b1cf630b2143361ef8416a1870fac2268416a17711d428290cc98fb164421d8c7c8afb09342be4c758a1642ea2bed1a30fb20d8c3938fcb235a0adc87f90c318ea0de41e4857d124e246c8a8c4791ad6253287fc2b70fb2256c15b91ad0e4e02b423a91a30fb2))) (q (q (ReplayFast.packedGroup 6 0x3dfa396c6f905720ab408a8c0a8df315c437c41ed8e5a117c8af91710e5a44dc4b3872d08be07b41f583fd1f3a454c15b88d710363eb437386e50d9a3e6430888691259259e396913722be1cb422f89c303da0fac4e4883107fa3e744b38fad0dce1b943668f990c222704434c58301fe112c21941ed8e5a117c1fe81ed088610f443441eda2be1cb422f91710e5a44dc1fe852f0ae2457c39681ed08be0adc48588d70462160447e9159126116062c886e70d1a0be42c0840c83db117c4ce843d08be270c24981ed055606ec7eb8c7d1cf21b9c37286cd1f3213fc30885111fc2270263ec4ef1382160c89041ed857207b42d78d37201a31f42888c789a6f0b143ad84ef1382271463c851b016107b60f688be931b466c17c898c83db15c44e2919b131a0be42c886e70dca1adc3378f99213a16f40f685111bee0e32637c29312a91cb68af867d0e5925562e382d287fb457c14a81d51d3a0ff489b856b07d644a423c8f851a6e045415b847912aa2384249857918de06ec15582b90b7e1bf434d8c5d06ca29944824c6f92b2463c482836518de317269bc2ad056234dc15c81bb0ade160c2df86fd056e1b344aa894f226b144c6a74f858ad60fac894847913d625bc2bc8f85022a44d40dd82ab057216fc37e869b18ba0d945328996a26b27ac89d89ef0da6463c32f899706ca31727c2c9eb055a0ac469b82b90376160c89a8f84a27727ac249850306ca44ec4f743fd852a457c1fe513ba31e265a894d15513e53a760ea829522be1c9c68bcd17126538760778e9c9a77112c6364cc3830205cc6268f93060e1072626c173030200ba601c5850346129419b84e8953715c4094867f04c2036c2c886e70d1a464c2044a2ba05e3eb2297c1d50a5e457c33e8a2b153644dc4934a9b94560adc539d137137528ae8b7843d092624d415b8a2a926b24d41f086aa945727244f886910b8e1b7c4cc467d82520ab4158867f0cf91aae4668c4711c519f67eb82cb036116ee8d48c4c8a5f457c8be89aa88b7059c55d4267843e086c27341d581460a540ea8aef128e2d745c082671682459423c876f114228ac21f85bb0d56122a133c1d5052a028c4a38c0322c9075614a81d5127e466489441d5a3320a5454d81d512ba232c4aa849304ce158c2a7824111c219ec49983e10a5e1a748a7836512b2466c4824267852a2574133893307c211e422d81150f8e1a74347863d104914be11885790cf9116e88f82ad11c20ae411885791a763faa133c29508be24920eaca9b23320754120854f045e158c14a91cb056e0a544f5896f092615e433d89c707c211e433e869d08b60d944f7919b132d075654d9199052a075489d82952396028c2498267056e447c08a8c9d0376271c70e87c706ca1a7c4cb865909fe144429789ee84cf0a548e582b709260a54051896f138e15e41f08479239a04543e38a730d3a0ae433e82ab04ce06ec7eb89ef1c3a0d944cb8cc32335473623c82ad05620ae40dd8e1d1f0a0d944f78511132e14be2e385070a5d075609481d4a3970adc4f951c78a0e0ea23b7c23b1f3a1dba2ddc4791f321a642dd8feaa353036c74e51a1a3362d4a8cec2f91ce242728ccc23b22bf2aec33f812f1d3b0a6412f4e0b87ea32ea539c4790f8e29cc7f54a9b852a245c8af829515ca2c0411d8f9d18062b6454d8a0b0edf3274161828f1fae1dbc2c38e0a953715b457c9199022a467415c8c2303762bf48cd8a9b06ca3a728cec11508f215b47f586fd0d3631741b28a9b15fa466e2e3919aa33311e411d856d15f24294158867f057206ec3008feb059a1bf43668afd17fe466c1b28a9aa3270f7c33d5191856e26828b9cfd70365459615b89dca2c30f846234d17856e271a605cc0b1a2d448619e912109cd457e15b89a8a28724fc894c2b713a543c615b899e988f15d462343fd87fa26e27d1c58d1f46355a860c44110f142ae2218866a15306ec2815031856e272a14acfe70529409e15b89d09fc30cf4273476f8482464c3b44295852a1dbc7f04fe596722ad43488ae69fc345244d74fcda2be26f27cec02923210a567f3829492cb26c4495c2b7123d235649589be8537252415b89de852b0a6c3b78f9d052a259415b847911aa15e47e64965852a259423c8fcd8b8a0a74169859d057210ec640cc810b7d3e9e6558103005209247e6479180aa1e427cec927056e26ea14dc29b0ede1cb263ecc7d13891cb68ce89ac853704a433d829b0ac60fb40eac2b1055a3f3401281d519aa0dbc3964f859a9e409c2e04c9f993e13fa306c57f089e18323c2c785091537f623c8b0892cb15e44b24da588f221da6a7c49309fd34de2d08d371f990756238812903aa11a26a0c2b7128934fe19c843099730f247e3837c992f0f5c0584c7586ca0e22348c36505f2420c7d38691022a196481882b098830bac1a147fd85f2420c86084b4853708ec14d87fc81c3013c07940a3988203840514c418146300e11d89a3825219fc85282cb0c0126467ce85909317142c6fe498987ea3eba0bac0d3020504762e28595135d028e08e80a30476402208ec11d0b8a16543b785a102ea26da3f1c36513151dbe11d829b04ba097c097867e8e9f0fd42b2473387820de22ddc5bb0f8d1cbe23c8571087a300c34e86ff0f8e3fe42ddc1150572429224dd0350cd90bee075818904c1) (ReplayFast.packedGroup 6 0x8ec4b0899e83cf075406e816b0482079c1c48493056e243446c91611251079e0ea849301ba05ac120823b0a9e08bc4608969133e15d41c489bd07c2151481382f92336263a06ec16b0492091c2b1829503ce037423a81ed0876106420b80ed07ce110c183871922f50f9e40183e883db05ac0f383e708ae07b41208a35056e24bc355895688af0f9c0f3829522d50f9e0f3816b04760a544f58389236e0f9c4b3883887cf08ec4da40dd83ce05ac11d81d501ba10f489840dd82d609040ea81e7146a0a7c1f38389056e24bc4ab87410e7a244c46e83e108f2311c2c88495092e1b9c372868d0d363e6484184090f8e3fe417e80dd028647221f3c16b0476079c1c491b703aa20e44b389b4871305ac0f6c5630cf5079e0b582410492091c2ab856303ce07b439a845707ce11d434882b7071215c42c886ef0cca1e8c23a87310cf90e2623a849322a6209c4718fad0dce19bc366895b231e241c1b284fd0a22112c2998417079e0bcc1c443e788ae079c1f38443087a0adc40b43e788ae1cd40f3849302d6090411d854f045e0adc1f385710912235c46990d3102512262498571188e122423c83e10ba1122648589310b02466c47e445783da05ac12482470aae158c39c869902d608ec12081e703da1cd439c824908ae22fc46688b508f21c1a22bc1ed0e721cd40f3816b048208ec1248247045e158c22b87c909111c1e3f5902f07fe3eb422587068fd728ac41844898926272487c89f10dce1bbc8c786cd0cca26642448365079e445c27e445788ea115c23c875b0cfb112c33e4457892627244b890f913e215d437387d90d9a1b7422b8bff232a077c78d473983ce05ac11d8739088610f44164747818643ca39cc1e702d608bc11d824109261cd439c857103da09242ab854f0ac603fc3a387b48e7325c42ba87388e8f124c21c833d14621ce423c899d138227144c68c428e7327244d590f907c2414a39ac45f03d91a6623a86918876403c33ec419082e03b41f4c307005d07b60f3816b0ac619ec0f682b7123614bc4b1892687cf24d448c41ed82d608ec2b1867b231609040f391b5220a1ed20f3c3e903da079c0ea8475092605ac1208295056e23843a2893312ba11e42bc8a65120a0d946b58e7b07ce253a1f4c16b04760a540f689c7048225bc3b581e703aa11d424989f308f215e4532899706ca35ac4f28e7b07cf144469d824d8492091c2b080ed005e0cfc097917683db1c9c0ea41e7852a249414a816b04760adc4dc416b83ce07b449d8691226e0934348867d0926079c39381ed1f3a0adc39a8739125223644a0857504621a6462586e70dca1adc36686dd0caa0f9c1f4816b06ca23fc8c791aa8d331cdc1f584750ad6168427789390b06112c2b28c6d082e129407691a68d23079c48e82b703d919f60f681e7052a237a1fec4a52125045e2838311022d09360f681e7127609340ea81ed03ce0adc34c424d8cfa124c0ea81ed03ce45248df824d056e3f341f09137188e23620acc4a702b107b60f3869103da38744e741ed8d2211d42b583fd03da079c7ce85a1112a1d7c39389bd10d210ec4d783eb18da105c07682f30e8e273453287eb06ca263a434c69103ce22540f683fd0ae23e744d783eb226e164437386e50d9a3e6430888691399225670e869183da0ff42b881e70d22273c5708895134616ec59b469183da079c8af899f0d2225862208832905704a4156469183ce07b41fe85710b221b9c34689d10b8e1b7c4c782f90d22101c8c989bc8d6b110444b4699921a110440e467f867a129427444b385e643321fec1e716da0ff40f3882b13aa11d4249843b03ce03bc130871718da106420f81670cfe0f7c179811509661ad434c8b031f420c4455a482b87fa07b40f38ae70feb110444d43fd83ce2db40f383fd1c3a27523a4c30b08390ff61fe845503ce3f944ea856d23362dc21fec1e713aa268c59c41ed83ce0a544e981e7052a0754077826108ea1f9c7ce8cc283cf0ff40f6843d088610ec0f382b70a5e3e742d08705102e15ac23a83eb18da105c07682f3188620843a3c583212914be221881883db07b41fe89630a5e45b40f3452f83da0ff44b1852e8d57164431fc479205d174640b8a2b11a514be0f381ed07fa457c29787f5056e209c89b87490e8e124c47186ab1f5a0f9c1f486e70dca1adc366865502d60d94532890682d7124c14f84fd17fe06ec10682ab057246ec0a990b30c7e349c2e8904d02d613bc64247f583ce0adc49341e787fa457c0f38443107207b44b083fd22be079c221843d08763e748828707905a1c1c2b5847507d631b4532841701da20ac179830706ca1fac3fa883692c30ff40f3844322be20fa0f3c1ed07fa457c0f389b512c225ac41c445d87c211724b5c47912cf40bc7d6913712d5117637386e50d363e64838845c92c3457c4f681e783ce07b41fe915f1022259c4dd88c912c2463c45c836523021ba47d69137116926ee8af88cc92cf079c8af88bc83cf07b41fe81e712c711e43e4c5710f6b40bc2c841e7a2be29cc3e48475092607b41fe915f12c60fac87c86e70cde1b344f8918f13320d94281919503ce1ed420b4963a2be26ea3e4c1ed07fa457c29787c912c344dc496896312da1a448ac8960925b11e43f1d02f1f291f260f6852f08f2457c14a84531b2626dc8cd87c90fc6)) (q (ReplayFast.packedGroup 6 0x386c15982f30f1642ec8cd87d105f21e7a23fc5470aaa11fc22f84710ba20acc3ca85c720591d7e1f984388e271c4c3bc806900ca1cde14981b68e2701ac0348065191e1c4c1ae81b305e60a643af8ac50fc228d43f382b718861cdc0bf87de8e27323c51a87e7158a1f842b987c300d2019421d844b0e261ec40d9816705321d7c06f82311ec52b163e19067200d2a6e2b0855305112a5e11c8aba94e733340394a358f86113c67b4a2b99fe1632502cd4f02ce06ec0fc49f58a1231e24f9c50d208a13024ebc3171b41270610c81631fc526f61d78be28233081c08c467d812619f2244c4710911045e23981169377142c63549a3816a27d22ddc4710b7525862868960934311b460b43a3818e04021d0c3a30b660e8235cc4cf0d72337a4cec4bb231236224cbc23f04bd26460b384b4931f091412185851ffa127c6018d8921fe1cb24c6ce451b66041c734498988f23faa4b7c0b912dd200e396880292e31474299496f876e2ea24b5c5550aae03624b4c4a1061e12ea009c0b50025259e26e856492cb0f8420549638b0a13a24b0c4a302ee12f20b2c16503b1257602b80f292af465c585493b805e04948d8486987ea0bc23a7c5870e9d06260c4886885eb0bd47e84501837a140249cc2750ac924de1b2917e926b141425e492f9dda3c3c0f08e049253167c494492b92563b946ff81e51d4524ae49581dd03d637e2495cdeb03c23a7a494c72d122516ee09385ba92270fcc7c1490b9d5638140f58f0e8f4b00fc3d2490582ae075a47fc23b04bd0a565858295165523f6170802e91c70adc15988ec91c30ad415988cc91bf030407c4845887a211246ec3b7177d0dd6176837491b3040414448d38ad2234c2b4880313111d1e10582a50e8d235e10f852891a708e47c1428b85160a0a44ac3fb08e217442338377024e3efa434cfaf0e8221a243dc5850e5a1592434c0e504bd20c61f685d0904f0a2440cc0d30ac9204e7878eab03ba3bb2401c5871f691fae25e85610942128c130876f81ca00ba3a0c23d047e00ba396c2430e591cf67cd8ff30fe51cee02990d68e7309b42b247358852108c2b2473187e61742396c245005d1cae2b889908bc315c42f04719958a2b1a235c12708d51c1e2c383f7048a1592355c4751f2600bc07384188b83170468f8b4908f22d921d2c09307491a666d288788d23032c06685648cfb11dc5e645d188e211922ddc3fb08cd16062b98b26899b13342ed4545858a02c227dc9090882206227bc571165d125e2b885751471125627789e287d306ec1f44489825211aa22bc555082d0fa61b1850287cf124c27e429586ca2a8a0f6ca310b19079e1f08b0882f3313412e416b92b205a44f740dd87c22422051c17901ba028c0b5893703ce40c423a843b01de31b458741e782f20374051816b052a2d7456e8441112105e606e80a302d624dc0f380dd014605ac49b90311c3a0374051816b126e05e40f3c23b206105e606e816b014624dc81880dd02d6028c56e817916660a545ae8b5f0ae216ec44841798146037414a816b16ba2d7c56e893703da40c20b5c0dd052a028c0b58b7902f2110c44e4179814603740b5894302f2079c11d8e1c83cf028c14a80dd02d62de45bd8aeb1286079c051829501ba05ac5bc8b7b15d6250c0bc81ed84762a6a0f3cb3d0e5e05e615b89d882d705e42ab856308ae079c23a816b087631b420b900f01da0c1c8bd416b8912028c0bc823b02d603740f641e7814605e411d822f02d6037414d848907d223541f3847907c2079a244c45f08af03740518179047625920f3c5710b2242fc37386e50d9a1b747cc84fb09ee327a0bcc1e7014605ac06e8457014603740b581790e4e079c0f6c8d512c60a6a0f3ce1d02f305e489b817908be05ac06e80a303ce0a6c1f488d508f215c439683e683cf05e422f816b01ba028c0f68489092a2b4c21e81e6892b15b4397886d1f5a1ba48c0836515da466c54b41e79f3a028c0bc845f01ba05ac0f386e703da122436686e51f32184459d858301fe12541ef8fb6892b028c0bc845f01ba2b4c0b581e70dce1a348d48408891305ac2ba80a301ba05e422f8af1168616ec45141799f3a03740518489092a1dbc64e8fd705362c1488f91ad0b0a045446a892b134205e44eb449581ba028c4b28489014603740b58247052a07b42298fa716422c1474184951fd61bfc37481e71f5a1cbc4364495857209a46118fd71dc1122605180dd1346259222bc443103e0adc41a43e9887a0f9e8c8890e8713110c436424d888621ea123c73b159107b65028a170e5e28b20f3ca171f5a22220eac4751a7505ae05180dd052a251c8b2823b1c3a075206ec16b047603740f3893b139d079e06e816b0492091c2b181e708ea07b421d8419082e03b412682b70e6e0fa2126c1e702d6158c23a81ed08761064076841701ba08ec1238307237107b61f381ed03ce11d424980dd02d609042b18389056e1cdc46c8929128215d42c886e7123a1b3449e918f11fe0d9439584fd12721444225824d08310f9e0f681e701ba05ac120823b0492155c2b188c112d215d41c485910dce1b344d789bd13a2463c4c7915106ca2ffc0ef844b1e3507b614a80dd02d608ec8a141e783ce075406e816b0482153c1c482b7121a2364494857507c245e48cd893c83cf079c0ea80dd02d6) (ReplayFast.packedGroup 6 0x2d52665cd6d0802309a65bccb70992132c6bb4cb79996131c65b5007a0da0f4a7fec39122113fe600a83289fe7068c0db4feb867a44fa718c1e503c238c27f2c5570ac2138a7f1c561097d3f8681e8e029fb706ac2744fcd8aae429a35dcdbf095a372a344c2690d75192e344864b10093ede016802b04953ed628584ba9f4f11cc18e904513753e760bd81f89cf7159c2b5856d13de39ec57e4f8387962d327b9c54b0a8e0cf488d4e9f89de229a66ec49513b525be05d80b91a09064e0a781928dc304a488f440192de15a47b9840519ba037c7c1843d11223dcc4b7840519ba037c7c1843d0802221421d8e9f0dc2224a200cf7312de10142008cdd01be3e0c2b8877120fd3e0e2b38883115e10ec7c14f8780ea3e1652f870c9f07151c2a68e4f1aa610ba7b4c0bd044533762b3856d19ba274c2b6843b0ad211044178f6910693dce2b3856b0ada3dcc41689a91efb110c4cf4f7392de10ec2b485670ad63dcc433886d10e63a7c370886e9ee725bc0868d3112de2f2c0d6825119411b8612886e09ed315b42b3883d1d3e310c41b4f638422080c68a4ee1829e080c0c84ed594be01d274ec3950649354e1a28d6098e302dc3868383204126e605d90fc92df10ec4dc85670ada3a7c1c4896f1dc2282e2b3856b15f925be74e843b1d3e0e242d485af0a7214c410c821f043a153c155843b07b616c42a3854d085e10cc1a683452212119480d873701fe02fc4b78bb31a7233d408680b90c1125be5058405196a01844b74a0b8ace15ac5058b010576293a4b7cbb71aba33e466b8d5312de31c274ec43b1daa3a7405843898ad20e24220843d1dca13bc44843898ad215ac7ac84ef07122b727accadf088621ba770cee113dd3b9621e844111251ad621e86b49dc3159c73d4edd8ad215ac76dcaed09de2bd276ac5470a9a019c03584349d3f151c2a6906a9373159c2b5856d1d3e26e456780df11053a8e0cf81b69d3f3a7c220843d10f13a7e2b590ab158d3a762a3854d1d170ce42174e7b81be22ba73cc51d2195393e2d485af0a71392e28e85308c7f010c31f46998d32221271bc29912a9387614e82d2976315ac5d84dff8d2200ba6fcc56b0512209c3f981009bef1bb42c74df382c6074a6f5cc771bc936e60e682b0809f013c87d4da582fe368628684bc9ad711cc18e84169007200c0174d3787e60dd267fc033228d2b1605c8ac4999b00b4012801f1949330e2b5859f2065327e23c90388f7b11d43de4c7d808e0252636c051012931ae02b84169847142c2614c1788ea1072605c21921951aee265820f0d752fd603f807d1d152f8e2c181590cfe00ba5e6c3bd0e492efe059807297530a4c0d181b0972f11cc20f4b7196e23b6c7b484cf1f0d2dc65b88ed5098e3b725b8c4cb09923daa35cc3bd029e0b5c35c4b65843e14925a4c0c501f12cde0f08201044505b6159816c96170b741da833096070f0485c4ae191920acc47a454982a207742a44ac989f21ac2112c07f04020892562c201045517e631685f8946b033c0804a05809203ca49fc3c705ce0d0a353c4c91fb618e431a84f0802f2fd41988011002e1a9a46fc50518f1205e2d581f8901f14240fc47f9818e040a370c5730dc11f9e05c86c6861b0164186818a8fc30eb41e947df87d6112c21747d780b2062a3e8c4e7069a06da3e6c0ef1fe91f2e2af84668f871f0c40e843d102d1f2648b893f087e20923e1c4430882243227dc4fb12491a8e241811f209e1a8a3dfc47307511ef67c984168f6b060c54b47b18b8e244429c853109860f14294821d0f5b0d4c0d947a9a15a0a7480e879f8bfe06c23ccc28f1fe91e5605e83b120311e2e249863b0cb22814258478980b223f2275c50909d51de61db83b1077e3df23bbc4cf09923cda3b8c6b70d1a12d4128840a8ec7072c051475b827616d200cc67500311d5e05e822707a618bc326474d8292237a38fc3bb14c11c4610a80b08e1b0ed437cc2dd06511a2e1c28b968c1300d4304463f85ae101417f44cd88da425a23fc4cd0c7e1d5c3e6847f0e2610ec3e4447f8b1611fc22983ed0e9918fe3e580ab1ae20a743e544cd899a1f343888ff10dce1a3431f87570d1611fc38b87a90e1a037c159840907be1d6a345c06b00d2019c0328f731dc23a0c6dc8e4f0bc21be434583bd065e03040a381070ce23f0c07c47118ef2133231fc7cd0046006c07980ab0e2618fc23f90050eae1f2c388871f0eee1dc43b1471f80d2019c38882b9051a090438f47118ee21be231fc3ed0e9a1d5a055c0ab0e221c4c31f856f0f6902ae055863f0ef31c4c3b8c4430e191d8e03480671dc209a4741475b8cf61e22390c2b70e411c4638880ab0e3e02ac23f85550cf51d3633d871f85661e22388c0ab0ead1a2e2678df28c7f02ac266d0050f9511fe38987cd08f21efa22ec317217502ae055844b19ed02ae67b85830b0e15fc2b780ab0ff21dac3c082310e26203c3dc806b00d2008c00d871b01e61e6422e845f0fb5117606f84790c7a0f8471b8e4b099a1a2a055c43b0b06161c2b785570e2611fc3a987710ec61644055845f0eb611e422e40ab8b221b9432a87710e9602ac03582c90e9a08cc15d872b04d613242678f5888ff15bc21d87130b2211fc38886e70d1a18fc3de863d0e3d1c462b7843b0b221b9c34685530a8e1eb43eb871101be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e2001c0031ba20d346d383451b9600e41a5812319f636ec05f8dd5029203e47e1913a8007375489f81231b7605241d89131024636ec10580bf100a03e40018cc0900b03ec13281231b7633ec1a38dc71b9600e40e486939b8218c61348fce8393082c2ff8dc300fe451a07dc12301f63f0c2f480a11b4e37140e48cfb068e0d9e5ef8dca839344dc03b418f97b6001c0c740fb824636ec07d81491ba903ee0918dbb017e03ea001cfc3000633420a9c269031d048e10580bf0056033c6de807d039227045ec8dd9043e086410e8dc51b92370c6e09137054a01841b381231b9a37543498dcf100a0edc820412383922f646ec821d1b82048c10c8dc302a6082c86b8190824707245ec8dd9043a370403080cf1b7a087c6e482191b860a946e29137138202bc03e820b017e00ac3188d27209e048c85b436783922f646ec821d1b8208646e181531b8a44dc10f8dc9015e033c6de80d301a2082c5ea8bd3098a2ed46e68ba506ce06425eccdc517b2369c02e80cf1b7a44dc4e0807d0416424c50c9075226e418a5ecc0cf1b7a07245ec8dc10436372410a8dc3054a44dc2a481a91b7d2f6689b89c1019e36f403e8dd5077e2f646d38641226e3fb481b49fd93fa337a5ecc9c1201e375a4e0c0cf20d907260e4864ba29e3722270c0a1219a369a0e4c0cf1b7a034405f802905720724270906113820f243258dd4974b050c10580bf00560a9482d812382460ed422a837d1b9d27060678dbd0056034406984e120c20ae405f80291baa259c325cdcf100a0a94325496786fa0ddc23784668d2731cc6b344e1839219e40678dbd028613846e0806100fa082c011908d0a3119e6011913f01620f146e841c9819e36f40a182b901a202fc01180291bb2072489f80b11ba20f0c1e08dcd1baa373c22c89670cf21a4c325c64b1b85259e89f8dd11baa0f046e7845920c2047a0e4cdd909c237040e486418992375a0e4c0cf1b7a050c15c84e11b820184068820b0052192c6e18153054a19040e484f91b9e416c015802307560ecc1bb8c971ba1190603e820b017e190483b906121de048c1de83b908aa37347e58dce8c970ab40ec44e1a12a034c068802917aa2f4c0d2864b1b9a136626c84e10ac9192e06980d1005206940678dbd04160cb46d390cd174a2f4c5ea84d7065a369c6ec83bd098a01f4896429f8fca3752105c20b20aa3762140c29f01f5082e87d81ff017e00a432583cb079237346ea8dcf0416069413282811b761f9414fcfc50e190a0601490fb03fe082c0d28bd517a6033c069828104fa37244e091488417192c1e58dcd0792373c16e8dd521f6029c05f802b003a008c5ea8bd3098a0cc4336904f04160a7c8bd880509ae035c6de420b8c9613141e48dcf1baa0f2c6e690fb03fe02fc01481d91b86082c6e482c90d2e09945ec8dba8c9707fc014864b03b2370c1008dc48c9707fc01190fb005600745ea8bd322f6192c29484d789ae259a325c02b053e43ec0ff80bf07f6035c1be8dbd1b9e14a426284df1b9a192c6ea514f8596371a829c14b20a609c46e451498416370a8a1c3af14c124e612280d3127144fe05d9130a1f743ec6e0509b84d2426a89dc5e900e9403e108900ea26f02e4898c0a11b4d44a61d89146a0f71984322907aa2430ef41d98dcd22370d2c6e85117865a369a866c0b91b8941ee1158dc4a0ab081c6e24f838176451a6e9c4df1acf0f2c1a146bb843a0f2c29140a1865a0282344c21d1f050cb60d58dc6814302846e9832d069e373231cc0bd0fc10cb66e08dd7099602846e983551b960b5c6ea83bb066219cc814904d1b86445c6e381ad1b7e43346e240a1a22e37046eb80652236372c0508dd1078a1aec6e682d7065a370c66a82191b922d346ea8dbb07761a22196cdc11bae1aec6e684cb2236372c82686390cea0cb235dc0a1069a3742050d11b222e375c6b38dcd0142370c6e08dd71b8a02f483d81530412372c6df86bb008a0774895905502dd445e88b911b86aa374c6eb8353069237446b38dcca22f375c6e08dd920f636fc35d86a681430f2c03280a0a19b08640328c0b1ba2433405851059b7609f46e4481981a2206285fc149028a42fa87fc3b31ba140de83d8dbe832b40dc0ca50fb8406371287cd0b31b9932f61718cbca1bb371c1398dbaa19b053c10180bd079237548668dcea1af132c6eb50cd81020ebc031870d0ce642c481490b7031e05240a28265217f36ec5e88dbca17300dc85550b387763752855c0bb00e5359e03290b305ba373c85c90ab079242fc2658d671b8142fe1d7832ea17337648358dc4a1670ebc19490aba1621a1c1d78dd5090e3714853c0bd07a9425e8358dd6a12b09cc6e3505b80fe416a5e6c21117992c0e1c78b02a1270efc6ea500f8992003c807507b835a371a838c14b1ba941b66de8ba5828a3752007c003001e2e925fccdbb19f62fe2835c119098e0ebc32490b1065d419e0d38dc6a0a703fc0678dbd02863f3e1658dc899b33f3c83d8cd88b8316f42b885c0a08b11042218adc949f293c21f8a76a07b14247ce5039884a10842b250338a4206e27cacf9514591f263e187c8a063161c219502f909a0acc41a502d805a058449a8324a04f0b5c65950219b4635cc2678cc6a03701641924e9d80a615a42b582e11d391f861c087e0a01f084486e4b558176) (ReplayFast.packedGroup 6 0x59c86d48d38472234a47bc2b311ed1b7611986dc921f0ebc1e945f9807e0bfc2fc808689af037c48743bd80c60ef2125c1a309ba135c7ff824a938327bc1598a8e933b03b420a90c293230c4c611498da062366407e8d0e8753096c67143a1875211bc1be83a08c13030c304496ba1560ebc812486b80aa014409f480597ce1c323f2c0cd21b11f8608d88d705551e1625d84a121ed1ce62848cc28c8711e43c245dd8792190a1ded027077a177237ccc2f097d150635b864f0a8212c236bcb4321ce2cf22e7c2c3223e033c2e74321933a46246178d8906411b1e2e385090a711a867f190088d27355425f468385f212ba33cca9700aa1e62325c33d219d19062b88b38881314f4204463182f62a5a305c50f03f9175e2eb844108862b1a302cee51eb101de03b8e011bda07746fd45ab8b560b4a2ebcb17087e2b3a28cca5b056626da26cc4d9110513864c684e11c5204346d644e1821604246d544d989b2430443544d9887a219a267c5550ac60a1a230c07b0402078480c400580d2001220dc311172d0e9618b841b0abe42ea1cfc50d09810d9e2e38c668683154c2aa8c62865b182c07142bd84c20bcc4c8429f8a12171c5d84281856a25ea105c50f0145072628783a4831f15842a98284825714340bf904a81f70ec40a5866081f301941aa86aa81430e548d2407780ee3b9c0f28ea480ef07ac0f08ea0802f0e4404a8021221d003e02988fc800b055465e4003800603e46ea400380ee370c00180fb1b9a01ac6e280051b82080c0508da7226e017400b90b70102373c1e380b10432376409584c5001d04ae0028dc10c82120203bc0031b8a00146e082030142369c89b805d00fe41ea00bc0a11b4e37140028dc1002e37443ff81231b9603ec6e6834700ed048e01c90aa802f000c07d8dcd00d637140028dc1040602846d3913700ba0f0c00b80b10432370c03f812b216e1ffc091412b802e03ec6e6806b078602c410f90711b91005e6ec80fb1b9a37140028dc10142369c89b834b00ee192483140039baa37140028dc1040644dc0508da7000604ac00b8dc901f6373403583b1077e0edc6e88dd91b9e087c646412b81f637346ea83b12235000e07d8dcd00d602846d38dc5000a370400180ff04ca37541d883bf076e37446ec8dcf191a08646e1861320a2178c091cbdf068a372a07dd0b3000a370486b8dc5040602846d391370d4100c602e906e800b001410e8dd91b8a03ec6e883b3042a370c03f821b1b9207fc03491370142369c0918dbf02aa425c6e68dd50142369c02e8003029644a433080310d06063a091c03703ba1b1a07dc005042a370c10e8dd91b8a44dc0508da720ce36fc36b827b09f219246e787ff16060d9a002c069000a37446468dcf024603ec6e64123800a3744034916681f737540028dd100d2375c6e280a11b4e02c41e28dd9098e081c2eb80f98416371a002c0691b8a02846d38dd7016203e40918dcd20d6376409583c9034a37546e7826501f64374140870d000a19d42f690aa81f302846d38dd71b8a44dc001829f1b9a137c1e383411bb237546e781a3033a040c0e480f8853f13140508da71b8a44dc8358dd90792373c195867320ea2b141168dc303b63f5a13dc2012255082e82981c9829236ea0c9c193006e1b020c7c02f05be0b9c6e587e11b9d04ae6ec83c91b9e375416e808100c644fc1d5815d1b86080482180fb217d048e6e2913707960f1c6ec8dcf024605540ae8dbf19d2370a091c3c71b9e37541e58dd9226e000c0d280fb01f2445a07dc1490296441207cc05d0102081c1d58f01228e340c01882df1f7d03560af827b034901de101913700061ffc6938077031e33ec04cc26501fd005e6dd814717f1004608080ff084610a439c4003800637348598dd5002e000c6e680bf024636ec3f286170cea05241058dc5065244dc0088098802f005c6e081231b7605240018dcd041609946e28dc7226e06ac0d38da71b7e00dc03985ed0392451c33a84c5207d005e6e29137024636ec0a480031b9a03546de820b005600a400b84cf1bb203e403f80811b86373c10c83c903b204ac1be40f9824636ec10581491b8e02fc318809881ab0a7c6ec81231b76050403e80031b9a017c1058dc5226e03ec302867501aa0f2437c8dce81ab371406a80230161035689b829f1bb203546e081231b76000c6e6821f043237246e18269216603e214fc4e1000637341de80d51b82133c0918dbb028201f402f820b14321814814867513f9035627080fb024636ec0a0807d0006373410580d51bb2371c0d58dd71b4e131c89640d580fa048c6dd81410416017c06a80fb0a323f0c05f8029043a0694132829e81f7000c87c40f9824636ec03e81410416017c50c839f0579035608a80030246008c06a821d211a048c001811501aa087433c84c5024636ec0a0807d000637341058dc7035644b46d340d592d63f94271855f01b1000e0918dbb00be082c5ea8bd3000603e407d8dc101aa36f403e814120f6000c07d8dc10342008c89f80b10786374206ac0d501ae136207dc0fb024636ec134864a81f303e46d380fb024636ec2308dc904d20cb46e0446181f2369c1d580230162087c6ec834d21fd03e607d8265024636ec01480f919f644846e38dd908c21a4a07cc0f9013a01da07cc0bf014a048c6dd85e30c1e)) (q (ReplayFast.packedGroup 6 0x28c6264c8da1a60acc633cb470dc22a0a0dac519052606d2244c3630911313615a8a828a33192c2778519164530d623a85630e120c6461a4519852616140d18c03139e2f2428c4bf3962a110c440482b85d60d72074c0e9005d1cbe2af84e48c972d6c325879901de2bb45bf8bf314f60b0c397882b167d2fce31882b5128926760938bf28c97276c3258b750ae6227c2218b1d0b0e0a4c4ce8aed1dba11d41f5844b1e7e34ac18c83070d560acc0b18c9d14f5267615990d314f61b8459f464b93b62f244ce41b5834619fc2c28f7311f60cf432585590ac2129c0c78b65078a3e6c7df8079036a1edc1ad4c2f8ad6167c8c286f69817039c00d4be392fa0ad44614bc985860a4c88e49cf84721e644da80c70511209e41388d891f7068c47d49b58dd22a5a4cec2b314f526362d98416847708ec14c87fa92770a646be492982c6075a47ec8c70145234e328841890f73cdc7048f4517923cba38bc4750e2e10641f888089033080475d4809825a04fa401c0ef0f31006e00d880287f7006c1fd43f980360fe23a7c01b0e9d1fc600d89ce8fd7006c63347e5803633023edc01b1369176600d85d88dbf006c36f47d58036267237cc01b0df11ef600d87e487fb006c1fe47b980362632007c01b001d1ede00d8cbc8f13006c3c44781803645a23bfc01b10f51dd600d8c2e809f006c027476f80361ef23b5c01b17c51d7e00d8e788ea7006c605474b803632923a2c01b21951d0600d8c8c8643006c190473d803624ea396c01b0fd51ca600d88fc8e43006c49441898036062238dc01b11a5151600d85448d57006c355471380361cf2385c01b0e811c2600d872c8e0b006c64b46e98036313235ec01b22f51abe00d8d888d5b006c66a465d80363eba058c01b016100be00d802e8ca3006c7c9453d84e2041223fc01b0a6e323433e430b8a7e1a0a0bcc2f9134a14ec29e86bd095d02b68ad8de4815711048ad907880d7006c0bc406980361edc33d81cd07f1019e1858ac480cb006c075876e804f2064080401ba00a006a011c2d705fd006e0348065036e01a403281b30526059c00d8781004e370401140278e3637043b5806b00ce10ec6dd87b901be4394328865d1a9a1f6c055875f08fd006e6e0801b004636ec21d8293079e1c4c24686ad0d5e1a3437485910a7a15d43a5870922ea1dd200dcdc1003500962e387d480371d1403580650036323c149874b0aea1fc4373868d202610ec6dd87530156114c01282f306b500960358067080e0f7c21c401b803601a40328737004a1b1c3bf4025991e0a4c390401b80d6019400d835e804733dc23f401b8e8a15d43f886e70c9e01ac0348065004e008c00d80251b761c141ad81b3036e0c940b3818b0752024c0e484770566439409f870b025202b2382cdbb0e8a15d43f886e70c9e01a403281b302ce05fc87282b70e52037c38247f180d601948a685908e8b1d1440487f08e8b37043b5806900ca06cc0bf82b70e8920266e084ab101201ac032802506b636f436387d69b8301a40328299036d30fe0778c290ac6305a236c46d187d36fe0778daa9b7b01a403281b28c17024c3054dbb889611fa415c23b105536b60778c170ac6097a11ac0570469085e10b8c069b5711d420f4da7a02e07e24d7d18b135d2cd615988e695bf2cd48418ade90073e4c20e474f8e9e200a26cc5d709b10fee2cf856507f30fec1fc802e88131a342044d6b9f2e2cb23cac1490f292e960838ba49acf0f241bb4bf387f603625e4d14317e62f226aac0b920222f7a27ec38109f9348e03280491bfd343e02683249a073d4c3bb8ed099f7000c71e81e11c8133ce718800296e72c0421f8b7299d337c476081e11d79337e7e289c297a72f4c5c7436986d2442c3864cc18a1a33044b08d8899a30be473886828c570f2431549bb9ad6157c4dd4cc3887a3532660c4bb185e061c2614c6782e205f40174c6396de10fc57e4c078aae153c2ae8563210d2fe6068810297cf15842ab855d0ac6058c80b915d09c9173e2b88b0c89a715dc2694245848a173a350c1830d41054e1078152966f02d459b47b18a0a1ec244ac0291129004e0a1801286d30ed41b44bbf8a1e378a39cc5c70e711aee26f86ba8e9311cc3a44a0b9dba282a5a4c033177d19fe2c1867e958f0f2469149ed82121d32388c0690e2127ae28481fc93d315442ac851f09d20f2c2cf8fcb16ca0232413c245104d225600e889493c302e45f749138b3e244a2c0c5710b01276681981b6939f01547f749c382822d224dac0ed01ce0ff24d2c2f9087a37aa4c9cf910b25231e2848bb09073028c2878faa8ecb171467941bf837e27a236fc9f5158e1b1a0dfc1bf13691b2e0ab915c837f273c30689eb037e110c41c41bf8c1a27ac46385090b8e273c3b28be713b227d436386df078a264c4f685710d9611e44e1859f0e721cc423889a522122c0c2da80b1037e0be46a8851d196a358426589e097cf18344f588c70a12171c4e7856913da15c4365847913861dee2cf8c0686c30d843bd835e8d9727d43638511079e1b2a4c0c1a321d9231e46382b5014626025ecc50d220d2f560d285ff05552f4e5c2851317112e9603d805d01664122269c4990a26134a5cbc50902fe244408d9106967304f46334ac7878a45a44aa4313862642ea562c473082d069610d81a493fb) (ReplayFast.packedGroup 6 0x11d422e83170976157c49b877485f70d9c28282fb0625192e0c1872c86270c4c1b385050146162c32587c9064200ac44a82b7056a06fc4b9897512f245144bd464b86ce028c074864b1462237c2888025079e164439585590dde0aec332848d1911156605184f686270d9c23b83130ab22b7a1b3c0a306ce2d1c5b388b486cf2d1c5b2843b06ce028c325871701de2bd449a4b6581462d1c3258b7116ce2d925b8c0a301d213dc5b3c299130d2d1e3258b4701462d9c4a482b514fd2d9e2778820968f192c30280a301d245645a382991c6e148480f82c918fa07fc10f853306ae0d4c4978e051e1e440479546058c0a13bc14d4b47968e2d965b282bb05ea13bc122897c96cb1cac17a84ef0a2609140df4b4781d213da593d10916060d72454cb67088622a214dd04505352bd627782f48a4306e40db8521043a086c64748e9856e0acc47447179b5608a438b498781de36b412f88e186320c1c38548b591c2261a27bc4f7056a0acc45a47df8b060cf43ef4adf8a0a30f24c0c98d030205cc4c04a9f856e06fa543c3f30b76467a507c3f5085d27ee3de842e93cf158c21749e3944a10f4506498d84ba098c075870a93030194385825e8c97028c07487d10c9614cc4c08c2f069a06840d98905059608824c0c4e70a660684617495f98d6146c63c47d192aa0b2428e81a10fa225c249ac24517c523d62d682c10bb214e238dc4ad0e3523be617853286cf0f6c18881171856263217dc1830e5a24d42b082fa824338dc2e38c7902420d9a468c575141d233e468838a8e0f0b3c39e42f585ea1c1a464c93d056a29d2462c96d056627ea449c9e71191048609085388f6b0ad4526471b84a2177a27bc95f056e233a25fc0df0882164412986e7095a1a3480a426f928a0ad453d424585660adc4774163837209bc0d940e982c6091418b80e9112612fc2618ade81d3060c07444bf912609140b1831709862a1a122c1630f6a224c12284bf136d130e2868de8897f091444984f702c6130c38d88c508820adc15990d3097e319a462c893048a2b3238dc2451126058c2b48585093e068c8d18ffb13d20f2c0138b651301130e4498163150e14340bf84c305660c6c38d8852897f15cc2c886e51f321b9c366868d01be405412982f302ce130c25f850d0ac2256c4a9861111e909160b18893048a060c0bf8adf02c609140bf8893150d1c1e46282b5014625fa17ac2b70566028c478424591261ad454b889302c6264438384a115ea1434261832105e609144d389d113e222544e28a9f05e909160b18af50a1a0c8444989910e0e12847f58587056622544f18573048a214c52690d314d12bd64498af3950e2b7e46480a313cf0ad44c1470782c615a425e85a50b0e12fc18d83090e12159438386af03362644390837b152e224c6d28feb0a3e279c21589e316e22a1c54f46b58d6a2b8c2218870953f26540df836513892a1e15b82b3014623d24f1c9e315ea2e1c5a390e3114d279e0b184bf0ad212f42d287070d5e066c2c3831b06121c24839499b96c63fdc5c3498d9f960d62129c5910dce1a3432790b504a51a4e066895c894712fc261855f131903a625f86930942128c074471b8a1a25846d0871b0aa6091230dc0af07b912ee00e83230c3625a42b484bb0abe15642a9899a926f039c60b48939116058a448c43d153d222e149886f804a31344aa471b8d5e1dd425d467987960d6a32ec4e10d323d2230dc4c3097a0c8c3ba46198cba128438d45bd856e279a294cfdf0e0d0a6e448843d10d906d618386aa82c7058c0da8237858631ba0dac1630b8e06d42c58c970a2232f415c82c70526400c36f82370ada19e454b87990472059c0b980db025e176429c85b30a0e14a41e583c908d203bc072829b0b02114c26c8619164216f43818665161e2c1424546198b0213bc1ac82f30c321bf42de8b268c331adc3468d0715be386c579429b81b60ae40da85870e9e1ef43db90bd18f60d6c21d80f500da0a6c277886f021e186c30c868d1f32347c5788b4319862d7a437c89d1112228c49b885c85370a6c08786191f32162c2e0882192a20ad4543429b90de222c45288a91126217c1b28c52846f058c14986df197a0ae464b8511036a08dc410902f161e110c395829a904313bc4108c8d08862c42646c72b164d208642782b5104108de163823707d614a41e5844b1b3108de14986df058e171c2ec85390b66141c29483cb07923e6c398812d191a471409f8237008e0d6a65ecc6f02c5325e0b18c97189a14ca652c3a30505325e1498163191f171c2d5853081e303c41444c8d92ba28141ad4c6b8b8e392c058464b8a36192a626c2c7185f0f6405849cf88ca16c42b240f1847209c408080c704bd03a607880e88cff11d42af87db0831129e6358418836b16140b181a3036a19fc14989cf0dbe06c47f9804b0316129c47d4b198ae211e47ea45ad8b6616b4298499b8fe21072442c05923811f3602c835a8c97147405841b5836a058a318c99b088220ba0dac2930dbe2ea47f9804b0526068c2c28c03139e06d40c545199632110c442449587da30ba0dac029048623620b1c1b50a32192c2778b630526229c31884431dba2bd422583eb0b0e13bc23a87cd1e7e1254183831905661aac6958a8302c63272318c1b50c9613bc4538b870ae2323424a8631129a))) (q (q (ReplayFast.packedGroup 6 0x18040d881f104c609742ab8d7100d604dc495892493030a6412e8557152e15b4131855d0ac208f44c08d23047e26362b18335233d037626c84530a3e263426c84530a3e3e3c7838eb917a6078c06e498d807a2f4c5c789571f19260614c81b881bb0c844848a2b01ba246a4adc335087124f654282b5129d210e42189589263245446486a1056a330c534491592b624f448a8c55126123d62e388f484230f34058420984220824785495fa2a200ac1bd48d19f022344783494d8b8e16b449dc5d905a524de09790a4925b0b242d54923a23e0b0c480ca35050523f61b980b091c3050423040f1834603c210bc5ab026e085c0fb48df88e60e9a264c8df0992132c79c48df9d8e131c76948d189f23e3a45dc03d1e9503c611c8585050a08e42c280f0843f087c16448ab806a00cc0014897836e06941694895840a2e92446c92d1629210e15a8a8e8fdf02bc16447e39e723b4c2658f528ee32f4c3f74491892233421feccbb07fa1dfa2edc67f231907263058d8d0a6e07240ab805905c21e2439e85bb21d5175615981be896710f4246430b86161dc21f3c4931a261f8c6ab420d982a0f9c5ff820d0ba912be24984af0966176a416c82d087a20ca3fdc0ed01ce1dd2394c5370e5207223cfc12b02fe14343cf81f88ff306f489a47ef8a3e3d322a4c2b30a911f8e0b382f305111f5661785388c1302cc30447b58b4223f20bcc43d02f1007e0aa801e87d3157c1f4469388261a4a3c2c5c51c390a9e0158894842f0a9c10b427984f22fe23a4c3ef0e911a8e20887d48d1701745394461816a118207cc04d01f1182601f868a8963051435144a78a161e121fac10d0c11007e00f902c87d30bbc4b3418983122632144c5b707d219f2035c06b0876129c03582990b16261c26c406b87ea01ac14443f5853226041fa8b67053200f42c584b08e671fe44cb8102852303bc83e42898b0a08e40d182911fea0a2407281008e37290c22088468dd313647a546dda2ba139a337c0570649140e1b98464897f30fc4708c2881fb08e42c2829103460a242b680fd1c161ba219fc33f141d01ae11c85850522068c1448c0301fa01aa258c4531e95116e247856108b612c2253c33d0b061ed2130cfdb06b508ee4d382b3149903ae0bf81b8807b00f4075826101d22bcc4b08da5177e130c25082f3062e1abc35a88950476237c2c886e70d1a079c566423b807a09840758af3098605fc11d80e917b217fc0d9834906aa42f46d2440d881a22ec15a8974881b0adc59a423b807a04ac075826115e500f613080e9007a288c11d80e912da28a439988430886103446880df092e1c6c129440d8fbe284211dc03d04c203a439987ef142100f62ba82610dba24044af84431f5a1b9c346803d09de2e0c249823b19ba0bd41598c47097e2a0c1ef8edb139a0e2e23a844b1a763cfc25380e7060e1af43f5802f039a0ac409a81f6847713bc130895f1202110c1c5823b15050e2e277858b056a25345b3893b02f63b6c06d860b081a0be455b403d84c21b744af89010ff6337458e82610fc629ec22f82b704c22ddc5ba84991f5a1b9c366868d0cde193c221858b167e18f476d847514ca112c69d8f3f156e036c17991a506ca43941c58f1b0a0600f4354c2010d511fee13086dd0fc608ec53d47e381d20ad4159894519ba0a640bd8981036200b42ff81a50b563e7236ec2610dba220413087fb0aea1b745f98923112e223425f8acd04c222ac3f1872716111f8e13084550fc624b66fe8b2e9157098458a489784c222341598a5a911b09844db46dd924609843fd8575067a160c3ef86b50b221bbc33286dd126e225c49688ab10e2124c62383e108be2232496c5750fbe098425f8aff125a117c56b4897912e12fc571493793a227c43d1845f13891b762ba82610dba0acc52684bf10a51b7613085750b221b9c07481bf1306269c24986dd07c22a1c4e2492384c21fec5ad889f13b63eb415986e70d1a2c7453d84430fbe2bb48ba863d07be19ec59f4801814624d23fdc26101d2162c2b68b6705321fbc229823b1f2e1fec4c0802d03ae09847768b2914b606f4491423b8476028a3fdc93b0ff62f9c09b8d808fdf0a644c083f5866e00ac2c183f5233d1ed60ac87b4849b093458747b593ce0a6455d825f030227ea350c7b512290aa64008c150fdd03ae15490090d4203ac49b49cd963a13bc591495f9d3e227a49bc3090e1524065ad84ef16c51cce0748a2909de28ba325c21d0e65101e2a2864a83cf079c20348df8aea2842468c0e914111cce1e285248e5b0c5c480426185f61b1c17d872d04c214241ed83d90e7227d42e387331762235c04647ad84061f9a22bc4e71bc213941a284568d4f12b4353436787b61b1a130c26106ce0bec074817b207a17fc14c81b084c30bec13086c68e970cf43b5445d960a2c3a130c36705f608ec284817b03fa40f42b68717202e2f9c1a684e704c243442968b3886cf0bec07483670a1204ac0bf8de917b217fc3d686c686cf0bec36382fb01d20f3c1ec89f50e5a18143a58a310b221bbc332848d06ce0acc22e474b8a12151408d82af026207ea396c2fb0a12257a38bcda70365192e015801d0e96072c05844bb8fb211a222ec9cb09de27321b3ca6f09de29c2190c57311a10bee1b3831305f614140518321003a192c45a43138a0a) (ReplayFast.packedGroup 6 0xa0614088c0892307ac701445b887a1fd21cbc2f9123d0396404805101c90a16142892486c3223c1b28862866f35e443d433590d6471217dc2f911cd0bc6221884485d7110442542e394ea28fc53d817914990a6601e8a27140e28840bc89fe850f284c2bd8b24850b14bc48e425f86b20f041ee425d95ca0be4559425988a2166211fc317094503f607e8b78847b2bbc21f8b5c84430c642364211805e1ef40f6c0c70865075e6798e2e837b2404156418385e640aa0c0c50707b605ee18887be82e7219443a81791135048680b86dc821f3eec5da40fd94fa06f44a340f185d63efc62040e5812a202206ecedb15f902be52e82b5124901ae7eb81b680cb2f4c7a84013853203740b9817b0302004c3cc825f11fe155c11f8d7100ca45644aa8fd90fde261c07f87d1012a1e04290853306ae0d3482e84d91e960bec497892480cb0a64009825f0aae35c411f80dd02f61e640c0870b0ac215742b188ff02e615b4032806b1fb21fbc0578527130e114c26c80e505ce1744421888d007a3e2a072c0e50ba20b841b883dd06b10396072847702760de444682f081cb04b48e288090da20c1412e40af8fde15842ab8337236501ae14c80130f320194399825f0aae35c411f80dd02f60604385856311fe05cc4c3845309b201ac05782e70666075c28f82c10162088423281a90cb902be22982c103ae147c07280af044206a41b0835d060a186a072c4530162084404a8503101101ae2b08557066e3f947e691b3078a06a41af4065853203740c080130f32097c385823f0aae2632009c0dd02f605cc14c806b203a004c4aa813705860b1c7ec812f01ca03bc09c806508a613640808f4b05f630bc058853307560f2423489571e0a3a0c74b8e211e3a017c470406580260a640358955027204842d2856d01de039416382b922b2407406e825901b606040c1817b02e6059c2c380fd01e20bec0328c2f0f7a08f43db81ed066a14cc21d835b0a2210e403680f5021e2e345618b01233a2e02087c5c10dfe1c0c30e8665021e22643d1888e81e3037403580130532255409c81210b4a161c163817301e210ec0f6c0e504b215b40328c2f0f6e0cd41ac40f181ba036c12c806b203a004c8ac829912aa039407781390ada04842d280fd0b0e060c16382b9030205cc0b38065185e1ef411e874f0f6e0cd4299835b0a2210e403680f501e207b42e08b5715862e043fe8b0083db1bf437f86b70c3a116c08788a081e301ac14c801312aa456406e817b05860ae480680f1030605ec31d865908b62d0c4a48a7f157214045bd40f18dda3ec4410401380d6004c1618936802703bc035901d0026114c26c81ed01d20a64078826fa03a1dc20f6c06b01de004c80e845309b207b2131c4530dd10846182870506b20ccc05841ed85323d2a009c06b01ba06040b980130f7a1ee2009c0dd00d640740bd801301d2210a009c0dd02e6060403580e500260b1c0f6817b0b0e03bc80e825901b6060c0b382170422098c2af895b0951098e2b6874e842310ec15c856d084e1cd488a851f0e62098c382821084c70e5c248858d0dce1b9435b868d1f32098a10bc51f001507b619e88fb0346139c2528fbf0a49004e035858701ca037412c8299050a06a416985a303da0a6406e806b0b0e096414282d30b4604e4097817b026e068c0f881a9031a0a1c0c181730ada10ec21387350fee12a4171835b079e01ac80e80dd030605ec00980e9171e2f4c49e8577042d004e28f826f17a63d7474c8f0b1c4e004c791426f84de12462b88573104109be2c686e70dda1bbc35b86570cca116c24686a116b2134c5af41ed82e615b44da87b7105501ae06e825902f605cc14c856d00d6255409b81ed00ca03bc0518139025e3f643f782c90fa21e0486385210a660d5c63f84d90b123f1c23482f112ae0bec78f8f071c46234435841ed853201ac4aa85cb01ba05ec0b9806501460cd43f787d10f0214842998357086101ae06e817b014603740b9818100d611c41fc8c6480d70a640f680ef00d609ba178cf1d1efe38847c68ac91e0909be63f84d911f901ae14c81ed01de03740bd817300ca01ac06d843b08a617146b8889705a615542a9856f06aa0d3c15c82f106c6223448a8b1519020ad454841ed81ba05ec05181ec84c712441318c85133616fa0f6c0dd02e6019419a80e501fe07b4218817b126107b607281ed01fe03740b98065066a01ac218818102f605cc3de80ef00ca060c0b385d1087628c41b8826e8d4329e415a894284df00f446486a104de26947d18abc83db03740c081730f7a019419a876701ba05ec0f68931889e210a0f6c0dd02f605cc03280ef00d6060c4f38553087600f40f686e70d6e0cd406d8167126221a417984b504dd24c601e81ed0dce1a341b1893093cf03740b981810f7a019419a90d480d703740bd80a30532361406e817b00d6210a4cbc9571e91260619d835891fb22347a4464396e622ca300cc63115d12465768d4d167d0e5e5608b7d170a124457e4263970e32145bf425d872e0bc211ec8fd0e61085e5a9864316dd037614c8a970c02097411e80dd1c6e06c43e881a481bb0a64131825d0c0203740d882171b4d255e4ab8b3081bb0a64131825d0ac603742388c6481bb0a6430081b103e22d9c12e85571ae2260426c8453152e098c06d80dd0532)) (q (ReplayFast.packedGroup 6 0x38240f5887a8af700a400e818a8aef3b1c1dd8ece8ab311e47f48d4c8a6f182c034452f8ad216144c781a3093e468c4f4882686470c8c1cf45258b0a263c4eb81a3093e16946fc451b83161f5c8c1409f8316027c29242f78b0a0bda27bc00319e607ac71c44d1a272161c19144a588320d5420e448983f607f40ab81e688af112c22b81b488b7300c61a445781da0c6460b43e58abe2a6c51a8466844303b4110431f8abe158c413406780ce1aac18f80ed083d0e7e1cf88cb056a26121cfc2b711ed0da64e98d0b13510c564488a9285fb01540c542f7a282031c46c408f83fa023c32880f9026e305a17ac51f07990bc60cd8171036107360e68ccc85d70b0c3b4405b811e05f403c831901da016a171c0290486066c46c41b5836a1dba048c47701220c52166c12505610a667de802e84d705c40be8c0b0fd508ce8708b48841b004c055417388b646f2055c03d015605cc1b380ab041a0c440558477041a05cc11986ef0cca1b9c366867d0a6e0d8c1e0874114ca363430581bb0ec61c44563816717fe06fc88185d1061e378414c865d05661e8c533420d815605cc23b850f012607f46c6816702fa05c411986e70d6e355c0df854101b604fc10681250ec61c1439442339896164c2c785750e15083635b8d57037e15041598e19149505ce0b98af283c720b42208f7c830715dc45f4173a2b202aa056c2f105d6291a055c183015a05cc055852e82e714643ef890305e6310c45440ab82e6110c0558ae6815b02b40f18183092e2e2c68982f312062cba056c1e30b261b9c366818304d6076c37b80ad0f4e2a745018c770aea0bdc17e82b314820da42498fa3188e0f7c1f083e5155a122410640ad815a2bfa0c1c26b03c60b8c17a8183088608cc159885307162fca119c4431075060e0f1826b05c6060c4ca82b3147e0e2c550418383c609ac62586e705ea0b8c37786650d9a15c41198183059a344c179890308ae41643938dfc859b0e2c59441838566312c37386b714b61f7c4818183150508ce0f1826b05c608cc1c589b6846725b462586e70d6e11d43728571130608cc4db844b095e0b3217ac1e305c60bd462586e50dce1adc2b88b69144608c423a84af08962c5217ac1e313a10b8e0f186b505c60bd40f1839f03c6312c373868d094a2a64430863d1542117c55444a598961bbc33286e51f321b9c366857122b6282457b84931a26311c1ef8457131219ec56b44578926122c24685b909f90e7e62586e71562456c57142e385ea078c17142f583c61662171c4ab05660b8a135caf303c7078c2e3855d04d61ce428488c72222023486382c884d7078c2ae88b503c611d42ae857118961b9432a84f7073e356c15d823305ea14441358533031a115c6f0867e873f312c37786650dca1b9c35b857108ea15741cf82b7046215ec40a88ed095e344c22187a308960bcc187891a873f312c37786650ae220a44bd8973037e22dc2218d1322ae0e0438b42f59ab60acc0df82b50b2d0a6635b8d570949078e0f185090b8e1b1c4fa851105ea312c14c86ed0dca448c3c58f990ea61d7c40789fd0c390bd60b982f50aea0da43c58df686d318ec55f42998a2212ac2848c4b0dda1e2c14c87530ebe356c40789fd15010bd650180ab1419078e2ac80a30b16078c3e482b7056a1c1a0f1cc4b0dde19940f182f50a6625c417dc51b01610bd605183cf0e2d078e2b880a3073e3e8c689849309ee312c3728f990dda195c37386cd05020bd42898c0f1ab6134427f8c9f06d2078c17d4717891a0a022acc5590ded1c2e4f18a6514291c1e4bd843d12e91bfe2a684648c3b2d14452861d16c11bf66ab81be8df7179403a440b85f2102a297c52f15391bde4ea89ab02f22662374c3cf0d8d0a06471828087d30f241f4406787de019a1c5c3eb07151b7602f87948d47039c351424b8026092a358c0130ded1a862cf89ce81f30c1c07c45998b32265232ed0db16c118ee5b6817915f5187622185c086171adc18545d19626110c43f45c1993e446458c459993a205e44d34559856e15622bdc8f30abb171c3da40ad82f202b42ba8a248ab32504483817912310c2e17c830a896b0be425a45539f6e3f1a187c3ed18ca11b20b2c55f0ff6305a034c0690526166428684c317b225840b2831b061d06f62c381bc83b3405c60381d900520a2a292c475003a03b440444a5837e0acc546439f8af606fa191c241058632747eb81bc861f405c6d089612122063a0b2c2c7058605920f3c2c3212101a600981e700d21cb419188c50a1a168418740698026079c1cf88c503ce0e7c1918069141228cc5008a231472451450d439f894a0c8e0f380130ab10c6e18d83090e79079e2cc81e7062e1572166c1bf05662a220f3c2cd0a4a16643d8803d0aea163c373868d002608ec261850d05e6368438b855f0aa60d541a4842f0d6a079a187cbb10aba0c3c1918707039a07e2166c5990b4214342b4812b17b207f40e685ff011e17047d982cd073e128439e86fb0f3d0b3618481b1059a1cf22e0c50d0b7f04ec0fe44a59222129440745258b320a9c2928da08b33004c3d88af28af70adc2804577856a25e22aec475073e1fec4f9452f887a2ad2292c50d0eea023c0fe4503856623aa280c2b311e501a623881290f960e7c18d806889a722e415a8972894b27d436383c50235) (ReplayFast.packedGroup 6 0xf4c1d88ece87db1a146ba87a487cb3afc3178638871b0dfc04a8ebf0362023c0f7881886e701f475f81b1011e0f4c10282010d0a3b0c75d904f02ae07bc3918fd8866f0e1c2fc4333802603ca191c34f1d8d0c7e278819f09e50c661d983d2861f0d246d74301a14e3afa17bc7ff17bd0bd661c8c370b690bc624482d2842f42b40f882170f090bae1fc846b005d0aee0bf80688547182c3658d8c85430aec1508a85170a171c15182c50a121f52151c2bb170a27d41758b8505422a141e287530fc20abc2a782a285d72e1436382ba85cb072c0fd40918a1e1c14048872885430acc15042bb929e0adc15042a3814604cc27542a180262792141c41512b9075e27b81d684ff28dc0558a2881ef0adc07b41bd858609040de82ea84df312c37386cd0d3611e41b290591b22317415c853f022a42a4157420982fe14da0f8c29d0dbd079e24f898b00d1061e01e8de682ef061c0bb802e83a322ac03840ad857602b452781d083b305cc32141d191660aec42a4117884e040a072c19f041a1614106847503a2039408b8417182e03b460181a312c615ac0f3877e822f004c10684ab0ab60fac00e40e5841a068c08b81d112c60b7c0ec83ed07e2103c209831906921aac23a81b302e2028c07241d9841a068c0e889630ad6221416f877f069217c20e8c55f08ea1f6c20e82f30cfe10ec247903a822f083408b855f06221f6c60b4117862215ac0d181d90ab6158c1f681d1022d07660d18963158a07640f3c34f0be107662b5845b0ac9074665c82a2833f03a4106418f92ae08340c2c45d164105f605189048233055c009818a82230be484e81670d8e27d440789eb079e14440dd80831a9e18dc1c640f7907a274c21f89a881e300f42c740eb8afe166a04fc03517dd023e05e9019225e076c1bf8c7c80d7183c82383bb1ff2420202dc8db0669013e02e80631b61006e149801d0ad2006c02d804e80cb2644034404f8526013c4378293203a098c074845309b214bc3b8404f8526248c13283170a4a130c445851f004e03c40748ed11ea63bc43098d270c9206dc78984750232105c1ab8f44804f24140d8401b803a066c0d18027035201e44c880690036068c80e829309b2114c07886df0ee1006e4c88069203a0a4c18b872d0ca211d400d86f900ca03242334027803a40741498027009e027c80e84d908a6222c047404f852603ac0cd84ab07fe0c5c03580f101d236dc7788f2f00723c4c05c80730bca17ac311907506022cdc16a804f1c1103c680e82930645023e14981a304dd009e0d1801d203a0a4c013808f013f03a4131408fa03a0a4c26c845310de1dc2013c01d03360c5c0478027030a194460b408f862e11b40d1819b203a0a4c0dc8185003616cc47a8064804f3e9c034401da03a0a4c132801d011e13642298027140a033406380c91cd23a3404f8f49135e0acc66c409f88e2119a013c293203a023c22984d91c8a007403c80270526407426c845301e234a42c28c0303460b8c38483fb08e20f92013c293203a023c22984d9003a01b404f8027058e02c407b91590dbe23bc61781b1061a0f2c1ac40f7a03a1364149845301ee03a47a540f785261364229877081e316647a440279a52016c1608283031e03d451a8467004e265c2b78f4901d2163434c86ef0c3e044204fc293203a023c22984d91c8a34a400e80790336067c0d48f4b01d2027c161827704fe1a5c4cb899d07f603c401782e506b230bc3b8409f89b20a4c2298eab1e1e099479282050d9238140988e8d01860a84879408f803a01e4149808f1806068c38482f708ea027a047c293003a407423a809f011e248c65282b9058e06c407b85c722b2231c4778c7d03a214441cf80e91af23e7c49340f78526007480e8475013e039c04781b1194a0e8c54d82c70162248c03c8af303b60bc43f581b506660d5c0f3851f0d460dcc096806501d23b447a78f131cda2fd47a282090db9023e149801d08ea027c2b580790336067c0d4808f04ee09fc05880e701f206d401780f106ae3f1c17a901d0526456409b830f0b2e03a44ab8f2d1545036610086c8811f06a40cd8079203a0a4c2d580f9036a023c097813712aa0d5c1a7911f099a07c403280e9066d027e2b58079013e066c02d84a4813f194400d8355083100761498ff3052600740db405b8aaa0c7a00ec01d05860b1c80e829303361a5c02d84d908a63c3c6d98e69013e02e409781371d1a3814058807d028200cc1d59147040e08047a6915d1dd9027e7878e6901ee05247a4405b83364074149805b025e133404f86df00ca03a44468f4e80cb147c4ab8064813f0bf40dc405b803a15ac13f827703360b0c23a809f00b6194400d8565060e12a204fc19b052606e424a809e803b0a4c0db8293203a067c00e80d909b2114c7928f0f1b6639a405c8205028e03dc0978e8d016204dc03e83ab19fe381207bce691b6609942708e4519a6030407b40d98a360a4c0cf85ab01b204bc09b911f03b207ea06cc51b05260b040cf801d099e06e40be8955083a0c1c3f5870901b204c44ce80b1075622346da8f271cd63c447238e07028e225228dc29305820074267819b0a3606e22ccc699135e037c38c8ad0803b0a4c1608a350202034c233801d0746066c13281b90316255409f81ef111a3bbc7938e8f0e8e391a2cbcf131d5a)))) (q (q (q (ReplayFast.packedGroup 6 0xc9411480a10a1a16ec0bb8775097905f67638053072a08a417080191c6a00341aa8351089636bc7658ed1064a00d405d83af12c201c400785e3208e16ec1e9404f801a01ec1a3835506a23b1c6d7804f1d963b4405d8b4b075e178c8238329065e0054264817d0792395c7678b4d0f0207fc07d8ec282fb00344de81439f86420476740c5803238d47438daf0166030c0068ec50e860fd47658ecd07820d2c1ee8ec705ae2d2c76885e3208e02a465983731da6047c295852d08aa444201fd0470aee2982011c71f09361df200cc00d0032008c0a18ec502fa0a0c1bf83911bde00fc1458daf069a0c647638e570312021c06285ee8313008c006828306fe05f41c88def02863b1401f828b1b5e0d3476380190632395c04e818914c10a2e5a580b317250a0e011817d07820f7400c82831d9a1b540db834d09b234dc3b3428386ae06da0dac63106d105f60da801902fa0c640a18daf1d8a3b24006860882fb395c7648023001a05f41a68ec70e1a06263388fc3031105f6764817d1b5d08e66d7800d00e905f60a18ec5001a18240da41438286008e76780190666395c18c80c702fa3b34765848700463b1402b800d195a32bc09b812f0272172c1d18def1d0e1fdc0798239173a0a0c30c828b110e0c94368845907263b22199cecb06be36bc19c833286bf05f476680f51d96121c0118ec5001a0d242188878866700341994339801a183c0c4c9c303110cce05d86d88047008c0c4c12f1d0d008e767817d1d9a3b2c0118e570762121c00681451386062430b8ec70c66120c22a84591f963b22011c0190632008c6d74319818e0124199418999be450a0bececb06323b141aa83471d9636bc05d8ec7001a04dc6f780331696178c2f28d75010e339c1bf8ec905c23f040c4817d018a395a18cc0231b5e0d3c76383af026e37bc0abc03f02670e1c1fd4023801a04dc3a18dee803300647688023001a220436a83388033008c075813300320c6418b8ed11d9600340ab835f08f60dd4884839d1d91055e073802301d604cc00c8319060e0c5c02b8ed11d9600341a4876b06ea0e7476483771da20f2401e815717a63b4a1cec38303690dd642e886309de217a18ccecd1d96003476289a106b210dc764838110b604f62438ece80330064011c3ff02663b2c20884151d8a112c09e837f004636bc1a78ec722860c0e85886871d7e02f44874225913e13bc4574023801a32b465780bb007226e42f285ed0c4618bc01182ff06063b1c16a82d91d923b4449f8319095a3b4c74d8bbb09b61fc209ec1331d9604f4006845110c600f4768413d882a3b141c381b48267050c1128ec9027a0dd44d08133001a216443b413d9d8a0b641ff800d1e7e04f46f7803f070a0bfc331862d208e17b43868b4b1d8e0d346d74375844a04cc2288ed11d92003401e8863115a0d94418888e844b0894766800d1da211442258339807a220a112c1330782050c21d89a106ea04e420b414396060d4c6d783451d8e3b240068143036b04dc6f741579da21b5427384c9007a0a820a1cf85169504ce1bf83ff001a0c445328ec50746395c00c8357069636bc76380390046198c062c06b1d9d0066532800d18561a64767400d836e050c765835702863b2c1a981331c6a01241a680131d8e003450280c71d9a10c42ce85d6801b04bc7438ec505ae018c0068def007e01ec0da8903029a0e8c7678e570e3e031400c41339d9a050c76583531d8a036c2028dab02ae11dc23881331d0e08947648741129a186a112c00d1bde0e1454a84591d9d055e0a18ecb01b63b340848e57001a04fc0678bd1146a06f440483f3069a3662006c1431d9604dc71a815706fe0e441cc8ec91d8a0b640068daf06ae0d347668ec7076a18fc8118662801b050c765815707223b241cd837f02623a1c09b8e35018604ec6568caf06e61b447678ec31d7e0edc22c8205017200320abc1431d9604dc71a81571b5e0434766834b1d8e0d4476282d71da215dc0988e8706e600d403e80c31d7e02e4345914717d607fc3a284c882af04dc0a18ecb06a631f41ab8dab1d9a1b7c209414386723b1c1d7806302ae04dc098813b1c6a3a1c0a18daf006a0dcc1128ec505ae0e721f6c41d08a50e7601a896a86e7051476742259b5e02ec03e8cad195e08943688ec31d7e08147c142258d660e7474d822903e63afc1128eba8287055c19c805b9d8e0ebc0318ebf02623a1c03e813b026e016c1678ec302860814047405b83623afc05e8e351d0e030c6568caf00b60dfc767814506e50f4e763870d065e3b242ee84c88673055c0db834f026e38d476681091cae04c4743807d069236ac76284050b3a136419c8b4d1d9e07fc75f83b1028a121c3d7808e850736bc01982e105be3b246388ec682fb031c14141579d7e06dc0d883ed1cae0f4c76283551d9a042471a83491d8e0ebc03180131bde04bc743814108c23aec0ab80f921d205f4687837f0d020fea0bec4b91b4a05f2209c6b50b3a18021f6c3d31d8a06dc1aa8ecd079e0fb418b859d004a103e35a860087db37bc1e98ec5002606dc1f68e3500760d2476383af07f60dfc2078101005203e4242440f9bde0f4c76281b706923b1c1d78e3500760fec1bf81b106aa31c476482e120fa406a1fdc0b7200e021a1f6c34906aa0e8c349876687a737bc1c380b707da) (ReplayFast.packedGroup 6 0x95625f89871b7e03bc12a82bc80cf11d4033414381a2050a143c321050d0cb605589ee864716cc47a423da08a08f218ec0e918950c3e36389f5078a2e5a181c2b3051d0c0608e89d313a20a0410489cb05b20832140c0a305010bfe1f5845685e3447c16182930b5604c40fe428f85e229bc147801305021e7c104829d14ed0bc61788a7718fe113c52a42f1841a0a3e009828114ea0a3c5378297041229da147ca75052e29dc178828f0d8e27d486d875f14e10bc653a801312f605a447682d985261b7a147c01319110a2e074804305160a3c15042c5904a232c06f8916851f037c112428b81d22bf2144c0a3073d0a0e0f6882484730acc0b24229852634cc00d41ed856e07b20f8c2b3109d07b6009816483a32a5c0b241898abe1d3a0b2c83b107e20bc306883d02ca20d42b48505031210ec0f183eb074a402c3968969068207b43f841898c1a20f47f886ef0cca20cc0c486c7079e12320c4c811056a028c414417d889a1d920b2c58b041a059441b81bf092620fc0c381671751059641f883d221a1b9c36681bf092600f42b98fa502ce059428984ff0376203c41d4165907a204410680e918961b9c35b86cd037e355c0b3829309a22ea441487f9106d05160a283b7077e3daa0a2cf6707723dda0a1c26d020504f61b088ac823f171c08f41338992340a08fc11f08de141c2cf85b50ada1f6208fc50708de167c2da846f0dfd03160e58090818746bc18e81648157030c055806902fe2bca061c0ab018a030a075c1cb058a0aba062cbbf0145030e0558bbf112502ae4e880bb134e10f44ed80ab01d205e42c989950dce1b3406180c505e606fc249828915e5031605d89a7087a276c05580e91325030e05d89a7087a276c05580e90b261b9c35b81670df902ee05d89db04122bca05dc9b7015603a44e8883b0886164c37386b7016f240c1798f7b037d01ee0df803d1a25013e01680210315010e66e89ee807f03fc08280d3218900ee01f803b121a07c4571403f95ca00fc021820d15b9010e572803b121a0aec01d8bbf121900fe571803f046e291a01fc03b121a14242e382b3133e0a3c3cc813705e100ee00990f080472f440ba846680331bcc5a4401587960f141ac400f80761ddc3f1400d9d9e00347628015068a3b2c01d8daf017600fc027400d803238d401d8daf006a003437d80191c6a00fc7668405001a00ec6d7800f1d920b6401a8623206a0bfc1c28def0262008c3be403f807636bc00a800f1d9200341a583471d963b144dc83e50bd900ee00a8349007e3b3401d8ecb001e3b2400c8e35001a3b1402182d90702101417f86670c4a3b4401e813d089100fe1a7801480770d3400ac00f1d92006471a800d1d8e0ed401d8015007e0d4c76283571d9a36ac2028a6110ce19b476880eb206a21cc3be80e900b702fc07f403f9b5e006471a8035001e3b24763800d1f0d0056765807b001e3b24763870d0cea17b400a8def1d96006471a800d198a016c6d7403b9cae003c7648ec70e1a006471a80c1001a050c338402381863a1a007c0191c6a003c7628043004632b4657803b1bde00fc1e0839106960f7476383571da2031476980b7204d0316296852b0eb502de6d7800d1da900fe765803f036d01ee05e8ebe807f00ec6f7800f1d8a008c023834f1d8e018c8a183af060604c4743807d06e60e3201dc02300760d5c00a403b8076020c0078ec5004600346d780b3007e3b3c0c48fc30bd243f201fcdaf001e3b1400c800d1d8e074401f85e280770064011800f1c6a00ec00a83571b5e3b14021800d05160dfc062403b801e3b1400c8e35001a28d472b80c11d9e01ec05b8ec70aee00ea05bc34b004501ee0118a351cae3b3c0a480191c6a030402f807b001e3b14021800d1d9602dc08f83b11d8e0f1c058834f03fe419411c411f875e00ee84086170cea2982007c00f1bde00541a88022801f0b8401180191c6a00340be839500a600ec6d7803506a23b2c05d80710bca40d4007832507fe038c06080c31cae28d4743400f872a08a44b0800f072a16ec8d2403b86aa008e01d8023023e0d24762411f80460a0c7438ecf028a006471a80c31d9a00343be86070152047c22a8fca80473b3c7668ec70aee00ec00c8e3505063a1c06181331bde00340118ec502fa0e541a98ecb090e12c422a8ed10c561324273887c80773b3c1b18daf007602e475f4283826604c46f7413386c60a0c0998ece85070a0c1a6801485073b1c76680191c6a003400a83531d8a3b4420282831cae3b3c38f866d0ce240d43128b9b088a3a1c0748bd085073b1c00c8e351d9e27b47e2871e826736bc059803b9d9200ec027cdaf1d9a3b2c00c8e35001a00d403885ed0c5e121c1d883008077006471a8daf006a003402780710bc6411c581803a809f006471a8035001a0dfc1c8828b1bdd00ee762871f22123b1a00acecb016e006471a803b001a013c76681331d8a10143d283370be6005419641338266013c7668ecb003238d401d800d1d9e121c1d88b55061d04ce765804f016e3b2c7668ec7075e00347688ecf090e0f543438669007a111a027c04f06463b2c00c8e3500760ebc14181331d890a0e1aa804f9d96006471a803b001a36bc3a18ec505160e0c0278ec88313006471a800d084e1d3472b417d83120d1c0be4189803241f4029839505c2)) (q (ReplayFast.packedGroup 6 0x941a991868097012c0d1858503160b8c014874a803f005401385c7003e14c429985ab125a0d34133401f802a0c8c01386df01ee171c28e892d0a720d4c8c3801f0362012c027915906ae0d340c59113005205643a58555082e11942eb80cc803f007c013c0150b8e06dc7f981a1125a31e429c85d912a9005600a85c70a423a8c36f87d5036e066c75181b90a0a1f5c05888ef185e19e200ac5c700f2009c0d88015069e0d5c29c85331c9e16942d5821d0d2e0b2400d8587033609dc0c48438804f03dc36f802722b231f408481a900f21b7c2e381270a7200942998e4f0b4a16ac027818b0052056c03c91590dbe0c8c3c087ef0796006c3908713025a281419a4127869a0f6409988d712a90426150803d1e2638247788d7904022cdc478894b0c92191c0e08d271aea064400681a901363ab207cc01b2006255207bcd85052e148463f85c706ae14e4299821f0b55009e7eb802681b30ad44bb40d786060c02032c065053e0134009817d01ae08341c589c081af019414f8903062e004c0be838b14f60acc19640cba1ea07f205ac02f0d7a36e2032c44b009a1684532859f0b4e3cfc8d2808d0fde0fac89988d700150136026817105fd0136032804d0fe60bfc0b0909880cb112c532858707d6167c2d38417234a02341638e8b0161013612182fe80831284434403f839a028a00ac5c7003e14cc29c85a503560b4c10e81a9002a2a5c13e80b1079610c400d401f8b8e06ac169821b185d00560d580150b8e0b4c10d86df0271005600a801f034200fc0588705130100fe00f804d060a032c20d81ab069200540ce8c7f00822f4401780d704261364093803e808306ac63f801f0196013420d830508ee0d2400a819d027e0e54175840f007f31fc01f84310199007e00a80cb0356004c0d48c7f034206740208c7d00ca02d42d985ab027e329c00f820d00d20a6c7878eab1c0a036477640b580ca31f482580b5041a0a6c722890b103e135c46140b598fe31f407c80f71215007e63e801f09b2391448582c4808f307460f85b4808301042d985be808301943cf8c7f008207f4023801f09b202d411f8996816b0fe409881e68083019405a84c518fe025c01e80b1075601e419d801f020a13647228f0f1d5639a479a804100be030408482d5066219b46ba85cd0136054470281f31dd9042601782a7132d02d663f806504c6007e00f8583067d019623a812e803f01e401783f72265005606581ab002606a463f85ff00ca00a40af8199002a007c0ed81f717b204c407f82b101620eac69f810901ba3d2c0c380b4821338fc71d8e451c5a38a403f820109b2050402f8dab20320d4c05e8e42816b39247a58e6d021208e452e4015835625548ac8014803f057406581ab003e083445d829b03aa093200fc15d0bfe032c0d58013035231fc00f9159083602d471f8e3b1c6607744ac40b581ba0b147568f1303ba3bc200fc15d0bfe032c0d58013035231fc63e80b5003e037400a8954803f01dc7048f131de23464354401580ca06642e380b111de005400f87b50fdd02d60eb8e3f1c7638cc00188cb016a15220aec065033206ac8c485ab0273028c16440658bfe032c0d58013035231fc0d282d305822554097881702ba019409c415d98fe04e4106829b1c8a03747a54139827203e616280f88273103c409412f883e013446940f98f923912066c997007a098a065c0cb0092004c0d48c7f026e03e4066869301e6128c1f583ef025e00bc0ce819902ba02c415881f7002a23bc09c832f124904e603b8043139a36a207cc1ab002604dc2e580cb035231fc07c812f140a04e401483070bfe2f540d28955081e07dc63f892b066601943b84333873e0cbe1068944860f31fc10984d903cf31fc233899703ce08fe10681851e9103e60d58475082e0c1c0d4823f2002032c009813718fe04bc07c819d0332057405882b103ee1fbc4aa851f099a0dec1978959041a00f47a08942865f01dc15b804281970124009856302be032c6308049019603e4079414382ea050c2b241f583ea1d6a15ec6830a7e102a0f6c2b303d90a1680d86e284ab004c4d9424f802602aa0c3c187065e004c21d858b049a15f415e82b702fe0a120c3c5d109260cbc21d803d17e611d407285190b02312c0c386e70dca1adc2578255049e15f2171c18b05260b8a197c013065e091c106863105661c6c2d0801a865f162c00980650c6205fc15b84fa844b0acc4d840dd844a036c009804301be00f406e84751a762cb2112c225114d0c860df803d1aad0a46100815119dd09be42a8857051e074442841ed90ae21440f6828e83e303a42c741ed90a6074442a85c30b2a211a0e8c333065e1adc01e826f041a312c6ab86ed02ce07442848a970f16059411b8ba90a2607c20e8c32f0d6e00f41378d5702ce08340f680a3102a0acc0e8426f866607b401e826f103e15a428280a30b8e1dec190829084df0cdc15d801302ca0cdc1998509007a2174159884d0b8e09bc8918888866f004c199803d02ca0acc5df8509109a312c08f86e511123e642ae85c705361702199c03d0666004c0b2832f03da1adc411889f041a355c0b382b305e2214a199c1ed0412208a197c571007a41fa148c815065e0a443e1432f8ae23f4a148c58b08760a14159829102c90c8623c881b056a212215ec9bb00d1) (ReplayFast.packedGroup 6 0x33405b80f19b360d2c6bb40cd8aaa160c2c280c99956259c0158102816f076c7eb872f03b63f5c064806f016e24a2064c2e705de13b205bc67b06f902a601183bb077e02a4742834b1ce902a601183b71786008c1dd80b71cc2076c05440b7804601b40ed834b02123992053c2191be5025e1d4825b0f21008e03783b707760ec41df809d014e0eac0ed80231cce39f473b8e811ce6025c71580c9016e00e41a38e6e81930b9c62b81db127e0d1c21284210896113c064869120721fc412b8e5301c237740f58e62819339bc73f8c571fba3ee41f490c91cba00f406487f11ca6308c256812901f9025e1d883bf1d020eec73983b71cee39fc62b806f013a029c1d581db006a025c05b82e7127e0d1c81c844f1f720fa4864846f019a264425b81310741025e1d883bf1d020eec73983b71cee027405383ab012e00d40ed80f1016f131426f8e590d8202da078c5611cfe24fc1a3844f1f9644242318fb5019b037409891c6812f158c1738966804701bc1db83bb07620efc0ed80231e863e247bc8f6d05ce025c215842d01e2033472640f19b16031c3f88eb701e215941368bd118e503c60ed8fdd07d23c0c0f281351c3d03361d88d8b076e3de41df8f8900de027401a80f70aca3f741f48f03019e2f4428a82650dea3b7a04bc3bb07623db41db8f7905ce362c1df8f891e8601bc04e893f019a374c26284db09aa3d6c76f8d8b00de28d40a18e9504ca0afc0c98f0318363ada011c1db07760ec404e83ab021e008c79988dd012e03c429e8a351eae3a4c082826504e6046c76b82bf1df103c646e83b1077635a403783ab02222f441f480f10e6904466b4806f04ca09cc136811b1dae1cd477c81111f71045e01c86f4822301b41ad83950032384204bcd6900de01b426280970846044476b811704ca09b47cd83fd03261f3475841179ad204440378bd107d23f3439a411180da01f41ad82e118e5025e6b4806f146a0fa404b8ed704e613740a14097831a258c0824023821e0edc1d8809d014e109c1a380231e763ca4173893f0072374c262800d00e6178c8288191209a053c7758c1b1d51008e1a3842700de0edc1d8809d014e0eac04b84c509b6135426f80231af63d8476c814300720994362402387560ec41db806f012e137c2138fcb221211bc011806d0e6d043e03783b707760ec41df83ab1e8e1de47b88097084e0b9c51a89670aaa157c0ba827309c904260848e5f03c207746ef80951ca902a60548e5b1836005c72881eb1bb502a60ed81e103ba376c728809580a20252041c0831256078477a89a117be178c054810f19f6031c1d4410f88aa33942fa807f1d11042660d917281f3076c7b28f1701f2384c0f581e11d66306c77d40f983b6005a07bc26d01e3034407f40cd84e209e408740b7832241340a78e5d1836394a04bc427127e0d0c6bd802b175a045a040c4c5063d01fe5e88a3504da244a03ec27317a10076009801c801f01f403f800f0f5207da007cd710afe31fc6c286df03520d3c28f800f164501fe6b885570aa240742e282d30ace1d6c0fa813103e606c410d908880fb40746c285c513b2225c0cc81b680f301f40098165056e01e4412407d850622bc03e801302ca0d9c09e888308be07b203ec283115e01f40dd8873113222b4009816500fe22845ff82b30d9e1b4c13786770cbe044445988631fa2047c447407f8a12171c3f280290d8e14c41ec840722b901f614188730026059403f8167010222842db81f710c6020c17c82b304a2220c137845f00f902065ec828280ff0a0c5ec828310e622b445084931b1a22bc431850905f207ec0418d9e80fb218c447813d119e259203cc0651105009e013807901e2009c2b8807d00261dca03ec0270ae215d43c182b3004e15cc2408bc9004e15c43ce40798dce1b3408e82a900f2004c03e80f7004e1b84106407d8b8e02dc04b912280f31b9c34d802700fa0204009807f01f208dc10680790fa501fe373869b0d9a004c013807f019a083203fc07d00fe1f4c05b87ed231e1e847d0853f1a9103363668c15046e033207cc69b00fa020407c812d05660422096c69b0f0e0acc07c411d823a009c093c209014504762b486e70d3601f4040811d00260acc2b480270b160cb437382b30602171c3a8869b00fa02043b98c5d0ef61d7208ec7970f3a171c282828f18ba1dec3c6410997fa1e3207cc07d01021d545fe875c81ef1b3460a80cc803b013400e40e582fe0bc204ac391012903362ea8792816f1e3c159876080f32ff43d9404b80ca00ea013c027009601e438e804b004e01e43ee80130eda02dc3dd82b30f36157440540b781be10fc62c4079802601e405b8c7f08a2113c3d540b7816e31fc2278758816f020403e8bfd0d3a1a3c63f863d089e1c3a03ccc7f089e1f02025c0270fd21f3c63f843b002604743e2844d00761c5406f8c58804f012c2e28567004d012e009876d0096004c23881290976202a025c2b30f35009e00980970ef5007e00f802703b6028c02584c5041a0a4c401831d0dce1adc15b80e9056a260c05b80f88097083415b81db004e200c05182b512fe03944c1401f83b6028c009801e804f004c013820d03b6028c07482b7050210340bc84d2804f162c15b91590659007e0ed88b4802b005436f80a2802b005401380790dbe007c0258ba880f3))) (q (q (ReplayFast.packedGroup 6 0x331c6d18f63076a02e4392405b813e152c2a38075039e027c02d80750236159c2b581a701c603a415081110752031c06040e3813e159c02d8569034e041403a811b021a059c2b58107054204441d48097018e076c5cc8c4501c6313a082c09f00b601d408681670a96151c2b380f5020a2ee40d384e9023e2e8a08dc5690ace046c06e410581ea04146a881670a96151c2b381a709d232d408fc0c1020e047626582a0820b059c2b485670ad60a4c08d81a701ba041c1508111012e076c0824111984e132c6094107941615b42b48567008603745188252820b159c15080e319fa132c65440e38172179c5ef40c181d2152c2a3854f0ace069c274828d054232dc1e2852680eb043402d809f0ad215ac1a58bc51a12356405c8bdf0bd641d403a8c31034e025c65f81db0406088a03acd0917be179481a803900ba15a42b3856d01ba131419e810518b6041c060807902ca038c074819f080601d442041059a12069c0828cbf04ca0442086c567010b15ac207406b8ad2159c2b58cf918321014086886d033e01e202dc09f0b6215a42d4856b0b5e016c6a98bcb1a2200e405c806b05ea069c663820317b617ac83a9057012d01ae02d834b0802365a02dc09f0b6216a42d78bcb1a2235846b9803905ae021417a806b18be069c02d85e517b5016e68880b91ae6152c2a384e9198e2f346d1811d19d61bd4406826500b504761e290a0810b344405c85690ad6069c04b8cc70752076c5ed80bf0bca20346ba8ceb010a07bc602406b9ae6041c68880b9198a178c0358d9c8237152c2a381ce821315a42b582e1071e0c9204fc109175e346c0db8d31068a347404f84c5098e34d408bc3c502030874291409f9a360d1468e8cf1017216c42b485a90ad616bc2b6810120360b84690809f21d2011a080ccf10172346c1c781011a863482088c203032a2f6a087c56717a5042608185b10ad216a42b585af0ada33c45d78d35040e00e40db8d3102aa2f7c3f385e303b6411c17e9027008e34741a58d29080a043443841038b5224ea080cd1b07322fb207ec039006e324207dc247163d03e628f8bd31a6903de2b4856b0536007c3e140f188e2143c0498371060a0e9a027c04f0509035618a8aa281a727dc4be8a63149221342ba90d281a3083449a40cfa212097a052c22514f501d662382db007201d42f180a5093a2272034c01300d226cc14e800f056e2482034cb11164601a40688313163501a612a82a1159610f40688b1b056e24840678287177e01a40b3825301be21f2068c2a104aa0834067c2b314b208dc5914083817a0ec4041404d81d201340c38592809b03a40f885731896033c02680d112a2004c2de40d1819e03a42c9843b1896004c02685db1169033e0748593189605ca047c58b14a211041374027804e023a066c027077900c601380308193009c07d40b7804e451a054c027225d029e01385cc814b009c2e4409d804e43ba04ac0270cc1021e01390b68107009c50c407f804e406200bc0171a5101f60098d1680df00ac0c1405180661eb2020c9bf0566298a015c2b70a05008e0118b5718fe008c5ab844f1619008e0119153007a00ac5a18bbf00560aec5a1402b8056059c10682f114d900ae106802b0dce164c2c786410b9e10f40268ada80571adc6ab8b508047004c4e4402180420efc1d88f7080433dbc1d98f76803300640f281eb199d006664181e1190d005e2008c1c8023008c054802b00fe0eec1d583b700420d2c02080110aaa09d421480c880230eec1d583b700420d2c0ed804100a2005c041806f0022087403e827307d2050c211873501a203541258517055d00461d5806f07760edc010834b0082076c02880170106006404381430e6a034400840879272004200cc3bb07560edc010834b03b6014400b8ce9160602741f48bd104ca025404380191dc502566fa81171c19021e1d583bb076e00847dc837f0696076c0288b03013a00cc0f08ef317262f7a041cbf719b6078467e405186963f7410c8fa903a63f5c016837d1ace047c02890a28083076c78680411836005c2488ea680a3033427440419e1a076c7748fe103ba0254753402180420d2c798402186963c5401080bf01a2034c0678e91008209d421481048083359403781db0aca3f7477b81e11c1e1cec50f8f5f1eaa2c1c17b862680430d2c78a8021020201bc1a58f151aca108c21487531dee07840ee8e0f1d5e014414c402180de0d2c0ed8101084610a40108ef71fba0d444344021804235940ed81e103ba383c757873b00821ac203fc06f076e076c03f8f3d1afe3c6c0418e170ea63bfc0ee8eb518da04ec1cd82d10b69020e0ed81eb03c23ad460d8efe80ff0eec1db80f9014a01fc6848d290a96076c7e58017160630040f580831836326a03fc3bb076e03e403f910907b6147a03fcfcb03b6005c1d582e700de135426d80870ac6259c053807f125d021e26a84db00de1594069842b020100ae1df83bb004602a41db80f703b6005c015808706963c2471281e11e41021e01180a90056076c1df83bb076e03dc00b8e151dfa078478c402b877e0eec07883ab077e0eec1db806f01ee02dc0ed80fd1e723dd4043802b05de0042043c3bf0776005c70a8033013a01cc2f28d7507560ddc1bf808681fb076c03782e9127e10b4051892881ef27e41a58144816f) (ReplayFast.packedGroup 6 0x2e9a01bc009036500660198d0517560024654896f0032178c02e8cf1059633d410780c91a1900662b4856b0ada048c67c86eb169201cc6438be9006a3064678809721d2024c3374009801200cc00c8d0500b6015c01b81dd0086338201bc033001215a42b380191b1e016c0d3856b0b5e15b403b81fd03f217fc145813718590066004805300b600dc00c8043852617fa00cc01900ea010c2b4856701ba04dc6084043807a15b42b48567008605a45be40759a2232840ee8cea806f016c0298033006e25bc00485af052617fc0fc80771a22328403a8cea80ef159c01e895880eb1bac10085eb20ea3da202dc053006e00cc4b78cf1191607a437585eb20ea08b467840538012069c698803d0ace03e201bc037034e2eba01bc009179600f42b38569175600cc5e08b7d100e15b402180bd0b5e06e45cf810f02d605a40fe81f91d3a17fc5de816304e60eb45d98b99040a051c03f400980122f2c019807500a6002426285af1b1e00dc6d184df1ae60d6c69881a700b501d6029800900ea01dc26f8da3006f00dc65081a71a6100de01b820703d21f9a03bc03300ea25bc0ce8053001213142b4856d1b1e35cc8a5835b075e144417987d717d6328401b8bdb0bc6179482386151616360c74e8fd719d601dc0e28d9502dd01d60048bca80b707f46508e9d006e2f6c6c18a5f0655014e688800980a600240d38cf080a700245d580331a0a131464390b90bd6068c31480748013014c26280330346016c1038085034e01d44b784c50d8618d482385ed00e61bac00480571946071c26f8c92810b016c10384c500a600cc0d18d25010a34d4361863509be411c2f68d1d215600240e3405b898a014c01981a300b50216262807480b725bc02d807589e60834278405b8cd6449202bcc99034e3492029c1a30ace15b40198bc1065a02f4262818d0ad2014c02b8497041a13c4514866b0b22192437286550d2a46ea02bcbc50ad2159c2d7856d09e62df43619047175e069c5cf810f02d60d1c0fe8bb91d3a2c2c5de40538066159c2b5843b08f635aa019c05b00ae00cc029810f0ad2159c03a405380ae00cc02d85690ace014c6438cf9095a01d601e8b7c80a7159c042805b006601d405c805700e617ac3149075020a326c6ac84ad01fa014c2b4856716fa09ec07485ff19c9014e26284f0806704140198b031afe04140198bc51a12016c64d803717b6178c82383451ada03f402b82dd13c232cc26281171b3500ce1a2810100a600cc083809e8067016c0198345020a15a42b580e3090a014c08080b9013600dc40281371995026e05c83450ad615b46498805006a2574608403380a6040402d83450166027c01980b3006e2f6c2f28d75100a026c5fb409f80b6027a071c0530202016c02b834501fa04241bf83d7073202cc071809f99fa027c64340e38166038c019cc9317ba00cc40240e3806e2f6c2f28d7513462fdc4f084c5098e148c60440538202016c029837f071e0e6464a8d0101c62fea029c10100b6015c1a285690ad6043474e80531aca32546808325006e2f6c16a85e3208e32cc6c383c507b90436080805b00ae0d1407e810901661d0464a8d0117f61bac870809a8203016c02b834501fa04240808741177904262a58547043a138c0844101820204141a2810d07b904061a28bb905ba0414086805b173e2eac07e805706fe0e645c889a30be642c46598b0b179e1314080410f973e12b45db410581fa192c082401980322fa45ee81dd17c904161a580fd00b6152c2a385670ad616bc2a684e3037204140fc85ff04e631ec229410580b6015c1a580fd0a8e152c2718567007a3f5c08241098ace16bc10a81f9007a04164ac810f1a2a328c0ee8cec81fb016c0d9405780ae2f2c02d835100ea34445ed85e3208e0d2c6b983511ac20b5c6ce83bb0651015e2a585470a9e159c2a6805707860f04350842f01fa061c4ab8d9c81fb2f2c02b85470a9e15342a583c10d420f0c21781050172016c64d8d6d1afe027e01b880480af365c5e5805b00ae027c6888ca106ba35cc05c803700e6178c8238b0b1606360a04fc057179603f402d83451a22328403a80b900e6178c2f290511aea3b8466386ad19d6071435d809f1b4613e46c1409f9a222c9c7fe837f1346301202bc05b00ae0d1403a8bcb1a2202e403985e50c2a178c66484c501fa32846888163036617fc0d28ceb029a077404f40579796016c2d885a90b5e3444650835d1ae602e401b8401100a0bd46c18057021104365e2854b0a8e153c2b3854d07820f5c5de842f0d42061c14a40fd9796043407e84c502360d2c1a88d731ac2344416b80b90dd6178c82383310776367208dc05b1941043602d8ca11796046c6b980371a22352c05c82051b3a052c086411b81fa016c5e58d971aa60cf465080371a2202e403985e51aea16c42d485af08020bd409b8ca11a2215a42b585af03fa30140f589a3072e2422018c3bb006104361dd80b6820f02e4059813708023062082c5671a1234340c3895681fb147c02d8bcb1a2232846a58d9d1b4602e401b820502960efc05b40e38466268a059c0b901662fa204fc16d052101d607e8bb7008a2e7a02dc09f00b6069c2a3854b068a13a42b380750542147c060ccb7204101d604f805b034e151c2a58059068a13a4084803d0a3e35cc6c18bcb1a22)) (q (ReplayFast.packedGroup 6 0x1a2003c0031a6a31246968d251a62346c6788207029202f406640038002001c0d68001001a16a42d783570a72000c0048e7a801b000c2008d970012001c000800d003206ac00840198802000a006c003001200041a68349080216a42d785390ad2159c00c8c9a8007002400380010ad216a42b385af000606ac0068c9b1b2e00441a683490a7200666ac84ad16f9004665f8d970a96151c2b38d6d09d20472006c00300020d3c006856b0632159c018400d8002001c0d580090b62152c2a385a90ace16bc17a8c3106ae0d3c1aa826102220a82001c5670ad6000c26c80010ada15ac502802921d2012421d85470421000e2d7800d03fa159c2b580030f9100362b3800900f215a42b5800d0022006409b8c11095a08f200cc5b10b5216bc09b82f4802304dc612400d800216a42b3856b0b5e0d4c29c840e8007304460c81eb0005002600680110ad6000403685690ada03a40cf800915e2228c4ef8a2d01be044c31086f08023001c0068d9d003200441658d4a803315ac0b9400d800e144400685e10e5600f4008c14b000206b40d58d971a223284663835506ae0d3c1028061029e35846c78d73008a02f41d8808305ae027481480a7213641a405f809918bd003621d8007000206b42a385670ad616bc2a684d901ee10bc0fc83cb043202c2004c5690ad6067c14d4007800233c40038357069e0d546928d1d1a3602f48a18673216241d4343890f06fe0e1c5f68c7d03b608b2003cd290002151c2b3856b0ada153426c8017140a031c21a834d1c9e103a000c00d000e00042d485670ad616bc004834b06a214c40088d0d1aba02e45ef85eb20ea0064018d08508a500666868a1f0d2a351a008c5af0b5214c41a8834b0876159c2b58453210a03d450f801119f233f467a803905ae0eec0a583290cda19d482785ed00e602cc3a981370262333c60c8c69054a0f42008c011077600c469c8a6114be2f7a008c0b900ba354469e8bdf029608143ff8d550022021a004c54d0a8e00642178009006600640068d931a1235146b68031817208140a580308067001c01a80008033001c00085a90b5e14c40198018806b16bc2d4853100670f643c040198a8e153400c8433006600246a240338a8e153400c8433000e0d1401980091ab100ce0008007001a0d1400c80330296151c2a6843307b601742b485670ad600e401a8d9718be344408580fb01aa02e410282f900e22b4401d85e308fa025201ac001000e00642a3854d08660f6c2b485670ad600d468480fb01aa0be40cf8ace806b003401c8001000e0d1400c80330296151c2a6843307b616c42b4856b0ada02e41028bdf1aaa02dc2f581db076e18a4040804f127e325423284ad030900ce2a3854d086615ac2b3856d1a1a364c6ae8d47040a06d415b8d54803300042d785a9000e14c41a2800d143e00646868d5d1a8e02e4102912717bd00660008007001a0d141ec80191a7233d405c8bdf0bd602c483a81ff045500660008007001a00642d785a90a6203d40a58033007200d468480b9040a1f9c00880b6806b00042d785a9000e14c400c800d0a9e159c2b580351a221d4c0ec8fc919d602b4344836d198d00d60068039000216bc2d480070a620d141ed80190a9e159c2b580350ea61a240ec806b1f92333c65480ad026e02cc37a40358072052c05c820517be02dc2f58629010215a42b3856b03b2181423e825d09e900ce1a2854f0ace15ac67c8d590ea61a240ec8fc919ae32d4056836c8033001c00085a90b5e040c298400d8a8e15340068019178a10cc00440198ace15ac229800d000e0d2c842400d800e00042d485670ad616bc0068bc508a6109c5dc83d90a622f2c3a28c6b043a00f408e8ba2801b2eac2b3856b0b5e15b42008b95018e03846718b9103fa2e7c0f587c88013159c2b584d8800f393c000c033000225bc00c80090ad2159c2b6800d05260b2c13f805103b6001c6588205045619243ff8b4900e600d401b40078ad215b4101822b0c921ffc69386eb169201cc003803500863044610857b04d203fc606405192de017411686490c8a1ffc6938b4900e6001c01a80370406010c6168c21019230ca021c5cb026e2f5c0a98bf0806f2f8409b8c12801b000400c8009035e00342b3856d065a16c42d485af006e011c01a82b70f5900de2b4856b0ada0154079857b026e076c0288bec800300dc5ca8001176e00cc5e08bc7076204dc0ab8b90806f159c2b6832d003200245d1820300c200cc5e080bd0ad600dc21d8e7b00a6010c1d880570e56052c15b807e80af00242b4854b0a8e159c28884e500ad010e2b385690086015e06e8bca80a722c406f8afe808739ec01b843b001215a42a5854709ca2f2c28885e1033e2dfa01bc001176e00cc5e28405178a2f042b58bc7090e00ea000c019006e01640218b9100a600245d1820300662f0405e85690ad6089c3238d7500ae05c4000837f070612143c48bbc800316bc02180331782006405e80371722016402980091746080c11386471aea1934317805703f61d5c04486a5075a00045e78bbd098a428a02bc56d0ad215ac186837f0115014e2b481db03c204645d340439796010c0198bc11d3a2ef41d68037003200245d18203017a15a42b58757044e0dfc324901b21620b7c5dc84cb1615010e01b8059003215a40ed811903be) (q (ReplayFast.packedGroup 6 0x1b6c00280d7056623cc47388f9228a239200ecb7f001b007c005820d001a12ac00e400d841a00ac02686e70d1a1adc074800d057a0be434184b501b614ec128879900f500360178027001a007c01682f1147d00b600680e9009a1b9c35b802b005e1a6c0b38d57147a2afc88f8115155e1f1c016402f801a009c015804d0dce1adc074802f0062059c25a8abc80632a5c2ea402f804e013437386b701d2355c0b38a97056602aa015c02b001a009c54c402b804e013437386cd00562bdc24986e1000a35240dd8c9c805b1b84002402b802608ec013c2d9003d0036013820d009a1b9c074801f001a00b406d802b0a8100b623b8093027e00a609280930a1e363406580c4801b007c0068027041a013437382b30d9a1adc074858b04de00a42b883e7005a150406f8a4a805b007c015c1670c1500a6013820d009a1b9c00f82b30b1609bc00686cd0d6e03a4528808f01be10241f38a8c804f004c106804d0dce1adc00f860b02ce0c8200fc027041a007c0148013046e14040df402980262a7c00fc027041a013437386b701d2355c0b38a97005608dc00f8029119900ae10680e9009a1b9c35b8d5702ce2a5c0138293002a007c0e8881c804f009c106801300562f24570402b8026083402686e70056009c366908b1a9e06ec64e8ae08057009c4a94029856623e2013c2b7049d002e00585a503f2427c0fe860b042e06c409b85a70b3e15442d185a50ab60a4c165808d014244444af83ed019d002e2d18027035206b4169800b032e1e02013c36b059617dc04683630ba6018c2cf81db0bf6081482f802706f20eac301807e804f169c2cf85a1001a024c6c690eb07522022011c02700462d7400989dd00f2001458f8b8100ca2bbc5be801b8dd2006a013c01313ba423c22f8b1e8047251c009916480430aac01f80c4803710fc06f8558800300043bd4019800220e2008c0010b69003639f80c308e60c4400c841d07e2107c21d800d14ca0084008818f1012024c057820d00121bbc332848b161d0066061801b01de0c44010800d0032008c06883110036006401180ef00420e7a011c02d08e6024c13581fc803303bc00680210a1e006200dc311002204dc239801b00ce05ec25380ef01da039c46f8357069600bc010800d14ca00640c7800114ca008400685fd0aa616240908d8c8037008428780ef0a16006a010c01100420c4410584730e92008a010c0210022009c07380a30122082c17240278622082c239802d004743dc010c0930145006e00680188023003400980c30022024c051801981a20a22008c0c314ca003400981810022028c144820d0149005e58c88b48023024c287831108da03c411080e7019600ba006ca65001a03a40098228801b096453280130526006c2cf89571a5d00267f88f94800f00042e385090b821dec002c0051fce004c4d68005056e246c14e800e800b004c006800500820024002800d0026004401580068023002410682930026004436f89c480230024106804d0dce1adc07480050022059c1598d5714cd0046004820d01d2001430582b3051e28ec0bc8a4500ca294a002c0010b420034009800900460044051803d18961b9c35b8017041a327414982f10482006c2c38529039606f40b3801d000a0c846ab8ad508fe0c2c553401780020024011803d18961bbc33286e51f321b9c366801101461684006857116761b5c59e849922c62ccc0c2806515a610f459f919b002e2a942ef84fd0965005e0098017137d00460068009002200040048bc9041a003401e8a170b4200640e58b3f09d60bec2d640198012008c62586e70c9e003400c8509167d006600989bf03f2059c8728b3f002f0a7c44480df15a500460098bc9041a2352006c0090412004c051806e8013000403e8013138e00240b38b530a1207f41598a6b0b8e16843ad40098026271c1598a6b00222d3c5a98013138e28742d0807d001a2d040048aab053e2b6484e86bf0ca6439406f807880232d4c0008013138e0acc535807d07c613aa006c07d061e2d4a004c00d14d62d4c00482a313e9003600091a080130ad44994007917e007c4df40038026277a000c0070876151c2b5800100060c642a684330019000e0008009000e10ec00185b10b5216bc2008017187630940d681ab1822304c35382f48013000400183492296001c21d85b10a8e16a42b3856b0b5e1534006843508020c6461d8c2705ea0e24004400d800616bc2d48531000e159c2b58d6a800f000c2d485af0a62001c00180010ad2152c2a385670ad600346cb83191a5230c40d584e501b900360008011035a0032008c00300020d3c8a585b10ad216a42b3856b0b5e34c406e8319008d0036000834f06aa000c008800d1b4500460018001069e452c1aa85690ace15ac06e81ab0632030460881c3184900360008d731ac232840d586b9198d002626382a0800f000400383570002001c2a3854d08660d346cb80031b3635b48a58008800f001c006800300020d541a78d5119fa35dc6288d6f1ad20084103805f029202f40548387004e2fda006c007000616a42d785350a8e00042a5854f0a9a366c6848c5b0866364c6c58d6d040e0efc02f8149017a2234350834901520dfc067400780060c9c842914b000e366c6cb8009898e01a2003c00106aa001c19380032296421400081ab0182) (ReplayFast.packedGroup 5 0x1053a000400780a3000235c42bf8003001e23a2001c0010006004c14e800f117a028c06c40039fce0006009802b01460004008800b000200e400182b9000200d40758007002e0d8c88490af22fe00b400c855521bd000e000802f006a0ab42b180048003002c0038015003e005c00d8001223e0032000c01d06ca11e40018001092615e40048543045e3644156865f05721c0c4c44015802a007e005801b0006000400b800b003e004c0198007092600a40038479001a15e41188009803a0d945d083e1004a0194004401f80060004010801f0d3e19640188c9c803f008408a8017003e001a010c2410016049400e82c30041007e1b28c5d2386012c00f40178016005a00cc02f0009005600c80eb059e1c140e44011806a03ac05880370071000e001802301ca130c01d82f3061e1314013800709322efc4b0831b0d5e0ae400881bb09fe1b4c32c865b0e0231d468f801480772efc184803b061e131428f83cf02fe258418d8545034a358c1e64003805e00d401c8003000a157c176850d016a05dc11a84c0807300d40178038806300c4003403b88aa0dea002c467000900e62348004806f0dbc002403582520012017c471000900ae015802e8067002c196402b801600aa008c2490599002e4fa86c70b8e1424005801102761d4c6af4031892606ec6a44023825600b2000c001004500be00089c0805b0004150402b80020e7a013c00117a500960008b2c803f000458b401d80022b0200dc00116dd005e0008b8e802b0004561400d800228da004c00115f9001e000800700022e240008079001a00140048b6b002606fc5c685c70f6a006c57c400d8002003422f8b2a801b000400340098026000489e40079516004c2ea40038b760012000c003024e000c000855d001a000400380651639001e0008013017600346a040038006001c0098af2800f000418980150007000410480650006004c00682248007003452b4001800e08240068001113e002402686e51f32000437380170d9a003414d801f04822f240018aeb003a1844574401f801a29ea004c001001a0a6c00486e7003e227c57680038d1a000c06f91751a9a0f7c33d8004803f00040068a7b002f0acc0014001801a001c00180130a12171c00086df0d8e0a4c1ec80170566034a00bc5090016171c00880b102760b92003c00300260adc003801f15e50056009800d1269001e001800d01460912001c0130156004c18085c703c6000c28282090146009400083cf002e0012001c01302ca00541498301001a000c00486e51f32001c400401f8b8e0c3c28280a30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31842 : (runProg 6 (evenMask 217) (s31842,get4 s31842 0) p31842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h56 h64 h69 h78 h80 h84 h88 h96 h100 h111 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u79 := (R u96 (R u80 (R u78 Z787 78) 80) 96)
  have u76 := (R u96 (R u80 (R u78 Z796 78) 80) 96)
  have u72 := (R u96 (R u80 (R u78 Z798 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 Z800 78) 80) 96)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s31842 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4711 u56 56) u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z1132 7),(R Z5461 u56 56),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2140,Z6086,Z2140,Z2140⟩,⟨Z3386,(R (R Z6990 u88 88) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4873 u43 43) u56 56) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1387,(R Z5577 u117 117),Z1387,Z1387⟩,⟨Z2417,Z6352,Z2417,Z2417⟩,⟨Z3677,Z7286,Z3677,Z3677⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5264 u117 117),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R Z1736 u36 36),(R Z5788 u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6510 u88 88),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3884,(R Z7676 u116 116),Z3884,Z3884⟩⟩,⟨⟨(R u84 Z904 84),(R Z5336 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1925,(R Z5862 u127 127),Z1925,Z1925⟩,⟨(R u121 Z3048 121),(R Z6664 u111 111),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4362,(R Z7838 u116 116),Z4362,Z4362⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4779 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1177 u88 88),(R (R Z5490 u112 112) u117 117),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2217,Z6134,Z2217,Z2217⟩,⟨Z3439,(R Z7031 u111 111),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z310 7),(R Z4892 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u30 Z1450 30),(R (R Z5722 u43 43) u56 56),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u121 Z2541 121),(R Z6394 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3739,(R Z7510 u116 116),Z3739,Z3739⟩⟩,⟨⟨(R Z623 u14 14),(R Z5280 u43 43),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1757,(R (R Z5806 u43 43) u127 127),Z1757,Z1757⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6546 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4194,(R Z7729 u88 88),Z4194,Z4194⟩⟩,⟨⟨(R u84 Z950 84),Z5376,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1972,Z5976,Z1972,Z1972⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6708 u111 111),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4531⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4807 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1274 121),(R Z5541 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2258,Z6184,Z2258,Z2258⟩,⟨Z3522,(R Z7124 u88 88),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z389 1),(R Z5201 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1579,(R Z5750 u56 56),Z1579,Z1579⟩,⟨Z2611,Z6436,Z2611,Z2611⟩,⟨Z3789,(R Z7581 u88 88),Z3789,Z3789⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5297 u112 112) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1808,Z5826,Z1808,Z1808⟩,⟨(R u57 Z2946 57),Z6580,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4239 u117 117),(R (R Z7757 u28 28) u116 116),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨Z1041,Z5392,Z1041,Z1041⟩,⟨(R u71 Z2007 71),Z6010,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6888,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4591 u43 43)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4856 u56 56) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1339 u94 94),(R Z5559 u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6232,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3620,(R Z7241 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R Z461 u14 14),Z5220,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u65 Z1692 65),(R (R Z5770 u112 112) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,Z6474,Z2659,Z2659⟩,⟨Z3840,(R Z7627 u111 111),Z3840,Z3840⟩⟩,⟨⟨(R u65 Z853 65),Z5316,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u100 Z1870 100) u116 116),(R (R Z5843 u112 112) u117 117),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u121 Z2962 121),(R Z6622 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4291,Z7803,Z4291,Z4291⟩⟩,⟨⟨Z1079,(R Z5408 u117 117),Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z6050,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3341,Z6919,Z3341,Z3341⟩,(R Z4654 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4722 u56 56),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1141 7),(R Z5470 u56 56),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6098,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3413,(R (R Z6999 u28 28) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z270,(R Z4877 u76 76),Z270,Z270⟩,⟨Z1391,(R (R Z5581 u56 56) u117 117),Z1391,Z1391⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6360 u88 88),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3696,Z7339,Z3696,Z3696⟩⟩,⟨⟨Z550,(R Z5268 u43 43),Z550,Z550⟩,⟨(R u100 Z1741 100),(R (R Z5793 u43 43) u56 56),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u126 Z2813 126),(R Z6518 u88 88),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z3990 u76 76),Z7684,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩,⟨⟨Z910,Z5363,Z910,Z910⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5869 u56 56) u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z3069 u127 127),Z6672,(R Z3069 u127 127),(R Z3069 u127 127)⟩,⟨(R Z4386 u43 43),Z7845,(R Z4386 u43 43),(R Z4386 u43 43)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4785 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5496 u56 56),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2225,Z6144,Z2225,Z2225⟩,⟨Z3446,(R Z7043 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4897 u76 76) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1487,(R Z5729 u56 56),Z1487,Z1487⟩,⟨(R Z2556 u117 117),(R Z6406 u88 88),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3757,(R Z7526 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u78 Z635 78),(R Z5285 u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R (R Z5811 u43 43) u56 56) u117 117),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6554 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4214,(R Z7743 u28 28),Z4214,Z4214⟩⟩,⟨⟨(R u84 Z999 84),Z5380,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1976,Z5984,Z1976,Z1976⟩,⟨(R u126 Z3200 126),Z6725,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4554 u43 43)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4818 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1280 121),Z5545,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2268 u36 36),(R Z6194 u28 28),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3547,(R (R Z7135 u28 28) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z418 65),(R Z5205 u56 56),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5755 u43 43),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2620,(R Z6444 u116 116),Z2620,Z2620⟩,⟨Z3800,(R Z7591 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R u7 Z723 7),(R Z5302 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1848 100),Z5830,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2950 121),(R Z6592 u111 111),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4251 u127 127),(R (R Z7763 u28 28) u111 111),(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩,⟨⟨Z1049,(R Z5396 u127 127),Z1049,Z1049⟩,⟨(R u71 Z2019 71),(R Z6020 u111 111),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3317,Z6892,Z3317,Z3317⟩,(R (R Z4611 u43 43) u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4860 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1358,(R Z5563 u56 56),Z1358,Z1358⟩,⟨(R Z2345 u111 111),(R Z6250 u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3641,(R Z7253 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z476,(R Z5226 u43 43),Z476,Z476⟩,⟨(R u65 Z1700 65),Z5774,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2663 u116 116),(R Z6484 u111 111),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3860,(R Z7645 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z882,(R Z5320 u112 112),Z882,Z882⟩,⟨Z1893,(R (R (R Z5847 u56 56) u112 112) u117 117),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6634,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4303 u56 56),(R Z7821 u116 116),(R Z4303 u56 56),(R Z4303 u56 56)⟩⟩,⟨⟨(R u30 Z1087 30),(R (R Z5412 u56 56) u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u57 Z2102 57),(R Z6058 u88 88),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3355,Z6953,Z3355,Z3355⟩,(R Z4667 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4768 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1148 7),(R (R Z5478 u43 43) u56 56),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2166,Z6114,Z2166,Z2166⟩,⟨Z3425,Z7017,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4883 u76 76) u112 112),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u84 Z1422 84),(R (R Z5585 u56 56) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2509 57),Z6370,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3712,Z7377,Z3712,Z3712⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z5272,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u100 Z1749 100),(R (R Z5797 u43 43) u112 112),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2825,(R (R Z6526 u88 88) u116 116),Z2825,Z2825⟩,⟨(R Z4018 u76 76),(R (R (R Z7694 u28 28) u88 88) u111 111),(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩,⟨⟨(R Z940 u20 20),Z5368,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1954,Z5954,Z1954,Z1954⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6688,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4406 u117 117)⟩⟩,⟨⟨⟨Z35,(R Z4791 u76 76),Z35,Z35⟩,⟨(R u57 Z1239 57),(R Z5502 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2237 u111 111),Z6154,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3500,(R Z7084 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79),(R (R (R Z4902 u56 56) u76 76) u127 127),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79)⟩,⟨(R Z1498 u94 94),(R (R Z5735 u56 56) u112 112),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6414,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3762,Z7547,Z3762,Z3762⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z5289 u56 56),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R Z1791 u43 43),(R (R Z5816 u43 43) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2926 u88 88) u116 116),(R (R Z6562 u28 28) u116 116),(R (R Z2926 u88 88) u116 116),(R (R Z2926 u88 88) u116 116)⟩,⟨Z4222,(R Z7748 u28 28),Z4222,Z4222⟩⟩,⟨⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R Z5384 u43 43),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R u7 Z1986 7),(R Z5992 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3205 126),(R Z6841 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4562 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4822 u76 76) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1305 30),(R Z5550 u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u100 Z2282 100),Z6206,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3569,Z7208,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z427 65),Z5211,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u80 Z1651 80) 96),(R (R Z5760 u43 43) u127 127),(R u96 (R u80 Z1651 80) 96),(R u96 (R u80 Z1651 80) 96)⟩,⟨Z2634,(R Z6452 u88 88),Z2634,Z2634⟩,⟨Z3806,(R (R Z7595 u28 28) u116 116),Z3806,Z3806⟩⟩,⟨⟨(R u1 Z817 1),(R Z5306 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1855 100),(R (R Z5834 u117 117) u127 127),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2954 121),Z6602,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4271,(R (R Z7767 u28 28) u111 111),Z4271,Z4271⟩⟩,⟨⟨(R Z1070 u69 69),(R (R Z5400 u56 56) u112 112),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z2052 u36 36),Z6028,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3321,Z6896,Z3321,Z3321⟩,Z4626⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4865 u56 56) u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1373,(R Z5567 u112 112),Z1373,Z1373⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6262,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3647,Z7272,Z3647,Z3647⟩⟩,⟨⟨Z486,Z5230,Z486,Z486⟩,⟨Z1706,(R Z5778 u127 127),Z1706,Z1706⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R Z6494 u28 28) u88 88),(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩,⟨Z3864,(R (R Z7650 u28 28) u116 116),Z3864,Z3864⟩⟩,⟨⟨(R u84 Z891 84),(R Z5326 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1902,(R (R (R Z5851 u56 56) u112 112) u127 127),Z1902,Z1902⟩,⟨(R u57 Z3019 57),(R Z6644 u111 111),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4310 u127 127),Z7826,(R Z4310 u127 127),(R Z4310 u127 127)⟩⟩,⟨⟨Z1109,(R (R Z5416 u56 56) u127 127),Z1109,Z1109⟩,⟨(R u121 Z2119 121),Z6066,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,Z6964,Z3373,Z3373⟩,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4775 u43 43) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1171 71),(R Z5484 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2185,(R Z6126 u88 88),Z2185,Z2185⟩,⟨Z3432,(R Z7024 u111 111),Z3432,Z3432⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4887 u76 76) u112 112),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z5714 u56 56),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u57 Z2518 57),Z6382,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3733,(R Z7397 u116 116),Z3733,Z3733⟩⟩,⟨⟨Z615,(R Z5276 u127 127),Z615,Z615⟩,⟨(R u100 Z1753 100),(R (R (R Z5801 u43 43) u112 112) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2848 u56 56),(R Z6536 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R (R Z4034 u76 76) u117 117),(R Z7717 u88 88),(R (R Z4034 u76 76) u117 117),(R (R Z4034 u76 76) u117 117)⟩⟩,⟨⟨(R u84 Z944 84),(R Z5372 u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1963,Z5962,Z1963,Z1963⟩,⟨Z3120,(R Z6696 u116 116),Z3120,Z3120⟩,Z4414⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4795 u76 76) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1265 121),(R (R Z5507 u56 56) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2241 u111 111),(R Z6164 u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3506,(R Z7107 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z340 7),Z5197,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1553,(R Z5742 u127 127),Z1553,Z1553⟩,⟨Z2596,Z6424,Z2596,Z2596⟩,⟨Z3778,(R Z7562 u116 116),Z3778,Z3778⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z5293 u112 112),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R u100 Z1796 100),(R (R Z5822 u112 112) u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2930 u88 88) u116 116),Z6570,(R (R Z2930 u88 88) u116 116),(R (R Z2930 u88 88) u116 116)⟩,⟨(R Z4227 u112 112),(R Z7753 u28 28),(R Z4227 u112 112),(R Z4227 u112 112)⟩⟩,⟨⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R Z5388 u43 43),(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R u7 Z1993 7),Z6002,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3231,(R Z6878 u111 111),Z3231,Z3231⟩,Z4582⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4850 u43 43) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1322,(R Z5554 u43 43),Z1322,Z1322⟩,⟨Z2310,Z6216,Z2310,Z2310⟩,⟨Z3609,Z7222,Z3609,Z3609⟩⟩,⟨⟨Z436,(R Z5215 u112 112),Z436,Z436⟩,⟨(R u1 Z1666 1),Z5766,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2655,Z6464,Z2655,Z2655⟩,⟨Z3830,Z7618,Z3830,Z3830⟩⟩,⟨⟨(R u65 Z845 65),(R Z5310 u56 56),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z5838 u112 112),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u121 Z2958 121),Z6614,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4279 u43 43),(R Z7780 u116 116),(R Z4279 u43 43),(R Z4279 u43 43)⟩⟩,⟨⟨(R (R Z1075 u69 69) u117 117),(R Z5404 u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u100 Z2062 100),Z6036,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3326,Z6900,Z3326,Z3326⟩,(R Z4639 u56 56)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R (R Z4869 u43 43) u76 76) u112 112),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1379,(R Z5573 u117 117),Z1379,Z1379⟩,⟨Z2404,Z6276,Z2404,Z2404⟩,⟨Z3666,Z7279,Z3666,Z3666⟩⟩,⟨⟨(R Z515 u43 43),(R Z5234 u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1729,(R Z5784 u117 117),Z1729,Z1729⟩,⟨Z2735,(R Z6502 u88 88),Z2735,Z2735⟩,⟨Z3880,Z7668,Z3880,Z3880⟩⟩,⟨⟨Z899,Z5332,Z899,Z899⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5858 u117 117),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u57 Z3031 57),Z6652,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4342 u112 112),Z7833,(R Z4342 u112 112),(R Z4342 u112 112)⟩⟩,⟨⟨(R (R Z1124 u88 88) u94 94),(R Z5427 u117 117),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u121 Z2126 121),Z6076,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3380,Z6978,Z3380,Z3380⟩,Z4702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4714 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1135 7),(R Z5463 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2145,(R Z6092 u111 111),Z2145,Z2145⟩,⟨Z3388,(R Z6994 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z247,(R (R Z4874 u43 43) u76 76),Z247,Z247⟩,⟨Z1388,(R Z5578 u56 56),Z1388,Z1388⟩,⟨(R Z2423 u43 43),Z6354,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3689,(R Z7287 u111 111),Z3689,Z3689⟩⟩,⟨⟨(R Z543 u76 76),(R Z5265 u56 56),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1738 u36 36),(R (R Z5789 u43 43) u112 112),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6512 u88 88),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3885,Z7678,Z3885,Z3885⟩⟩,⟨⟨(R u84 Z905 84),(R Z5337 u56 56),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1928,(R (R Z5863 u56 56) u117 117),Z1928,Z1928⟩,⟨(R u121 Z3058 121),(R Z6666 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R Z4367 u127 127),Z7839,(R Z4367 u127 127),(R Z4367 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4781 u56 56) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5491 u56 56) u112 112),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2219,Z6136,Z2219,Z2219⟩,⟨Z3441,(R Z7032 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4893 u76 76) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u30 Z1455 30),(R Z5723 u43 43),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u121 Z2542 121),Z6398,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3752,(R Z7518 u88 88),Z3752,Z3752⟩⟩,⟨⟨Z625,(R (R Z5282 u43 43) u56 56),Z625,Z625⟩,⟨Z1758,(R (R Z5808 u43 43) u56 56),Z1758,Z1758⟩,⟨(R Z2874 u117 117),(R Z6548 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4197,(R (R Z7732 u88 88) u116 116),Z4197,Z4197⟩⟩,⟨⟨(R u84 Z952 84),Z5377,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1973,Z5978,Z1973,Z1973⟩,⟨(R u126 Z3195 126),(R Z6710 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4535⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4810 u56 56) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1276 121),(R Z5542 u43 43),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2261,Z6188,Z2261,Z2261⟩,⟨Z3524,(R Z7132 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z392 1),Z5202,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1580 96),(R Z5752 u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2612 u116 116),(R Z6438 u111 111),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3793,(R Z7588 u28 28),Z3793,Z3793⟩⟩,⟨⟨(R u7 Z719 7),(R Z5299 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1817,(R Z5827 u127 127),Z1817,Z1817⟩,⟨(R u57 Z2947 57),Z6584,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4243 u56 56),(R Z7759 u28 28),(R Z4243 u56 56),(R Z4243 u56 56)⟩⟩,⟨⟨Z1044,(R Z5393 u117 117),Z1044,Z1044⟩,⟨(R u71 Z2010 71),Z6012,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3301 126),Z6889,(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R (R Z4594 u43 43) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4857 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1340 u94 94),Z5560,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2330,Z6240,Z2330,Z2330⟩,⟨Z3632,(R Z7243 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R Z462 u14 14),(R Z5221 u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1694 65),(R (R Z5771 u56 56) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2660 u116 116),Z6476,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3854,(R Z7636 u88 88),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z854 65),Z5317,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R (R Z5844 u56 56) u112 112),Z1871,Z1871⟩,⟨(R u121 Z2963 121),Z6628,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4294,Z7818,Z4294,Z4294⟩⟩,⟨⟨(R u30 Z1081 30),(R Z5409 u56 56),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u57 Z2091 57),Z6052,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3351,Z6925,Z3351,Z3351⟩,(R Z4655 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4723 u56 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u7 Z1143 7),Z5471,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6100,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3415,Z7003,Z3415,Z3415⟩⟩,⟨⟨(R Z271 u14 14),(R Z4878 u76 76),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1392,(R Z5582 u117 117),Z1392,Z1392⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6362 u28 28),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3707,(R Z7341 u116 116),Z3707,Z3707⟩⟩,⟨⟨Z555,Z5269,Z555,Z555⟩,⟨Z1743,(R Z5794 u43 43),Z1743,Z1743⟩,⟨(R u126 Z2815 126),(R Z6520 u88 88),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z3994 u76 76),(R Z7687 u116 116),(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩,⟨⟨Z915,(R Z5364 u43 43),Z915,Z915⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5870 u56 56) u117 117) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3071,Z6674,Z3071,Z3071⟩,⟨Z4390,(R (R Z7849 u111 111) u116 116),Z4390,Z4390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4788 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z5497,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨Z2230,Z6148,Z2230,Z2230⟩,⟨Z3447,Z7048,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4898 u56 56) u76 76) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1495 u94 94),Z5730,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2560,(R Z6408 u88 88),Z2560,Z2560⟩,⟨Z3758,(R Z7527 u28 28),Z3758,Z3758⟩⟩,⟨⟨Z644,Z5286,Z644,Z644⟩,⟨(R Z1788 u36 36),(R (R Z5812 u43 43) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2907,(R Z6556 u28 28),Z2907,Z2907⟩,⟨Z4215,(R Z7744 u28 28),Z4215,Z4215⟩⟩,⟨⟨(R u84 Z1004 84),(R Z5381 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1977,(R Z5986 u88 88),Z1977,Z1977⟩,⟨(R u126 Z3201 126),(R Z6738 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4555 u43 43)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4819 u76 76) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1282,(R Z5547 u117 117),Z1282,Z1282⟩,⟨(R u100 Z2270 100),(R Z6196 u28 28),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3550,(R Z7155 u111 111),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z421 65),Z5206,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5756 u43 43),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2623,Z6446,Z2623,Z2623⟩,⟨Z3801,(R Z7592 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u7 Z725 7),(R Z5303 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1849 100),(R Z5831 u127 127),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2951 121),(R Z6594 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4254,(R (R Z7764 u28 28) u116 116),Z4254,Z4254⟩⟩,⟨⟨Z1051,(R Z5397 u112 112),Z1051,Z1051⟩,⟨(R u71 Z2022 71),(R Z6022 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3318,Z6893,Z3318,Z3318⟩,(R Z4614 u43 43)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4861 u76 76) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1363 u28 28),Z5564,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2346,(R Z6252 u88 88),Z2346,Z2346⟩,⟨Z3642,(R (R Z7254 u28 28) u111 111),Z3642,Z3642⟩⟩,⟨⟨(R u78 Z483 78),Z5227,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u65 Z1701 65),(R Z5775 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2664 u116 116),(R Z6486 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3861,(R Z7647 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z884,(R Z5323 u117 117),Z884,Z884⟩,⟨Z1895,(R (R Z5848 u112 112) u117 117),Z1895,Z1895⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6636,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4306,Z7822,Z4306,Z4306⟩⟩,⟨⟨Z1088,(R Z5413 u117 117),Z1088,Z1088⟩,⟨(R u121 Z2112 121),(R Z6060 u88 88),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3357,Z6955,Z3357,Z3357⟩,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4769 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1149 7),(R Z5479 u43 43),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,Z6118,Z2171,Z2171⟩,⟨Z3427,Z7018,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4884 u76 76) u112 112),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5708 u43 43),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u57 Z2512 57),Z6374,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3713,Z7378,Z3713,Z3713⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5273 u117 117),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u100 Z1750 100),(R (R (R Z5798 u43 43) u112 112) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2836,(R (R Z6528 u88 88) u116 116),Z2836,Z2836⟩,⟨(R (R Z4022 u76 76) u112 112),(R (R (R Z7695 u28 28) u88 88) u116 116),(R (R Z4022 u76 76) u112 112),(R (R Z4022 u76 76) u112 112)⟩⟩,⟨⟨(R Z941 u20 20),(R Z5369 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1956,Z5956,Z1956,Z1956⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6690 u111 111),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4792 u76 76) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1248 57),(R (R Z5503 u56 56) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2238 u111 111),(R Z6158 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3501,(R Z7085 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4903 u76 76) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5736 u112 112),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6416,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3763,Z7548,Z3763,Z3763⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),Z5290,(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨(R u100 Z1792 100),(R Z5817 u112 112),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2927 u88 88) u116 116),(R (R Z6564 u28 28) u116 116),(R (R Z2927 u88 88) u116 116),(R (R Z2927 u88 88) u116 116)⟩,⟨Z4223,(R Z7749 u28 28),Z4223,Z4223⟩⟩,⟨⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z5385 u43 43),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u7 Z1987 7),Z5994,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3207 126),(R Z6844 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4567⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4823 u56 56) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5551 u43 43),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6208,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3570,Z7210,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z428 65),Z5212,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),Z5762,(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨Z2635,(R Z6456 u28 28),Z2635,Z2635⟩,⟨Z3808,(R Z7596 u28 28),Z3808,Z3808⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5307 u56 56) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1857 100),(R Z5835 u56 56),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2955 121),Z6606,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4274,(R (R Z7768 u28 28) u116 116),Z4274,Z4274⟩⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z5401 u112 112),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R Z2053 u36 36) u56 56),Z6030,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z3322,Z6897,Z3322,Z3322⟩,Z4627⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4866 u76 76),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1375,(R (R Z5568 u112 112) u117 117),Z1375,Z1375⟩,⟨(R u126 Z2391 126),Z6264,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3649,Z7273,Z3649,Z3649⟩⟩,⟨⟨(R Z490 u76 76),(R Z5231 u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1712,(R Z5779 u117 117),Z1712,Z1712⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R Z6496 u28 28) u88 88),(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩,⟨Z3866,Z7660,Z3866,Z3866⟩⟩,⟨⟨(R u84 Z892 84),Z5329,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1908,(R (R Z5852 u112 112) u127 127),Z1908,Z1908⟩,⟨(R u57 Z3020 57),(R Z6646 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4311 u127 127),(R Z7827 u111 111),(R Z4311 u127 127),(R Z4311 u127 127)⟩⟩,⟨⟨Z1112,(R Z5417 u127 127),Z1112,Z1112⟩,⟨(R u121 Z2121 121),Z6068,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3375,Z6965,Z3375,Z3375⟩,(R Z4691 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4776 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1172 71),(R Z5485 u56 56),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2186,(R Z6128 u88 88),Z2186,Z2186⟩,⟨Z3433,(R Z7025 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4888 u76 76) u112 112) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u96 Z1433 96),Z5715,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u57 Z2524 57),Z6386,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3735,(R Z7491 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z618,(R Z5277 u43 43),Z618,Z618⟩,⟨(R u100 Z1754 100),(R Z5802 u43 43),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2857,(R Z6538 u28 28),Z2857,Z2857⟩,⟨(R Z4042 u76 76),(R Z7719 u88 88),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨(R u84 Z945 84),(R Z5373 u43 43),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1966,Z5964,Z1966,Z1966⟩,⟨(R Z3121 u116 116),Z6698,(R Z3121 u116 116),(R Z3121 u116 116)⟩,Z4415⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4796 u56 56) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1268 121),Z5534,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,Z6166,Z2242,Z2242⟩,⟨Z3517,(R Z7108 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z341 7),Z5198,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1566,(R Z5744 u56 56),Z1566,Z1566⟩,⟨(R Z2607 u116 116),Z6428,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3780,(R Z7568 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R (R Z5294 u112 112) u117 117),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R u100 Z1797 100),Z5823,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u57 Z2939 57),Z6572,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4231,(R Z7754 u28 28),Z4231,Z4231⟩⟩,⟨⟨Z1023,(R (R Z5389 u43 43) u127 127),Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z6004,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6884,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4583⟩⟩,⟨⟨⟨Z87,(R (R Z4852 u76 76) u112 112),Z87,Z87⟩,⟨Z1328,(R (R Z5556 u43 43) u56 56),Z1328,Z1328⟩,⟨(R (R Z2316 u46 46) u61 61),Z6218,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3610,Z7231,Z3610,Z3610⟩⟩,⟨⟨Z440,Z5216,Z440,Z440⟩,⟨(R u1 Z1669 1),(R Z5767 u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2656,Z6466,Z2656,Z2656⟩,⟨Z3833,(R Z7621 u116 116),Z3833,Z3833⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5311 u56 56) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u100 Z1867 100) u116 116),(R (R Z5840 u56 56) u112 112),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u121 Z2959 121),Z6616,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4282,Z7787,Z4282,Z4282⟩⟩,⟨⟨Z1076,(R Z5405 u56 56),Z1076,Z1076⟩,⟨(R u100 Z2068 100),Z6040,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z3327,Z6910,Z3327,Z3327⟩,Z4642⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4870 u43 43) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1381,(R Z5574 u56 56),Z1381,Z1381⟩,⟨Z2405,(R Z6284 u111 111),Z2405,Z2405⟩,⟨Z3671,(R Z7280 u111 111),Z3671,Z3671⟩⟩,⟨⟨(R Z519 u43 43),Z5258,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1730,(R (R Z5785 u117 117) u127 127),Z1730,Z1730⟩,⟨Z2738,(R Z6504 u88 88),Z2738,Z2738⟩,⟨Z3881,Z7669,Z3881,Z3881⟩⟩,⟨⟨(R u84 Z901 84),(R Z5333 u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z5859 u117 117) u127 127),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z3033 57),Z6654,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4354 u117 117),(R Z7834 u111 111),(R Z4354 u117 117),(R Z4354 u117 117)⟩⟩,⟨⟨(R (R Z1126 u88 88) u94 94),(R Z5428 u56 56),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u121 Z2128 121),Z6078,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3382,(R Z6980 u116 116),Z3382,Z3382⟩,Z4703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4718 u117 117) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1137 7),Z5467,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,(R Z6094 u116 116),Z2151,Z2151⟩,⟨Z3390,(R Z6997 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z268 u14 14),(R (R (R Z4875 u43 43) u76 76) u127 127),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1389,Z5579,Z1389,Z1389⟩,⟨(R Z2427 u43 43),Z6356,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3690,Z7289,Z3690,Z3690⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z5266,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u100 Z1739 100),(R Z5790 u43 43),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u126 Z2809 126),(R Z6514 u88 88),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z3982 u76 76),(R Z7682 u111 111),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩,⟨⟨(R u84 Z906 84),Z5338,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1931,(R Z5866 u56 56),Z1931,Z1931⟩,⟨(R u121 Z3059 121),(R Z6668 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4382,(R Z7841 u111 111),Z4382,Z4382⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4782 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R Z5493 u112 112) u127 127),(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,⟨Z2223,Z6138,Z2223,Z2223⟩,⟨Z3443,Z7033,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4894 u76 76) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1461,Z5726,Z1461,Z1461⟩,⟨(R u121 Z2547 121),Z6400,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3754,(R (R Z7520 u88 88) u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u78 Z631 78),(R Z5283 u43 43),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1763,(R Z5809 u43 43),Z1763,Z1763⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6550 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4199,(R Z7737 u28 28),Z4199,Z4199⟩⟩,⟨⟨Z969,(R Z5378 u117 117),Z969,Z969⟩,⟨Z1974,Z5980,Z1974,Z1974⟩,⟨(R u126 Z3197 126),(R Z6712 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4543 u56 56)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4816 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1277 121),Z5543,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2266 u36 36) u43 43),(R Z6190 u88 88),(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨Z3545,(R Z7133 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z398 1),Z5203,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1581 96),(R Z5753 u43 43),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2613,(R Z6440 u111 111),Z2613,Z2613⟩,⟨Z3795,(R Z7589 u28 28),Z3795,Z3795⟩⟩,⟨⟨(R u7 Z720 7),(R Z5300 u56 56),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1845 100),(R Z5828 u117 117),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6586,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4246,(R (R Z7761 u28 28) u116 116),Z4246,Z4246⟩⟩,⟨⟨Z1046,(R Z5394 u56 56),Z1046,Z1046⟩,⟨(R u71 Z2013 71),Z6014,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z6890 u88 88),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩,(R (R Z4595 u43 43) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4858 u76 76) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1341,Z5561,Z1341,Z1341⟩,⟨(R Z2342 u111 111),Z6244,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3633,(R Z7244 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u78 Z472 78),Z5224,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u65 Z1695 65),(R Z5772 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2661 u116 116),Z6478,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3858,(R Z7639 u88 88),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z856 65),(R Z5318 u43 43),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R Z5845 u112 112),Z1879,Z1879⟩,⟨(R u121 Z2964 121),Z6630,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4298 u117 117),Z7819,(R Z4298 u117 117),(R Z4298 u117 117)⟩⟩,⟨⟨Z1082,Z5410,Z1082,Z1082⟩,⟨(R u57 Z2093 57),Z6054,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3352,Z6926,Z3352,Z3352⟩,(R (R Z4663 u56 56) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4727 u56 56) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z1145 7),(R Z5472 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6102,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3417,Z7009,Z3417,Z3417⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4880 u56 56) u76 76),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1393,(R (R Z5583 u117 117) u127 127),Z1393,Z1393⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6364 u28 28),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3708,(R Z7358 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z561,(R Z5270 u112 112),Z561,Z561⟩,⟨Z1744,(R (R Z5795 u43 43) u127 127),Z1744,Z1744⟩,⟨(R u126 Z2816 126),(R (R Z6522 u88 88) u111 111),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z4014 u43 43) u76 76),(R (R Z7690 u28 28) u88 88),(R (R Z4014 u43 43) u76 76),(R (R Z4014 u43 43) u76 76)⟩⟩,⟨⟨Z917,Z5365,Z917,Z917⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5871 u117 117) u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6680 u111 111),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,⟨Z4391,(R Z7850 u111 111),Z4391,Z4391⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4789 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),(R Z5498 u127 127),(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨Z2235,Z6150,Z2235,Z2235⟩,⟨Z3489,(R Z7058 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4899 u76 76) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1496 u94 94),(R Z5731 u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2576,(R Z6410 u28 28),Z2576,Z2576⟩,⟨Z3759,(R (R Z7529 u28 28) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5287,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R (R Z1789 u36 36) u43 43),(R (R Z5814 u43 43) u56 56),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2912,(R (R Z6558 u28 28) u111 111),Z2912,Z2912⟩,⟨(R Z4219 u43 43),(R (R Z7745 u28 28) u111 111),(R Z4219 u43 43),(R Z4219 u43 43)⟩⟩,⟨⟨(R u84 Z1010 84),(R Z5382 u43 43),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1981 7),(R Z5988 u88 88),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3202 126),(R Z6754 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4558⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4820 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1288,(R Z5548 u56 56),Z1288,Z1288⟩,⟨Z2271,Z6200,Z2271,Z2271⟩,⟨Z3551,Z7163,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z422 65),(R Z5207 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1639 96),(R (R Z5758 u43 43) u56 56),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2629,Z6448,Z2629,Z2629⟩,⟨Z3803,(R Z7593 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z811,(R Z5304 u56 56),Z811,Z811⟩,⟨(R u100 Z1851 100),(R (R Z5832 u56 56) u117 117),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2952 121),(R Z6596 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4258,(R Z7765 u28 28),Z4258,Z4258⟩⟩,⟨⟨Z1054,(R Z5398 u112 112),Z1054,Z1054⟩,⟨(R Z2024 u111 111),(R Z6024 u116 116),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3319,Z6894,Z3319,Z3319⟩,(R (R Z4618 u43 43) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z4862 u76 76),Z141,Z141⟩,⟨Z1370,(R Z5565 u127 127),Z1370,Z1370⟩,⟨(R u126 Z2380 126),(R Z6256 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3644,(R (R Z7255 u28 28) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u78 Z484 78),(R Z5228 u112 112),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u65 Z1703 65),(R Z5776 u56 56),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,Z6490,Z2665,Z2665⟩,⟨Z3862,(R Z7648 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R Z885 u20 20),(R Z5324 u56 56),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1897,(R (R (R Z5849 u112 112) u117 117) u127 127),Z1897,Z1897⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6638,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨Z4307,Z7823,Z4307,Z4307⟩⟩,⟨⟨(R u30 Z1093 30),(R (R Z5414 u117 117) u127 127),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u121 Z2115 121),(R Z6062 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3359,(R Z6957 u116 116),Z3359,Z3359⟩,(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4770 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1167 71),(R (R Z5480 u43 43) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,Z6120,Z2177,Z2177⟩,⟨Z3428,Z7021,Z3428,Z3428⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z4885 u76 76) u112 112) u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u96 Z1427 96),Z5709,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u57 Z2515 57),Z6378,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3727,Z7388,Z3727,Z3727⟩⟩,⟨⟨Z599,(R Z5274 u56 56),Z599,Z599⟩,⟨(R u100 Z1751 100),(R (R (R Z5799 u43 43) u56 56) u112 112),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2839,(R Z6530 u88 88),Z2839,Z2839⟩,⟨(R (R Z4023 u76 76) u112 112),(R Z7712 u88 88),(R (R Z4023 u76 76) u112 112),(R (R Z4023 u76 76) u112 112)⟩⟩,⟨⟨(R Z942 u20 20),(R Z5370 u56 56),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1957,Z5958,Z1957,Z1957⟩,⟨(R Z3118 u116 116),(R Z6692 u111 111),(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R Z4410 u56 56)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4793 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1250 57),(R (R Z5505 u117 117) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2239,(R Z6160 u111 111),Z2239,Z2239⟩,⟨Z3503,(R Z7097 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z337 7),Z5193,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5737 u112 112) u127 127),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6418,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3775,Z7553,Z3775,Z3775⟩⟩,⟨⟨(R u78 Z683 78),(R Z5291 u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u100 Z1793 100),(R Z5818 u112 112),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2928 u88 88),(R Z6566 u28 28),(R Z2928 u88 88),(R Z2928 u88 88)⟩,⟨(R Z4225 u112 112),(R Z7750 u28 28),(R Z4225 u112 112),(R Z4225 u112 112)⟩⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R (R Z5386 u43 43) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1990 7),Z5996,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R (R Z6845 u28 28) u111 111),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩,Z4571⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4824 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1316,(R (R Z5552 u43 43) u112 112),Z1316,Z1316⟩,⟨Z2295,Z6212,Z2295,Z2295⟩,⟨Z3572,Z7211,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z430 65),(R Z5213 u43 43),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1659,(R Z5764 u117 117),Z1659,Z1659⟩,⟨Z2651,Z6460,Z2651,Z2651⟩,⟨Z3821,Z7612,Z3821,Z3821⟩⟩,⟨⟨(R u65 Z840 65),(R Z5308 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1859 100),(R (R Z5836 u56 56) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2956 121),Z6608,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4275,Z7776,Z4275,Z4275⟩⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R (R Z5402 u112 112) u127 127),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6032,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨Z3323,(R Z6898 u111 111),Z3323,Z3323⟩,Z4631⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4867 u76 76) u127 127),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1377,(R (R Z5569 u56 56) u112 112),Z1377,Z1377⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6268,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3651,Z7277,Z3651,Z3651⟩⟩,⟨⟨Z493,(R Z5232 u56 56),Z493,Z493⟩,⟨Z1717,(R Z5780 u56 56),Z1717,Z1717⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),(R Z6498 u88 88),(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩,⟨Z3868,Z7663,Z3868,Z3868⟩⟩,⟨⟨(R u84 Z894 84),Z5330,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1919 u69 69),(R Z5854 u56 56),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z3022 57),(R Z6648 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4330,Z7829,Z4330,Z4330⟩⟩,⟨⟨Z1121,Z5423,Z1121,Z1121⟩,⟨(R u121 Z2123 121),Z6072,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3376,Z6975,Z3376,Z3376⟩,(R Z4695 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4777 u76 76) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1174 71),Z5486,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2187,(R Z6130 u28 28),Z2187,Z2187⟩,⟨Z3434,Z7026,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4890 u76 76) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5716 u127 127),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u57 Z2525 57),Z6388,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3737,Z7506,Z3737,Z3737⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z5278 u43 43) u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1755,(R (R Z5804 u43 43) u56 56),Z1755,Z1755⟩,⟨Z2858,(R Z6542 u28 28),Z2858,Z2858⟩,⟨(R Z4043 u76 76),(R (R Z7727 u88 88) u111 111),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩,⟨⟨(R u84 Z947 84),Z5374,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1969,Z5968,Z1969,Z1969⟩,⟨(R Z3123 u116 116),(R (R Z6702 u111 111) u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R Z4419 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4797 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1270 121),(R Z5538 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,Z6168,Z2254,Z2254⟩,⟨Z3519,Z7114,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z344 7),(R Z5199 u43 43),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1574 u32 32),(R (R Z5747 u56 56) u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2608 u116 116),Z6432,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3782,Z7571,Z3782,Z3782⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z5295 u56 56) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u100 Z1799 100),(R Z5824 u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 Z2940 57),Z6574,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4237 u117 117),(R Z7755 u28 28),(R Z4237 u117 117),(R Z4237 u117 117)⟩⟩,⟨⟨Z1032,(R Z5390 u112 112),Z1032,Z1032⟩,⟨(R u7 Z1996 7),Z6006,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6885,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4586 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4853 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1336 u94 94),(R Z5557 u43 43),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6224 u111 111),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3611,Z7233,Z3611,Z3611⟩⟩,⟨⟨Z450,(R Z5218 u117 117),Z450,Z450⟩,⟨(R u1 Z1672 1),(R Z5768 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2657,Z6468,Z2657,Z2657⟩,⟨Z3835,Z7622,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z849 65),(R Z5312 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5841 u112 112),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u121 Z2960 121),(R Z6618 u111 111),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4283,(R Z7796 u116 116),Z4283,Z4283⟩⟩,⟨⟨Z1077,Z5406,Z1077,Z1077⟩,⟨(R (R Z2080 u72 72) u112 112),Z6046,(R (R Z2080 u72 72) u112 112),(R (R Z2080 u72 72) u112 112)⟩,⟨Z3328,Z6912,Z3328,Z3328⟩,Z4643⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4871 u43 43) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1384,Z5575,Z1384,Z1384⟩,⟨Z2409,(R Z6288 u116 116),Z2409,Z2409⟩,⟨Z3672,Z7283,Z3672,Z3672⟩⟩,⟨⟨Z535,Z5260,Z535,Z535⟩,⟨Z1732,(R Z5786 u56 56),Z1732,Z1732⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6506 u88 88),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3882,Z7672,Z3882,Z3882⟩⟩,⟨⟨(R u84 Z902 84),Z5334,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5860 u56 56),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z3046 121),Z6656,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4355 u117 117),Z7836,(R Z4355 u117 117),(R Z4355 u117 117)⟩⟩,⟨⟨(R (R Z1128 u88 88) u94 94),Z5456,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2131,Z6080,Z2131,Z2131⟩,⟨Z3384,(R Z6986 u88 88),Z3384,Z3384⟩,(R Z4707 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4721 u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1139 7),(R Z5469 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6096 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3412,(R (R Z6998 u28 28) u111 111),Z3412,Z3412⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4876 u76 76) u112 112),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1390,(R Z5580 u127 127),Z1390,Z1390⟩,⟨Z2459,(R Z6358 u88 88),Z2459,Z2459⟩,⟨Z3691,(R Z7322 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z548,(R Z5267 u127 127),Z548,Z548⟩,⟨(R u100 Z1740 100),(R (R Z5792 u43 43) u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u126 Z2812 126),(R Z6516 u88 88),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z3986 u76 76),(R Z7683 u116 116),(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩,⟨⟨Z909,(R Z5339 u127 127),Z909,Z909⟩,⟨Z1937,(R (R Z5867 u56 56) u127 127),Z1937,Z1937⟩,⟨(R u121 Z3060 121),Z6670,(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨Z4383,(R Z7842 u116 116),Z4383,Z4383⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4783 u76 76) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5495 u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2224,Z6142,Z2224,Z2224⟩,⟨Z3445,(R Z7036 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4895 u56 56) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1484,(R Z5728 u117 117),Z1484,Z1484⟩,⟨(R u121 Z2548 121),Z6404,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,(R Z7524 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z5284 u43 43) u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1765,(R (R Z5810 u43 43) u127 127),Z1765,Z1765⟩,⟨(R Z2876 u127 127),(R Z6552 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4211,(R (R Z7738 u28 28) u111 111),Z4211,Z4211⟩⟩,⟨⟨(R u84 Z998 84),(R Z5379 u56 56),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1975,Z5982,Z1975,Z1975⟩,⟨(R u126 Z3198 126),Z6713,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4549 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4817 u43 43) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1279 121),(R Z5544 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2267 u36 36) u43 43),(R Z6192 u88 88),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3546,(R (R Z7134 u28 28) u111 111),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z415 65),(R Z5204 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1584 96),(R (R Z5754 u43 43) u112 112),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2619,(R Z6442 u116 116),Z2619,Z2619⟩,⟨Z3799,(R Z7590 u28 28),Z3799,Z3799⟩⟩,⟨⟨(R u7 Z722 7),Z5301,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1846 100),(R Z5829 u56 56),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2949 121),(R Z6590 u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4249 u127 127),(R Z7762 u28 28),(R Z4249 u127 127),(R Z4249 u127 127)⟩⟩,⟨⟨Z1047,Z5395,Z1047,Z1047⟩,⟨(R u71 Z2016 71),(R Z6018 u111 111),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u96 Z3305 96) 126),(R Z6891 u28 28),(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩,(R Z4603 u43 43)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4859 u43 43) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1352,(R Z5562 u117 117),Z1352,Z1352⟩,⟨(R Z2344 u111 111),Z6248,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3637,(R Z7252 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u78 Z473 78),Z5225,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u65 Z1698 65),(R (R Z5773 u112 112) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2662 u116 116),Z6480,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3859,(R (R Z7641 u88 88) u116 116),Z3859,Z3859⟩⟩,⟨⟨Z864,Z5319,Z864,Z864⟩,⟨Z1885,(R (R Z5846 u112 112) u127 127),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6632,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4299 u117 117),(R Z7820 u111 111),(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩,⟨⟨(R u30 Z1084 30),(R Z5411 u127 127),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u57 Z2100 57),Z6056,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3353,Z6931,Z3353,Z3353⟩,(R Z4666 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4730 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1146 7),(R Z5476 u43 43),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2164,Z6104,Z2164,Z2164⟩,⟨Z3422,Z7016,Z3422,Z3422⟩⟩,⟨⟨(R u78 Z290 78),(R Z4881 u76 76),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u96 Z1421 96),(R Z5584 u56 56),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2507,Z6368,Z2507,Z2507⟩,⟨Z3710,(R (R Z7359 u28 28) u111 111),Z3710,Z3710⟩⟩,⟨⟨(R Z568 u16 16),Z5271,(R Z568 u16 16),(R Z568 u16 16)⟩,⟨Z1746,(R (R Z5796 u43 43) u112 112),Z1746,Z1746⟩,⟨(R u126 Z2818 126),(R (R Z6524 u88 88) u111 111),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z4015 u43 43) u76 76),(R (R Z7693 u28 28) u88 88),(R (R Z4015 u43 43) u76 76),(R (R Z4015 u43 43) u76 76)⟩⟩,⟨⟨(R Z938 u20 20),(R Z5366 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1951,(R (R Z5872 u56 56) u127 127),Z1951,Z1951⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6682 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨Z4399,(R Z7851 u116 116),Z4399,Z4399⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4790 u43 43) u76 76),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1235,(R Z5500 u56 56),Z1235,Z1235⟩,⟨(R Z2236 u111 111),Z6152,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3498,Z7083,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4901 u56 56) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1497 u94 94),(R (R Z5734 u112 112) u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6412 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3760,Z7546,Z3760,Z3760⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z5288 u117 117),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R (R Z1790 u36 36) u43 43),(R (R (R Z5815 u43 43) u56 56) u127 127),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R Z2925 u116 116),(R (R Z6560 u28 28) u111 111),(R Z2925 u116 116),(R Z2925 u116 116)⟩,⟨Z4221,(R (R Z7746 u28 28) u116 116),Z4221,Z4221⟩⟩,⟨⟨(R (R u84 Z1017 84) u88 88),(R (R Z5383 u43 43) u112 112),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u7 Z1984 7),(R Z5990 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3204 126),(R Z6808 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4561 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4821 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1293 30),Z5549,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u100 Z2276 100),Z6202,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3564,(R Z7167 u111 111),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z424 65),Z5208,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u80 Z1642 80) 96),(R Z5759 u43 43),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨Z2632,(R Z6450 u88 88),Z2632,Z2632⟩,⟨Z3805,(R (R Z7594 u28 28) u111 111),Z3805,Z3805⟩⟩,⟨⟨(R u1 Z814 1),Z5305,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1853 100),(R Z5833 u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2953 121),Z6600,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4270,(R (R (R Z7766 u28 28) u111 111) u116 116),Z4270,Z4270⟩⟩,⟨⟨Z1060,(R (R Z5399 u112 112) u117 117),Z1060,Z1060⟩,⟨Z2030,Z6026,Z2030,Z2030⟩,⟨Z3320,Z6895,Z3320,Z3320⟩,(R Z4623 u112 112)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4863 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1372,(R Z5566 u112 112),Z1372,Z1372⟩,⟨(R u126 Z2382 126),Z6260,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3645,Z7267,Z3645,Z3645⟩⟩,⟨⟨(R u78 Z485 78),Z5229,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u65 Z1704 65),Z5777,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,Z6492,Z2668,Z2668⟩,⟨Z3863,(R (R Z7649 u28 28) u111 111),Z3863,Z3863⟩⟩,⟨⟨(R Z887 u20 20),Z5325,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1899,(R (R Z5850 u56 56) u112 112),Z1899,Z1899⟩,⟨Z3018,(R Z6642 u111 111),Z3018,Z3018⟩,⟨(R Z4309 u127 127),(R Z7824 u111 111),(R Z4309 u127 127),(R Z4309 u127 127)⟩⟩,⟨⟨Z1108,(R Z5415 u56 56),Z1108,Z1108⟩,⟨(R u121 Z2117 121),(R Z6064 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,(R Z6961 u28 28),Z3372,Z3372⟩,(R Z4683 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4774 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1169 71),Z5482,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2183,Z6124,Z2183,Z2183⟩,⟨Z3430,Z7023,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4886 u56 56) u76 76) u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1429 84),Z5711,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2516 57),Z6380,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3729,(R Z7392 u111 111),Z3729,Z3729⟩⟩,⟨⟨Z612,Z5275,Z612,Z612⟩,⟨(R u100 Z1752 100),(R (R Z5800 u43 43) u112 112),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2842,(R Z6532 u88 88),Z2842,Z2842⟩,⟨(R Z4031 u76 76),(R Z7714 u88 88),(R Z4031 u76 76),(R Z4031 u76 76)⟩⟩,⟨⟨Z943,Z5371,Z943,Z943⟩,⟨Z1960,Z5960,Z1960,Z1960⟩,⟨(R Z3119 u116 116),(R Z6694 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4411 u56 56)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4794 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1251 57),(R Z5506 u56 56),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2240 u111 111),(R Z6162 u116 116),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3505,(R Z7104 u111 111),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z338 7),Z5194,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5740 u56 56),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2593,Z6422,Z2593,Z2593⟩,⟨Z3776,Z7557,Z3776,Z3776⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z5292 u112 112),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u100 Z1794 100),(R (R Z5819 u112 112) u117 117),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2929 u88 88) u116 116),(R Z6568 u28 28),(R (R Z2929 u88 88) u116 116),(R (R Z2929 u88 88) u116 116)⟩,⟨(R Z4226 u112 112),(R (R Z7752 u28 28) u116 116),(R Z4226 u112 112),(R Z4226 u112 112)⟩⟩,⟨⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R Z5387 u43 43) u56 56),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R u7 Z1992 7),Z5998,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3230,(R (R Z6846 u28 28) u116 116),Z3230,Z3230⟩,(R Z4579 u56 56)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4825 u76 76) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1317,(R Z5553 u43 43),Z1317,Z1317⟩,⟨Z2306,Z6214,Z2306,Z2306⟩,⟨Z3608,(R Z7217 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z431 65),Z5214,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),(R Z5765 u56 56),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2652,Z6462,Z2652,Z2652⟩,⟨Z3823,Z7613,Z3823,Z3823⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5309 u117 117) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1862 100),(R Z5837 u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2957 121),Z6612,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4278 u43 43),Z7777,(R Z4278 u43 43),(R Z4278 u43 43)⟩⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5403,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u100 Z2057 100),Z6034,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3324,(R Z6899 u116 116),Z3324,Z3324⟩,(R Z4638 u56 56)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4868 u43 43) u76 76),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1378,(R Z5570 u112 112),Z1378,Z1378⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6272,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3663,Z7278,Z3663,Z3663⟩⟩,⟨⟨Z514,Z5233,Z514,Z514⟩,⟨Z1720,(R (R Z5783 u56 56) u117 117),Z1720,Z1720⟩,⟨Z2731,(R Z6500 u88 88),Z2731,Z2731⟩,⟨Z3875,Z7667,Z3875,Z3875⟩⟩,⟨⟨Z897,(R Z5331 u43 43),Z897,Z897⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z5857 u56 56) u117 117),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u57 Z3029 57),Z6650,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4334 u43 43),(R Z7831 u111 111),(R Z4334 u43 43),(R Z4334 u43 43)⟩⟩,⟨⟨(R (R Z1123 u88 88) u94 94),Z5425,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u121 Z2125 121),Z6074,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3378,Z6976,Z3378,Z3378⟩,(R Z4699 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4778 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1175 71),(R Z5487 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2188,(R Z6132 u28 28),Z2188,Z2188⟩,⟨Z3437,Z7027,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4891 u56 56) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1447,(R (R Z5718 u43 43) u112 112),Z1447,Z1447⟩,⟨(R u121 Z2535 121),(R Z6392 u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3738,Z7508,Z3738,Z3738⟩⟩,⟨⟨(R Z621 u14 14),(R Z5279 u43 43),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1756,(R Z5805 u43 43),Z1756,Z1756⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6544 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R (R Z4046 u76 76) u127 127),(R (R Z7728 u88 88) u116 116),(R (R Z4046 u76 76) u127 127),(R (R Z4046 u76 76) u127 127)⟩⟩,⟨⟨(R u84 Z948 84),(R Z5375 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1971,Z5974,Z1971,Z1971⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6704 u111 111) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4522⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4798 u76 76) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1271 121),(R Z5539 u56 56),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2255,Z6172,Z2255,Z2255⟩,⟨Z3521,(R (R Z7118 u28 28) u88 88),Z3521,Z3521⟩⟩,⟨⟨Z387,Z5200,Z387,Z387⟩,⟨(R Z1577 u32 32),(R (R Z5749 u117 117) u127 127),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2610 u116 116),Z6434,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3783,(R (R Z7578 u28 28) u88 88),Z3783,Z3783⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5296 u112 112),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1805,(R Z5825 u56 56),Z1805,Z1805⟩,⟨(R u57 Z2945 57),Z6576,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4238 u117 117),(R (R Z7756 u28 28) u111 111),(R Z4238 u117 117),(R Z4238 u117 117)⟩⟩,⟨⟨Z1038,Z5391,Z1038,Z1038⟩,⟨(R u7 Z1997 7),Z6008,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6887,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4590 u43 43)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4854 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1337 u94 94),(R (R Z5558 u43 43) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6226 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3613,Z7234,Z3613,Z3613⟩⟩,⟨⟨Z456,(R Z5219 u56 56),Z456,Z456⟩,⟨(R u65 Z1689 65),(R Z5769 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,Z6472,Z2658,Z2658⟩,⟨Z3837,Z7623,Z3837,Z3837⟩⟩,⟨⟨(R u65 Z851 65),Z5313,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u100 Z1869 100) u116 116),(R (R Z5842 u112 112) u127 127),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u121 Z2961 121),(R Z6620 u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4286 u112 112),Z7797,(R Z4286 u112 112),(R Z4286 u112 112)⟩⟩,⟨⟨(R u30 Z1078 30),(R Z5407 u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2083,Z6048,Z2083,Z2083⟩,⟨Z3337,Z6913,Z3337,Z3337⟩,(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4872 u43 43) u76 76) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1385,(R Z5576 u127 127),Z1385,Z1385⟩,⟨Z2415,Z6292,Z2415,Z2415⟩,⟨Z3675,(R Z7285 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5261 u112 112),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1734 u36 36),(R (R Z5787 u56 56) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6508 u88 88),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3883,Z7674,Z3883,Z3883⟩⟩,⟨⟨(R u84 Z903 84),Z5335,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1924,(R (R Z5861 u56 56) u127 127),Z1924,Z1924⟩,⟨(R u121 Z3047 121),Z6658,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R Z4358 u56 56),(R Z7837 u111 111),(R Z4358 u56 56),(R Z4358 u56 56)⟩⟩,⟨⟨Z1129,(R Z5460 u117 117),Z1129,Z1129⟩,⟨Z2136,Z6084,Z2136,Z2136⟩,⟨Z3385,(R Z6988 u88 88),Z3385,Z3385⟩,(R (R Z4709 u56 56) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31842 ok31842)
