import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s34673 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 99517413499013) (lf 15033171979) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758931077) (lf 136353133035596) (lf 13758931077) (lf 13758931077)) (node (lf 1859779) (lf 909828289194442764) (lf 1859779) (lf 1859779))) (node (node (lf 221195) (lf 3424633) (lf 221195) (lf 221195)) (node (lf 103915728511117) (lf 1117009263874179100) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436448837) (lf 1103509461182251016) (lf 5436448837) (lf 5436448837)) (node (lf 630829) (lf 8191264177221939052564) (lf 630829) (lf 630829))) (node (node (lf 1812111379) (lf 1008900883859898412) (lf 1812111379) (lf 1812111379)) (node (lf 103915996995733) (lf 8043645206227906461748) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430134467) (lf 1103509463866605616) (lf 14430134467) (lf 14430134467)) (node (lf 2007261) (lf 7674755346455666966554) (lf 2007261) (lf 2007261))) (node (node (lf 10477894764999764770828) (lf 1035930177937129530) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 140200551866543) (lf 1144037459110920246) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101305045) (lf 828753600028393480) (lf 15101305045) (lf 15101305045)) (node (lf 3227927) (lf 909828291207708714) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597573) (lf 3211601) (lf 1597573) (lf 1597573)) (node (lf 12416508069) (lf 1117019160485757030) (lf 12416508069) (lf 12416508069)) (node (lf 12027736550504854511622) (lf 119861129461846) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1892455) (lf 7453160227091591118868) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835717) (lf 136348502523915) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 6862999537914772619308) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 1103486372243030036) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 8560009908611962896406) (lf 974899) (lf 974899))) (node (node (lf 3557007381) (lf 954862086377865268) (lf 3557007381) (lf 3557007381)) (node (lf 11437512784544503578662) (lf 119858847760436) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641470535) (lf 1103496271471706186) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204310257855) (lf 882806692772347936) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 4362346527) (lf 1116998270033264704) (lf 4362346527) (lf 4362346527)) (node (lf 106115691389105) (lf 9371810782835944980538) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825364451407) (lf 7453376393276635529224) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440925) (lf 999903583229689918) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 1409392645) (lf 1409392645)) (node (lf 15637815433) (lf 981883680853491740) (lf 15637815433) (lf 15637815433)) (node (lf 14027382921) (lf 125358956118106) (lf 14027382921) (lf 14027382921)) (node (lf 135805726941383) (lf 7305631310497920057364) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187975) (lf 116557292929052) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 9371810775139363586092) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972619) (lf 134702523744288) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 1044936278686892054) (lf 2007253) (lf 2007253))) (node (node (lf 3691241495) (lf 1144013270459334708) (lf 3691241495) (lf 3691241495)) (node (lf 103916399648923) (lf 1008908577555300406) (lf 103916399648923) (lf 103916399648923)) (node (lf 135804116066455) (lf 7010429355525432049672) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195139) (lf 828753601907441700) (lf 3195139) (lf 3195139))) (node (node (lf 123158188531856) (lf 1117009265149542484) (lf 123158188531856) (lf 123158188531856)) (node (lf 9445602264933327044768) (lf 126456320278586) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1144037465621479630) (lf 7231790286609372577804) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3260715) (lf 7674755370644922777670) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 12550758563) (lf 1008908577555300380) (lf 12550758563) (lf 12550758563)) (node (lf 12175202411205714526218) (lf 136354877866086) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16712016103) (lf 7453250299084138692628) (lf 16712016103) (lf 16712016103))) (node (node (lf 5435957257) (lf 1138716) (lf 5435957257) (lf 5435957257)) (node (lf 3557187619) (lf 954862082686631988) (lf 3557187619) (lf 3557187619)) (node (lf 14027432081) (lf 1103486373450989606) (lf 14027432081) (lf 14027432081)) (node (lf 17114783975) (lf 7453205266386399789082) (lf 17114783975) (lf 17114783975))) (node (node (lf 50029859676187) (lf 125353654517814) (lf 50029859676187) (lf 50029859676187)) (node (lf 864795044787683500) (lf 13690830902) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1558297154224275482) (lf 8191029983444245594120) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293449) (lf 855785095410728998) (lf 3293449) (lf 3293449))) (node (node (lf 8338730055520019054755) (lf 1117010363385823243) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 9150593972437638709312) (lf 1613893) (lf 1613893)) (node (lf 15101304993) (lf 7010456379322219577356) (lf 15101304993) (lf 15101304993)) (lf 3522871)))) (node (node (node (node (lf 548869) (lf 3342661) (lf 548869) (lf 548869)) (node (lf 56628540137507) (lf 1144037459983581280) (lf 56628540137507) (lf 56628540137507)) (node (lf 125908377247941) (lf 119860995244116) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 7674755338759085572108) (lf 7047258181) (lf 7047258181))) (node (node (lf 1269899) (lf 3187075) (lf 1269899) (lf 1269899)) (node (lf 792728653582860428) (lf 1117010363385823260) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510062301387) (lf 1103475376589717516) (lf 121510062301387) (lf 121510062301387)) (node (lf 1648378493358686254) (lf 6051225692985136201750) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 12013707411) (lf 11543085067) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 9150449850652492824628) (lf 103915996881045) (lf 103915996881045)) (node (lf 8043744303020015894674) (lf 134703731900490) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2089087) (lf 7453223284083444187168) (lf 2089087) (lf 2089087))) (node (node (lf 1279039888305586188) (lf 12483387450) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 139650863194286) (lf 1144039658134208566) (lf 139650863194286) (lf 139650863194286)) (node (lf 1826911) (lf 8191102041038283653128) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 7674755355251759988778) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1204363) (lf 3342673) (lf 1204363) (lf 1204363)) (node (lf 11879637129) (lf 16644104312) (lf 11879637129) (lf 11879637129)) (node (lf 15503777987) (lf 9150593984532266614870) (lf 15503777987) (lf 15503777987)) (node (lf 57731273252903) (lf 6051225691885624573972) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918828891648401546) (lf 98959536390151) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879702695) (lf 864785690750533676) (lf 11879702695) (lf 11879702695)) (node (lf 7449747535) (lf 1103503964429336596) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 7010510428015306260502) (lf 2007267) (lf 2007267))) (node (node (lf 5704687637) (lf 981883683873701940) (lf 5704687637) (lf 5704687637)) (node (lf 12953526453) (lf 8486529193584326639668) (lf 12953526453) (lf 12953526453)) (node (lf 12618104422856248672278) (lf 1103512764549021776) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153061708849987774) (lf 999900283084193824) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 6509830173) (lf 1026932874555457612) (lf 6509830173) (lf 6509830173)) (node (lf 141300197744817) (lf 9150539925943575281722) (lf 141300197744817) (lf 141300197744817)) (node (lf 105785658228184424664121374) (lf 8560199052099731406856) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277089) (lf 909835988728627270) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630814725) (lf 3277151) (lf 4630814725) (lf 4630814725)) (node (lf 1044931881714614408) (lf 1116991671687872540) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1712325) (lf 139652607492186) (lf 1712325) (lf 1712325)) (node (lf 9076870068535266394310) (lf 8560009907512451268628) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695883) (lf 117653515763723) (lf 1695883) (lf 1695883)) (node (lf 1369129474381414416) (lf 117659287601196) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 16040845519) (lf 1103509462792863776) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 7453367393773962166294) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134634630) (lf 105562176487478) (lf 10134634630) (lf 10134634630)) (node (lf 102816351084699) (lf 1116994970222805046) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711868629) (lf 8191020976244990836744) (lf 16711868629) (lf 16711868629)) (node (lf 3293443) (lf 7010555471708161441828) (lf 3293443) (lf 3293443))) (node (node (lf 2885984291) (lf 981902372551442443) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 9372062984415078187066) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 8191020978444014092300) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 8781650087062056714310) (lf 3211569) (lf 3211569)))) (node (node (node (lf 581639) (lf 3260783) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 1144016568389681180) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893214411) (lf 1103458883646619656) (lf 13893214411) (lf 13893214411)) (node (lf 2040041) (lf 7453277320681902964756) (lf 2040041) (lf 2040041))) (node (node (lf 9731940489) (lf 139647037456412) (lf 9731940489) (lf 9731940489)) (node (lf 12148170899) (lf 1026919677798301748) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 1103503965637296166) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 6272640667264605274138) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897477251082) (lf 1105974) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356211743) (lf 1117009263874179126) (lf 35738356211743) (lf 35738356211743)) (node (lf 121510733373595) (lf 7453178234893030866952) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244301) (lf 936849888703545382) (lf 3244301) (lf 3244301))) (node (node (lf 10773132750418740527108) (lf 1008926169741606923) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042021381) (lf 126456722931776) (lf 55531042021381) (lf 55531042021381)) (node (lf 17248821409) (lf 6272613637970259607564) (lf 17248821409) (lf 17248821409)) (lf 3506491)))) (node (node (node (node (lf 548875) (lf 3260743) (lf 548875) (lf 548875)) (node (lf 10847144912192639614982) (lf 15301959780) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172895966150788) (lf 125358553464916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134550210374361710628) (lf 5903633724897170210836) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 15033171996) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1103509461450686476) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 6051252714582900473878) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 98965106638900) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 8265096207105371308084) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1531270608053633044) (lf 134706147819630) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563640382) (lf 7453232291282698944544) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6375612447) (lf 954868683179196480) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028272) (lf 17046683702) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690034719) (lf 855785093397463048) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162395) (lf 909828291610361904) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 12416589989) (lf 17046683659) (lf 12416589989) (lf 12416589989)) (node (lf 127008023109831) (lf 126458199326806) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608643271) (lf 7305604288900155785236) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385041) (lf 9060139036) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 1144008871808253996) (lf 12819226795) (lf 12819226795)) (node (lf 6375989319) (lf 134702523662358) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 7453250300183650320406) (lf 2023635) (lf 2023635))) (node (node (lf 98966046916740) (lf 1035926879402246196) (lf 98966046916740) (lf 98966046916740)) (node (lf 136352328261812) (lf 126455917625396) (lf 136352328261812) (lf 136352328261812)) (node (lf 14967038151) (lf 6124949611188743929864) (lf 14967038151) (lf 14967038151)) (node (lf 17249067233) (lf 7674701306558673305632) (lf 17249067233) (lf 17249067233))) (node (node (lf 4362346513) (lf 1144026464598868044) (lf 4362346513) (lf 4362346513)) (node (lf 106115288670369) (lf 9371909862027747311674) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202833862875) (lf 5682263784414951669772) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211559) (lf 1044946176573243466) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 116553870131228) (lf 1400875) (lf 1400875)) (node (lf 1613961) (lf 9371972933313251541088) (lf 1613961) (lf 1613961)) (node (lf 9076870068535266164902) (lf 6272640663966070390804) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927837190414745734) (lf 119856096296988) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12953460909) (lf 125355869110316) (lf 12953460909) (lf 12953460909)) (node (lf 1513254010252525584) (lf 134702523777060) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 8523800663) (lf 8191264178321450680342) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675913) (lf 117656804573238) (lf 1543675913) (lf 1543675913)) (node (lf 846779546229620890) (lf 981890277923356726) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843413) (lf 6272568599774962565128) (lf 1843413) (lf 1843413)) (node (lf 3449251) (lf 7453340379872779288612) (lf 3449251) (lf 3449251))) (node (node (lf 6644129827) (lf 1008923973604081750) (lf 6644129827) (lf 6644129827)) (node (lf 13356277955) (lf 9371900858127027437632) (lf 13356277955) (lf 13356277955)) (node (lf 193520556703776) (lf 828744804203675660) (lf 193520556703776) (lf 193520556703776)) (lf 3375413))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (node (lf 3288703013) (lf 12885426204) (lf 3288703013) (lf 3288703013)) (node (lf 14698537163) (lf 1103475376321282056) (lf 14698537163) (lf 14698537163)) (node (lf 15235375275) (lf 936849887495585812) (lf 15235375275) (lf 15235375275))) (node (node (lf 10805715081) (lf 94567060127788) (lf 10805715081) (lf 10805715081)) (node (lf 1482805) (lf 7084387492795500675124) (lf 1482805) (lf 1482805)) (node (lf 5704933395) (lf 134702523826218) (lf 5704933395) (lf 5704933395)) (node (lf 25233924200) (lf 7010528444612839030810) (lf 25233924200) (lf 25233924200))) (node (node (lf 119857170497674) (lf 136347495350283) (lf 119857170497674) (lf 119857170497674)) (node (lf 69823216672799) (lf 14362001462) (lf 69823216672799) (lf 69823216672799)) (node (lf 999920078253867210) (lf 7231844327605877866504) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162383) (lf 7453340380972290916390) (lf 3162383) (lf 3162383))) (node (node (lf 15369281699) (lf 14630469643) (lf 15369281699) (lf 15369281699)) (node (lf 11953940565911115702276) (lf 9372062987713613070400) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 6913040483) (lf 7453205258689818394636) (lf 6913040483) (lf 6913040483)) (lf 3277119)))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 15503515811) (lf 15435874311) (lf 15503515811) (lf 15503515811)) (node (lf 56630687948871) (lf 136353669906516) (lf 56630687948871) (lf 56630687948871)) (node (lf 1099005867797004452) (lf 6493929535256949604372) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 81000834017453136398098442) (lf 3539327) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449485359) (lf 1117018059967332380) (lf 7449485359) (lf 7449485359)) (node (lf 936861435992506508) (lf 1103473178103300116) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718383) (lf 7010483406417541988374) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220629) (lf 864790093561856052) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 9371900851529957670964) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803989) (lf 1103496271203270726) (lf 14832803989) (lf 14832803989)) (node (lf 141304358887647) (lf 7010555469509138186272) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 4228112407) (lf 1035933476472012864) (lf 4228112407) (lf 4228112407)) (node (lf 175926222913568) (lf 8412580091001303466042) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825498701903) (lf 999900281473581064) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293467) (lf 8191264192615101841456) (lf 3293467) (lf 3293467)))) (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 15637880997) (lf 1116987273641295900) (lf 15637880997) (lf 15637880997)) (node (lf 15637995717) (lf 9372062999808240975958) (lf 15637995717) (lf 15637995717)) (node (lf 128108608413863) (lf 6272613642368306118676) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 647199) (lf 102263909990428) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 9150422824656682041388) (lf 16040583343) (lf 16040583343)) (node (lf 14027448519) (lf 1103512760656707606) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 882806692101259286) (lf 1728691) (lf 1728691))) (node (node (lf 954862087049461892) (lf 12080734260) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414164371814629402) (lf 864793387331960886) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122609976631495) (lf 5903624711100845686792) (lf 122609976631495) (lf 122609976631495)) (node (lf 17248821441) (lf 7674755349754201849888) (lf 17248821441) (lf 17248821441))) (node (node (lf 123708011454609) (lf 1035944471588290644) (lf 123708011454609) (lf 123708011454609)) (node (lf 7121298999747529801888) (lf 9150593969139103825978) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140202699612367) (lf 6272559594774731063308) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326247) (lf 7453376422963449479230) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 10994520702000933650442) (lf 136347495350300) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1908873) (lf 9372063005305799114848) (lf 1908873) (lf 1908873)) (node (lf 197919140266084) (lf 8191102047635353419796) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 3288473613) (lf 125353654517788) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 139649520484396) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027448525) (lf 1103509463061299236) (lf 14027448525) (lf 14027448525)) (node (lf 7986667575) (lf 6272613645666841002010) (lf 7986667575) (lf 7986667575))) (node (node (lf 153933104447496) (lf 119856096297014) (lf 153933104447496) (lf 153933104447496)) (node (lf 12685107373) (lf 12885426230) (lf 12685107373) (lf 12685107373)) (node (lf 136354475983060) (lf 7231799291609604079624) (lf 136354475983060) (lf 136354475983060)) (node (lf 3178761) (lf 828755801064947750) (lf 3178761) (lf 3178761))) (node (node (lf 15235063971) (lf 14362402902) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 119859653066816) (lf 15235342531) (lf 15235342531)) (node (lf 17248821471) (lf 6125012663782550487052) (lf 17248821471) (lf 17248821471)) (lf 3522869))) (node (node (node (lf 1122437) (lf 3539315) (lf 1122437) (lf 1122437)) (node (lf 97318390292621) (lf 1117004865827602460) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 1103490769484300296) (lf 44535388921925) (lf 44535388921925)) (node (lf 15168258218) (lf 7453367392674450538516) (lf 15168258218) (lf 15168258218))) (node (node (lf 14027071633) (lf 954857688331354156) (lf 14027071633) (lf 14027071633)) (node (lf 1387137825643986964) (lf 102266661453876) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698586323) (lf 1103489672657010736) (lf 14698586323) (lf 14698586323)) (node (lf 9445854497302812360888) (lf 999900282681540634) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18143888236557) (lf 963872583899070522) (lf 18143888236557) (lf 18143888236557)) (node (lf 96114251522628260181950494) (lf 1117012562409111606) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 999919527894007962) (lf 8560009900915381501960) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293455) (lf 8191264187117543702566) (lf 3293455) (lf 3293455))) (node (node (lf 15369347237) (lf 1144034160575987723) (lf 15369347237) (lf 15369347237)) (node (lf 117111747289283) (lf 119860458373196) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789603) (lf 7453232280287582666764) (lf 15369789603) (lf 15369789603)) (lf 3408193))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 90117) (lf 90117)) (node (lf 125906229502117) (lf 1117015860944044043) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369674949) (lf 139651667968076) (lf 15369674949) (lf 15369674949)) (node (lf 1859747) (lf 936849886958714892) (lf 1859747) (lf 1859747))) (node (node (lf 352267) (lf 3449251) (lf 352267) (lf 352267)) (node (lf 103915460010125) (lf 1144030862041055260) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 1103512759717183496) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 8560199058696801173524) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 1026915282369413164) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 8265006135112823734324) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 1103512762401538096) (lf 14430134419) (lf 14430134419)) (node (lf 2007229) (lf 8560199061995336056858) (lf 2007229) (lf 2007229))) (node (node (lf 1279039888305635348) (lf 12482723847) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105565935583406) (lf 1035953265466703926) (lf 105565935583406) (lf 105565935583406)) (node (lf 15101305037) (lf 7010510420318724866056) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 7453340383171314171946) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204359) (lf 3244369) (lf 1204359) (lf 1204359)) (node (lf 11208532105) (lf 1117019160754192486) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821735768159698950) (lf 9150566962934502342742) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273482311) (lf 8191029990041315360788) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 774698310208405636) (lf 139647037456395) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449468967) (lf 98967589650476) (lf 7449468967) (lf 7449468967)) (node (lf 5436465227) (lf 1103489670777962516) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 8781370837496880168982) (lf 679987) (lf 679987))) (node (node (lf 5704491029) (lf 963869285364187188) (lf 5704491029) (lf 5704491029)) (node (lf 11437512784544503578646) (lf 8412724202890844700724) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65427317907527) (lf 1103503968053215306) (lf 65427317907527) (lf 65427317907527)) (node (lf 140203773386943) (lf 891813892027105312) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6509830175) (lf 1144019867529101376) (lf 6509830175) (lf 6509830175)) (node (lf 106115691389089) (lf 112162668904506) (lf 106115691389089) (lf 106115691389089)) (node (lf 69825364418639) (lf 8191246156226359771144) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490077) (lf 1044939579503476798) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 2483134469) (lf 2483134469)) (node (lf 15637880969) (lf 1008905279020367900) (lf 15637880969) (lf 15637880969)) (node (lf 1908935) (lf 9371972930014716657754) (lf 1908935) (lf 1908935)) (node (lf 135805726941351) (lf 7453205263087864905748) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433745) (lf 116553869918219) (lf 1433745) (lf 1433745)) (node (lf 1369121227842879504) (lf 112161729380396) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16040714443) (lf 1103489671583268896) (lf 16040714443) (lf 16040714443)) (node (lf 2007221) (lf 7305766419586253045782) (lf 2007221) (lf 2007221))) (node (node (lf 5838725143) (lf 102263641554998) (lf 5838725143) (lf 5838725143)) (node (lf 105015911276715) (lf 1026922976333217846) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076798001593970114710) (lf 7231790284410349322248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227907) (lf 7453232293481722200100) (lf 3227907) (lf 3227907))) (node (node (lf 123158188531856) (lf 1144030862645379156) (lf 123158188531856) (lf 123158188531856)) (node (lf 9445602263833815416992) (lf 9371981919621785370682) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1144037465621446862) (lf 7305577262904345001996) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3309867) (lf 8191291226307494019142) (lf 3309867) (lf 3309867)))) (node (node (node (lf 73735) (lf 3342697) (lf 73735) (lf 73735)) (node (lf 6862972516324592599178) (lf 1026922976333217820) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12175256455500821782538) (lf 139653412798566) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1908967) (lf 7674611227969055965204) (lf 1908967) (lf 1908967))) (node (node (lf 3288604689) (lf 136348502523932) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 963869282075590708) (lf 3959873587) (lf 3959873587)) (node (lf 123709085556881) (lf 1103490771497566246) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783959) (lf 6272631660065350516762) (lf 17114783959) (lf 17114783959))) (node (node (lf 50031738724379) (lf 126452897726518) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 1117004865827602486) (lf 1564735) (lf 1564735)) (node (lf 1558295504352788506) (lf 8559964864919107715080) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326217) (lf 882806693175001126) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 1117010364661170262) (lf 1351717) (lf 1351717)) (node (lf 55531042021443) (lf 9371954901322555981888) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890896033) (lf 7305604284502109274124) (lf 123709890896033) (lf 123709890896033)) (lf 3359035)))) (node (node (node (node (lf 286727) (lf 3162439) (lf 286727) (lf 286727)) (node (lf 56628540203047) (lf 15301640199) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747289221) (lf 9150566961834990714964) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 8191264172823892541452) (lf 7047258149) (lf 7047258149))) (node (node (lf 1400971) (lf 3219847) (lf 1400971) (lf 1400971)) (node (lf 846773498580123788) (lf 1035947767908483100) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912724082829) (lf 1103478675124649996) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648386740299874350) (lf 6272586621870053474326) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 14161191059) (lf 1116987274648551468) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 9371810779537410097204) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 134704134553680) (lf 1744981) (lf 1744981)) (node (lf 69826975096895) (lf 828753601639006240) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 2214846491) (lf 1116994970222805003) (lf 2214846491) (lf 2214846491)) (node (lf 139650796044462) (lf 15435874358) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332690034775) (lf 8781397851398063046664) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424537) (lf 8191264189316566958122) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3375445) (lf 1335435) (lf 1335435)) (node (lf 12416508041) (lf 16643981323) (lf 12416508041) (lf 12416508041)) (node (lf 14430101703) (lf 125358687682646) (lf 14430101703) (lf 14430101703)) (node (lf 61029808365607) (lf 6272586620770541846548) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 918828891447050372) (lf 98965106622492) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819243183) (lf 1026915279751790636) (lf 12819243183) (lf 12819243183)) (node (lf 5302214727) (lf 1103509461987557396) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 7231871356900223533078) (lf 2007251) (lf 2007251))) (node (node (lf 46732801187861) (lf 981883680853491723) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184565) (lf 125356405981236) (lf 136902151184565) (lf 136902151184565)) (node (lf 12618104419007622332438) (lf 1103509466953613406) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1153061708313116862) (lf 1044936279357980704) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 35736342732817) (lf 13691347020) (lf 35736342732817) (lf 35736342732817)) (node (lf 141300197744801) (lf 9371900854828492554298) (lf 141300197744801) (lf 141300197744801)) (node (lf 105785658228184424395685918) (lf 8781559980984648679432) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178789) (lf 999907981276201030) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279761125512) (lf 1144013269854748700) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15638077637) (lf 9372063002007264231514) (lf 15638077637) (lf 15638077637)) (node (lf 9076870068535266394278) (lf 6272631656766815633428) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1433735) (lf 117657073008668) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 119858310889516) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125297862) (lf 1103512761327796256) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147479) (lf 7453376400973216923670) (lf 8121147479) (lf 8121147479))) (node (node (lf 117657878806662) (lf 105562444922934) (lf 117657878806662) (lf 117657878806662)) (node (lf 855787295844221098) (lf 918839882200645686) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1843415) (lf 8559955857719852957704) (lf 1843415) (lf 1843415)) (node (lf 3318163) (lf 7453277329477995986980) (lf 3318163) (lf 3318163))) (node (node (lf 2886000675) (lf 981902375839809622) (lf 2886000675) (lf 2886000675)) (node (lf 6644342851) (lf 112163071557696) (lf 6644342851) (lf 6644342851)) (node (lf 193520556818512) (lf 8559955859918876213260) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244337) (lf 8560226109981379395658) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122439) (lf 3285391) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 954868679756480540) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980291) (lf 1103463281693196296) (lf 13758980291) (lf 13758980291)) (node (lf 16040878283) (lf 855785094202769428) (lf 16040878283) (lf 16040878283))) (node (node (lf 10805715085) (lf 139646432673803) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 12080037940) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 1103509463195516966) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161192) (lf 828753601236353050) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85232590957989897410068490) (lf 442379) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956087) (lf 1144030862041055286) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245066955) (lf 6125039683181291503624) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260685) (lf 999900283486847014) (lf 3260685) (lf 3260685))) (node (node (lf 10773348923200854310916) (lf 1008926172627337306) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953868503918561476612) (lf 9371981922920320254016) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 141302345375905) (lf 828750301761896460) (lf 141302345375905) (lf 141302345375905)) (lf 3522875)))) (node (node (node (node (lf 286739) (lf 3293511) (lf 286739) (lf 286739)) (node (lf 10847144912193109417990) (lf 1117018060974129252) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1630279) (lf 9150611997831264501844) (lf 1630279) (lf 1630279)) (node (lf 128108474425509) (lf 6051207677487115059220) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 1144037459110920220) (lf 3288719403) (lf 3288719403)) (node (lf 121510062301325) (lf 1103464382010146836) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911055) (lf 6125039690877872898070) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 98965375074356) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 8412670159695316156468) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1531270608053633044) (lf 1103509464806129726) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563509310) (lf 8191102054232423186464) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2080595991) (lf 954868683447631936) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028256) (lf 1144050653250650166) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690001999) (lf 882806691161735176) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195163) (lf 7453340386469849055280) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3539285) (lf 1597603) (lf 1597603)) (node (lf 11879620745) (lf 1144050653854679160) (lf 11879620745) (lf 11879620745)) (node (lf 8486466157489704943750) (lf 9371981935014948159574) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777095) (lf 7453178241490100633620) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647185) (lf 3624108043) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 7084387488397454164012) (lf 16040452267) (lf 16040452267)) (node (lf 7449731143) (lf 1103490770423824406) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 8191120063133374562326) (lf 2023603) (lf 2023603))) (node (node (lf 116558232961156) (lf 12080021511) (lf 116558232961156) (lf 116558232961156)) (node (lf 1531963) (lf 136351522422836) (lf 1531963) (lf 1531963)) (node (lf 14967038103) (lf 7453115184498247565320) (lf 14967038103) (lf 14967038103)) (node (lf 17249067201) (lf 8560145022098342395936) (lf 17249067201) (lf 17249067201))) (node (node (lf 6509830161) (lf 963886877550231636) (lf 6509830161) (lf 6509830161)) (node (lf 141300197695665) (lf 119859250413626) (lf 141300197695665) (lf 141300197695665)) (node (lf 140202833862871) (lf 5903624713299868942348) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227943) (lf 999913478834339920) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 123151745204252) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1908945) (lf 126458870415456) (lf 1908945) (lf 1908945)) (node (lf 9076870067985174806694) (lf 828753600833699860) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187857) (lf 123151744991243) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 9150611975841031946284) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502292496) (lf 1103489671851704356) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523800631) (lf 8560199059796312801302) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214780937) (lf 117653515976715) (lf 2214780937) (lf 2214780937)) (node (lf 855786745484361882) (lf 1008911876090232886) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711950549) (lf 6493929528659879837704) (lf 16711950549) (lf 16711950549)) (node (lf 3514795) (lf 8191237164420267802660) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 1026938371845161046) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 117660629778496) (lf 13624713411) (lf 13624713411)) (node (lf 15101321437) (lf 7453160222693544607756) (lf 15101321437) (lf 15101321437)) (lf 3391797))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 3288702989) (lf 1116998268757737500) (lf 3288702989) (lf 3288702989)) (node (lf 14698504387) (lf 1103478674856214536) (lf 14698504387) (lf 14698504387)) (node (lf 15973761226) (lf 999900282278887444) (lf 15973761226) (lf 15973761226))) (node (node (lf 11879456905) (lf 94567328563244) (lf 11879456905) (lf 11879456905)) (node (lf 29140480991253) (lf 7822257255745224917044) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107619411) (lf 1103492970789290026) (lf 6107619411) (lf 6107619411)) (node (lf 16712130745) (lf 7453250302382673575962) (lf 16712130745) (lf 16712130745))) (node (node (lf 119859250946186) (lf 136348770959414) (lf 119859250946186) (lf 119859250946186)) (node (lf 96111964126363120197550110) (lf 1117010363385823286) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999920078253867162) (lf 7305631303900850290696) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211535) (lf 7453376409769309945894) (lf 3211535) (lf 3211535))) (node (node (lf 99517413499043) (lf 14630871130) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758931139) (lf 116561923440716) (lf 13758931139) (lf 13758931139)) (node (lf 15504023779) (lf 7010501415318493364236) (lf 15504023779) (lf 15504023779)) (lf 3309887)))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 15436144742) (lf 15503581351) (lf 15503581351)) (node (lf 12027664488512300269574) (lf 139652204838996) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9003056068993060733092) (lf 828744804740546580) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 95117487743109) (lf 9059926027) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154468903) (lf 15435874332) (lf 3154468903) (lf 3154468903)) (node (lf 990906280989769868) (lf 1103475377126588436) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203773452495) (lf 7305631311597431685142) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1946329107) (lf 918833289358835764) (lf 1946329107) (lf 1946329107)) (node (lf 65425170161687) (lf 8412679166894570913844) (lf 65425170161687) (lf 65425170161687)) (node (lf 14295802005) (lf 1103503967784779846) (lf 14295802005) (lf 14295802005)) (node (lf 141304358887615) (lf 7231916398394055458848) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6375596055) (lf 12886007872) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421881) (lf 8486367067296275890234) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825498701855) (lf 1044936277747367944) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326235) (lf 8560199074089963962416) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 1409359877) (lf 1409359877)) (node (lf 15637717129) (lf 98959670804508) (lf 15637717129) (lf 15637717129)) (node (lf 13356277897) (lf 8412724223781565628506) (lf 13356277897) (lf 13356277897)) (node (lf 131407143526599) (lf 828750302298767380) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647215) (lf 105562176487452) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 9371783753541599313964) (lf 1450033) (lf 1450033)) (node (lf 14966989007) (lf 1103492969715548186) (lf 14966989007) (lf 14966989007)) (node (lf 1108019663920054450) (lf 891813891356016662) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 116560313360516) (lf 1116991672695062580) (lf 116560313360516) (lf 116560313360516)) (node (lf 1414162721943142426) (lf 954865381221548086) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 118211661586583) (lf 6124985639985762959368) (lf 118211661586583) (lf 118211661586583)) (node (lf 1157564758855778496) (lf 8191264183819008819232) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 12886220944) (lf 14227767307) (lf 12886220944) (lf 12886220944)) (node (lf 9445602264933595545776) (lf 9371954898024021098554) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140202699579599) (lf 6493920523659648335884) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162411) (lf 7674755366246876266558) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3391845) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 139646432886812) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476048404616) (lf 126459138850916) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 197920146923622) (lf 6494019607249497178132) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 5435957261) (lf 126452897726492) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 9372062976718496792620) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 1103512761596231716) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114800375) (lf 6493974574551758274586) (lf 17114800375) (lf 17114800375))) (node (node (lf 153933775552520) (lf 123154362794038) (lf 153933775552520) (lf 153933775552520)) (node (lf 12953559221) (lf 1116998268757737526) (lf 12953559221) (lf 12953559221)) (node (lf 1794139) (lf 7305586267904576503816) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 7453250308979743342630) (lf 3211529) (lf 3211529))) (node (node (lf 11476983971) (lf 14362001419) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 9150566950839874437184) (lf 14161633475) (lf 14161633475)) (node (lf 15101321377) (lf 6272586616372495335436) (lf 15101321377) (lf 15101321377)) (lf 3359031))) (node (node (node (lf 1187977) (lf 3252619) (lf 1187977) (lf 1187977)) (node (lf 103915460059301) (lf 981901273039798300) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436448843) (lf 1103492968507588616) (lf 5436448843) (lf 5436448843)) (node (lf 130857051963562) (lf 7674728321559367811092) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14027202705) (lf 963864887317676076) (lf 14027202705) (lf 14027202705)) (node (lf 169328347742228) (lf 9150422829054728552500) (lf 169328347742228) (lf 169328347742228)) (node (lf 14295916739) (lf 1103490772168654896) (lf 14295916739) (lf 14295916739)) (node (lf 2105589) (lf 7453340374375221149722) (lf 2105589) (lf 2105589))) (node (node (lf 15944730714125) (lf 981886982408585274) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405487) (lf 1144034160575987766) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305051) (lf 8781370829800298774536) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 8560289140584953397286) (lf 3326223) (lf 3326223))) (node (node (lf 12148056197) (lf 1144034161448697946) (lf 12148056197) (lf 12148056197)) (node (lf 125908377182403) (lf 123158993305676) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892579) (lf 6494019602851450667020) (lf 1892579) (lf 1892579)) (lf 3440961))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 1144037459715145824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295801989) (lf 117661971955796) (lf 14295801989) (lf 14295801989)) (node (lf 1876069) (lf 7453340366678639755276) (lf 1876069) (lf 1876069))) (node (node (lf 614411) (lf 3506553) (lf 614411) (lf 614411)) (node (lf 6936768500368374268044) (lf 1026938369496236060) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448781) (lf 1103463281961631756) (lf 5436448781) (lf 5436448781)) (node (lf 69826438291535) (lf 8781559987581718446100) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10134659219) (lf 11543085063) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 8412580087702768582708) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569923) (lf 134703329247300) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 828752502127362080) (lf 1810621) (lf 1810621))) (node (node (lf 1279039888305635340) (lf 12483354682) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 139650863194298) (lf 15301640246) (lf 139650863194298) (lf 139650863194298)) (node (lf 14832804045) (lf 7453232278088559411208) (lf 14832804045) (lf 14832804045)) (node (lf 3293463) (lf 7453367404769078444074) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335431) (lf 3260753) (lf 1335431) (lf 1335431)) (node (lf 15637733541) (lf 1144040758250029158) (lf 15637733541) (lf 15637733541)) (node (lf 13893165251) (lf 8412724221582542372950) (lf 13893165251) (lf 13893165251)) (node (lf 61029942616135) (lf 8559964871516177481748) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 918813498284261508) (lf 94567060045852) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449600047) (lf 9150395803058917769260) (lf 7449600047) (lf 7449600047)) (node (lf 5436465223) (lf 1103490770289606676) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 7453223278585886048278) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3556941829) (lf 963869282075574283) (lf 3556941829) (lf 3556941829)) (node (lf 11437512780695877238806) (lf 123157382692916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232641372183) (lf 1103509465611436106) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153061708850118878) (lf 909828290536620064) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 2214830097) (lf 1144019867797536832) (lf 2214830097) (lf 2214830097)) (node (lf 141300197744825) (lf 9150503897146556252218) (lf 141300197744825) (lf 141300197744825)) (node (lf 69825364418591) (lf 7674755336560062316552) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522845) (lf 999906881764573252) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3162463) (lf 4630618117) (lf 4630618117)) (node (lf 828759099600830600) (lf 1026919677798285340) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1630345) (lf 126458467762266) (lf 1630345) (lf 1630345)) (node (lf 131407143297191) (lf 7674566191972782178324) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695889) (lf 116557561364508) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 9150503889449974857772) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972615) (lf 1103490771094913056) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 7453340372176197894166) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 102258474139659) (lf 5838921751) (lf 5838921751)) (node (lf 105015911276699) (lf 1035930175722176566) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101255893) (lf 7305577260705321746440) (lf 15101255893) (lf 15101255893)) (node (lf 3252619) (lf 7010528450110397169700) (lf 3252619) (lf 3252619))) (node (node (lf 1335331) (lf 1144030862041055243) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 136351925076026) (lf 1597507) (lf 1597507)) (node (lf 1144036915530088654) (lf 7453151215494289850380) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3326251) (lf 8781587036667273412678) (lf 3326251) (lf 3326251)))) (node (node (node (lf 188423) (lf 3162479) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 12482723868) (lf 1417261) (lf 1417261)) (node (lf 12175256455500754599946) (lf 9372063008604333998182) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712016101) (lf 828759098391920660) (lf 16712016101) (lf 16712016101))) (node (node (lf 5436088337) (lf 136347495137291) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 981883680853508148) (lf 12550840499) (lf 12550840499)) (node (lf 15101206673) (lf 1103492970520854566) (lf 15101206673) (lf 15101206673)) (node (lf 16577781975) (lf 6493992588950267789338) (lf 16577781975) (lf 16577781975))) (node (node (lf 85231410240267290920763402) (lf 126453166161974) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 1008922871206674486) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610379350219) (lf 8781325793804024987656) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178765) (lf 891813892429758502) (lf 3178765) (lf 3178765))) (node (node (lf 55528894275619) (lf 1144031962157006934) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042086981) (lf 125357211287616) (lf 55531042086981) (lf 55531042086981)) (node (lf 17248821457) (lf 7453178237092054122508) (lf 17248821457) (lf 17248821457)) (lf 3391803)))) (node (node (node (node (lf 155659) (lf 3211591) (lf 155659) (lf 155659)) (node (lf 10846928735012479320070) (lf 15301927012) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907840311429) (lf 123159530176596) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139018789) (lf 8560199054298754662412) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1663115) (lf 3416479) (lf 1663115) (lf 1663115)) (node (lf 846771849111306380) (lf 14630469660) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 112713566560397) (lf 134702523580428) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584176538181550126) (lf 828747003898052630) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10403111059) (lf 1116987273641295883) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 112162266251316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 186922681647172) (lf 134705074077790) (lf 186922681647172) (lf 186922681647172)) (node (lf 69826438225983) (lf 7231871362397781671968) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214846487) (lf 1116994971498381370) (lf 2214846487) (lf 2214846487)) (node (lf 1581121) (lf 1144040757645852726) (lf 1581121) (lf 1581121)) (node (lf 53332690034767) (lf 7453250292487068925960) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490073) (lf 8560199070791429079082) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3391829) (lf 1597579) (lf 1597579)) (node (lf 15637880999) (lf 16644137080) (lf 15637880999) (lf 15637880999)) (node (lf 15503843527) (lf 9150611998930776129622) (lf 15503843527) (lf 15503843527)) (node (lf 56631493189671) (lf 6493947549655459119124) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 139275) (lf 98959536390155) (lf 139275) (lf 139275)) (node (lf 16040468655) (lf 11543167020) (lf 16040468655) (lf 16040468655)) (node (lf 6375989323) (lf 1103473178237517846) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 7453232285785140805654) (lf 2007219) (lf 2007219))) (node (node (lf 117110136283283) (lf 981883684142137396) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622837) (lf 9150611980239078457396) (lf 16711622837) (lf 16711622837)) (node (lf 12618104422856248573974) (lf 1103512766159634536) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1148553160883421374) (lf 7305766425083811184672) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 53328528777233) (lf 1117004866834595916) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115557171361) (lf 117660227125306) (lf 106115557171361) (lf 106115557171361)) (node (lf 105785658223678075989245982) (lf 8781650052977196253192) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227941) (lf 1071965575314260038) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3342687) (lf 10000343173) (lf 10000343173)) (node (lf 1044936280432230536) (lf 102258474139676) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14027366537) (lf 125359358771296) (lf 14027366537) (lf 14027366537)) (node (lf 8781695141208057757862) (lf 7453223277486374420500) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695879) (lf 119855827861532) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 123156845821996) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 1103475378200330276) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 8191246163922941165590) (lf 8121147447) (lf 8121147447))) (node (node (lf 14362534022) (lf 116557292929078) (lf 14362534022) (lf 14362534022)) (node (lf 855787295844221082) (lf 954868679756480566) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711950551) (lf 5903633718300100444168) (lf 16711950551) (lf 16711950551)) (node (lf 3326211) (lf 909828290805055524) (lf 3326211) (lf 3326211))) (node (node (lf 3422871587) (lf 1008923973335646294) (lf 3422871587) (lf 3422871587)) (node (lf 5033746499) (lf 116561118134336) (lf 5033746499) (lf 5033746499)) (node (lf 193520556818464) (lf 8781316788803793485836) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309873) (lf 8781587038866296668234) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1237127) (lf 3309935) (lf 1237127) (lf 1237127)) (node (lf 3020251149) (lf 963875879145439260) (lf 3020251149) (lf 3020251149)) (node (lf 14698520779) (lf 1103472077786349576) (lf 14698520779) (lf 14698520779)) (node (lf 16040878251) (lf 891813891221798932) (lf 16040878251) (lf 16040878251))) (node (node (lf 11879456909) (lf 139647305891868) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 1116991671687888948) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 1103512761730449446) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161192) (lf 7453232287984164061210) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 120409073868947) (lf 1138742) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705591) (lf 1026938369496236086) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245066907) (lf 828750301493461000) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293453) (lf 1044936279760633894) (lf 3293453) (lf 3293453))) (node (node (lf 11611185315) (lf 14630469639) (lf 11611185315) (lf 11611185315)) (node (lf 11953940561512599404548) (lf 136352327729216) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9445746397716005126304) (lf 7010483400919983849484) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211583)))) (node (node (node (node (lf 548899) (lf 3342663) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 1117018059967332363) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630151012419) (lf 9371972926716181774420) (lf 56630151012419) (lf 56630151012419)) (node (lf 128108474179749) (lf 6124994653782087483412) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81000833945388945089052676) (lf 3441023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 1035953265466703900) (lf 3288719399) (lf 3288719399)) (node (lf 990906280989769924) (lf 1103469879568367636) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040911023) (lf 6493974572352735019030) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 837768495797583924) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680295) (lf 116560312827956) (lf 34638307680295) (lf 34638307680295)) (node (lf 186922681532436) (lf 1103490773510832196) (lf 186922681532436) (lf 186922681532436)) (node (lf 141304358953199) (lf 8560036935707285307424) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 4228112411) (lf 963875882433953856) (lf 4228112411) (lf 4228112411)) (node (lf 1441187619047604256) (lf 7822284280641524072506) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825498701911) (lf 891813890416492552) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244315) (lf 7453376415266868084784) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815461) (lf 1144050654123114616) (lf 15637815461) (lf 15637815461)) (node (lf 14027382981) (lf 136353804124246) (lf 14027382981) (lf 14027382981)) (node (lf 131407277777063) (lf 6051252713483388846100) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385035) (lf 9328574492) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 8412553061706957799468) (lf 12819226791) (lf 12819226791)) (node (lf 7449862223) (lf 1103496267982045206) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 7453277321781414592534) (lf 1859795) (lf 1859795))) (node (node (lf 116560313360530) (lf 12080701492) (lf 116560313360530) (lf 116560313360530)) (node (lf 34638576050203) (lf 139650057355316) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577650887) (lf 5534689829625983565832) (lf 16577650887) (lf 16577650887)) (node (lf 17249018081) (lf 7453367399271520305184) (lf 17249018081) (lf 17249018081))) (node (node (lf 6510092321) (lf 963886874261880843) (lf 6510092321) (lf 6510092321)) (node (lf 141300197695649) (lf 9150566947541339553850) (lf 141300197695649) (lf 141300197695649)) (node (lf 140202833862863) (lf 6051198665889813790732) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260711) (lf 1044957171689521246) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 10994466657705893576714) (lf 125351036895260) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1712265) (lf 136354475212896) (lf 1712265) (lf 1712265)) (node (lf 1908841) (lf 7231871355800711905300) (lf 1908841) (lf 1908841))) (node (node (lf 1140957193) (lf 125353386082332) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 126455380754476) (lf 106114751766673) (lf 106114751766673)) (node (lf 1513262256791076880) (lf 1103490771363348516) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7986798679) (lf 8781559988681230073878) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214764553) (lf 119855827861558) (lf 2214764553) (lf 2214764553)) (node (lf 12953559227) (lf 1026926274868150326) (lf 12953559227) (lf 12953559227)) (node (lf 2040021) (lf 828744803935240200) (lf 2040021) (lf 2040021)) (node (lf 3547567) (lf 7674755351953225105444) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 1035945571099918422) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 9371909865326282195008) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212065) (lf 5903651734897633214476) (lf 123710025212065) (lf 123710025212065)) (lf 3424565))) (node (node (node (lf 1140924421) (lf 3424627) (lf 1140924421) (lf 1140924421)) (node (lf 3020201997) (lf 1144019866924613660) (lf 3020201997) (lf 3020201997)) (node (lf 8043708269824413548682) (lf 134702523547656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15973761194) (lf 1044936278552674324) (lf 15973761194) (lf 15973761194))) (node (node (lf 14026940553) (lf 837764092583575563) (lf 14026940553) (lf 14026940553)) (node (lf 169328347856932) (lf 8043618184630142189620) (lf 169328347856932) (lf 169328347856932)) (node (lf 5839151171) (lf 1103509463463952426) (lf 5839151171) (lf 5839151171)) (node (lf 17249018041) (lf 7453277323980437848090) (lf 17249018041) (lf 17249018041))) (node (node (lf 981886983751221386) (lf 139647037456438) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 96114251527134608856825886) (lf 1144031961552699446) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 999920078253801626) (lf 7453205256490795139080) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244303) (lf 8191246172719034187814) (lf 3244303) (lf 3244303))) (node (node (lf 12148121765) (lf 1117012563684425818) (lf 12148121765) (lf 12148121765)) (node (lf 14295802051) (lf 9150539935839179931724) (lf 14295802051) (lf 14295802051)) (node (lf 1876195) (lf 7453223273088327909388) (lf 1876195) (lf 1876195)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 15435874315) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736546106338197510) (lf 9372062998708729348180) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1099004218327990436) (lf 7010438369321756573716) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112709673787525) (lf 98965106622475) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228243499) (lf 16643981340) (lf 4228243499) (lf 4228243499)) (node (lf 990904631520952460) (lf 1103478675661520916) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1144045712428351662) (lf 7453205264187376533526) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3556941843) (lf 954862086109429812) (lf 3556941843) (lf 3556941843)) (node (lf 65424633159703) (lf 117659824472116) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 1103509465343000646) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310388959) (lf 7453277327278972731424) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375858207) (lf 12885426187) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421873) (lf 105565599039546) (lf 106115691421873) (lf 106115691421873)) (node (lf 52232909938767) (lf 7453340364479616499720) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375389) (lf 8781560002974881234992) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 12416589961) (lf 837768490630152220) (lf 12416589961) (lf 12416589961)) (node (lf 1712327) (lf 123159932829786) (lf 1712327) (lf 1712327)) (node (lf 131407143526567) (lf 7010483405318030360596) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81605370723245044590002182) (lf 105562444922908) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 105564659515436) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730831) (lf 1103472079396962336) (lf 16040730831) (lf 16040730831)) (node (lf 2040053) (lf 909828289865531414) (lf 2040053) (lf 2040053))) (node (node (lf 1237015) (lf 1116991671687872523) (lf 1237015) (lf 1237015)) (node (lf 11584834533905444192282) (lf 963872580610506806) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122609976533143) (lf 6493920521460625080328) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162371) (lf 8560199065293870940192) (lf 3162371) (lf 3162371))) (node (node (lf 15033704592) (lf 1117009264881107028) (lf 15033704592) (lf 15033704592)) (node (lf 9445602264933595545760) (lf 125356808634426) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1008928926708973774) (lf 828743704692031500) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195179) (lf 8191264200311683235902) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 13221798021) (lf 13221798021)) (node (lf 11611234467) (lf 864793387331960860) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 136354743648356) (lf 1663051) (lf 1663051)) (node (lf 15638257893) (lf 828755799856988180) (lf 15638257893) (lf 15638257893))) (node (node (lf 2214731785) (lf 1105948) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 837768490630168628) (lf 3691421747) (lf 3691421747)) (node (lf 15101206735) (lf 1103478676869480486) (lf 15101206735) (lf 15101206735)) (node (lf 16712130791) (lf 828750302701420570) (lf 16712130791) (lf 16712130791))) (node (node (lf 153933775536136) (lf 123151745204235) (lf 153933775536136) (lf 153933775536136)) (node (lf 12953559213) (lf 1144019866924613686) (lf 12953559213) (lf 12953559213)) (node (lf 52232909840411) (lf 7453160220494521352200) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 828759099599880230) (lf 3227913) (lf 3227913))) (node (node (lf 12013887651) (lf 14362435670) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 8412724209487914467392) (lf 15235375299) (lf 15235375299)) (node (lf 123710025113761) (lf 6493947545257412608012) (lf 123710025113761) (lf 123710025113761)) (lf 3408183))) (node (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 1026937269984591900) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 1103496267042521096) (lf 44535388921869) (lf 44535388921869)) (node (lf 827469) (lf 7453376399873705295892) (lf 827469) (lf 827469))) (node (node (lf 7674638256168252833928) (lf 963864887586111532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101716973740181) (lf 9371783757939645825076) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916691) (lf 1103496269726875696) (lf 14295916691) (lf 14295916691)) (node (lf 2105565) (lf 7453367395972985421850) (lf 2105565) (lf 2105565))) (node (node (lf 18143888187405) (lf 981886982677020730) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117051) (lf 1026943867054456886) (lf 140200686117051) (lf 140200686117051)) (node (lf 14832853205) (lf 7453223270889304653832) (lf 14832853205) (lf 14832853205)) (node (lf 3162391) (lf 8781650069469870669862) (lf 3162391) (lf 3162391))) (node (node (lf 15369412773) (lf 1035951068658057312) (lf 15369412773) (lf 15369412773)) (node (lf 14295867589) (lf 125358016593996) (lf 14295867589) (lf 14295867589)) (node (lf 15504007363) (lf 7453250294686092181516) (lf 15504007363) (lf 15504007363)) (lf 3506497))))) (node (node (node (node (node (lf 286725) (lf 3227973) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 1144037459110920203) (lf 1368103) (lf 1368103)) (node (lf 15369543813) (lf 9150548947436481200212) (lf 15369543813) (lf 15369543813)) (node (lf 6778806341) (lf 7453367388276404027404) (lf 6778806341) (lf 6778806341))) (node (node (lf 1155211) (lf 3539321) (lf 1155211) (lf 1155211)) (node (lf 846773498580123812) (lf 14362001436) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912724082885) (lf 1103472078054785036) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438291503) (lf 5903651740395191353366) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403094675) (lf 11543830572) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 105565196386356) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569875) (lf 134703463465030) (lf 14698569875) (lf 14698569875)) (node (lf 140753864720572) (lf 7010501426313609642016) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1279038238836817932) (lf 12482723851) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1144019871287689390) (lf 1117018059967332406) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1008927827197329612) (lf 7674593206973476683784) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3326231) (lf 7453376411968333201450) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597575) (lf 3293521) (lf 1597575) (lf 1597575)) (node (lf 12416589991) (lf 16643981319) (lf 12416589991) (lf 12416589991)) (node (lf 14430036163) (lf 123159664394326) (lf 14430036163) (lf 14430036163)) (node (lf 61029942616103) (lf 5903651739295679725588) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7527046280383705464964) (lf 94567328481308) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 837764092583657516) (lf 11879702699) (lf 11879702699)) (node (lf 6376005711) (lf 1103496267847827476) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 828753600967917590) (lf 2023669) (lf 2023669))) (node (node (lf 5704425477) (lf 963869285632622644) (lf 5704425477) (lf 5704425477)) (node (lf 11437512784544503480342) (lf 9371954894725486215220) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12618104422856248672326) (lf 1103509466014089296) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153061708850118846) (lf 936849888300892192) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 4362346525) (lf 963882479503720524) (lf 4362346525) (lf 4362346525)) (node (lf 106115691323553) (lf 116560715481146) (lf 106115691323553) (lf 106115691323553)) (node (lf 105784551419033653416149022) (lf 8191264170624869285896) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178785) (lf 1044942878038360132) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483200005) (lf 3244383) (lf 2483200005) (lf 2483200005)) (node (lf 1044936280432230564) (lf 12080021532) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15637995657) (lf 136354072559706) (lf 15637995657) (lf 15637995657)) (node (lf 135805189808295) (lf 8191075026037589147668) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433739) (lf 117656804573212) (lf 1433739) (lf 1433739)) (node (lf 1369129474381430800) (lf 116559775957036) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16040714439) (lf 1103496268653133856) (lf 16040714439) (lf 16040714439)) (node (lf 8523817079) (lf 8560145016600784257046) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517546408279781031942) (lf 102263909990454) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911211163) (lf 12482723894) (lf 105015911211163) (lf 105015911211163)) (node (lf 1761493) (lf 7453151213295266594824) (lf 1761493) (lf 1761493)) (node (lf 3260675) (lf 7453250307880231714852) (lf 3260675) (lf 3260675))) (node (node (lf 2617548835) (lf 981902375571374166) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 139650460008506) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 7674512144379207122956) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 8560289158177139441734) (lf 3178801) (lf 3178801)))) (node (node (node (lf 319495) (lf 3244399) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 1116994970222805020) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410416455883) (lf 139654620758136) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908965) (lf 7010555462912068419604) (lf 1908965) (lf 1908965))) (node (node (lf 5436219409) (lf 136348770959388) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 1008905279020384308) (lf 12148170915) (lf 12148170915)) (node (lf 1008921229322190992) (lf 1103496269055787046) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1144050661371723990) (lf 7453223280784909303834) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 85232590831888008332066826) (lf 442375) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 14227767350) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610379350171) (lf 6125012661583527231496) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 909828290939273254) (lf 3195149) (lf 3195149))) (node (node (lf 55528894341157) (lf 1144031962425442390) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412128261) (lf 9371972915721065496640) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101206689) (lf 6051252709085342334988) (lf 15101206689) (lf 15101206689)) (lf 3440955)))) (node (node (node (node (lf 286731) (lf 3227975) (lf 286731) (lf 286731)) (node (lf 10847144907794593103878) (lf 15301640203) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377182341) (lf 9371954912317672259668) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778560549) (lf 5682272796012252938260) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 846773498580074636) (lf 1026943867054456860) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849485) (lf 1103490769752735756) (lf 121509793849485) (lf 121509793849485)) (node (lf 13503584176538181550126) (lf 7453178242589612261398) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12013723795) (lf 1116987274916986924) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 8043735278220454035508) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 186922681647124) (lf 134705745166440) (lf 186922681647124) (lf 186922681647124)) (node (lf 1720444884563640414) (lf 7305658338692754096160) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 4228128799) (lf 1144016569262653498) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 16643981366) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701915) (lf 7453277314084833198088) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522841) (lf 8781559999676346351658) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (node (lf 15637733513) (lf 17046757502) (lf 15637733513) (lf 15637733513)) (node (lf 15503909063) (lf 9371972927815693402198) (lf 15503909063) (lf 15503909063)) (node (lf 61029808136231) (lf 828747003763834900) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253969) (lf 98965375057948) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 1116987273641377836) (lf 11745452199) (lf 11745452199)) (node (lf 7449731147) (lf 1103478675795738646) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 8191102048734865047574) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283269) (lf 1008905281637974068) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711688377) (lf 9371972909123995729972) (lf 16711688377) (lf 16711688377)) (node (lf 14430134471) (lf 5460866824533992112136) (lf 14430134471) (lf 14430134471)) (node (lf 17249067257) (lf 7453340377673756033056) (lf 17249067257) (lf 17249067257))) (node (node (lf 53330676293661) (lf 1117004865827602443) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557105825) (lf 9150548933142830039098) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025195735) (lf 5534689831825006821388) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162407) (lf 936859785516154954) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 1044936280432214152) (lf 105557411676188) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1908933) (lf 9150612004428334268512) (lf 1908933) (lf 1908933)) (node (lf 9076843046387410583718) (lf 7674584206371291693076) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695919) (lf 119852807454731) (lf 1695919) (lf 1695919)) (node (lf 12953460911) (lf 9150593961442522431532) (lf 12953460911) (lf 12953460911)) (node (lf 12396644407632502292496) (lf 1103478676735262756) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523800679) (lf 7674755344256643710998) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214780949) (lf 116553870131211) (lf 2214780949) (lf 2214780949)) (node (lf 855787295844155546) (lf 963875879145439286) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 2040023) (lf 6124994647185017716744) (lf 2040023) (lf 2040023)) (node (lf 3350935) (lf 1044936279626416164) (lf 3350935) (lf 3350935))) (node (node (lf 6644097059) (lf 1008923970718318603) (lf 6644097059) (lf 6644097059)) (node (lf 6644359235) (lf 9150539929242110165056) (lf 6644359235) (lf 6644359235)) (node (lf 1585320401457250336) (lf 5682272791614206427148) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326257) (lf 8781695136252470034526) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1368199) (lf 3342703) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 1026926274868150300) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198019) (lf 1103473177297993736) (lf 13893198019) (lf 13893198019)) (node (lf 16040681643) (lf 909828289731313684) (lf 16040681643) (lf 16040681643))) (node (node (lf 14026940557) (lf 810742500255236140) (lf 14026940557) (lf 14026940557)) (node (lf 837768498751226002) (lf 1144013269854765108) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5704933443) (lf 1103478677137915946) (lf 5704933443) (lf 5704933443)) (node (lf 25233924214) (lf 6494019610548032061466) (lf 25233924214) (lf 25233924214))) (node (node (lf 102264984453258) (lf 136348502523958) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216672815) (lf 1035945568885194806) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245001371) (lf 7010483398720960593928) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 1071957877524906022) (lf 3326221) (lf 3326221))) (node (node (lf 12148056227) (lf 14630838362) (lf 12148056227) (lf 12148056227)) (node (lf 11953940565910645915652) (lf 139650862661696) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1859683) (lf 7305631306099873546252) (lf 1859683) (lf 1859683)) (lf 3244351)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419427) (lf 1144039658738401380) (lf 11745419427) (lf 11745419427)) (node (lf 56630687883331) (lf 126458065109076) (lf 56630687883331) (lf 56630687883331)) (node (lf 1099005867797004484) (lf 6272568606372032331796) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 81000834017446539126980612) (lf 3506559) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 15301640220) (lf 4228259887) (lf 4228259887)) (node (lf 8117504253868195217548) (lf 1103472078591655956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718415) (lf 828750302432985110) (lf 17114718415) (lf 17114718415))) (node (node (lf 7748434236364146507923) (lf 837768496066019380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 9150539922645040398388) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916693) (lf 1103509465208782916) (lf 14295916693) (lf 14295916693)) (node (lf 141304358953151) (lf 7453250305681208459296) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 6375596059) (lf 963875882702389312) (lf 6375596059) (lf 6375596059)) (node (lf 1441187619047604256) (lf 7896071256936496496698) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690001951) (lf 909828288926007304) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277083) (lf 7674755358550294872112) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 12416491657) (lf 11543085084) (lf 12416491657) (lf 12416491657)) (node (lf 1630405) (lf 139652339056726) (lf 1630405) (lf 1630405)) (node (lf 135805324288199) (lf 6125039689778361270292) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 385055) (lf 102263641554972) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 102266124582956) (lf 16040452263) (lf 16040452263)) (node (lf 14027448523) (lf 1103509462121775126) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 855785094336987158) (lf 1859763) (lf 1859763))) (node (node (lf 954862087049461892) (lf 12080021515) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414164371814629418) (lf 9372062981116543303732) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14430036119) (lf 5682263782215928414216) (lf 14430036119) (lf 14430036119)) (node (lf 17249018049) (lf 7453376406470775062560) (lf 17249018049) (lf 17249018049))) (node (node (lf 87046201075363972919820304) (lf 1008922873824018516) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 141300197630113) (lf 123157785346106) (lf 141300197630113) (lf 141300197630113)) (node (lf 140202699612375) (lf 6124985642184786214924) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309863) (lf 7453367415764194721854) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 10994520702001000833034) (lf 442396) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 15638077577) (lf 139653010145376) (lf 15638077577) (lf 15638077577)) (node (lf 66527500755045) (lf 7453232284685629177876) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731789) (lf 125351036682251) (lf 2214731789) (lf 2214731789)) (node (lf 12953460881) (lf 136350985551916) (lf 12953460881) (lf 12953460881)) (node (lf 1513262256791060496) (lf 1103496268921569316) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 7986798647) (lf 6051252716781923729434) (lf 7986798647) (lf 7986798647))) (node (node (lf 153933775552532) (lf 119852807667723) (lf 153933775552532) (lf 153933775552532)) (node (lf 12685107381) (lf 1035933474257109046) (lf 12685107381) (lf 12685107381)) (node (lf 2040033) (lf 7010438362724686807048) (lf 2040033) (lf 2040033)) (node (lf 3383707) (lf 8191264186018032074788) (lf 3383707) (lf 3383707))) (node (node (lf 12013838499) (lf 1035945571368353878) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 8412697187890150195264) (lf 14161600707) (lf 14161600707)) (node (lf 15101321425) (lf 6051225687487578062860) (lf 15101321425) (lf 15101321425)) (lf 3506485))) (node (node (node (lf 1188959098322862084) (lf 3506547) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318390292645) (lf 13690830876) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 1103489669972656136) (lf 1679437) (lf 1679437)) (node (lf 15973564586) (lf 7453340371076686266388) (lf 15973564586) (lf 15973564586))) (node (node (lf 11879587985) (lf 918828891312324652) (lf 11879587985) (lf 11879587985)) (node (lf 169328347856916) (lf 8264979113515059462196) (lf 169328347856916) (lf 169328347856916)) (node (lf 14430150867) (lf 134702523875376) (lf 14430150867) (lf 14430150867)) (node (lf 16712016057) (lf 909828290133966874) (lf 16712016057) (lf 16712016057))) (node (node (lf 18143888236565) (lf 139647305891894) (lf 18143888236565) (lf 18143888236565)) (node (lf 96114251527134608588390430) (lf 14630469686) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 990912328639266970) (lf 8191075019440519381000) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260687) (lf 7674755353052736733222) (lf 3260687) (lf 3260687))) (node (node (lf 11611185285) (lf 1144034161180262490) (lf 11611185285) (lf 11611185285)) (node (lf 15369543875) (lf 117661435084876) (lf 15369543875) (lf 15369543875)) (node (lf 15369789635) (lf 828753600296828940) (lf 15369789635) (lf 15369789635)) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (node (lf 11879637157) (lf 15436177510) (lf 11879637157) (lf 11879637157)) (node (lf 12027736550504384708614) (lf 8412697199984778100822) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1099005867796758692) (lf 7305586274501646270484) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 112711552868493) (lf 116557292929035) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 17046683676) (lf 7449468971) (lf 7449468971)) (node (lf 990906280989720716) (lf 134702523645972) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 974931) (lf 8191075027137100775446) (lf 974931) (lf 974931))) (node (node (lf 5704425491) (lf 954862082686615563) (lf 5704425491) (lf 5704425491)) (node (lf 11437260579116744491030) (lf 9150548929844295155764) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1761367) (lf 1103512763877933126) (lf 1761367) (lf 1761367)) (node (lf 140204310388927) (lf 855785095008075808) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1318945) (lf 1116998269764829248) (lf 1318945) (lf 1318945)) (node (lf 106115691421857) (lf 9150449853951027707962) (lf 106115691421857) (lf 106115691421857)) (node (lf 69825364451415) (lf 7453367386077380771848) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391773) (lf 909831590682116158) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 15637881009) (lf 864790088797028380) (lf 15637881009) (lf 15637881009)) (node (lf 15638077639) (lf 9150593986731289870426) (lf 15638077639) (lf 15638077639)) (node (lf 127008828350631) (lf 7231844334202947633172) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187979) (lf 112159246352412) (lf 1187979) (lf 1187979)) (node (lf 35737416605713) (lf 9150449846254446313516) (lf 35737416605713) (lf 35737416605713)) (node (lf 13893198023) (lf 1103473178908606496) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 999900282413105174) (lf 2007269) (lf 2007269))) (node (node (lf 3691175955) (lf 1116991672963498036) (lf 3691175955) (lf 3691175955)) (node (lf 105016045559963) (lf 981886979388424246) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804653068439) (lf 828743704423596040) (lf 135804653068439) (lf 135804653068439)) (node (lf 3187075) (lf 8781559994178788212768) (lf 3187075) (lf 3187075))) (node (node (lf 15033958561) (lf 1117009263874179083) (lf 15033958561) (lf 15033958561)) (node (lf 9445602264933595480224) (lf 9371972912422530613306) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1144037465621479638) (lf 7010429357724455305228) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3244331) (lf 8560199081786545356862) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7231862348606289805445) (lf 3228009) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12550774955) (lf 954865381221548060) (lf 12550774955) (lf 12550774955)) (node (lf 99739700883462732043010058) (lf 139653278580836) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257893) (lf 7010528441314304147476) (lf 15638257893) (lf 15638257893))) (node (node (lf 3288473609) (lf 229387) (lf 3288473609) (lf 3288473609)) (node (lf 3959857203) (lf 864790088797044788) (lf 3959857203) (lf 3959857203)) (node (lf 15101206733) (lf 134702523793446) (lf 15101206733) (lf 15101206733)) (node (lf 16712130775) (lf 7305631313796454940698) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 125353386082358) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 1026932871938015286) (lf 12685058221) (lf 12685058221)) (node (lf 1558297154224275530) (lf 7674521149379438624776) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260681) (lf 7453277330577507614758) (lf 3260681) (lf 3260681))) (node (node (lf 15235113123) (lf 1117010364392734806) (lf 15235113123) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 123158187999296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305041) (lf 828747003226963980) (lf 15101305041) (lf 15101305041)) (lf 3424567))) (node (node (node (lf 106507) (lf 3408249) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 14227767324) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1103503963624030216) (lf 42336231399437) (lf 42336231399437)) (node (lf 827437) (lf 7674755343157132083220) (lf 827437) (lf 827437))) (node (node (lf 1204243) (lf 981879286095626284) (lf 1204243) (lf 1204243)) (node (lf 103915996995749) (lf 7822284277342989189172) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698602707) (lf 1103503966308384816) (lf 14698602707) (lf 14698602707)) (node (lf 2105533) (lf 7453376403172240179226) (lf 2105533) (lf 2105533))) (node (node (lf 10477894764999764770828) (lf 1008908580441292858) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 140200686117039) (lf 15033172022) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832853197) (lf 6272640657369000624136) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 7453277332776530870314) (lf 3211543) (lf 3211543))) (node (node (lf 15369281669) (lf 15033491552) (lf 15369281669) (lf 15369281669)) (node (lf 15369609413) (lf 9150611993433217990732) (lf 15369609413) (lf 15369609413)) (node (lf 15504007331) (lf 7453277316283856453644) (lf 15504007331) (lf 15504007331)) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p34673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdac52e5181838e08328bfc2cf01a145a60389168a2fb0c64853517b810642f28bcc80b0eb145de3c9880ca2b3018c8ac5175817a20643b95173879a119285dd0bb017945c614d90a6a2df03ec8b5516d901a20664458818a2d7022c15380d0a2d314dc0a5516781da03428b1c063017a1dc4444875900ee001c854480f876206ea3bac0bd0ee21dd4444887b0eb2203c8b1841aa2cb01bc15480d0a2c306540409160a2c7002403b51618206457e18c90bca2bb00e404b515b81be12ac3a25159858e405c85351578946018c1e6841ca2ab018c20e515381be12c43148744a2a3207c268477b8ef602f28a7c70d06f1453605e914b8ee222243ac80769feb17247fa5149a1d6208a3a2c0630e89451e3b880bca15342a4107513da27a02f2439c88d10e61a928a2c33506e5450e87587caa2830e3c163513f8b92135285dd0bb042544f63bb87f190d61fc2850c017017a42843a0513b90961f0a89cc06d0a66052a403c87b100d44de08290f6902b1fd440a51358fe644ce4258798a17342e405e51318ee602f2858c335017a42c40b24ff5817a13547fa8770a25f44641cc512da1d61da2895c4f30b161582894c58b18a1094e0418252a24f0d9c1c8512591261f9644687e4a24721ac3e0512190521fd43b7511f812644763e1884b0ed9446e04380ed04fe438288cc8810ff51d2642587488f4f1e9c0db511789da42523a9c7531061445681685cca2271b1c3765061912620fe446883e8fc741843f1488191062202888c7790179225e41d8857112d20b6446882ca21f053c17b501585be0bda3ddc7bb202a0b02886c1cb21bb4374853506b872241ac3f1510ba1020bd2884c6d10b2a1c4a883c2df05e944163ec88012207221c7ed51018fb2200444386eea1ff0b8c1b68338a10b03ac84e488f9122223c84250fd897a034287dc4c90b8143e6074874ea1ef01b40a450f587464012874c2df21d143ce05e90a10f7943c644487baa1df072c3178214a1db21ec3d950eb90f61d7285ec065017a42f40a350e985ea414c19c50e791221f8a872d0810dd9438e3de90c30585420e84186ec8ecf222c3b350a3a1460b0a870c0550145437e04180670396433c86ec25521b71ec486cc88b0f7942ee85d87b2a1af019c86750b98ee222243b2474f810e012c051474b902a02f43a7877a8e7f1ebc3db873f0e961d6440990b8a1ab1dd405e4745817a1dc43ba873f0e8a1d6440790b9a17201da869c87b101d43463db884b1025433e0e5820ea19b0f342928422a19703e4864c5e70385431e2ed85c0a18b024c16087672187222c3e450c1811a12dc06850bf90f61e0285ec781217721ec3ba47cd8e961f3285cc00908394276043909c8efb22243be50b790d61e5a856d0ad0f5d42d644487ae8f27222c3c9480b9112202a859c0bd21631e4c850c88b0ee51e9e05e90a10f4d05ce0448172a15f04140a447838f0621ac3da50ad91121d62855c74b0f6d42a63db80bd0e961de20bac08902e9429e0e5820c82eb04340ba50a58582428e05e87c7214322243b8509f846a0f0a84ec0530145426e061838aa1333f8c3754fe7811205d23f0c6c71fcd1d563aa87e0a12f0bdc829d0530fc54256287909390621bbc3a9c753110942463ab9064a11f1b1c84287578eae223a846c1a90b99422e19c86a30ac142260b18182a10f20c416f87530fae0bda842c6c70e25411682287e2a1070bdc840c87f0fa722343e9507f90fe1bba3a8c8810ea21fec1c84835906a1d5e3ab887d0ddd41f615d8390a0f713ac287507982320bda83bd05b0b9941d635182f6a0e71b1c377507183b200d2837c1af0b9941b60da85cca0d71d5c3fb50698b9a13ac4299067905e143a832c6d30e25418e0da8392a0c31d5c3fb8392a0bf0e4c191905d8fee1f6e44887daa0b720b44468850a0b306bc1c9505789e615823eac7d507261d443fd5055911e414e44887d0a0a30b7417b504f8afe1c1a826c145064521d643a86a4a0971e84417c883105d412608a81130d751e363a9878ca08f20ac41ec89110794116448887ca0871d443ef8322a083149c81fc82b207b224441a503b8f4240e644187d4a06f1b640a28528a06b0ac413150338b0a102424a50318afe11b424a502f8b9640b6440888310a5185e35f8616a0571cbc37c50298da60dac190502789d6143213dc1d504f6098a80fc4c5203d40961be834c8a7314f429c8116a047160c0de50218606042409845eb87aa17aa80fc5310b794076361832906b60c2a80dc00700020a5410790198586405e3d7901591121f1a809c35906a14046399900f86ba1c1a806c0c50379402e408863790d61e0a318c6310c6e1aea804c35705ca0c2a803c0c9019a00d20ecc1d703b21aea802c0f10375400e26480d08a13042c28450018b06126a7ffc0f103793ff6183813a908b22244224ffb820a04ca7fcc583093d2afe55f8359173d3fde07b82d89feb222440f4ff3855a1a722f5c08d097e11d22f1c5eb0bc61c1a7f8c6c303fa187a7f7c1bb037a1ce42ea8706890f02341e98487096e11d27f6c1db04c5216e446885a9fd7160c3834fe98c8a3f5226ec4dd09ca03427f3c6ed1fcb1c447f1c87d1fc322444474fdf8d961bba7eec11502e13f6e36686ee9fb313ec27e80349faf0b8c1b283369fab076c157821c9fa7162c7e8c4f30abd) (ReplayFast.packedGroup 6 0xa5c04181cb0f2e3a3c6e9833504b21ef444587c904d2036416147978632072c0418067052e1e5c6f2826921b91e5e18c81cb0106019c14b8335167d1e0614b8f5b1dda3ab46fc8083032a0cd408180d904d2095c3de87c31116212c3e4879902ca05e478880f10ef32de416043c1852e0f043c08eb106323e043bc80e708aa3e223bcc7970f5e22243e387788f2f019c11b91811e8d1e0614b87811d1e0c640e5808300ce429c3d9887b0f7e09541338ee7046e3bda3c0c1cb0106019c14b833504b21efc3de887b11161ecc3e4878101ce45f40e58067052e3af476782431da6110410786291d951e0614b877981d21d3c13282c287833bb41e080e708aa3dda1e0cf5b066a0f023b8c2371ecd0f0607482970e9e1de413290e2858b0b141e08f711f263bec7c18d9d1d8a019c14a80810396037c0c9815302a23cbc73b80eb213a1c2c1328fbd04aa1ef444587730f92464c16087811f7516860408b7a87830b141e08f5f1eb636147768ead01060cd40ca81030ee205ac2d08083052e03ac3bc87970e163de23cbc7bd11161fb43b98f8e8ef3020c043825904ae072413290e11e851dc619a8083052e1dc22d0c1531e2116762ce90bd028e16843c291a506f116762cf859d227a0de23b8c79710d61f0412b815302a2099478890851cad0f06162806705420f048cf83191d1e3ad46ae8eb10102065406f8335039609643df87bd0f8621ec445884b0eba1eb43b987c90fda1e6405e84a10ee2156c3bc8ed10f6e450474e47b7832a03ac3db8b79871a06ea3dbc2a106ea1c24863477981be02f48c984b11d9e3b2c21a8ec9007e01da3b8c08102d603fc00281011c42014c09882f1060e3a9413381e887830a8403383c11ad23bcc74780830396054c8538ee10f66054443d8e330f7e4214132825487830a84033808116f2021c7bf8eb11b1a33cc0a980df1e2e03ac7c081511cc2014c052870b07821de40df85e10bce17a43838495060a146c09d470b8bb606f21e0c70b037e0f0439883c58e521abc33c42c59fde1edc1e287711ebe3d6c6c28eed1bf20a5c041833501be065401c826904ae1ef43e1888b10961dcc3e487ed0eda024c0bc8f111f1e3de4162838d23690b1614b82c49f1f037c0318297017a464c2d08f7706ea1e061c690ca8ee30c648d58e8e878b3fbc7c78fef0f6e02040ca83c51ebe3d6c6c28ead1bf20a5c19a8063020609a412b87bf0f7a21ec44587810fda051c8a2837902a6167c1c68f11236a3de21e2c1950102019c15087711b1e3dfc75a8dff066a072c08180d5007209643df87bd10f6222c3a187810f661dcc00b8147042a02f41e284150a3e18842508f95086701c421947718542019c040877116f30cd40e58b3f84b21efc43d87b3214d1dc615081950102156c7588d8d1bfa054c06f8f171f021de43b885db16f2070c80f85bd01f23e1c28f8f89094a45823b8c195054205447308f8102a63c5c01c806701023e2c59f81bf0bd2179c3948f890db6464c198877105e20c1c4448f470f56071c13781e8967f037c0ca82a102a63c5c033808121b6179c7c4914b23251de608182a100ce0654040855b071a0eb43bc8f8b0bb62de459f85bd0e12147c1bb81470fe742fc3f7477982060a840338195010244341bb87ef0fe621ec42587810ef2051c2ce80bca21b0a842d0859f22c1436e15090db22c216842c68b80a1b7167c2c58b809fdf3dc47c98efb1f0636747028067052a02040e580df007209a48d482548f6f46bc3db8f8f9dda3bd46f28ef300ce0a8403f826922191ede8d79133010206548d6819501020a843db8f7f1d6a0cd40e5810316f705ac5a8d12304b11ede1508067032a1edc1c68b5101be468486d8dfd02a600e478b8151075a1c2c59f870906ee469c3f74b7980ce128426284c921763e1c3178f8e967f176c67982a11fde403407c85c31f12147c2989161094a3e1a572c2a10b8216fc250851f22c11c2e1d6834f1cc20ed47c59135167e0ca41978ae516f240543ec8801110e1c2c5bd87290d8a1bba385c70b0ddd44d62bc85750a0e13fc27c85e1026a0cac2ac4b51832a02046c68d5d066a4514081913502d51ede5a887b72372468486d8153236d46e66c68d33066a09a459c8aa906b20d3a3dbc38f21b6040c3db91b79e2e46d62ed81bea36717042e191b189fe15da3dbc2a100ce065404083350f6d436e150806701023ac46e98335214e09a486d825696a30f045a88b76a35f46bc77683191d1d46be0408195235646b67af8f5b1d5a37e414b8335020609a40b582572247448c3cb51ab8102019c15083191d6a35747588dd301be0cd40e5803904b246a63df91a790f61d7403b51339dee3e7c8cf91331ecd469642587f2a3430a840338195228a468485351338542019c0ca80811f023af419a81030f6f429c0b591330f6d468e37e8705077546863d9887b0fdd2d462bc85750d621bf439443c1878215d45a88b7b06ce2cfc1a986b70cf10f063828679069e1ad42bc8b3f16a20d9c5bd43b987821bfc1dc519f9ece467618c8ebc903b1fd440e479191121e423a4c0170e921eda8cdc031082146660198410a1e743cc12c51978c1a316a8cac067041d464e07384a7017946462f381bca31f08dc14347778eee02f28c6c0fb231712e4068518981f6461e25d80d0a30b42e404b5183949a)) (q (ReplayFast.packedGroup 6 0x1940a3445f810a117a231c08508c5025603f8094813301fc04c425981060962232c08508c9219644188749073220c41c47df91061f7a3c5c8830f151e7e446879e8e8721ec3a1485f90f6217a3d6c87b0f59215e44491468e7b222439e481791122192400c889102d1ffe40087fe8fd720043f547d990021f623d2c8010f491e3e400878e90ab215c42a483b90ae20ea418c85710611e8e42b87a28e9b22443a647f58fea21ba431c7f510c521363fa884c90531fd441448098fea2022425c84b10d921864258860909321ac42447a990d61ea23a0c88b0e81201644588048d4b21e4352487190ee1a923a6c8710d49005e3a680168e8f1d1c00b47438e86005a3a0c741002d1cf639e80168f870cd40ca829d06e51ef603391708f77022c81a47b38d7a40aa3ccc059204109ee045827a88eb023423a40ab810e02aa053c087014d186635f8618861f1b0c18743118d860c423c0c06f1fd10876037821c84c7022c131477381163fb20a6c06d0299029604380a48147021c05140a9810e02a20a5c06d0295187e35f861e8c371afc30d461d8d7e187228ec6c10a390c36361830c86271b0c189430b8d860c2a37cc6bd0df11d760448fdc82e302240b8416f811205ba3a7c6c320110b160378fd4850b1cc43834149857243f205ec2c5017a05247b842578f7609520a4d1371cee3bec0a48d9d1f2601b40a68257032e14cc7de42578076037c040829500ce14dc2998fb90f5e3ef20a4c0811f061e047c940bd858a02f43b981491dea3d7c7bf8dff010206541508335039609643e1884b0f320a120a4c7b3226e0a5c04181491c663bb46b48de50076072c06f82690e9e09520a4d137052e01b40ca833504ae052414b8083066a072c12c87bf10f61d7403380ff0f6e3e6406f87bd1b8a00e403b4f999a8e05ec6994257810637e472b8269020205ec12b912302c91dce16287731dea3d7c7bf8081032a0cd415081cb04b21f0c425879907823c747cc91371cd13e66040810102ee05923b9c0bd058a1dcc3d9cef30f6636325bcc60100692a8639d87068f673d6c0368149020a398401d814d00ce0654040829701be14dc2998f871f161ebe258914c8ee702f4162877300da1ebc3d98d691dc205548578e328f6701b455090af0f652a8614b808303960cd412c87bf10f61d7403381010f6e05dc6ba80df0f7b00ec03b47b3852e020c0e5833504b21ef444587c91a8e390c06f91408f5f01b46c28f1102aa42bc72b4773858a0f060368149003a0f023a7c067235110560758087014606ec107835d050d0f060758087014a028c0de81bb0e72160c1ae87070d5219e2107c0eb010e029405181bd03760a0c39c8fea817b0b141078ef51ebe3dfc0408195066a0a840e582590f86212c3cc80bd1bfe0a1687b808101fe04140b2817b1cd102f67bf82a10102072c19a82590f7a222c3b987bf10f61ecc0ca87af1e3a3e44033806d0486433c7cd86291f2a11047cb80e5017a129c7cc853d0299083e162829707820a1477984151e2e0e3c1078f8100da42bc6fe8e6100823c5c779817901c60204862826f046e3d1a107cf17071e3bcc0ca82971f0201b485782371e8e071c1218f8d01d23c5c0718ef3010239840808047041e09943a74415832a020414b806d029a052407f81050f5e37f47c08e6100820364078823704863d1c7c681c704de083c1c68aa0876b0ed4383420f80ce0b0485287cb10f61d0c3d687b3002e07ac10784150c1a3e1c21d8f849543152c0e14285852e020c0e5828515422de46f28ee104d209543de888b0f922d425bcc1cb052e2de47008f2501b209a40bc80049f1f09a47004f7781fe04143db8ce599ca05e40bb8dc499cb37c40bd8e4296f3072c5bc826904ce2dee11b8df496f30a5c041833504b21ef444587c90f7e21ec3d68b511be20364002817b16f20134721400581060cd412c87c310961db43db800501252d4614b8b5096f337c40bd8e43020a04c417883071e12010c0f44aa196f23bdc0e58083052e08dc7738267154209525bcc1cb01060a5c19a825901d2072c3a7826515421ef444587c9052e3c945a8c0e3071e0b02550c7bd11161f243df887b0f66019c14b8243041e2a8407380e31e723cf422086291e6d2a8614b82c2850b072c041829700da03c40a480ff021e04141a987af050a379406c877984d209543de888b0f921de2142c1cb01060a5c19a87b704b21ef4802888b0f920a14700817b1cdd0a161c68237075a0ca41428aa1167f09a41338df495430b0455080d9024237123dbc083032a0cd45a881648f5f03c48028fff0e9e1ce41ae918f07750f0614b8f5b1dda0cd41e08f11071e038c19a82971ece020c11b8f430392099c3dd82588f2f430c3de43c1810601b40a48029003a041472b83c11bf20364134804102f6447c12b43c181e233948028fff0e9e029439c835d1fd50b1616283c11ee23e4c7c18f9f0f5e0a5486f8243088a1e5c7df47af84ce08dc7a84781852a3e7c11b82430f023d447df80e704ce3eec86f84410f2f18a47dc478183960a5411b8f5104ce438c12a43c187823bd47af8f7f1d6a02040ca833502060a840e5831904b21ef43e1888b10961fb43cc914502ca0e340d390051e390f0614b83c10f021e5c7588dfd06321ebc7a382371f011ebe06c8067038e09bc80c820c8f2f) (ReplayFast.packedGroup 6 0x3bb2780c0bd1e023d7c7cb808700d603a47c48ef501023dfc14d81cb04863e6c87a8f1d031603947c28f989f2b14940a34f89894212a406882b91f393e1631386291f3a44347ca4f019e023d6c7c480e7009603a412182371f1a3d1c88f8f84a1bb215c8a84f85838e0a5416187cb0f5a43b48ca86291f0e10ec7c280490c1a07aa780d0df1dda3c040e580e7046e437477350df80e602aa7f7c2b90d391de622a804b041e038c0c587710396019c14980831fde3ebc25284451f5102ae1078771017a1de405580c301d203bc6d2805301c6062c0e580670526020c86f91112276095413282671ef235f286fc4a70952369c6d5872307160e241aa83511eaf0b941768130815702f43b8820f0ef23d5c0718c7b21be02ac6be50af887a36827f7d1112276448a7e5c4a1094a12a46d08dab1d5b01c47564f57846e438c87c468b90961a2a3d3c4a11cfe12a47568e848ef3038c0c581cb00ce0a4c0418779018603a40778d471b4a05dc0808f730666053c6ae814d070614dc299838d1b42369c25885c90f4d1de60e582930ef20954132826721f235f402a80a29eab3f2c1c147c58a9e0cc23bcc08701c6062c03382930106436489d91310ef211546a3814f1aba01b40a68533215e369c25a8daa8ef30a4c03380e30106062c86c91310ef2351c6d2814f094e35747c78da68ef31f1441480e3046e1de47268f55029e22347528f571f1f14cc0a647798396038c86e44578cf217d43018204841f1dc40e5829308ae037c10787791fde37c23bcc20f08ae1dc405e8779018603e406f81cb05263e3c7008fef84d200e481a4f8f9fde037c0e58293074644dc7c781cb00ce38246e981930f5e020c12c90d92262129c8da8e0a9fdf072c1498fef1c0209a48a390f104a93fbe06f8293074645143ac91471fde37128a3c75901be3f528a2c1cb21e2450612c87af86660e0a3bcc7710396115c05e8779041e3834700477981be0a4c0418778841f115c06f87710526020c10787af1c863c9489a826504ce3de4784512384aa447e13280a28f5f019c01d81511d3a053429b85331e6e3cec0cb87aea19f0f1c79b4fc18a3e18842194f7382ca448c12c428386660592055c30700aa02ac052879902760a0c1a885851ee61c1a7a6cf390952129c79f87231e75083e22b8771017a42ec06f8d0921be3d3402a820e83b3076410246158c2a0932706c3a30375381e36186bd066137d62f4870689a71d343e844578ee2072c05e845709a637c459fc26901b24382269c4d301ce03646998e09089a381c70081cb052608dc59f8df504aa01243df87ad03d618341218e0c89a7072c2698d331f1f09a487044d3a1ea3e3c89a44578ee20a4c2698d751f8202cc0738f39089a115c2208f351e7a3cdc1e38fed8c523f7486b4fc19f823c927e6c4a51e6d3f060e5823721ba3c22269c771017a134c0738fc11b4a365c07583a321913f2e15c87249f83039c07580bd010e3f2c11b823b1fda01ac4368fc108823ec67d886291f513f2e07390f5223d3f067e586290c4e3f048868fcc89a703ac05e87712282437c6be8055226a099405384d31b2d42be15c80d10942132488881971b4d134e23b90cf18f603ac1d181c30bc6369426990af1ab9134e2e380670526020c0c985db1b4e129c42b881f09a545063b88fed226944fe1c681c28e930f1c3a490d6a27b12947cc513583964382899c3c70839447e12384571f5d44760e58b3f21c1443615c90ef898e0342871c2870e0a0d7c0748053014a04ec1fe84550929438614990cca1bf072c86ec29304ce4332867c05501d60a0c05150c38e460ae41c45033805e043c18682049d5b0ae4068486b907621c23b8c7711e2221ac6c28e5782aa395c89b81531d593de618380ab80a604ec09880a3015600bc077903304093dce1d283310e5e0e12435c77110d53d0e02181c91bf3024c88e825490d721ac78842578106099c0e4825690d7038c7b38293046e3d0c13390ce8ee302f48618df901b209a4149808321ba3d0c4358e5702f60104049876521e2095400587711b0a0544756814d0a6614dc7bc8f73032e12c442b486b9ece37e486e8f43074621aa86ec0d904d2436e14990cf839243368718254a18f065c42b50c3a1863d9a862c2b90e360e22861c0bd21770e8c07581baa15f43dc0a6810f06a20e0c1c282b921531cc437185b30e49429e3ed87d0a14b037c149803d04ce072481ac2551f7a1efa815c7ad0f7d40860bd8fe8a03f0e34802486b837e1544435500981de028a7fec5db0bce3e2c2538f88882b014c20a47ed84b243643f64fef807601da7f6c26521f13fa608087b69fbb434420e4fd5807201da7ded0eb00ed16760ce859c84af0a4c12b4005853a00127ddc07f23093e6603390a89f27019c85d4f8381ce13427b8c08522b53bee14a915291230a548ac473f80d21cfa3dbc29d0f6d2236253913e91170a5c8a04889810a45ca441c2a122c121ee03490ee90f312b4866487780e2463243ac4a522a921be03f915c90db0a6c86f486b80b23ff203bc06300ed05960408164841b019c106409780fe025a12ac08304a9059e040816682d702040b5441f80d2107a20ec0690839024e03f809288c30214230441b80d2106a211c06908451086034842082d302040b4421180ce084210ac0670429084e0338212828f))) (q (q (ReplayFast.packedGroup 6 0x1efc8768d33020a021c036829b039608fc8ca8da90c52052c6d08427006a180c33c4da79b2e36946d38d9d05363c0c0768d329e070a6c0c58f031a673e746994f0387420a6c0e580670106021c7e5913122224364855825504ca08fc7ea91951b52189c6d54cf380a601646998cf31af9369e0c581cb00ce43cc25384a51b4e36847808d5d020a14f40a54f0183960a6c19a82590f821fc408183190f6e069c3e14d479aea062c6a390df029e3dcc7f44eff9be23c2479e8f3704d63e226ffcf3d1e6e3cec31481971bfd3bf614d81cb1f623e7c773d0d7066a395e89e87b08edb02ac3b680bc99e705e4679476d9e9608f414d8f2503161db2702c2ab05b1379608183190b3a168265dc0ab01ee02f414d81cb1cae32ec6b481bb074e36743f6c3350fda3c0265dc0bd053602ac11982411c0a32ec7738f03226a3794021826b1d9221b430686291dfa10ec77f4e05815602f4120823d046603dc7888f471de638127a3d01f1e8d381614d8e051ea23efc021826b1d9221b430686291f6e10ec7dc4f479f9a467c8d04f11847a0134119911f1d6a1b0489a4e578156203c6cb80ab101e3bdc05580bd101e03dc72b8ef321c5395e7a39004817b02f46c291411cae3c421ebc3d907ae1aea8a0d1411ecd45161d890caa283203c05550b181060a7485850f381060a7419a90f2a27b436412c513581e6013411e8233223e42141688eb5037e02942f183fd0b061252891d0ad23290ede1db83af0e0d447e14090f8a23b0ea46848706a1eb035c70050f19e4a03947d750e39f3e072c7d44fe99b3a3fa46a350df9a8e05dc6ba50cd89da157a85dc0f70375203e07b880ea06b1abc37c502b847a3e0280cc4a710ad400e076909c9ffb1b8c39885b30e513ea67d48e009fab0ab416c4fcd8396380489b8fa9a04239ba7b9cd5d1b2e44dc7c38d47066604047b94f9d82f233cc1188d7c9f23099416c4f8d9f9a3ce27c5c5f50c2d3e1e1558f8587420e0a7bfc18b03263a727bcc29b0396020c0339111227645027afcf4b1ad13d6e1d88ef69e9708f477b426d84da00127a3c2d121f13d0e03680d09e3b06540c58f2e9e030e341d887c3226e467a77ac5850e0d3bce1d381ba817b02f47b34eed85564622764c1c904aa40ac0f54eb5826604ec084830a9d4b1a74747c5fb0cf139861e3841a817b08f4055c0ab017a3e426ffc4b11f31363e3fa87b8829301b40a440bd815602f47c04b7ba32a005420e44158992105259fc2950c4e1a223bcc2b920051dc62fa8678841f17ec32740bd8ee2072c59f80ab1dee02ac700820f015602f46cb815502a639bc89b8ebc8edb072c0418459088a11547d88fa9227a3eba20ac7231fdd02f60748779015702f4055876d1ebe3dfc5bd8f1d1bfe10546c74dff9bfe3d7c14d8ef51e3a05e406b8cf3046e3d2a679c26b1e852dee7bf8dff074643d46c780d500720a6c0dd80c3228a38323b6c0ab017a1dc4679876d01c63bcc0e582951bca09a4866476d8eda2dec6fec15502a6398489b8eb09bf30b7c19b4b7b852a072c5bd80391bf12dee0aa8dc5226e054c6e9476d81c62dec6fe8d8d02f208dc3b680431e8d39a624180948edb0a5411b8f4704de024c3b687cd05852dee7478ea516f639a2752ce8f006e072c0c5808101c6067c14a8067029e2dec6998d4704d205e47a1804504aa35f46cf90d9060e146c89881370052112407e8fcb1b492dee5bd80e304d244d2747c1cb052a37e46998295039637e45bdcb7b01c6078c88e4e699a66357402091371a8d37e6071817904d237e2679c771052a02ac05e8cf31de6379477081cb04d2036412a87bf21d643d47ea8d6899e71dc414a8067015602f4040820f1bfa3c5c06c90f51b1a00e46798eb1226e0534730817b0a6614dc7c58f87032e3bec2588f8d10ae1d94049823904de3d1a679c081032637f401c83a319e64532706c75900ed33ce7fe81be8ee33bb43b88f5a815702f478080ab1b1e42ec20a8f1c8f4f0bd43e987f9072110560aa81531cd244dc75a40ab9e0202f40558cf31b1a1e9c73091371d6210540a98f168f4f42ec0aa8f16886b03bc24980a481571e9c0778f011c1a3a3c3d380ef1c1a038c7c280bd01563a9489b8153086a114c7694435a26e014c077911f03960a4c12a886d0f7e18a48758ecb00ee10d401f8ec89d4b062c07180ef03960a4c041808702aa054c710806d029a14cc29b8e811cfa12c47cc862f02923a123d3c7a701d63c0481a8e8f0f4e03ac81a8f850156034c0e59019226e054c7ce8ea5226a09947bc50198316034c0338293010640640aa81531c42053429b851f1cfa12943ba5035841e3b8280cc1551cfd1e9e7808e0d0f4e3a3e6b48e8382aa38cc89b81531d1d1e9e7068f85017a02ac3d3801d00a643dc0aa81531c411e9e07181cb1d061e9c89b81531f3a08e47524f9d8526099c01e90348f4f062c07180670526020c043815502a63884036814d0f4e147c29b88570ef639f43ac881500ee3ab6004841a9d073a0c89b818b01c6072c03382930106021c0a98ecf21c20994053847721ba128425284a91d963ab476a4f9b8d7a1c1a741cf9b02aa3a0a7cdc18b01c6072c1498083010e05540a98e2100da05343d385371f3218a473e4e0d817a083c7068ee09e0311547804f97852a189c80c91949f1318a44364f858ee2) (ReplayFast.packedGroup 6 0x13b46f2d0671081374e4288853105a2204287869f0ddd36ae6d582f68bef17e42fb80349b571a843774da989f215c26d2c3590e0d368688c83929b3f22047ed4d9d8256061a6cbc3630725363623686a90ce535f6873879c9aeb097c33a4d698bea18626a3c25f069534ce16f833a9a43020403f8185835e0612679d12b16f2210265dc1230a1d2de644086ee95cb13b42b1486d8dc61cb23f6c0671026434c85590d5001e46523e0c08701d603423dfc57f0aed1ede02b80a48efb1d9c406476d879a1d7620e8749a2f201da3a1c0f9230d178e032852510f2402c0a345d38efa1d922d0c03f0b3b037c03b44418bf619ca1b9c297071e44448d28372886b012c05243c1821a43da1d7c0890b6a16c4068802302e109fe086816e83d315b43ae41698c4a1a220a4c10702dd02f606d80450906025a055c16f02e604542b8407584ce436a002c0ab000a40ac6c680751bfa3c5a03ac80f1f01001605580bd000a034c0a480dd01c201d406a81691e7237c4792829b0396019c0f48053053608fc1188f3d1e12028c052826509223b243068f3483d33b846ce8e4303d23cbc87b8f87003a043c80980a283d3040404183350f6e096409087bf22361eb43a18f0903d209940518057087a433c79a416982d2451477b9145078209fc7004281874e070a13fc3af210a014c140827f037e3ad436085e2878345147798f9f1ad243220b4ce091f5e34841d883c11d9e054473f9085050206fc2f08df4829302ac7af8cbb017a02ac0a481690b3a365c00280bd015608cc12084411dfa10d487a8efe886b0014069804d088202ac12080bd223e10d41558fb110da099488e82d88b3b08f42ce91371ab9167611e8103047e08c46d487491af905a614d81cb08aa351a0a4ccbb000a02ac8788149047a03946d24149847a35d2002c76d0fda00147418ee0800b1fb43b680bd0156052400281690b3a44dc14d81cb01063dfc2d081531d7a3b4411f8ed316f21f047cc45a18536072c0418f25047e10f46ff459d9b420aac7bf85d302a63af41d08f790b3a1c8c76a84b30b41174e15580fb1b3e3c941d0823f1e7a174c2988f370c523e4443645d38bae12ec2e187231e7e12cc21e8f3682d302ac05e876d0fda00140a48169226e3c740e580670ba643cc57281531da22de625885a095cb0cd414d81cb00ce020c74e8de51e7505a63f680ab017a1db4002816902911f0631485a1887a3b2a1bcc60316f105a66d084bb1e3a03ec14d81cb00ce174c19a90f304b21f0485b87f106f2054c75e85d70b3a1c241ba838d034e05a42ad85bd0a623b2c2598ed5055a08fc16c8ed304ca3e222cec5d7097603ec2e091b30afe139a1bcc1cb05360cd412c87c10fe23a7408183190b420de42ad85d70e122b921c3c03d00ed00160028149070e44dc2ce426d832209b22cec2ab1efe34cc0a98ebd19e61672699c2ab1cfa34ca1c3c149070e36860829138870f0014155829b03963dfc1c38d9f02a6167475e4d9f855634ce792859d87423de21c3c2ab070e054c75e8da107421c8c1c4438789423dfc1558e9d1e9a3e340818f25074214c41c385c5066639da002c00502910b3631d86410d75001689b800484db129c7fa40059e3a0a6c0e580670106174c19a90f3000a33cc0818153063216842ce8f3a800b072c2e98f1d00ce43cc25082cd071a34cc0a981a71d9e368425282ad1d960014076826d1ba5001603880d1010e00146e94d3383960a6c19a82590f821fc42508f391d3a129408183191e6e16841bc85310ab61c242e245d39e5e054c76242cd8536072c033833521e6096425087c1216e1fc43e1837506321c2474e8ecf094a3b2c29885c50b86156c2e9816b02d215dc07f817909f204cc0298dd282930a6c0e580671b3a01b473782cd1a6603ec6cf82ab21ee3e1c1c4814d0052043c3718eed02920d4437f87249b3f0a6c0e580671e3a36ac87984a1066a03ec6ce806d1b3e05548108df11d02021c79d80d1096a0ab479f4d9f9e3a36ac87984a1066a3674740843d1b3d3a062eb91390a6616f407f8e778ab61682699c06703960a6c7378d9d010639dc7c3814d0666096486c823f0a6614dc6ff818b02aa34cc8984e779e3a36ac73b90f29cfb3ce42538f3a9cef12846ce806d1cee05548108f391be212a404380ed1e7e0ab40684e77894236740368e7f1a6612a47429139055a00a48b38f76859b39bc6ce83a11e3a0b346d54e6f9cde05547924d339a6639fa6d5ce7702aa3cba166c06d21e6128487b8029003a3ddc07680d1059a028a6cecd9d1d3a05547104d9d82a2054c72147ed81561fb47ad90ba800b3e4400247ed815602f46ce80f71de61fb26d3c6c30e0d1fb607b87ed0375368676784a91da91fb614d81cb07621fb47cf43af875e0ec407b908500a609fc0528eb50b0a1b041db4d69839635a47d44d9f9cee3a0473e8195096243ca6cec0f71de6203c0e58f9f1f52203c7cf80f7037635a60e5829b066a09643e087f1032a0e341b983c1233934ce2538e8099e73b3c2538ed08edb02f414d81cb015632ec3b68d691aea351c6cb8d691b4e0a6c679818b1e02367469982ab074210d47bc8c7b0942367c6d584b3215d367e15580fb1d4a0b6438d82810e0d1d2614d81cb00ce020c21e84491b42367c31480490e913c0614d8cf303960cd478082591aba)) (q (ReplayFast.packedGroup 6 0x26a6064808d01121ac436d85c30af124b639b83ad018e02fc82f90c90e0a0e2c0de83bc9203023404389f291fb21c4418850c91f31a044d448f39db223ca47bc08d01161dc2479c8f311fa23e417186cd11ed23fe2bd8de891ef023404586ef10fe24b447b88ff10e617bc33c48ff811a022427484ed0f7e23fa47ec8f3075a40844fa88ff0112229c0b18e8d028a23f42a288a7017e0224480890f837a06a476e48ef925a23da1d6c32f121e0eb44c490e311de23ca64dc12912b123be19488ef05c60ed445349f389be126a496c08d011624b24c6c12b12b3440417b49479ba61732496c67d0ee2240a48bc2dd02420bda1d6c32f121e0eb44a38329122e0b7445c83b58242441417b43ad8652408405f8029003604c44f983b107460eb40de8ddd12b224b471689210d8216041da492d8052006c098808702c60cd44968dbf04d2399a4acc0bf037a0eb41d183b10052006c098808b011226344898121193638ac0b189590af60ed24c6c029003604c4043808b0112376c0b18dfb125a36e4137898c925b24844fa8121125926364c68e5f1c960c641108e509bb7376c7458eef1de20c641378ee904423b8a6eec0870116022445a88af05c637b46ee833b1bb63bbc3f3826f2072441a6eec265011a006c045802b1bba447c7724ded817e06f4046808b1be6232c0a28e5b066a37b272dc0bf037a023404580891d621c2c2f085751d6615744684df3811a022c7fe88ed06da37b63b888af04ca021c00d808b0056081446c81e71be63d124f9c08d011627cc8674dd5811a022c3b888af04ca006c0158089040a23640f38e291dae053c74449f3865227ca6e7ce3502f236d24f9c029003604c44d29021018e0234043808b0112373c19a81631bda19dc33c838b0e461ad42bc89f29b9f00a400d8131134a021c0448e2d1cb6373c0a78dd49cb709a4135817d1db608c476b4e2d810e02246d8826904d638b41188e289bc30db43f04dd99b9e376418c8de09bf7021c0458dfb02f6396a7a4c87f0fa6441a6eec087011209ac1338ddc9be737cc1348f489bd3023404485b10ae9269604589a51bd205e40bd8e389bd32694043808b1b7205dc6f449a9811a022c33f89a8946b13b428749f5811a02242be90f4931b26344f183a31c3924864fa8123024224824fac8af025223124f1ce0f1b5e05e4708498d9c2e0cd470749738db24132487c98d12e6243c473816313ea452c2be89c1223a0b8c046808902560bdc3e887d71fc220c483d89e3219213fc51a857906da43c28a5c98d121e239c0b189f512e60234044905f0aea15dc4f1858909d213e48a589c0a2a31f5c418907aa2971b640a281230a5240fc287514989da04a48a3c50f22830bdc89ac7d91065243e48788e69dcb021c04580891bae3b8c1348ee4a23f1dc410250f589f215da487c90f21ea021c014801b011602241948131127e04846d88e2904d638aa87ac0870052006c045808904620ca4098893f024236c471682691c55243e4878087011643d4487835d010e022c118828aa23b0ca449f50f585a20a22848c35f212143c62c49064a1c70d74043808b215d3b66046808b0ee219fc50849a5810e022c0448ddb1db205f47154977934a25dc1b3894a934b0d941b689a4a1bf27ec1b68958a1b700e43b6c4ab0ed9433e3b8867f11b125864b088f293531dc44d450c9811a022427f85b70af142be168828aa12307d4146501f8d9a42426f6d01f1c7a05ec6f650618fca1f72821d043112938be83083229bbf021c0448edd1bbe05f471750918646419e37790618eaa221a740c6c31d012586046808b0cfe258282fc08d011246c24b0c77112c140ae36682e306ca417a810c02921ed219643288949e070d74781501f82ee05e46df497d8b1e25f2805c6e30e5140163e9827505f5077e0ee81df0d753fd62c5883f10a217327f4c4ab079a108c7e6d16d08c93f2e2ed85c29f7f03ec2734fb980ce071c39e4fb7895e0f3431784229f63021425688569f5f0a840ce90d49f5303b413c80a69f3f0d1c0b74f9d8d9e1c427c8c0f701a109de15382771f1b07541314f8995b219fc62f4f878cfe2b5a447c88f10f93e0616282489eff3d1c068808906a13de623e84791b813dde6d08fda9ee741842b04f5b81f203ac6e34327894a1d24210431f863e1a841934f3d87461acc79e82e51eb60cc27afc55d08bd3d6e2a681be9ea3191410e4f3d87063cf406181c28ed742dc3b5809482cb064c08181649e9b152409b4f4ba29213427a3c08b0562034279fc7410eb53cf61c18385057216cc79dc7310e491e5e16a835d013e0a2a129c29305821e5c1294f398526072413382549e6f12cc312841c9e6b14dc797c10d02953c961a382b107053c7681c87fa9e2f0db48484f1189923fca784cfe10e1d3c0e16883c29e0307d41854eff8b021c1a77ec6c7222d04ee27f8572826b04ec00e81349def0ffc30b4ef389d6061c825850e9dc30ac41c4427b856609ea76ac0ef09cd3b4e07780a69da31adc30e4ecf8b1e1732765c2e506a13b26275882d0a193b1627c851c9d7b1a0c3874e9d88121472742c35b03fa0c4a741c2dd06d60c8a740c35b0e0d39fe1ad830c9cfb1f9c81c90149cef097c8094e6f8b1215ca704c82f0fcd38062fa86729bff15fc23685709bfb174481686ee9beb02040428ae51be3) (q (ReplayFast.packedGroup 6 0x116c87a83e1223e1b6427588cb0a210c7607080cd00e201bc0368e9f1d423a6c74985c3094a18a439f875d063a46523aec015000e1d7241dc84f062a03844cc80c103860334038806f00da438c74f8ea11d363a4c2e184a50c521cfc109831d85460a8475187231d310c564cc80c10386213c266807100da01ac18e8d611a9a3abc88f855508b643d41f084eb21c601b40358d6300e2356c0378d4f0c5203346b085c30db23dd4294864f0ca220ec2f7872310e20c546ab431d933203040e1884f099a01c4037806b1aee05144ca89cd223e155422d8f091af235ac6b983e11d5e18a418c831d1eea3c4c6b74d77933203040e180cd00e201bc0358f7d1aee35e46b58d731d5e170c314914b12c53df64cc90e28f671b6c3d94ddd80da01ac6ee413f828204fc8504d418eb2202c20d477d8efa02524ccc6690e6e213c266807100d6153c2aa845b07c20cbc37c86c50dba3abc4cc8d411eea18a47da4f7592c626e44ea84eb028a40fa3d3c2dd0f4d3d368a182c29e27430c3284eaf819a1b7c7574f09818201ac0da81c31aed3abe36d85c29bbb35146ee8d3f00da01ac72cc14f1aa937760368d4500d635b26a4c023003204ca6a2cd4502a6055470d4d459c76054474b4d3b842a1e0c0a34d358a321c1a4fec1531e5124be036806b1ac235dc0a78d48909f24bc066854f0b8634d40368d3b109e27f44b18ddd13a9213e49780cd0a9e170c2aa806b018201b40118019109e358419781c31d3e05540998e22909f1bcc49780cd0a9e170c69a8d3b0aaa01ac01180191cb23514195884f026e05146a489b30252248a6a2c0cd0b86030403580230032070c6bb814f1a8a352272cc0c1004600640a88153065e070c7238d45865a04da6a0c0c100de01b4035802300323624757815102a63dac72c8f13026e0cac0e14d3b819a032c038806f0c421a7469d8f7b1eea18947be4d3b9a763f1c3138fc89a7718a43178fce9a6b1bdc2298fb2909f01c4037895b12a225d44b186d10ca2172c3418f09109d27f6038806f0dba083a4ccc0711f5526463ff8898925f26448a390f10db61bdc504832d00e201bc03580230032438c4cc81b5125e34ec2aa813721ea351469a812913fa352439186509a7701bc036806b004600646a7814f028a34ec7a689cc93331b6c87886f7141226448a3832d00de01ac0118019123235044cc8555026e43d488e8d4580e201ac0118019026e43d40948d450c52352a6a0d0f1065a1b6c37b8a0912322644871914700e201bc0358023003219442aa813721ea04a46a48d3b0e4634d6036806b0046006409b90f5025234d418c8d40a1c7256c0da894893231b6c87886f714120cb42a7855521c626428a3d0f10dee0cb436d8a090aaa451c4c8854f21c526de3e982f6932301bc035891d136e25344c885cf05ba214442c87d30ffe0bd41cc81e305760922871c023003204dc06081c300e201bc87181291c82392471b8629229d438e491892f122213ac2e790e3206d451e011801921e20cb42aa81370db61bdc504807100de451c8a7c9fd22971a44328514780e201bc036815302aa385470f86291c493cce18c8f3293fb27f44cc893112c626e40da82dd0252173c891c2f72072214a88fc9cd036a265288ec1291a7544161aa83bea1eb26dc0da8990a07f14a481f850ca1e31b6c33487b29b2b01c4036806b1d7636540a98f229da3080c768830aa1c740f442750df89d6433c81f9036a19f04a483d509f8cde19c4324505f852a3e6282ec73f23293e6e82e83929e8b0a8c8ca4ef9899e3bc67de88229ddf17ec33d4ee9818a070a772c6930bf61922771c48d1dbb0f4c23a4edb8aba05aa76cc19d054a453a759c1930206051a758c06503364442747c0eb01453a361ee86ba9d170a6c10a453b822214ec0a54e898332051a733c40f00b2187272fcda10de1396e0dc84e30bd939462a58e4b8d961b345b84e2b9c5638b6090812914f938ae5228123162537ee6fd88ab025223026fdc123024224726f9c3550e0d37b637087249bd31b243754ddf8e72403a6eac69f0d42451a504c32f121d09ee2fa877104f619ca4fdc46d0939229e2f988a693e71bf4234849a93d70ba4096831093cf163c2af49d187ee101c01a49cb803a466a4d4c36b07252626046808b1d1d24b636e890f8e6e1be2479c8f3000923e6043808b04060a32479c08701160b440fa828891df07d418948e7a24601da002c0051311232e415903d0a510016002855711952386091907a919723cc51648a78cba185a002c8f3000a28b224bc93f0256239a1d6c35b061500164708005092e0eb4453854f019202244e585bd13e5229e1d688a6800b0eb400288a7925a26a46ed4005892e0eb481088f9000a153c4e540058e6e23bc04680890116001437c80bf0052006c2ae88cb037a04cc6ef88a71baa0d6c84f8312919702fc044854913a2243c46549618e6e3e6a47cc6df0db6272c4e8858f13cd23be063802b043a23bc36e86f8892f147c4b083ad0192031c04484970b7a23e436d838b13d63be47d0836d21be058c47649eb941227ac2ca89fa9413162c2cf8a089bbb051475f49f382c63be247cc3ad1bb523be063802b0cc2087224bc51f0e6e0eb44d486f913e6125c47787370df223e424bc08d010e114c22784969bb71cdc33486f893e715fc477857f11f1) (ReplayFast.packedGroup 6 0xb74366832088cf12ec2338494a52349fc1a5528f8b2a437a946c6c70d9a1b245c6528b89e640da944c3bd04620efa943c34d069e022c93f52858112022c1a7528389ee4892940c0c50b7949fe17582ed006948be9179278a4fb0df41de527b85661c9a93cc73306fa1ca293bc6670c2d17e635f82eb0bf21aea83cc4e90d4641e293ac59f133141e683c851c8cc3198437c52738cc224b2938c7f9073149be87c845aa4a7165484648378fa620da420c839108148fe397923ea3bb0d548ee873324a5420684082faa4db06a40c14c1f8b1e307a1cac121034e0e52614c59f0b1e30a2612c59f184949ae35b834aa4d3445437751b985ba04848dc8186a4cf17e40f88618a4cb1b9435d5263835e26a2930c57d09f2017402c851c8ea31d44376525f87120d2a3d3c36b0f4d49762758c22a4b7212c40952598252404a92bc1af0729495635386a90c91494e1be91b6a4a3450428a524f90c2204a926c5950e1d492e16e86d70e9941f61b1907ca40313ac9009050a493079c885d10b1fb5491e0478188a48b45048675243828a4906419878f02ad48fe36d8724a47b0b7417a496186aa258291dc1e705f548e60959012a46f0154052520785ba48da8fec2bb050d37a632b8de8a0273754903439586d647f20c2c7a50ffe06bc1ac90130696057c1b18185072a023c15d828aa46f078c17a52358d5e185a919c24f086a0a3a918c50702da15ca917c6b3204941a62ca9068a45b1b9432451b7a36e1ca2885c2dd221548ae050828aa45335f48de52278fda1072779c12b1de5489637186baa447405417b82dd1685194632886eea10342043785221835229ba816c5cd205a1baa60fc595183d487e0d39216a43b0d744b0521b820e04c290cc3651eed476639791d8a42f0dac7bb5215945e27fc2ca89d8a42700bc7f3521185ba0be2270c4e101a1483e2808034a25f44bc377520d8da60dac388520b8e661c92892d1251bf1194e370865287bb0f741e9861689a70b742699050a4130ffc45351ff8be647fa903c6ef240b21fc83ac7d3105a41d2901c6a30a1d480689a850e8c3b078c1f0861ca3ff197c32451fd8faa41428eec37d23b937c66f891fc8ca3194443f51fd89da279a8fdc03505da411e28186ba95cb13b457290470a1947e607390dca3ef048c88b509589d64252849d0930a29477639991dca3eb40b437851f3825641ea8f8c65f0c3142563659094a3df1384200849ea3db06bc7bb51eb953a04ac60c51e98c5242628f3c1f90c3947960fc861ea3c707e430c4fcf9f9e14528f0c1af0305477e331864ca3b7114c8ed51dd8cde1caa8edc43d0c99476636d8728a3af041c09c51d5835e2fb28e9c2d3051d47461b690ff224b449438851cf833e0d8c1df5075a0ea143a8e6c6c70d9a2bba77cc0e11df13c5e3698f16a163065485850f3832a43ca819c1052065472e07382c69f5f019c7d751c98976170a193c0e1064d178e0cd85e282d312cc0b44f8389523e0a448c0df11210a0607b8280a1af010c86b4edb832e3b6a4fdc57f13f539a606d8e68a38f0aac7c851c581ca2232445c0e311152226255888890f70a7c43d487980d221e28c2c4a3230945860769160a203010488049018b0624027a8c2b71ea1470e1b590649d0b0ca4742486f81aa21ba812c355204946ae17291aa91f30d7c47c4773855e1dca8e0c055040946fe317905ca37b02040418d32a377132415980d0a37340ec17b51b78d660d2a8d9c19f05a20efa8d8c7531fbd46be3348a08a35b19843d951ab86ae0d2a8d4c6b70c9d469e06f905ca3430b941ab834ca33f0f1c20f4b5184ce2d4282ec75d20b93a2e0e58e8aa33b0d940d78e3ca3371cc43944c658daa1b2c3688c64a327071c150820c886b03a421a518f809a3fea8c6c4f90ae546262ff8034a1331b1c84c870ea30b0f2423c845ea3030e2c1c4835506a145f6024860d07d945ce260856f0b813b461af8ed0a2e318042358672a2db074c10e516784be0a1a8b0c27922bb015c051515b8102040c0c990a0a2b3434c20d5155837a377c0dd4f458c5e3d123d6c7690f5a07aa8a9c5850a39453e35586a70a85452e276850c8eaf1d5c38751478bae156c2de511f847e447a8a1c56f02e1447e1188618906b15fc24d45e58d9620d429345df8bbe1792880c17d2201447613e80a2a203035c04a50f58c520a5407187ed0846004400a905e8bcb179438350e380e201bc372864ea1af09bc04b507780e201b435a86af0a8540fe0a98e409f9f20cc3ec82fa9f8f06bc2e84fb5a0a225427d9c1cb1f313eae14d90d6911f223c8894f7d84de428a7bac6cd1e2743948284f09a20240520e7c5f50c3907360e781cd0e993b7e375874d10f93abe2f986189d4720643d846518fa60bea326c6510d5e193274eceb902a63c826f7c0110845378e6f18edf02f637ba6f1c17d02ee378a6bbc6f10ea6409a4e6c4f70b0a3a724ccc6c70e1d256e236867291ab071c82f48cb941a19fc4834871879a117a427c90b1276079c509483b8cfe2352288c1c31bb90c563348314863b1f5480a43158a9e155418e883b028a0c540a88153109e1334038806b08b60f844ad894d09d641dc288483b862a0c740a88153109e1334038806b139a155422d89b307c2173482d8514863b0c544cc80c10386213c266807100d620ec18e81550aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x11c14d915a92f3054c038806b1b4618bc6d648bf938e255416e904c804f009406588bf04c61ccc36286ef10fa40f443f87d3004e25e44a1928b12f5009e35786a7019a009c80a87070cf211d42c28dfa917f1ccc36286ef110a21548d985cc8ad3008c9178171245e27bc49a89ff26ba04fc36293630afa15fc2b486ef10fe22143e9882d10aa172c50b88bf12a24d9446348bf80320304052907b204e04ac45f848308f2382a50bd08d118127be49a89ff26ba04fc4f79259142d4d960959050a6c71ccc3538df2a4b31b14377887f105a49649b1814511623e7499d536392a247cc46352598d8a1acc0118171204a4d8c16f92590b1605144aa536392f2162c4bd535f85be0ce292cd33b118d269e28e83fd0806269c33e89d2a3e70b7499d4a17827e48524f7c93513fe4d7409f86b113de28148f9859513633f7c442878d10fe20b486789c30afa496408c851d07fa100c4d8867d142d49660ab81a911d147ce09f893513fe030403680230032496446349ef827e27bc4ec4f9d8e661a9c16f894306aa22c4383857d23e625324f7c9ff0b164d742c486e9027e27bc2ac87330d4e1ac47ce51e98c5e47a29aed35d26be04fc2ac536182be43fa9afc0c1004600643798137037a3772502c9ff140a16542c789c6a6bb1554514535b93fe030403680230032238c92cc131037a06a40908e109f3b15f42b98931804637cc0b7459992a216544ba413f8a8e1b8c37286df027e2884104c93b12de27fc51989bd018201c4037806d0046006409b812911c606f482881a90fa238447208e371fc218bc18c8f9c827f1b8c37286c524b224444a089310dde21fc442882d0f1a21540118019026e27fc48e889d018201bc0de8dfb1156143c28a908d035213bc2cc85d102ae057471b803f01c2082c104813ea4b34d6c92c894ca6b71b149acc6ef10fe1f4c9abcdfb20a1438e33185fb21c53ee633186910c9935e60a8814f1af1383601e8fb91c194d5607080e502b54d4e331864ea6a315f43834f3f9e7e01da833c2dd20ce0c929a7c2e306ca0c829a6c6c10d76145c1884d4786b2351a9a5cd7504be49aa993c3e1099a116a8e5c299239549f6399927ca2cf0d648b350d781b2435a98dc57b264d49c61ab931aa00b04140a5413f80ca04fa1b9c18f06e53f763178fdd1e8909ce139900524e14cce398857b2665450686782df22813c061af8f00a693185c93389d0a68f04ac80a534586be1c1a83fc6cb20fd4d0e07c90fca68340ec80a533f83724cd26d0cda10dd94cf616f933b8242256277fc7311dfd4ce627681230a1e412c8445337855a3e4299ac37f01a14cce2d885eca4fb0d5493e4f1d9e3a4c4a998c58f20c94cbe043808d09394cb6044808d0aed4cae35886b3022d4ca62048616a63303a405350db81aa436a6a9c155029e354a321c6430d7530a602d8136984730a46118c3e98cb4c645f84c3398ca30ca993c5af027539666a28d6d1cb234fa823c6e5208d4c96044808b06a1484e90982628fab02343ea4aa786d60d9c553532386ca2bba990c2a7055a19d298fc2a704c54c7602e86169cd30114734531b85ca0c323eac3d300690f6e1ed847485eb1f5417a4e838da63a0a98ccbc906ca2e4a989c36707254976971925d1815429e91e90a71d0538be3638e2f20e50c9e01e8326a6134c24989531782221aea98ac2e705d200d27f2c6c71fc91d5e36387569b330adc10e49fd9b3227f475f5313973e0db45ad4c238b2a308a502ca0513ee162c4f253118b124262987c36706d62cf2983d20d260e1c42986cd911cd6055478f530b8dce1aea5cacb9506da2d32984c36b260f0d9c5a453058212042c35d4b738d8e2dca834c12920d143ce0e590f298671b24619530395be0db4578437b86f60342980c36b0fc14bfe36386cb186d4bf636386cd17212cc632b8b30a5f7030c1c452f988f23be297bd28d0dd5308627684eb18414bd639c8e80a5e70aac1c452f1a5b20c2a977c36b07214bb656b81e716652dce36886d316e54bae19583bca5d32644388484189e621027b9c6d10b3e13cc7b9870ea5cf03142e252e588ba158a971c4ed09e6301a93dc38124f60d2a271c4e309b60342970c19f22294b7e2278248a5471b9435d91898bfa46222ffc5ff25454b761fc851c912f1b440a291c3112e14a296dc1b5028a3a5a96cc1ef03f600d2890d121099d4b5e2dd8724a5ab039c14c90a290831b6442052b1a5621f42420c14510814b4e27988419082158241bc2f7106e14a2968c6d109e6167c7b98712a59f0b7409482f6a59b163c2ca8c20a597470c82a923ca593418c78ecf1d05ed4b1e3e98788a1e30cb48784841908214a2270c4d909c143be03890eea58b162c2e643d787ae10ca8a0c12922814b0e0298136a2930b748a452c1818a170a920c14520f606d49204fe59fca1bba679c6cb19e545d68ba8460a57f13242de52bd8222052a95dc6e10e4d4ae62809224a56f199c30d52b590823f4a959c501084e0f7a30dc1fd0c354ac641e8560a55f13cc2c59036a55b08843274ee186a23b841a652ab8cca2822922c12924894aa6153834aa54f13342c485caa54b04a451a529d8dca4a72951c2190c9d4a86217922ca53f1624394529d885e193a94dc1b507314a6637192788e8f42dc3a3502fa05e1bba94bc1ff0c3d4a561ff9276a527) (ReplayFast.packedGroup 6 0x95e6dd8db504ae36e26ecc14f1b7936b6404876e9b47013409b4d6181e2070a6afc4bf07aa10ca512c7ed083a285e0088a05802a3e624fbc1b5035229b24f7c9ef17c606a453a49ef836a069c54949d9896a1a3a4e3c06500ce0c924d8c57b0b6215ca4d3c129136d268e81d9088933f037c7a68076932b0adc8b6498da362409a4c0c05d233208124bdc1e32215252625184d09283017410249298db61cbc3ed903d064606cc2944919865a07f448c830b0dfe40d430c49198d6e186248ac357062124461e0854290cb219438948cd898211d245fc585093d22ee1689166913b17d48f847f788e615c23f7c05d0fa91d1e2458ed48de71b4c85346df852a469a2e7c6d3208641922cbc063229914b607382c309a2148e41487ce8a4303d403591868a23022c15780d089eb12ac1e6841a875704348a1439f87560e7c38343cf83363e521e5c15502a63862179c6671ad1074633385f523c504fe2fa8674823b15f48c640ada53e1732013c9d9015a1b64288802713fe032c030811d062a1cbc2c485970b161ca41b1814505e622742aa891d09d604fc1c1891509ea0b8c3ee88730fca20b483d9027024e048c08f83cb06720cdc0b381d10e8d04fe01389ff018249e40e18919027e06d445f88cc85e705143978027062a162439483630db20b7419187dd0fa615549ab4125a2a2405208ec559015a1444384811d024a0f3c49d89ff028a3f7c01386c1110a215417944f58e661ca493c8363122a0b8c19143cf93fe0334060857d0a3216f449481bd0b161bca179c7331be6245417188ab203e42340d9c363253d0496056814526b602b416e85110e12156408e8733028a1b6401389ff019a3f7c80f887f10fa22141b187d30fb640f442a8729064a16242de82a1206e14b42be84f520f2113c22485cd00da01ac0d181b312b205546af8d63094a18a4913411d828a27fc060806f00da01ac0e183311bba04fc74b8d551d4e046428d82dd036a068c0d98eb9133e00fc80f86df05420dd47de87ee816b44547ef40ad815a16242e740ad8a22009c4ff8023004a173c2c580ad241649e4488895505de250c05a85552282253205ac5590d8215f427c85710cd61aea056c9ff015a06a40da88ba815b25242e780c1038601c40358023003202b42928d7302a204c472040ad8b9e03040e1807100da3a6c290852300d6353474b89ff12222504030897b20c61fec3fb878b039a055c092811d015a01dc3ac90b5041a084405a84171e7d02b603681cd00d635340388e9b00c202c405680df041a3a543d882310e823a441e782f30e9925ee03680c103863a5c288836323b20cc24a0c07100de01b474985251e1d22fe038806b0ff21fec3fe882d110221547ef893b0aaa1bdc48e9027264e174236fc6cb1e11173e18a896f13fe3f7c4428855211a22c2288c93512d20b7445f851113fe1b7c06685c300e201b40358fdf10fa3f84884836f0b2a1d5c44288550f1a1f6c3658145064a358476691e9096641749aa81b30b9d22fe28888bf0dbd24be40383ec917f27fc7ef887d207a1b2c37481450ab222fc4d88a05251627da45fc4e909f2281429446df8a22248c36f811913ca41cc43f87d31f691c862fd8d748dbf14444f280cd0b861b7c4ff86f325c241ca36fc6e9140a156427c857d134d144628889df12461b7c094855513651b7e28889df1246279401389ff0dbe376c4ff851113ca248c4ef832f0dbf254416e8995117e4b22288c9ff0a2224ec4a0859506291446288802713fe01c4037806d0dbe1b6416e81450e420c542ca8555138613ac09490cf1c36387c70a882b0dee1d342f7862d0c9e2892390c6df028a4d6a36fc6df12dd1bce036892f0de6391c0a98e228de705440aa8e9e8dbf27fc2cc83148a23008c00c813084131b448219108804f009c39086df0a220c54104896f13fe0304036898084131c8410445118e4225ec104c209004e030401180190aaa1bcc09b85108413277c37286e31442151c104497b804e1c8436f89ff018201b44bd896f1303070c19892da92f7009c39086df13fe165436d8975018201b40e181b5028a1bcc74b46df93fe267c18a86db0dbe268c2ca899492f30d949af493192ea1b844b148cda0b222aa45fc99506d62542390c0270182070c3748331004600640988ddc8a4f12cc0e38fdc827f01b448c92db1221009e09f802713de27fc9ae852713ca3f7c4428855211a23a2293d35d13de1d5c341806f26ba1ba4013813f0dce01c48ef40478dd21562013c9ef126a4d7409f86a713fe033439980270b7a1c8402386c50d62149c2b4c46d0f7d149e377888510aa030400c80a50b9a25a416e89590a4e2372023c5671261009e9ae89ff126a04fc4f78569004e1ac4011816f0ae615f436286ef10fe20b49ac89511f3a22c44c6894c804f1b14377887f107e030400c802706ba028c023895112aa250c45881632255011e36286ef110a21542e680231fce21f481e82dd12b2011c1b18527119a4a2c463452780de01b40bb817d1bb1011e16e86c50dde21f43ed832310fe1f4c88740278d8a1b84377888510aa21f43ed887f004e0d8c38f85cb0b9a039445f8047107e1f94357895112863f4c6fc845d04a219ea023d03d0fb620fc3f287d300c20b74190832312f227544c084f31fa644ac80a91071bf2149c0e683cd0956)) (q (ReplayFast.packedGroup 6 0xd945df4ab38cfe2ac65588b5506da2e62558c36b06ce2d0a29acb5706d60d9c5a2452f8a6a14bc35d4aa9954e2aa4559836d15812a9e5538ab106ca2aea6a8d16d049d31969848c64979f3f6c5c44a73979e29cc0958b08958b19f45624d458a821aea69bce9d1b2534c60708ef108f133961e38f3699c734b468e862f19d532ee02e84109293015c35f86c107a646fa23cc47912912ec6151916297572eac31386291a3d2eae676862519c52dd614e90dc968304a40918a4a943f3a847998f1494231adc33691809413078c8b349e389da37942af49a186ce0dac5a04997822605ba4c9cb6b17560d945e8499197622dd41b28bd492973a0409a4927835e4222015c8f7005524860fe889c922702340458089069e0d4c38286b90aed154e2768cba8057262450885530055240e7ed90451fad23b6043808b2121154e32b8a1e80fb031c1c590ae805b26448e1402b945a00ac064802d1312153c219402b8aa623cc4c4807d00e623b401589a091e73b2c47948ed9312154c03e8073071a28b4015c0c70056087405f8655065a092c12681f505b12346046808b1ddd231635986b70c91154e03e8553145922f61ae8355000922e678f81531d6d22be0a88e6a8aa719544578553005243dc05f801b011204c40dd8073117205440aa8e86917334dc71348b585be3c722a9c655115e02fc0dd8552915f031c0458089141242bc35986db2301154e2a985551241154e00d80290262023404380890aa6240c672808700520224457854f0296249c4f18145122522be6a2808700520224457854f0aaa052c4cb899313c6149486f894a915f031c043802b034e36cc06a80390eda1884314821d1c6d154e00d8029026222bc6a288bd1a6222e4014808b011243dc45a8d5105ba0bdc3e887d70fb620c46ae836306d60d4c1a788ed0d721c148ec932d0aa6234451a88c49abb02346ae8d6101ba054c18f8e211c3e0a6c255905c9ac302340438e411b66436c7214d5d8dae0c841918629207d3516014832f21ee3512698c333018e00a487b83831aa20cd46984d51811638e40a98e169a6338f40a98e1c9737373c7144a239bce3b5c0bd8e348aa703244fa85530a9216f2481cde3120501f647b807c93af08ac327437584463aba03ec07d06ea28b24d5c0c7000a0e0a4b6c6b3235123660a28e1286eb023404380290116195414f86db0f66282411e8237065a155c2aa845508a20a246b08da30932248446c837513552366043808d1c9a39e430688d91b890dd60438f7906e925966da860d1b810dd604680870932022c1ba447f8b8615ec2bb43759c9e398c6e3847f1cf50a7e4c4829e80fb26244b6807d053f031c064869d011a022c33b407d818e00ac10e808d01161c2403e83751afe36146c584ab079a189414f868f10ce434c20e43758e120234014808b0c52288c4b283750a3e052c0a28d511aba359414d84ab079a1a3c92d8f3686eb18a44eb407d80fa18a4511837513af153c4eb43758c52259404680290116147c0a581451aa2357425583cd1736107203ec0c700560874014807d21ee353a03ec0c7005608740468d85079a12ac0438d310112359c0458d7f0e1201a40648103032645646c487231b060cd403e851f06ea16f42ad816b0fe31e6c40e846486eb175c2ed8d871ad6036c0bc90b080fb022c6bf80891ace360c19a829d032602346c284ab010e34c43848069017e01f427a881121a61fc486a837501ae0e340dd8d6aa2b302246b38193011a36141e684ab0a4a15742d69159108d45de046808b0cf142be043808b22ee00141ae90aea2ef022c0448355069d3b2e045808906ae3b2a43cc87922ee3b6a820c6e10bf641024eec5fb0d7525b6516802921ee25b46ad81450a9e2772993c4ff0af14c9615580d0a63300d40b69286a5d3097c1ac916725c30a3407680a4a5b70d7c0fa8286a53f0d9c9749312a5171af436086c323d747ac59952598d5a1c0c0458087264a0a2c002522796622caa8fec0e101be33f2872c6cd21ca48f28f8c295232947a6640823918e92fee626867d17f5477e4058802a37f1234208477d81b613d423e877ca367087412251b183aa1fba8d3c47d1df136863668da0a3331af43608c18a31b43dc017821ca30f1afc36089c19822195c60b44978d7a1b0436184971381456e2fd8674a29b3db476083191f4544562fd86910ce9443e1b28fd7072209448fe50d1a60a00d2853c37d07751efe0a487bea0d717ec8265059885e410a826c42f0d22410e331922ca0831a44324503789924cda81ac6e10d22192a7eec55108213ef60318fbc85c30b8417b4fbd80ca01a46ad41b78b9206da7dac6c126a126662c789989f3b15ec0b8404b80964c627cad02709d6410219bc36d05c60cda79fc25f069e0d2c35b8113228619e2787c107021615ca76ac08b05664d0a766c2a104252fae14a8a258c5228925cdd0d11f552d5e5f58b9b06da2d5a74ac4b3237d11fe135847f1585391e06a80769c633f5c1b2906a934b1ccc99a8728932326444d449039206370a107c20f0d39240e72081791c61236646c890304d626923d6c04304de1eb486b4e23805e04c270cc10302cd077e0ef82629c2b0d1c0554e0f879a15742324e0b8ab605c26a9c3cd0956107269ec2e306710f2e1e58d531a7934de70781531a6d094e0e4826704a5) (q (ReplayFast.packedGroup 6 0x370c05d80b701fe02c41ba807b1a5e05140a984211b7a36cc40a82210ec6393c6da4375879e051c6e4851f0b86176c92d40b185221fc46e6802f08c6087434986350d2218848c58dc3017602c4018801d0f0e18dc40a875f083a4c5c2108009079a0f1c6e4851f00ee37146e085c50b8634bc2b5856f0ad20dd47ee53839b8e3d6c9bfc0f5249f36cc0a98d2ea317118c78a87f11b993c560178f508fe31fc42314e7d804600a407a918a8fe30a6492746439db6371231ec63d0c85118e6db829b1b720a846df937f068e00c40148023003a49fc3f882a31b9a00bc642866d08c637243cd850323f614fc08b479b8e463c5428385c488c736dc14d8db9054637343378dc5054236fc9bf83471b620ccc0118e7d1b8e02ec07f855d1db61e6c40e846508c60f347bc9381886e370a9bfcdb7052a36ec01482910fe20a846df802301a20a6c6dc802f0f760b541c147f19b6e0a846df829126fe0e2c1518dcd098637142638dc3079a13246e4829b1b720a846df80bb01fe0ccc1a38db10aba1fc476d537f85461a5c6e64e7d8546373425e8e7ca6fb1c943578672a2db189c15191950f7220a43fa916ca15f0a8c292862f215d4dee25484b3095e371c6e18dc5011a21da9bcc6210c8a21d46e153778c52090c6e55375855a43f29b9cdb90106099c8515371a1563a2a9abc0e101ca4d5a9b7c4451a5d4db63378db8a6d7020c042935b1b7138860a98e20a6d3090c6ec4e219c4234ba9b3c31923254d8e5ab8d2ea6bb114c6e54bb185462ec29adc66f1b894d6607180df26af36cc69d8d2ea6ab0a641635351887a370a99bc4b309524cb678e8dc2a62f1494210525b9b66054c73c8d2ea49f46a46dd51bf9aba372a8d4c2271b7946360a98daea2df00fc59fc4371b810856038802b01a23d1c14882b5055636e46db8dbb039608548ca87b90fea2cfa8b6c2a30942131425c84bf0d1a37246e38dc501c2361c2cd84d4a2b303842cb510d898e10ca86fc0f71e85405e25183c908c1111e2238dca92cb37041e38964845f08a41178dbb02d2372a69dcd3b1cf308ac6de4d3b9a7611146e14e2981ce11e269dcdb716ae372c31484511b820f1c73c8dc90962107440990ab1f5636e47148dbd047a34ec6dd4e2996ae372c22a84451b8e38a46e14ed5847e36f269dc2b3011603c40358ed51b8e398c0684215805618a43138dc3221a3732009c5311b9100360cc80650632003486a90bd21da004c10a400d801a003c69d4e1d81ce0a4415a82b11b6e36e46c98db51f56405c70e505f8106072c82f50db85220aa41558db71b7e072c18c90af842a1e0c75950ad821e4c5a848cd2f208b03dc81fc1531b653fb61d090c29f67054c7d8d0f71b5d3e1628f85251c853cce4058781058a370c31084209e3b10f46e34d8b89ba362c2548dc69b170a642e384dd1b8e13546c586889e2b1c8c3378ef188fe1712777cf851b793b5e6de82211b693b366c78db49d5f188434e4e9d80d603cc0684e87831e0a5c42b4633894a128c25384a91b8637146e48dcd011a357c81b86331b7539f614a829b1b7645bc6dc4e7b9eb603dc25284a3094e12a46dd8dc31b8a37246e686331abd39e603580f108a2370422284551b86371c1e384a508b2372c0158e290992034414882b3056e36e47f68db69cc70a5407384c9098637246e28085094a01a473190d321aa2e660cd8197173236ba731c3cd08b210743148dca90cf01a46dd80e7007a01dc3ac880b10ce36dc14a8de31b9a13242618dc91b8a3ec427a819b032e147c6d78f2f1b61219e6dd80e7007a01dc3ac880b10ce18846b08dcd0992130c6e48dc509ea14948c68dae90cf455c6e284c310ce3732727c0f11eb634bc726c03d1c69390e0a58dae8a4312c42908dc89c730ccc1c54e3581c201da70bce17083938a62288dc1078e37340b48dbb04662592713cdbb1c4308f46de4e1f81ce135270ec2670585219e433887492cb18944b28f371c2f493c32c4e1380ce1dec7cc881d002a11926f3c0831f65364e6f18d929bcb00547a24de381ce373e1518e948a4312ac2528dc51b8e02342904d678c4e0a546d1800f1acd368e14a80672222212c3444bb18c4e239c5d84d939a5e363e11b8dbc9b0b02e46e381691b8636142f5847709a22cfc6c5c84b104d36166e381691b8636146d88193032e36bc6e48d898a7a05326c2c56f1b92066c1e08dae8a77371c310829511ce32148b184a50952129c6e18dcd1b9218cc6d981530a7636ba473c003001e239a319c4c500e218cc6e5802b0d2a36140684d87810a128c8b14d8581e234bc3228db70c4232146c28dbf0a7636bc21b83191b823b3485685a08a7710bc29d4d85885e13146c1c7231f9514ee0a5853b021e0b321d5c4151b7e06540cc8db1075636ba6bfc7090b85359e3448d8f2329219e1e38dc102d2113c6e5416985321894252816910ce1a220b4c29901ce05a4161862510be19fc32c4169853205a43e34d619b760a640738e951b6e35846b2c2211b7935866dd8d611b960a640738db5007a01dc3ac8169902e05a26b0c29901ce3a546db8d5d845a36f2508c2b90e4628425f3d0f7177f04340a68db1032e14cc6e44b99878236c25c6cf451b852d5e1218dbc968b18bc1e384b308452ace73e935e95532aa4559867f15752b065ab8bc306ca2e3255dcb8917ce) (ReplayFast.packedGroup 6 0xe341c781bb1b65111e9ac935486eb04346d881a5035a36dc15a8dbf055e36e419a8dbf1a7636cc1c7935904a6088c6da41ada6b22efc0868db101023e3c6e484b5035a34bc2578dc306ea189c2234375a6b20dd2257d3590c5e0dd646a8ecc835b2efc033810d1b62020405890d521a6444485581ad1b8618bc7a280150846147c0a641ad977e04346d880810162165c5d8803f1b9610e46e041a5821a36c4088810f0062008c0148c8506ea36dc0d280d101a614fc6e684af1b8a06b46e185411b6603e486f8dbb0d1e065c6e4853d086636143188dca8d1f00a401181a501a215046d98f5b0a7e373486f8dbb0952034c1ba8db7021a36c4040868f1b4515060d68dc30a7e37340148023034a034406983750d1e150425a84a926f6191c6e48dc71b7617ec29e843f1b1640d48e4468f835a370c2578dc50c4214dc6af4541821a36c40c58081016200a401181a501a2034c1ba8db700ce1dec41481ad1b8612bc6e2853f1b9a043c2a086210c4e357c6e58539087e37248e28dc68a830dd46db8067021a36c404080b10052008c0d280d101a64444425853f0d1237320d6c53f1b9a00a401181a501a2034c0d68dbf06ea36dc033810d1b62020405880ff0c5e12cc4348db303161ddc8888f8f0fda3e6485b884b1b920054211868f0b3e1c2471c816a895f14fc6e680290046069406880d306ea36dc033810d1b62020405884af0a821c243da8dc30c5e21a46d9818b2222212c347486981a6207669d8e951a5d1ed62a081a50222043c0188c850f6a10cc37089dc8f6b1504384853f1b9a12bc0148023034a034406983751b6e019c0868db10102043c058851f0a7237240cb855d0eee21242d645418a7e373425780290046069406880d3035a36fc1ba8db700ce04346d88081021e02c407f881d1b86150429c838b1b920ccc0cb90b31db5150629f8dcd095e11740148023034a034406981ad1b7e0dd46db810d1b62044405880ff0f6a3bc46e4453f8a82069434e8c85021a043c08881ad1b7e14fc6e28541059a20746e1453f8cd619bc29f86ba903b00a401181a501a2034c0d68dbf06ea36dc0868db1016203fc25587b51f1e37223dac0670102065c3bb90b707160ccc76d45418052008c0d280d101a606b46df83751b6e019c0868db10102044408780b100623214384871f0e461aec6e481970cd63714256855d0eee1dec424881d0b5a147c2fd8465221a0f346e1453f8e3e46020d2c53f035a36fc1ba810d02224d5c2d48dc7097612dc2bc81a51a5e037c06e8dbb1b660e9c86541a59b624d5c6e384b71b8a12ec6e4855d0972373469d8db301c636ec0d282410c99069669d8db31b6e4d5c6e384b91b8618bc0d28a8a8a7f2f9c25083751b6e019c0868db1010202c488890d50ef642ac869881d08fe373429f84bf1b8618bc6f284a1083914fe0868db1010202c425083751b6e019c3bd881d08fe37146e684a1010202c4033877b103a4354869853f0aba37242628dc30c5e0f3420e453f894211941e683c9167e370a23fc4a1098e13242618dc31b92383c6e241ad86ea36dc033810d1b6202040588195035a16a423f84a1098e1324261877b1b8637246e2881d1c1d11fe0d685a9021a36c40ca83751b6e0204088810f016232142a08621059a370c29f8db908fe19bc6e48dc509621574709453f8162072c773447f8cda19bc34886bb0dca11fc29f4541835a16a40868db106ea36dc088810f006221a42a08d451b89150601881ad0a821fc46e185a9021a36c404080b1032a0dd46db8067021e0444434877b103a0f340338c8508ca156c29f86bb0cda281229fc71d0a7e17122a0c1ad0b5204346d88081016206541ba8db700ce00c4087811110d21dec40e87b5216e03fc6428dc91f9a37142ae8edb066a36e433686bb08ca0f346e1854122193f366d88d4580ce19bc502d0f31b7121a664288691b9212c42568dc31b8a2766886866b1a8921a664287f11b8621a42558dc48fe314f488647b5835a16a40868db1032a0dd46db80670102044408780b1190a1ddc3f88dc90f6a12942518dc31b8a14f41668d5e8f6b043c08881ad021a36c40ca808101620dd46db80670b521ddc25087f11b921ed46428f1d1b8612ac6e288690c423eac9b648698d3a19ac38e86ba8fe3129c258932c8b53008c01480d326ae034425e8dc6835b04346d8819506ea36dc05880ff004600a46e687f101a64d5c0688dc7097212ec6e18dc90c5e1c340d6886913b106b69ab8dc70976372425b8dc50aba02cc85b884902ce16a42e381ad201a36ca3f8cdcd021a36c40ca83751b6e019c04080b10c6a191c86a90d3029a147c29b8dc30c5e1e1e50284228c8f043c08684b5096612bc6e48dc31b8a14e46af46358c6a1b940a646358222043c64289dc86eb0444087802f190a08741ba8dc308c718fc32386ba86eb3214088810f005e087431e8dcd0c4204346d880b108c60dd425993571b8e12dc25d8dc51b920f342ae8fcd08390dd673c83751a5d118e6428111021e00bc10e863d1b9a008c01480d108c634bc11780f51b8d118e014802301a2034c088810f005e08740868db101620dd6642863d1b9a12cc310808117ce1d12058c02f190a0a4423187f11b9a08740588daf021e044431e40b180520a4401187f11b9a00bc231821d0d26034434886212316)))) (q (q (ReplayFast.packedGroup 6 0xa425884ab1b923714391866f08ff0e2c93f918088cb36ec0d680131b8604446d78023005214f46dd82531b7e4d6429f8dcd022236bc0c980810026370c05880ff217a14941bbc4151b91094e0d693590a7e37340598db7022236bc0c980810026370c03280b1004600a431891312222220c1298819234a147c2928db91b9211fc068866f1b8a0f34232855b25ce16f438485db06ee0e3c6d946318026370c0888daf004600a429e43359eb6493a0d6d3590a7e37340598db7022236bc0c980131b8602c407f82b9056636fc6dc8319066a06b4129816b096212942ad8dc91b8e1a642eb90fa8a7f02cc6db81111b5e064c0098dc3016218bc25986350c6e36ec9ac8631063214fc6df46378c6a033c0098dc3016636dc31781111b5e064c07f82a7055636e46df81cb21b60cd418c90af0a3e21ec3188dc90f624d5c3c98dc7228e05aa31ac0131b8602cc6db862f022236bc07f8023005218d4069935726b2178c0688dc71b760c6425d84b71b7e36f46e48dc507421ebc43c46358026370c25980b31b6e18bc0888daf0326020403280b122221dec85588150c623d1400a8145084518c60098dc3096604446d78193016202040598db70c5e3e4a2f1c0131b8604446d780ff004600a4069935701a2371c25d84b71b92178c6e240b3805e02cc31893591b760aa6154821c8c6318c40888daf032602040098dc3016218d46e68dbd045a08ac6e58d2f0c4a1d1231ac0b3005e3662318c0131b8604446d780230052128425984a51b9a371c15b93430a834dfc06843738e464b9a059c0b3237d094e0098dc3022236bc040819301fe02c485e85251b92019488891a5066a1f0c1b9838d236a36ca059c15f0026370c0888daf004600a432a80b3056e094c29ec4a1094a4e0c06842538222004c0af865501660adc2d48621022236bc0c980810026370c0588dbd04561d1469740b3a656231432486b5022d004e0888daf00ca094c6428013016636dc29e8db1032602c404085412222212c3228dcd0c421a222a0c013016636dc10d80230052034c9ab80d10972371a29ec113022a118a059c0b3022236bc0a08029022236bc05983191b7e02c4009862104a614f4697853f1b7a18c46dd83a110ee371c9ab8de70a8236e2318c53d1a5e094c009862101624d6447391628a833c946d8808122c514fe15582b11b7636e49ac8de68a7b02cc0888daf0a7a11e40098253022236bc69d8db3031a14fc73e8dc726ae18846428dbd047a08dc1218dbb1b6a372c46a8d67010237346d886410c76412229fc6210556086c1588dbb1b6e36e49ac905e8a7b36fc18c84799cf236da129d36f0942004c05981111b5e00c400e8023005200bc6428153266e36f46d98dcd1ea2190431d8db7063236fc15c83a301a20e0c8fd8e7a842b04446d7802300520852009c0131e39085677680fb1b7e459418c8db6802700c4129843300264d5c0888daf0336129c9b7803104a610cc28180b3022236bc0588153086e36f46d98dc1007e0a246db8319042a36fc6e6859707463cf415c80830706045c1a38db8851302c41628db90106165a129c1111b5e00bc06784a1098a12e4263821d1b92371c6e68db703364d5c10ac4451a5e2ec42218dca816704446d78065016202cc25084c5097e12e46e48dc51b8e066c04293570ef620a421b84791b8102ce10a86370ebe111469780b31b6e094c6dd84370b423702129c25305524dec14440b3888a34bc10a86370ebe1e1485580b1095e14f46dd80b304a514f6058837586ea01da257c59d06eb001c1064215822236bc0188c850a7a36fc25780af0172066c0c681931b9236cc6d88113022a0dd46db8531086614fc1668dc71eb6373421f82151b9514fe0588031190a10cc31082cd042637343dc88290fea135434685c71afd12be0888daf016203fc01184af028d14f60888daf016203fc01181991d1212be28f84451a5e054c21b843d1b6637046e38633007e4d5c4b5859684a704446d78065016203fc01884af05520aac1538db71b7e36e40cc808304a643549ab8f1c8a731e0c74544af822236bc0118029088f034474e909086eb04446d78031190a066c0c98dc91b6207a408984630a6210ca1a9d1a91b6d0a2678a8dcc84a742fc87681471f823a2a0d6c79521da072c0d2c3190419044605880ff00623214086810f022236c404081a5177e06b46e682ad05720acc15b8dbb1b7e36e46db9359066a019c31a82531b861fc46e489d91b8a3b6c25690b284a706940d68dcd056e36dc1ba82b31b72072c05880c3055a36ec8ca86291b960ae46df8dbd021a36c419a9359021e0d4c0a682391b6a0a241338253154e0e341c78ffd038636ca1bac1a5035a373415b8db7021a36c415c8dbf056636e419a81cb0162395a0d6c1a5035a36ec15382a91b7236dc1ba87b1088e18847d5444786ea1ec40d281ad1b760aa46db82a71b72072c5c681a5035a36ec1548db700ce2efc0868db1010202c41ba864722624d5c6e382ab1b7e0a9c6dc8335021e0d4c34180cf006210cc29c886d087e37246e5870d0c4e2f0a1bac10d1b6206940d68dbb055636fc1538db9066a0aa46db81cb016244f20d6c3751b8606b46db81a5019e00c410d853708650dd60d68db706ea34bc031810d1b62069415a8dbf26b22efc0618081016212cc88887cd088e) (ReplayFast.packedGroup 6 0x10dc2988dc11abe00fc6988dc48383034c03b41ada16a202c7a280151e6d051e26693590a75045633780851b89044676a8dca8167147c0a540b19a5e02be06e8db326b236ec9ab8dc7228a36f2009c0fb26e9003664280131b8602cc6d88113022a003425984b1095612946e68dc91b8a371c33586bb0e3a175c8b9400d801a06b46e48259038208bc6db80131b8604446d780b1015e36cc0c6815302d634bc9bb8dd8815f00340578dcd26d606b46e48259038208bc6db80131b8604446d780650162008c0148d3b206e34bc6dd8775028e204c40a90ab0ec6050425741478026370c1178db70052008c0578dcd035a372481b8dbb1a7634bc36f8621022236bc05880650382003412c936b0eea13d41d58dc4815f00340d68dc90026370c1178db70c5e09640e081111b5e02c40b5818d103a36ca006c1c1045e36dc0098dc3022236bc0588213015e0a246e6862f001a36fc15582b11b7636e470e8fab1b8e1ee440a8fb7168a37142438dc0815f033c0e0822f1b6e06b46e480131b8604446d780ff015e4d5c9ac8dc71b76085415682a7028e37346dc87850c5e4dc2144c1c1045e36dc0888daf016203fc15c82b31b7e36e40cc831922f5084e0e0822f1b6e06b46e480b31b6204446d780b101fe15bc6e2808504260a246e682b91b7e06648af4289816636c40d68dc90ade37142ad81c1045e36dc0098dc30c5e3fa2109c0cf038206b46e481111b5e03fc057935726b2371c6dd8215028e1dfc40c8288838308bc6db81ad1b92004c6e1851f03824d5c9ac82591b8e36ec06785d7042a0ab415385bd1b9a36e43178e8b1d460a220e0c0131b8604446d7851f045e36dc0d68dc9004600a4109818d033236cc6df8d3b0bb60ccc6978dcd03821d0c6e38de31b763e441d38ee88383176c06180cf1f960dfc0e04213822236bc0a2821286eb4d8c6e5421386ea36fc28f81ad1b92084c1cd8dcd26d613243918eaf08450dd60098dc3022236bc28f822f1b6e01940588319073637349b590d521d643b421186291b96464c1ba83cf1b69108e058822f1f2636da1e7c23b1a5d0e6e109822f1b6e004c6e180b10c5e3e4c0098dc3045e36dc3178683035a37240598db1004600a40418085143a36e46e284c10ade034497386710ca5084e1178db7035a37240598db10026370c0678213010602146dc8dc5056615bc6e685c50ce218bc3298a1c842708bc6db81111b5e019405890d521da084c6e682b30f7a36e2109c0131b8602c43178212845f04446d7822f24b50a260598db10026370c2ad856f11123712117c22f018606b43858dc8845f02cc6d88115022600bc642822f07363732117c289045e34bc0098dc3235235821cdc63d043908be009822f1b850cce2648d82851306b46e481111b5e008c0148dc70e8612ec2a04259804600a4069935701a212ec6e341ad835a36dc0888daf0336004c6e18525016246a46dd8dbd26b208ac1108d2f1b6a00f403b87630512165c40a86211bdd06b60d682591b6506b60d68dbb0026370c1cd8dcd0c5e0f3c0888daf0666108c2f183191dde36fa1e7c0131b8604446d780ff054e0aac6dc8dbf063214e41e74333873637340d68dbb0026370c0888daf01fe0ccc22382ab1b7e0c6476c87f3079d111e0d68dbb01ee004c6e1839b1b9a18bc0888daf0846178c18c8dbf1b7a0e840dd44238026370c1cd8dcd0c5e04446d7819b0a4a02c40b5439b835a36ec0888daf0336004c6e18525016203fc15685a926d642f412c83191b6636fc1d390ba84b306b46dd81111c4236ba0d6c1111b5e066c0098dc30a4a06b46978d3b1b6643d49b48dca84a718bc0b541ada6b204446d7819b0026370c29280b102d618bc3148dcd1b964dac0888daf0162066c6de80131b8614940598db1022603fc85e8153063236cc37b8dbf07460cc415c8383047224520b5c7ed142e108a059c0131b8604446d78065016202040c980b31b6e111c6dd825926b218840b58dc90a4a12c43bd88150f0d05ae01484471b7606b401193590736034408880131b8636bc0b584a50a420cd20b5c53f1b9a094c6df87230052111c6dd81ad00464d641cd80d1022236bc0c9808102be019405880ff00620074898879307160ccc93f816b022e156c28192e684a7111c6dd80b31b6e04446d7831904a5111e29f8dcd022236bc0118029055a16a4223839b8a7e37340888daf032602040098dc300ca02c425084c309921dec6e28dc9102a0e6a12cc53f1b9a04446d781930102004c6e18065016236ec9ac853d0ef6205412c84c3099237146e4839b879a149420d42599b764d640888daf032602c404080650a7a1dec426913121b202cc6db84651b7a0c646df81ad0a7e37340af932b006200740118029190a18c46e486351b7211fc0598db70396004c6e181111b5e149429f8dcd032602c40188c850e121c6c2d685ab0ab615746e2847504b20ccc1c183a3073636cc38385c90912371a31ac0131b8604446d78c8502be4cac29f8dcd1b7606b423280b31b6e0c646df8dbd0c6237242929359032602c404080650a7a1dec42691310f2603fc31a87090b5a15749ad4635871619bc19986428c6300a40118031003a00bc39190c314220e2c1cd927f23f61e6c1a8453d822236bc0598db708ca0c646df8dbb035a14fc6e6815f0026370c018801d0046)) (q (ReplayFast.packedGroup 6 0x66412b8d2f00c602bc069800310ae1d6410a40039b7e02e46d780af018200340418085001e36e46e280031b6a07543f78dc101621d6485a81a51aca36da058c0af04ae34bc00681db1eb602c2001c2bb017236bc6df8199015e034c12b8d2f03c608bc6d98f5b000636dc18c81470492113c6e04003815e08bc6d98f5b04ae34bc0418db90022000c06982c50c4236f41168dcb00ee1d643b0880b102e1f344309379058e196c6e6868d242e25aa117c2571a5e02e48c6421584ae34bc0e0c1c1015d05ae8228dba82d302e46d79383015d051e01f81db0b2e1d6400790b5041904562e485aa816702bc06982571a5e018c0b582150166371a05cc00d21ed02ce3ba80031c6902be0598dc3017202bc2628b991b9102be05c80b31b8601c40b48db7015e095c69781151b5e06640cd818d1b7e37246d98f471b72072c44885db227d02e60a38dc7017202cc6e18071015e05a46db829504ae34bc9ac800d04a636e41178dc1007e076c2cb8759010a003c85a8dc5041a12fc7a383cf1b7d08be1298db9011602e40598dc300e202bc0b48db7052a095c697935900c608bc86a80851b8a12fc06882b31b9a0a2431088e6851302cc6e181691b6e10e450e86271b95094e05c80af02d236dc14a82571a5e4d64031808321aa08be12b8d2f028e371c87581db1b8202cc9c041db807e38d20a3c0b326a102e60598dc3017237242538f1c817302cc6e185311e3a095c69780b90166370c05781691b6e128c6e281471abd04560598dc3001a45a2059c00d022a02e405941cb801a05047d84115822a371c12b8d2f015e4d640b48db7052a085482e4143801a147c0a18e428167072c05981cb00da08bc25581db1b8908be08a8dc7015e05a46db829526b205ac10ac62926b9076e08a8dc7218204546e380af02d236dc14a82571a5e4d6474a8dcd26ba0acc3148db91f561ee485a88150eb2107c004859c839702bc0b48db7052a095c69793591b5e072c310905d09623724385924e839736bc05781691b6e0a549ac81cb1b9a18bc2598253143a05147c941cb822a371c05781691b6e0a5412b8d2f26ba18a47b88dc50cde36e47d590b50eb216842248dc0822b104c05781691b6e0a5412b8d2f26b2378c11784a51b9a417431081cb1b72022c15980d100da36bc0ed811500c643542cb877521da001c0a2820c83b7066410a8dbe839705a46db82571a5e02bc14a84a526b241743108de31b9a104c117800d03b636fc15c81cb042a36bc7a180891b62065c144421583360dda0e5c1691b6e072c04184a504ae34bc057829526b2018c00690d50eea43b428f820d028a390a0edc1691b6e072c04184a504ae34bc057829526b2018c00681db21aa1dd4876851f041a0c6472141db83322f9c6d741ad9ac2370a0b4c169055e36e405793591aca01d46da416980de05a46e390c11b8a076c0d68dc283b705a46e3806f09720344015843f1b9506b60b48dc700de06b46e484bb01a200ac9ae41ad82d2371c037935d015e095c697802b01a212f46e6862505322e647b8416980de02bc15d8d5d1b9600ac06881db04ae34bc6e580af26b200340b48dc30c8a131425f84311b9a37246e28219029606b410a4169815e05a43498dcc835b066c6d74111807e34c2057cdbb015e0442058cfb31b6502be1a980af0056189c3148dcd1b860ab487740af84ae34bc058806d00de01c46d780af1b6e370c1488963063236fc6de82311b6a071c01e80770eb2202c85a81ad232a373405d8fed262e3722148cdbd01620a44038806f0caa25b43268dc300da36bc065800d1fda0e846e48383071212c498b8f8503361c2438f881105b2193c424823106b241dc2d583110b8e009a148c2571a5e01bc6db80711b8602bc0068dbf054241742528fb31b7a371c8a28db281630d4c1488dcd04ae34bc151837522d636e40588fab216a1d641cd8dc3096641721cdc2571a5e45bc03b4375854600ac12b8d2f019e12841ba905d1b8621dc26284bf1b8e37246e28d8722da065c0ce81cb1b6236fc6dc834704ee071c6da437584ae02c2148c02b04ae34bc00982ad1b8e03449ab84a1098e130c2648dc31b8a37248ab808521a61db401e8db5043e36dc34b82571a5e00347d78dbf1f660e241d38db284af389c6c78b571b96095c6e6802b00d60dd46e380f5073612e40688db508f22d5c6e5829126b234ec6d98627038e46547cb90ed04ce1f2c6dc888b056236fa12bcb571b9600ac03583751b8e03d41cd84b901a24d6415d8d3b1b660acc15c8dbf071e363c12b43cf86323ec21cdc3751b8e03d45ab8dcb005634ec6d9806b1b860e6c1e78dcd097a034415b82b3057236dc6dc8dbf1f5643b43e58b511d990f3e6e183751b8e2d5c6e58d8f089a25921cdc0f516ae372c015806b0c5218946db8dcd056e43f21bac47916ae372c006839b1b5e0dd41d591691b850eae14a84a50c52387c41190d321da2dea1cdc29526b22d5c6e58d3b1b6606342228dc3094a28921bacd3b1b6600342e48289a272372212cc4a5226508be6e18db704b236d41178dcd1bc605a41ba4259852a01a49ab84a1001a364c6e684c3099237146e48085079a2e6486a90d31f0a106a117c2bb019e398c4338d2e83b736ec9ac821d03a6076c6da80751b7108560318085053212848fc85971ef200dc1e890068427) (q (ReplayFast.packedGroup 6 0x3c9c1e380490a792efe62a91d515392ec6162821d056e04fa5ccc17726252e360e885470cfa0d7c2a78abb952e2cac608923918b909fe299827f02752ac65588aba96f7057c7374b5786ce4d7a5a7c10f02952d164ac8afc967f05bc2bb4b0f86da419255ccc23189521360da884c954f12c498b4a8b8da2493253dc3591e7d21c625588708a8301ac2a04a6b894a39820b5c35f02d5290607d8fd4944b161496e4a178bf640d2508c5f524ed28168c3919893b300e47234747896e1d1a288c06f0a2122e637488b89123160c448461f8e62187a4b2c57d1b5124663328918922b12a496a476d81be1db2473c01d206522e63638c3288cf15fc23348918e72396a445c09d23dd22261aa928690f73544126487980b241c21d4c0d91ef90e761ce83a90e0d21b62c184df07fe1252434c1511e3e08f46b74867a3ea4232426d313223241ca425c365102521263ef8320903b0d8c4b9456d8d721ac493c856d20490e860a283a08bc71ccc2f14817869248ac93f481385c625ca21cc667087120462c182848feb0ffc3f9c66723c91fc62c18da48fdb048c84a47d5856e09323e1c12b03051efe6248163153d1ef645c8d908f732f440958a748e3311b437e86790cee1ad438c85708f6b1ed437e937c8f6b15d42b880ab0d621ad493c872d1e4a19ea2dcc0d10b721a5c90547b18d221102177c10f05dd1ebe23687bf0a0e04cc02d805313f51e6e33c867305661a723c3c14506491e160d48783828a140a3c0c26103c10be616f82f88eff3c2c75381531b011dde122876b856a08723afc1bf1cb11d2e2c7908c8bc7178c394474986fa178c93c474586da2ae238dc73306aa429a386c2e310e51c2e2db86f789fe37fa352c4a509a11a3e02283eb1b5a0252346c1930d131ad42b4464780ca018c0ad46438b9e224c44c87d30ffe40540a793128c833d24839447980d211e231dc2d7078518de090812914d518d62f886d50d4905a62fa8193039e27ec02a827d02d118ce3338ff08c631cdc1ad92ea8c3f1b842da869b0e4917de1ff861e8bc71ccc1de83bb206e1c9a2d6c8930fca20fc84545ab803e00bc09945a9818606ea054c0eb015115be39c8df28a8303c47a3453f9eaa1ca2256c4ad1ebd14f671a84a51a8114ee3a484f48a73042c907452181d6029602980a48a0704840ab92c720a1131636193150d7512e69878b4e895f4c245c944898cf20a342618ee2890f308c62c447f8cc6093a019c03304c60acc8b8447999ca12cc3a540d7808a035c0bc876b02cd119612f8359051911367ce8284888f0d940d38da088734d2493385f713a24a5a218d23d20aa4832211c35f262a0c4220fc40b22a50f3e0d38e5e87431bc40ab878d11090e6e018802102610dde091812914850dd61ba81230252291a1baca7f02422c521a9c35314f604845874353824604a45204335811a13040684333953a0484599429b89be3fe2148cbf90cfa3102144c58b186d095e61e92cd1891094e80685c2845f0a6c6f342158afe084e3619344841b09844e88f8a83d3038c85141cb86da0b8c0a28e2e83830b744d3907e835b097c33c41a593f60fe401a860304c2064e236867882d70804097831082d3028c0779030828f1bf424a9009093902e690980b124e102ce253819d10ad02c60838170815f039480c400f8d3a130c33c400d891602a2001c0b91b5e095c697903f000602bc07b8dbb052e36fc1498db90532373414a8db7017602e46d7800d1b86003c3ac8f330a3e14941998dc8801f02bc07b8dbb00060a546db8e4f1dad003600182931b720a646e682950f0236da001c0b91b5e02bc12b8d2f208a000c0b484a71b9213340068dc3015e030412b80fd0a6218ca006c0b91b5e02bc12b84a50669000e0068db7000602e46d780af01a6030c12b8d2f00c6054c6de8db304420e8c07b8db525f60e0c6dd800f016237240a18331016648fc6e18e4f0a4a1d64799937282870b9448a40b38162000c0068db7001e02bc05c8daf04ae34bc0a98db301ee36ec6de83a325f608846da80d300c60cc491f878126e502c600180b91b5e095c69781531b6636f41d191b4801f095c69780b91b5e36f405780c302a636cc1d1838301ee3d6c0c9819b1b6237241a290c3001e06b46e6400f815e3d6c05c8daf033637240c98db104ae34bc642821303d2118a006c0b91b5e00346da81c701621d6485a820d1b7a000c05780d304ae34bc0318153039636cc42b83a3001d02c60068db504ae34bc01e81c0801b02e46d780af0182095c697800d02a636cc7ad80b10eb2076c6e080b30f7243b440a8143010602146dc91b11b89050e12b8d2f015e02e46d781531b663d6c0ed8dc101a6018c86a8143086e370c7568e34816702bc05c8daf04ae34bc0a98db31eb602c43ac81db1b82051c10681cb028a02cc9c0414784ae34bc0038e348163000c12b8d2f017236bc6de81531b660e8c05780d300c6003485a800f10ae072c0c987bd1b623e7c6dc400f810602046dc8f251b61000e05c8daf015e095c697816b015e034c12b8d2f00c602e46d78dbf0332000c86a90ed10ae1d640078db7063212ba007c0b91b5e36fc0cc82571a5e018c05780d30006215c3ac80b11b82003c01b803d1b6a074c05780c3018202fc12b8d2f001a087431080350faa0f446e28f711b85003e05c8daf1b7e) (ReplayFast.packedGroup 6 0x19fc33e8ac28277130c76e40ad84ba0782005c54f00162a742a5800b0276153c056858d06b21a7c5dc8121116a30fa34fc00b0276153c623869f02c6153c005835917891a7e2c6869f025602b40d7800b0276153c1ac87c30f4240e44178a35268e2ed234fc0ad001604ec2a7858d06b2151c6058ba9075304841d440ad8016152c1ae80ad0a9e2f82056c13b06ba002c056854f17b502b6005835d17da02b42a4835d179902b6132835d06b20d7c2c681830a3e2a4c51a8833105a1e3c4289149254a20cc3d287d90252405417d80ad14b9191e89a8a348ba706a499c458d8a9e16322c8cb01147e058c578458d80160d7c59943a9a682249a1ccd05120a618da19cc3650fc618da0c1c12910d1002e2a38339157e002c1cc90150fae1e8c0c1813b0b1a249c1d4458d957e0ce48098a7e8753404c604439986722afc1ae90130a8e2f32170c45d0ee1060e2a5835d17be0ce455f800b202a1f44873854b02762a440c181631879060e4bc8b7e80170d642a5800b176d02b60d4815d02ae060c0c485d101c200f475984850ba5002e1ae8359173a0d642a58339157e1bfc0058a6111520d8c170895905ee1b1436387d7015a29a2170c2dd1499002e19c8abf035e002c1cc912f0ff21a844db400b835e22a41b183590dfe1634005865105f61b1436387d710aa41bc2c48729178d002e0d788a9052e182c17086ef0d420bdc3eb87a310aa060c0c48d2120de17440ca84a7090a0ea400587ac85c321fc442879f0fa621540c482e10ba212143d6458d835e22a414b835904ca1bc4840887f110a1e7c42a8183031241bc2e8819500860364253848513063eea19cc7ab06be0d742a5813b06b21bfc19c8af715e22bd4530858d0ff6214c1c9908d1d9e0d8c2c4900b15f916361ac835f067204ec57a8abf105e28d42a38af28673152c1af8b250f562afc19c835f02762c8219cc1a902c642243d0879d0f4a22043c5883d21ce2164377864702ba42342e8869f0d4203842c8858d0ac60ce419d808508f62dd2573c365036a3dda56ec3c70a792afe1af854706e91eae1af8a468b9b21443fc81b50b9a418a39ec42f208107ae39e87ab03d517360d985cc815b21540564a9394ba04845784a7586ca0b8c7bb814f203d29ce22e867694bf0e4c88c911294a72e8c33e8bbc949719f45e54a438d2a110251ec163256240524d1c0a108020a6a48ac4af230507de0f681f7006912be2578a7506da293a45ad015034e268a454c3930ff21fec3e988811b5521a68438a348ffb0dac1b38adc8f8b4c8c57e47b995e243fc56f41ab896a0a640c881ab2145190e090831a8ba7174c04b463786ca34f2257c36706ca296a1bbce491af23a8218dc1a711690a86229849482770d641ae86ff027616dc5e8413b8a8e0d7c1ac835d04ca0c6c31b837702760d941b38a5b132604ac809854f095d04ee1ae835906be151c1c2870504fe1ee40cf813b0a9a0cc409a82a082771ee41ae89ef0f720ddc31b826506ba0d641af854706361c140da82df0f8a190c2c4813b02be25e43f390390fbe0bdc0a78e828f8b069c52947b984ca0d741ac835f0a8e0c6c1bb82df0c6e13fc38283930ff21ff43e987e510aa0bdc9af815f263615cc2c485cd0f7204ac549864314a51ee6607864316c90dde31b826506ba0d641af854706360e141bb8aef14760d9c3dc8ae7035e28ec52f8ae08f7328ec570854d026a1ee21bbc63704ca0d741ac835f0a8e0c6c1b283771eee1f140d38a4a86ef18dc132835d06b20d7c2a3831b070a0ddc58c8a4b166e153409a8b41037e467459343778c6e09941ae835906be151c18d8365070a04d41bb854d14921ee458b437786be151c09a863704ca0d741ac831b06ca0e140df88691622290c0d383771c7921a61af8547026a18dc132835d06b20c6c1c2870504fe28f443481230a9e2c5a434ca3d0da60d9445688a9036a4c4c94f8e9910d21ff40a08f1910aa24542e84a3d86ca06d471e463784ca0d741ac835f0a8e0c6c1c2863716162b7c51f8aff06da28f4584854d026a06fc5818123035238f251ec35f06ba18dc56f8b0b04ca0d642a3831b0f8b1b4c1b68705211e1bbc2c4887f02761f949b047b98662048c735463784ca0d741ac835f0a8e0c6c27f87050f7209941ae835906be151c18d82df0c6e2d6c5278b4d0a9a04ac5a981a90f8a162489185cc8f8b0d745c686f7169518de132835d06b20d7c2a3831b0c6e28f42a68bf126121f1251ec70506be151c09a835d06b209fc0df854f147918de1af854704ca0d741ac831b0b120d745f782df06da419444987d30c6e0bda51ec38506622fc498482a08f8b0d742a3835f14e62d6c16f87050276057c84b8d3c8f731ee4527923916991ee636686ef1e1221fc43e87b90fca3f841b690ff16f6419218dc70504fe0c6c5d08b390da62bc452e82dd2676153c55f431b870a0c6c3e28afd147a2bdc5798add06d606bc52fc135037e048c71e47c5826a297c3e28b4494c306d40d38a60968b06fc1c28e3b1cd627bc0da89a086370e142a6833106362b7459d8b4914be404a18dc31b15fa28f490f8afa863704d416e8a5f1c3639ac18d836b168a2f2252fc1210252297a5f3cba714ca04ac57c464386ca0b8c32191c297a31b8c29f42a19cd63c7c0a78eb6853b0a8414e8f5897873c847918d6d1e0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20da093c2e50ff5047e2be8ec48237078c17940cb8206156c0b340618196266c060807100de01ac01180190376046c28f854f0a8e152c09989ff023e06bc0308a21137a048c69c8e371c8218a4724866708a6113c5098e451c7e0f8c1f4853c80c3046c2a589ff023e266c0d7854701960184093815b0d9244bc377887f110a221c3cf88550ffe348483785d104170e4c25380e7052e0674851868121b9056e09189b8824f046c2a589ff023e266c0d780230032151c099851f018206ec038806f00da01ac7088d391c6e39040938dd320de174425880e102b61b7c39f875d225e1b34108415b835e1b2431486ef1cbe21fc441879f23c1049e06081bb00e2046c2a589ff1336047c0d780230032151c0998e4100de38dc0368e11019626e431483cf0632253208fc11b0a8e153c46088e3023e22ac6fd9012823f046c2a788e30a8e152c4ff80cb11b61b244cd81b524d21bbc44288550ba2129c2c4907710fa226c01180190266147c06081bb00e201bc03088b1023e0504093815101c238dc720820b0ee9049e4588fe1018206ec4cd807100de01ac6b98d6b0c5e18b418c8317241a35ec6b7874d11d21c7c86284e917a1047e2cc88b1018206ec4cd807100de01b418f411b8b32046c08f8b7511c5047e08d88c70196236c011801902b604cc06081bb0b32266c038806f00da3f7c43e81271bf6047c4588145063f40ac7498e9b116e18a40a182391d41049e08d88c71fbe21fc416815b20f6230208fc99b034206c446084eb0daa226c038806f00da01ac0308127023e05540a78d5b1a9e22c420c8417039a082c850411b82b603040dd8023003204cc18f89ff0aae266c065859900e201bc036806b034e0da44dc889f137a26cc36483971d26353474d8e110c522f8420b811b1d42383411c8e90872f05144a643699336069c0ad80c10376008c00c8133063e27fc2ab806f00da048c7088e371452266c0d38bc90fda254218fc5990b8e009c196855882b703040dd80cb133601c4037806d00d615542a889ff02b6258c4ea8a210d9a05140da8e931a9a3a6c89780b50b261b7a0adc5551452266c2a889ff0d921bbc442878d17b6056c4b4831f118e05140da8157205604640a188b6863f266c2a889ff0dde221c3ff887f0fca2f6c037806b035e44bc15d82490cce241c506415b8b32266c06081bb047207f40fa831f035e056c4af867f11e10c7e41d88a482b7266c037806d1eee0d8c50f86571419033635c851c819701bc0388599019a198c32686831336032c036806b21c62dd445089df16b628cc5b9896f071205141b5920d1d8e355c7548ec3112a22643ef88390ffe25cc35185290b4a3bec1cb81a711c50336331815b13362d6c03780710c9a1a0c06680cb041e1b944a887e313c9056e3318b5300de01c4331864d0d06266c7ef887d1fc221fc416870f063e056c54587e313fe15444a688e11161056e4cd8fdf110a1e34365851f019a0304038806f00da228c4ba814506d224c44e1855113fe070c2e181b502b63a4c74d8e9f1df644ba498cfdf10fe20b447088e8863f01bc03886630c9a1a0c4cd8fdf110e1ffc43e903d0fb61b2c31080cb00da01ac7f2838912ea05144b98d57063e3b0c351852909621b7c1c8470f8cc601bc038864d0d0616644cd8fdf10fa3f8436586e90c420334065820f0d620cc41c48931145e2a2c980870f06ce27fc2c4859f128625548d5857b0cde15c2498c0cb071201b43f08ec7028a24c25ffc1fd05e5261616e9244920f266c33f890722ce0d7c887898497fb0ffc50849d38e624aea47dc8fb0cfe274a5f8c1f504892f8606e80df225d2f6e2a38551004d2f4636186bb05ca14fa2ccc59917a235246ee4bd1818206ea2ccc0c10b3215440e145998b32266c03685470aa227fc0da8e9717a2277c0a2896e97a301b44ff81b51d2e01ac6ca806f0efe2f245a086ef110a21544a888b10a4a42325e4c3191eed2ee6036806b1a6d2ed6366909296cb153c5b245998cd2266c06580c100de01b403587b30712155c2a789ff062a16640e181b50efe1ef418c8e9697370d8c037806d22992e362018a1096f713348184b758a9e0cb45b2c557004d2d6e038806f1f712d4e0378a16969b256c35a8dfe969713e46ff4b4584c20d420efc6bb0692077a3a4c35506fa4a143a44b418d961b344a84ad195a21a045fe4b398982130c9054b278f7619d258cd3350bc52c4633986790566077a584c7df269d17e635f85f923f52c0e23e886e96033cac76081531b35288e5118b9a95ff1aac35681169447288c0be81771bad2bf61c1920b07152bde5ec8bdf0b162f4a57ac483008a0f1c12c91df07d90f6e2b584c107b52bce0b192d0884312cc2104aef86b20d2a569cfd90a392b0e56185bc958b1aec282c5070a0a00d2561c5c50e621c9a55fc4a909a92a4e0d684c31ae929a6301825d0ce929861628674915f22bc6c84a5d86b2097c14548ef86be23ba4dbc16d0a0e045a4bcc08b2375249e04090c6868b0d144cb4915852a037c80d899e9153037c7a685a0895f24542578a68910330946284869a0624a9c6ff48598d823bd23fdc37d06aa0d2a3f1cfdb1fc648323e1c06b009a4342028c05108211eae25491f88f3b1c9c81b87288f17020c14990d48d43126c8ae84948d3f1a7c5ff868115a51a7e33f8ac48b1b) (ReplayFast.packedGroup 6 0x26c1474ac190c2196229ac53515812e8621b854296df1b245b745918b221ee25aecd5f24dd26de17689b682930d140a4830c880b10141fa889a90272d745ea8813174123c617388f097e310b42de4b6f8d961b345b74a1b94360a1a5f0c12b24a128a65148c1697a316c45e84bdb8f7e2f1a5e8c34523352f262f99328977303bc1454b9b826a000a451cffd0b6622444514b79a2962c825bac57b167d18ee2f188dd114218ea5b9c12b22a12d965c2910f177907a67ed88870ffe1f8c25a921725de06440f44b5b8d9a0b7464d4b5389e617925a0c0c505b12c6609f8771161f1a5c23a4ad3a60a04ca562c09f093526e657c8b3513722c1a519c6551f1528be3408b0c945348e454d41ff83fe07c401a4a218186033c2734a1f9ba6423250dd2370515119e23385c284171bbc44387ff110a21540da908d0ba2082c8974a138af61c1a506c08f051522064408c3a8aef13e42be8b3f020e15da4ffc7df0d75270e2b887010d7520d64e5845a8a0b04bc4e1409d8afe20d42b8809d0a0918fe35a863f0a85076627c81d893cb154460b49df8cfe2b524eac67f146d274633f8ad8938704b401a49bda22e30420ecc6c124c207624dcc3671fc926ce14b80b290d30f8443449ad942e1dcc88a49ab8dd22aea4d2c3592695266e194927105ca40740f781fb0d8617ec466c53924c9140628088cc92f306e431d4975820e04ca4b7c46b028d22ee0f188ba8b5b0db4998858f02c616b24b4d09b037914f6276853c92bf0db47f090e712be4192104c1450411257e2c4895f1a79258e01683390b12257e0af811c92ab0db40b189518c1643a24a6c5811bbd08be1b682e30d8e1f8c7ed921910fe21f44438f1703221f943ed87ff096a0cdc190912701c608ba4a1c583042524ee349869501a11c6e3498ee5097e1102281c1a70a050c7e0b18cf2817302e438d41f386be147418f84fd09f608040f98034926b0b2c16980d092631b84348872c924703140dd491d8b760342485c2931eb1241e4d588a282b71b640ad47d586ca06d47cd8812855b0ab43ea48fb848e3a7412548f18b560c42474c37d0e6649e495f87268e370ca438d927d05ae06f2093c2d7116102e605c806f8b6201ba05cc37d2342049c17283290e363c0416780b88033006456948e3803225e246ec0191631236e00c8ac48a0b0064282474980321d222fcc0190bf121e600c88788f3b00643ce41f7803207da444c019111116e600c85b88bc700642f148178032205a106c0190419108e00c8422866b006419a4539803214e246cc0192311233600c92a2898b006426248cb803243023f7c0190fdd004e00c8012918f006499248c180324c6245bc01923f522c600c917e915700644d248a580324a42451c0192669228600c933e913f006481b4439803210e21bdc01906f5226e00c931489c7006427144e180321382441c01925b1214e00c927e909f00644e8483b80323d1a41cc01922d520de00c8f90900b00647bf47f78032471a3e0c0190f811d0e00c87428ef300643bc47ed80323bb2068c01901a1137600c84dc806b006401a47df80323f623c1c1af0ebb4b143ae88528e33097c38c475d8d962de239fc5b11bfd04960958124863b069c090831c815702ac2ba470f8c6e3f5c0af82510d191b7e00c86e10c3e26921ccc163073119ae1b1935e8b4b058c2a98e091a79166612886748b2713b4375887f105a14f638686072295149e46686728a0f41042f587b0889b1adc8618674882f097c93581ac8817103c733851c834b00640d2840b13f50fa699080ed05b10ede1db83470ad10ede23681930cee17ec20a43979bfe1ad41bcc57f08da064c70a857486d3006428287f700690c562bd85b10d6a1abc2b8866b0181070600c837882cf07f46b441318d221c82060c5b11e75024600c92f080e300640f792d90c022b12037d2790d4e0d54917816d089901b63488dec80d715fc2368dff0aea0186283816e804f0d1c0b94025a15a052a00cc06100320cbc012801916ca00642a78167123223ea012c01916ca009400c851f21e2006490a8314804b155c00c4023807e2b7200cc061072e0ca401280230032009c2a38132804f03046ee854b037900960128b4100d6009c4b4806d118e47cc491406d80da22ac0e08551118101b67ef887f105a47cc4708bdb1239009600c802300d604c401380c106d2018416880a300da242c47189df127604840018091135a160c012806f047e17dc4b7884f11b101be6ee819f0f0625ba012c36900c20b4400c8025046208146ee86bf076d01ae514836900c20ca41ad806b062608d403780711cfe25b41f48ddd074e3e8c5cd896880d7008c00c81330a16018419480c106d20b44051807100da01ac20b890b11c6277c4b781451d7635546e8803913b202443ad89ad100a0ff475c83c707d5105e5a086ef110a1e3442a841712d110661e38526882f008c00c81330aa2008c00c81330232018419480c106d20b44051806d13fe06f46ca851b17720f1c46e81a91d2e37ac0ae85d1028a00e429e43e987d2195c50d43e983fa28321f1c58325e90f3e39c85811d010da60358061072e01bc194836904890e5e49a896914521b34377887f0fa6245c46e436982ce07f4465431f819a0c4218bcfe1161d08463608efe82cf0184037806b05a22fc20adc14505ba)) (q (ReplayFast.packedGroup 6 0x46841d38515160227045da8c248d2708a411a82cf11e60b5c119845b0026232c339461184ee36ba1ecca9d1832311c5e285d318a90ef61148235059e087c19481f506b607f447983ad1106239c085820f03de07ec6c3854f020e08cc08c81e30d86150c2c483bd116e46842f783630fda116c1f083d90a2b2b5c33f8c5c87b30f641f78c33143e27021ecd2f7111e21fc42d882d0c22145460a43bd9e220b5c16782770cee1304068420f8dca19342a184c9041d0eb611481fb006204cc2a3855511e634c43618303075a10a41ec930a875b00c409983f5043e0b5c11a823308b60eb43738e8d0c020f7a1d6c03111b2193469c84bd08d6139a114c32906b60eb435988f3077a01ec3a782290d26371c46e469384521a4c6d58dc4890f308c2438ab90b1630e26e2c329048e1b0c1ad8313075a1acc35b82e711e60ef43e180790d723ad46e2840508520a1c84f83de9b5711641de469386520eb43598ddb04520d6c18988f3077a01e430d874f21f225a475a8dcd0dfa101422a849f0d3e16346de422986521d3c1d682e7059e0b44131835b0d6623cc1de807b0d260ca41d686b311e60ef41ad831305a21b0c35b82e70f8608a43a782cf1af3098c6d74229885208a21dec329075a0b9c1de824f048a198c6e2469b85d236a2349c5bb11b90ef619483ad0d66376c47983bd059e403441b43bd85ae0b3c19483ad0d6623cc1ad83bd1b921a4c46e869b085a2312349c3bd0d26156419482cf1b920eb417382e90d6e1ae4479835b1a6e1014214845b118a0f7c25e846b1f7d1a4e19483bd059e37243a783ad05ce0b4413188f30c361adc1ad83130232151c21786dd245a116c3498fbf0f5e19e422e8b39884a19ee56c8acd158e37c456544258cfe2a5c6268bbd1822174c62043bd85a20ca41ad8313059e0b5c4798663077a109409785588b771adc35986972416130433d442585ae0ca41d686b70d661ae4479835b06263ad444d84050b7623742128b3907bd16ee19483ad059e0b44331874f05ce0ba46d543bd8e9e0eb417382630d6e1acc35c835b062637441de91370b7635e26e9c4430a8516ee46e842b0b76150a6e8c7331b5d37361ad83130a8e3ad26ddc7731b760adc33d48af915e3ada6e5c9891b81366e1ad8d9a9b930eb412582e70439371e80683c307721ccc6bf4dc58ed636dc10e46319afe40343184dc397a20c421bbc37702aa054c7124dc18bf614026dfc6e50bf614bc3274501a08e140401a4d798e9e0e2a6b1cd791ac536f65de8c5f170a072c6154dbb9f1a19e26dcc24d1b1e21ec3b587391b6d001676580049b6f36441dc4d879136361a6dac585093936ae98f8daa84530904114896c81ab45642cb80d51c052bf634b85b515f9189e6da86270c523eb26dacf650c4a3dba6d9c93b043611046d8c46f01a136be00786749b5b11bc33942b38566098a6d5cda91fe6003c30090069b5319d433b808d03810cae1ad832b0e6e0f0a6d1c05b15a5366e1d682e70eed365601880210265364e75a83129b23030c0de4d8f849a1dac1dd47778eee0eea4b4c3c312d20eea4bcc73912f10a2620f809084af0a2412b4d8b8d6e0f7a6c3c50506193616470905b24a5095e6138c570b3e095a144d2cd0512095a6c1c5c31aff033c1c54d7b81f2139a6a6c30b061a01647fd42039da2080c36ecd4d0625198636e832d0cc135ce54b816318812e661fe811e96af2d5c5cc9014990b0adc393453d905a14f22f9c5f3190935b6279924a9ad70284200805e91f3080c47c835f1da20c2c1fb84071135359e0d38a909acb0fec44d4d618d62466a6aec22f1781355616282448bef199c0fe85f6987f069c61f43a182320e825eeca8514de212c5314a9194e206d45484abf9aaa069c9108bdc944b1b34833441f8d72107a30dc6670c3508061af820093373b2c4cd463f8d5e18fa483c37d120d27fe0738abe822b129c08a41b781ca06da40bc6b313fd105e1ac841689f713ec512477580d21dd2244c4890ce90d061a088168f570a643d548c7810e231a29dc03f0a750836045820c9ab71b348f94d5781c63a1a057c191015d04560c88114834b27d40d248c1922623024a5c6ff129506de0c881b6914b4a144524bc98cbe2f226aaca6f036a2a3a6a8c12114a9353e1ac925e9a9b016c75a4d49813e474a6a2c5df093d35060d389a89a730f7c358864e97a31ae417e8d3893ff1ae45e889b093431b844ff469b8d362372426c993172a0dac4d0884d167513161f98401098927fe46c89fe8bfb17f495c4d3b8d7234e6512841e9a6f14144418312883f0b9c282841f11350e061c0880493af198c4eb845a9a630ca41ad86b909fa13ec0484d2f8432091c12581e1054e01ec16c4d219782195c5de4c9b94fe41ec5434c858dc2236a62ccc5f0cae318a30fc7310c3d186e35b82e705d2213c30d461f8652187a628cbe50cae2fa231dcc2b0cae30c230fc6e10c3e18ea625c6cd041530fe377912f10fe0aec3cf9247051d30ee21a8f809867313432b8c5287df2a6c32b8a96802f005c40483ee984b2e1432b8b8a96db2db45b34c21946e2af456c92631599307e53e907b150928a65148b30922310bc3728911264d305e610850c96db48e452b46cb8d961b345b64c0f85ba2d1a5eac295133d14d632b85349103307c4404b838d9a1b245c142018402) (q (ReplayFast.packedGroup 6 0x94e2df85b484771ef46a683032619088e10a81fb0192001434d821503ea001411d81fd04a6088c1c28aa91f46178c7c3928d0cae0fbc6288a1d18a628641054223842a088c11d80c90d86156422288351b7d094e0028385047608540fe81f5037e094c31f8b010a6a1ef2129c215000a07ec0f781bf01921564129830d1cb20ba487b42538d860c0c09980291b8108ee10a81fb03fa07d40f780c9000a198c11d869b04a60c3417490f710b5094e1de87770146030c06282630d3a04641294777889e114c08c83bd093211743d78b38842b0324189830b11e21b746c986b300a601e44588215049e092c16582d3043a1c6c41c828c842b19a433186550192364c189830b0dba22c403c86b7256e00140df87770e9e0e1410a87bc8eef44dc18945e3870a06fc3bb42158e7612bc5588c65109a4a3497b887f105a154c46582150bc5232e61e89f113da082c5ec48b180f21adc95b88b0918b10bc8218a4108b522c63a7800510ef44dc42dc1bf070a2aa43de40c98aa20322402c6b522ee1f7a3bbcabf1e3d14d6558853518c901f636185050c0201f4985432987be11cc19447498186028a064c0c9061a146400285550e76369a064c00505ca1d24202845101911d263a481f506061ae40fe9153077903261c289f501911d2636183130a3215542a8800515411a6e17292710cf725d4770463f91ce43da318c1451869187e78083bc8c372ac42f1c67d16c2300c1b68ba28b8b19f45b0428987f20a2213bc277049917061e783bc8b7717142f640c9a04203240df85c10f7a27f44bb897f12fa263a2dac2571f410f3e172889b0066109a1bfc3f912de21621adc0310afa11cc59f432982e23b8216bc2d9236505263b98244817314645504005800a0ca41ad88f3029225e405c83cf03de0dfc35781f50c361ccc16b85b50d2e1caa1bfc5e311ba0dfc57e43cf879e001405c832906b623cc0a489790c3e1ccc3618313203a1acc35b82e711ba1f0c3bb82d1263e16ea1e7c00506520d6c479814912f200c401083cf02660c34359860111ba08a634b8dac829300140a490f10452156230dc71f164d08a611481f506b6001439981fd0aef21641de454188e615da23fc6e30d2e4b5a0a4c32906b6001447986e304521d242f1814903de151c0fa87bb03fa18c43468425884a28dc55b8ac7159a174c56544278d6e0cac44d43bb8852198c462438ba252310a03ec93b0c990016194807d11de0014742838a85af25e439c88b1077501f6002807d03ea0b5a1c5c3e307790b5e1f1863e80fb001439c86c3203a1acc35b855115a601e416b82d100f90b5e194847f1b3501f619480050e9e1b0c80e86b705ce15443598ad300f20b3c98f8da31b5e0ca4002874f203a01f430d866304960b5c322915a85af116c107c4df077900161ad8329041e0c3416b92711afe08a40fa800503f6226c0f787bb07163fbc34d438b8852198c462869507150b5e194820f24e208a40f781f50cf6098c213835b061a1acc6ed800503f6226c35b86b90ab213ec202851d0dfa468c94482d7046a08cc80684e708b60f5433c442786b60ca4107830d05d208a40fa800503f6226c93881ef0d66109c35b85410f7635fc40288351fde36a241ac6b70d664d4a402c2b50715150633d84270a8235e233dc2cf1b6d1506331864f1dca087c11187731b760ee419583d31af6116a1e1c6011b52401c34e432b88d619e2129c7af04a50ac6228844f0499083e158867b04520c0c10781fb078604cc0838559045207bc194835b0e6e0cac33483bb12d2363c806854106a119ee1e182b1065249cc2ac43c385620f0c2aa86e7025a0d6c479822903de0ca469b8d3106061b0c30086ba878704b41ad88f3045207bc1948d37085234c41fa81fb11b20f7c0fe81f508d60ef21d6cc11146a3102158c3ad045207ec10785470266041c8d0835b06060d4415881f50652266c0f781fd0cf636e403d90f908aa20140de83c313e60ef233dc547045207f42a783ad03f604cc08391a106c607d41ad8329060635344cd88f303de14e408c8655088618c42b48515251a3e243f0888f0d0616242a186af0ce6117433d867f137a31023f6cc010cfa317231fc1fd077918c611481fd03ea0ef21d6c35b041e0ca411481ef11e6151c0fd86c303ea07f41818d4d0d260eb2308c6fd21f21154228849e897f40c41de43ad9b8e25a437e85c1075a184487c84be8c2336e4126863f0a010eb62278453075a030c0518432875b04647c683ac897f11542288433893e0ef21d6c6630d3a094a107c22905ae0b3c47981fd03ea446c1d68883020e083c21991a106f621dc25f843709320ef2219c611041e0eb419487ed24e618c421947ed8452184447983ad06520d6c0f781fb1b0e1562349c7af0779184647982cf05ae083c2c6c42b01a10ef62c68ad084a729cc59c420f845223cc1d6888302160d6c0f7832903f6361c11a823303fa083c2ac8737077a094c2df92891b061fb41db8834877b0d6c114832911e60eb41078883020e042c0fa81fd11ce0b5c11983bd23420e9c1bd861108e215e2308c25713f90ef61948229046a0d6c0f781fb11e60eb46c3820f0ab2243c3579273059e1842107c22911e60eb4441810702160ca40fa835b03fa239c0f781fb1b0e087c1678235046604642a7820f077a1abc34983e10c22) (ReplayFast.packedGroup 6 0x3260648033060a0c1c2fd832d0d86365407d805b1b46104409986e50f5e00a41058d490912096c21b855912861764068893b08d2132a125c2a909722634632420b819200cc36185fb1b461b9436286b10b560cb417e83070cc60014156824905764c7c33a8683155214540a4c6ef10fa221c3ed87ff1fca0e4440940fb80663654196830505fa0c1c33186c308b610b4217855901f626240a4820b0af6284c2ec8f0f0266014c49a830e841714242f5824a8293262436190310a120c2207dc033065a198c22d842f0ab2365418282fd060e1b0c1de90310292142480184630491032601982fd060e3b2c064820b01f6083e1fa8504841717ec13f40fb8192016c019830505fa001433d40c981f609dc1078277097e00cc18282fd000a032207dc2771d9600cc18282fd060e17ec331832d000a0c9c07d824904320ddc105812d0a2e0ca4282420b85fa44dc7de84cd023217ec36185590dca48b435d868309d213fc1058515080627bc97e8dfd18ad100e839887f105a143c5b3836b1799082e08c85151fca082c4e28df513f1082e7f292fd18ae2a7c1058bee86ef3b2c2fd86c3085210bc7a884630a0a14244ad83bc864f3b2c2fd86c308b610a421785590a2e1414231878083e716040f9430f86be0a3a16cc5fb043202b207dc0fb1c0a4aa416c430988c624d412442d78d860d5c2ef42ad8bf61dcc31e867484ff08643c042779d9617ec0fa91671aea0b4c49d425383ea1452125c2cd0881088e5ee8a5484372f1454e8b8f1832169462341498b063512085c3771ac6352a064c0b11dc1022e6b78f311e0e0c9c796407d989a014633f8acc80670014064803300fa11441af835717fe0144184846e80a3022c028803304a60522028c005019200cc228835f06ae1b0c4c4892100a20c240f781fb05fe370410d4051924217ec064898900fa1544019800506ae0d7c361810b061e1ae435982e705d22c4426283d300a2088c87b8e58821724842fd89890cc60d7c1ab87050dfe0014361830100b636542d581331b96104408584df0f5e0acc23482d704c619d431e88fa80fb00cc064835f06ae1bfc002824b0cc219a437c86af08a201f2125c24b17fe022c019845104fe1562125c0c90496022c019830904a716ac2278451018d092e064808b0d86092c0f781fb05fe1702125c0c90066022c490824b0bf626241af830f0d721acc26283bc849717ec4c486c30602016c2d585ba811700cc064835f07fa100c1de40338066032437f86690df21abc002835f0cc218cc1ab8705086601f615686750ee609dc125403380660324319835f0b520014064835706be18cc03e8309155200cc2a5808a80fb01f41298149884a11640a4425380660324319835f0b52032403e80330c660d7c1ab87050dfe001438887bd0b56031c11184530bda20140298252900b0ef414d87af25ce028a3dec55100651c462a5803280fb03241af8633006601f42d4d0f904a501f6064803300fa18cc1af8357000a11be2a5821b9552022e0a68385115d01f62fd866306be0d5c00286c306020c242a8807d00f201ec099846f0116042c31e824680fb17ec4c486630496086c3b984dd0cea191422d403381921c14019807d0ab203243198705006601f41af843304fd10962d4830e84ff0014064835706be2aa41c28705115e09fc212414981920d7c1ab8005029101f6066851d03de07ec4024033819200cc002863306ae0d7c382807d0e2204cc03c88768e23041442d8433a1f21154219408b88de19d43b9824680fb0c043618547025e04b428b86e70d76180c04540338192262401987050d8601f40f781fb05fe00642e0cdcb0ab101f6064898900660014319835f0e0a0c3c066807d00f2170203ec5fb0cc601f2237d32105b100ce064835f0612001433183010bf634bc4c486c3006611bc03c85bb919a1562237c5fb0cc6001403ec24f118a1562019c0c906be0c240028663060217ec697898906ae151c09787df0a0a10a401983df08de16ec03d8db300f916ee22d8fbf049d052618786b705ce0522207c40f1ac916a6064835f06ae001435b82e71af2030c990871114c2091a066c0cd061d0b5e2d485ba82930b5c6bc867526420522045c08b03811dde2d783688e233f546cc824685af18fc7ea82d7056e09121c4c0cf07111a6e35c8d8a806700cc195469397762f8c1b28b808c7f030c062869c855b0ab434e8b4110f512e625c89908c231b4c3888849112912e625c836d261e2e5a2f1c67d180116d697082868aef10d46aa43c393823062154c993172a0d9c1b58b3a818f093c154824a8117022c06383c2856719e4159867286b71cec2bb421593ea0d6c69b40c9800a032410a874f03f61a6a186cc41182247dc54b423b8cfe2b1c5658efd15b1085610a823b11de03240fa8d9300f200142a59005070a16d418687bc8b6b17a42f08212861b085411d800511de03240fa86dd1b26014c14d88f90c3508ee18681fd000a032410a8aa9070a07f436183bd0b061c1c30885e904750c4e62c8c66861b032418586b70dba4adc6c9831300a60854129c29b0779088e2d48ff7048a093c331821c842b08540fd800501921a6c111854f042a07ec0fe81f5000a1b0c1c285b5061a1ae435986b722ee226c5548b1108e6094a2dac223042a032400281fd03ea0e142a78aa90d26)))) (q (q (ReplayFast.packedGroup 6 0x50c11b823901f6042c32b8c2507de30cc50e8a1918950146172835706c60d340af811913aa014433f926d155a367c3d041b1970a282c6268a97141e312a0d0c71522e105264ea81af00a105060028117028219fc55689d523da01420a0cabf1eee2e1208bc005011503ee11c8221142d02e62768ede80f316244b2407181620d4202fc3fd117d016e5ff800500660cb4361807100b614541af85510e763bd43f6405b80e2016c02f8033065a001403c81f506be02e41898bc717de2e442238a9e8173099407d8141022e052432b8de90fc2223c52f887f110e1a1434380b903221f943ff8391221e038c4b3896b214505265de8b85152e069c4b18d73067105065ac8b9d0396151c5e940fb95362f045c58be9034e258c19c8163188902e60d38a6480f3017c038805b000a3e2403c808b022e02e432b87e1111e19fc3438905155a24240f440b98a8e36f2045cabd0cfe2f9203cc9df18b501c602d805f000a00cc196807100f231846338c650d9e099462e8a2714562fb45c78c19178a17c417185e301161f743fc8893269e0c8c1c98391260e0a8c0a080e30d0a428a045c7e50e1a0cdc69e84ed04a2057c3468c4680f301c41af81f500660cb402d805f000a4a3403c83130dda21fc44387e50ffe2f1c5f7910f172101e602f928d00e2016c1af81f5000a01e404580fb0cae02e437740fb822e1bb443f88870fca1ffc07d411786ce0dac5a340fb86be07d413287e10d0a1a1c07d910f224e4c4c4b3896b0362068485140fb8fc21a1c4478265168e261c4c181e88173221c3ff887f0fca2d92045cc5116b22e745e68be50dda37841b682e30be221f4341888f0e9a292c2c484ed169a2f6203ccbc1171608bc5f4407180660cb428a8033065a016c02f80051f1201e40458535077a423c0388fe480f34a3405c8079013a2ef46128a7518a102e694686ed10fe02e433f8aad15962b1c29e8ab681734a346088b85177a2f946208a75222d027633f865715a9022e1de8aa9111e1f84038c5890d062d3202dc07100b501e61e19117188a195c620407185ca00140fa825f22ce0b2c6a7405b80b600140198357065a01e202dc00500660d5c02f832d0d86016c04580710a2a02e47c44071828607ec0f7800500660d5c172809d1d960cb4361857b136e01c43bb86e681734a34377928d110e1ffc18689d50cfe2af46a08aac8117022c28a409d87823b82045c73b013a4a3437788870ffe022c33f8c211559022e946830c80b7022c1de82e506ae001402d408b8d860d5c019832d000a1cec08c805f0a2a4a34377809d0115016e33d805b00a60a6a04ed04f0779022e43f882d04760eb203cc55106b5017e03c8663013a07d41af898906221acc38d805f080a34ec49a830f25b610d412d80d101de026c22d84290845017e04e866303ea01e41af83110d660ba416d86b9000a09dc4c485fb00660cb436181170d06022c2ac85df00be081c113822b0c8a4b6c22d82510cde0f842628b75049603ec10d8fe517b5017e04e8033065a022c0fa807906be0c4417481170d06198c173800504ee26242fd88350852111401a824900be0aec30d80b90fd9022e08b8683013a198c0fa807906be0c4435986b9000a09dc4c485fb0c4200cc196851f085e152c327873b044e08ac109830f25b619bc0a485871222162449d80ef0116319425782a90eae048c34989ef128d022e0df8385011627bc55f8fe50bc50526262849308b5045e04e866303ea01e41af83110d661c6c17482e7131217ec019915b0c960eec12d8227006a080406840fb8fda4bfc377887f10fa1f9441687db067a0c8459e8b3b11c2293202fc35f06221acc35c84c50142017a05cd2ff0291027603c809d077a17ec3318033065a001436183fd0b0a13ec2a8851d1312107c39d86b109fa3bd4441835701921a5449d84e100f6222c22d84950032191405c40c98bf619d43b9864a813b0ef40648683000a0274019832d00f203ec55485151fca2b6433f8dbc81f717ec33186e5085e17fc32782b3044208ac07d840108b6122c02f40fb93121b0c1e78dc081930274019832d0bf6198c9508559077a17ec33180050cea1dcc3268437088a0a6c1f4824903f61d247c6409d877a00cc36185fb05ca01e40a181fb1d9607bc280822106ae0cb433180050ab20b5c2c187070bb20324770815f218a0d2c337814720021a8404e8437011e193c36281170a2a0c3433f80fb13a9045e28a86ef10fe1e7c416823b030e307a064c033065a1b0c2fd82e500f2050c0fd8ecb03de14042ac83570b061c1c2f4814d044208dc331864b12b611048b886b10d8a1174441811702be145408580c9061903ee0918ac6819319fc3048ac715ca2b2a05cc66f03c101e601980b900f20cb418382fd060a032421a823d0415032600286c307fa161407d8495093e262423580c921f101e601980b9047a0c1c03c843504170c3c1de40798172115405c84510d8600cc2fd80b900f22b4c372822b047a01ec331832d04164b6c22285590c9a160c33784948417028c14d855881930b6428240b98d860014019832d060a02e406440fb89be1cec77a40c9806603ec19680c9060a1b0c2ef855881f7032401983070bf6198c36186e5085e48b4569864f0d2a006c0298227061e13841de40c9806603240028305065a1b0c05cc5510171) (ReplayFast.packedGroup 6 0x16c01b87b10dc223b40fa8663142e410438d850707aa011c113830e808f1a4453485fb0dc21b0c02382fd00a6236a023c69122b6108c04d8510806f01441af81f5008e0c2c17386b70d6623bc01b88ed0d86029405680c7009a1f0c2138eb508d60fe413c8db4815b014405282cb006e0d7c0fa804706160ba435986b90d86016c4088d4911da1ba405685590886247487b8542815b00dc028835f03ea011c18582e905ce23b42c28d37051211ac15040a5808e029422c81b0808f014402d835f006e011c05686e303ea23b40998141047a3524165891d02d6070400e80a108020a3487b820b0d6a068421e854284170bf4361852f09c2116a0e0c05100b60d7c01b8047015a1b8c0fa88ed0266050411e8d49059624740b58d9511e200d429c81050b1a150a0d0c2790ce212620b5cd6b04150506028835f03ea23c402d86e3006e3524476828f25b60284162825b0492082c29c918f123a11142a141338282370a056c6c300a2016c1af803710221ba42ac805100b60d7c01b88ed03ea27ac5e8816b038204cc11380ad034104ce028803711da2f440b5805b03ea4b6c12e81a0808f1b0c028805b06be00dc40881f51a9223b411f828f25b6028412e825b0342011c371820b026614e4082891d1ba5082e1af831108461adc23583f3256506861af885913d62f440e0803503424d320d8c05103ea091c16292da814b01440fa8d5525b500de002805103ea016c105803711de06c4052835f06160b9c15d86b70d660b6c35c874f0a8e364c02680c704fe16dc05cd1371ba5029600280b900a207d41af803711de06c416980a5051a094418582e905ce1adc35982db0e9e082c47686c3041e031c02687c3026615042028b6f0dde21fc3f2821b07de348419d81630521086e0df8fa71e56092c7a7420f81721ba42ac81b10482082c00280b900a200dc47781f506be0b4c18582e905ce1adc35c874f11da016c09782151b0e101411484e716de1954375887f107e06fc1488bfb08861a6c22e8fd313ee2f0a05cc6c300a20d7c02d8eff03ea00dc185881711de0b9c16d820b1b2601340638655017106c601b805106be07d4147857725b500de02881f5006e06c40f9d2e900a611920d8c1f3041e01441af81f511e200dc17e820b000a23b402d86c304460a6c10d82bb05a6029414681b109fe16dc91286710cda1ed20d8c1b10dde221c3ff823a85371b8c0d88655047e0a3c02981330a7204146e985890b6e0c345fd8a4b036a40b2111c20f03e6011a107c54b00a22dbc361800506be016c3988a1303e600dc08c820b03ea0a6c10d82bb05a6029414682510446083a14dc005041607cc0288b6f0d860d7c02d8731142600dc08c81f50caa083e378887f105a0eb464d8c3f149507ce361805106be016c01b88ed03ea04bc2da825d0a0a27ac0e082fd0fbe1aec12d81f304360b4c10785190425092e3078abe841f1c546d8867283e7014402d8005006e23b40a086c306be3bfc0fa812f0b6a097428285410fbe27ac0e0820b041e2dbc377887f107e110c1ef845d05222fec7e989f7175a2f4c90c8b70806f00dc02881f506be0c4417486b305b61ae40a1820b00b600140f9854b0496086c11e81bf03621bbc43f88870fca1ffc87b810b1a4231448878c2484ff09fc05c82510445092e32a824b01731bc43a980b8849716dc87b8dd2817306c41868291017219f48a58bf283e700dc02881f506be0c44174814304160014476805b0dd2092c10d823d05a6156435b881703e609fe2da86790cea008458741f384f207ca125c0370dd21564002805106be07d41058655062200dc16d814300b6205c5b786f110fe21f441687db049602e618682910c0e19f405c8bf28497305c6028bcd16ce212c5d3423b83622fec186929b1495088e6908c511c6230920f9c14b16de1acc39888171fce07cc08583ef1446182c18641f3924620ec3ce4037800a0144476822303e606fc0fa835f06220ba4105854716de052c01b82bb047a08fc08583ef18a2069c897403780a207d41af83110d72088c28e86fd0d66050c002805b25b6096c01b866f07061c9a01bc05103ea0d7c18882230436110c00292db058a0a3c21a88ed03e6151c174814b023e082c132869b084600dc11d8b6f0dde221442a829117f6092c0d48a9084971744962848117ed08ee0df823b07963c6a11dc1bf04762f5472a8eab029e3c3211dcd431ae2053c6ac422380a207d41af831111da101210dc05106be07d41478c3b25b5082e0e8805197fe0142100c6990e5507be38e852683c3402424a41cb8cc6192a0a4cbbd0cfe2ada028c0510779050627b86c305fa04b4097814880a301440a0414983824892028c05b0d860d5c4088050828305040028148828300140a0805b0a8a03245b781cb01161bbc43e87db04462ef40d392191709032637086910cc603220a0c0050282016c0f081cb077a07a40f741fb8d9a47da0f7ce510619072e04589d50cfe069c0e541e98b620c5439f83791ac107860028141029305240458bbd189a2b9c5c24149800a0504045867f0292072e55b9219155906c636486cd17150506361805b06ae014440883bc80a301440a0874f03f60b941ab8363069a49c41a5826112ea0ef408bc3571d9604bc1bf850480a30b941ab814106c60d341e08005037e016c08b81b100a2)) (q (ReplayFast.packedGroup 6 0xefa101c1a50cfe2b1c10a8a36834b19fc551418b88da06b420b86b50315059e12f8d4715261e5c1bd4071800a01c209fc46d0a8e0ff4233896480e304fc038830f222621f47f0887f0fca0c341ae816721ca078c1689167050e094419b8277176d059e5238b21164a16b44cc933104ba2be209fc071061e2ddc52b8b7f0b1e219a038c30f03fa444c43e8fe110fe1f94363846d02ce069427c89650ad216240af871321320d8c34189a50cee094409f8070834b059c0d281fd08da444c43f882d0fa6083c35a81ad06222be45f38202841f444c43e8fe110fe1f9436385691bfe057c2c490ff0e2642641b18683134a299457c9239174d069652b8aeb042a2d9a0b3c1fd02ce17ec18a84f9041d059e0fe857f222621f47f086c70e12059c35a85ef0c02180c2b48dff0b121c4c1b1820f0642444c43e895f0afe21fc3e986050cfe277c0a48aa324960d540b688c1034a015c83c420f8642444c43f87d30cfe083c55143218cfe2ab2187c1fd0b060c3c6ef827f07c60994168813506ea327c6558c9d045a090c11c8c9918d6325c01e8bd4862b256c6ff868326210c46889887f0fca378419b86830b310c3e0fe83e3061b444c0a1c14310fd07f630281fc8617097c390869524bd07f600281fd05650c2616f8c0e860b11744f342d7800a0bcc16b83050566356c5c2430790fe221c3e987e50ffe2d5a182c2d705e62a5a181c00b06c10c061f2851285ff351c83e916685fb156c2f542e9816a3ddc2c4836312610b961728b2285af0b5c0fec67d03fa1712173c657244e30949248ad485cb2a3c48b8b7c85b32b649248b9085af001417982b384a62caa0a1c7d30cfe050a156c6c125050aa6382894a85471804195426d81ca09b2150c3430899092e125836883170edc1cb408981120d0206bc18b01ad0a6e07688c68513097c53d91b683e7294c99e8a9680434ba40b581f3003a008408f82890d6e05c473b4289835a2a4c23a427f8d82253213bcbb30b1e01c212ec3630d062692129c67d1619092e044808d0ae908ee624914b183508a65d9914b174d088e5bc8b14843728bc55142158256375490286ea842716dc94c420f958e4d9451b420ba1063c4c16f8b468407414417b920316cd07f66ad8a7683eb0df41aa87330bea49f488f83be8363058c59041a186b2097c244416ba5d2015c232416788da256c3cd863f097a1a820a3c87f105a143405c413388ba04ca0a1caa3146e245c556413f9a660cec1718aea82671a0c700412f8caa35a2096c13f1c02098c0678edc8123024455b41178d2204fa07dc8f7019b1a6434b80d0806f1b6401b404780da011c2de40c78dc237b49508bf10c9102e65f98681158d02463408ba280e32edc4338a6480b72ab43408b60808f13043d8403790d64aba019c04715ad0016019805b000a0cb48d6400580b600dc05c800505ca0d5c36180330bfa1b8476585fb0d224c14048852f0ca608b49164037806600dc13b8004806f2ffc01b803300b601c42fd869112b61a7a038c0b90066016c370800505ca1b0c0388d950a122772038c6c300660014765835705ca016c05c812f025a26841308070817300140a1805b24e203ec019400580b600cc8358033000a1984397805a815b1a448ad89d304b60e0a002c005006e02b401b80b903fa094a05cc0370416016c39889430a2a2274019c03321e2016a052c4e32001014612f80708067016c05282e5006602e402881f508ca39dc0a180a112e902e63618033014a0d5c1728ef507fa031c05c825f0e3201c2063cecb028613ec8a984fd110502e636183571dea0b940978117028e09842368070814b016c05c80510d860d7c0198811014a151c78082e711de07d46c986dd0142013414680c708a6126424f866f0199029600280a4819b16ac37180050dfa1c140d087271b260e0c155804d048902e601980b90e161b0c028835f0066204401b83d9017201441af803311da07d409940b9800a1b0c028835f00662044052c0370159014602880370a2901462fb803380660b9402881670e9d00ce028803300a21b0c05281b103ea3c0447786b90d6e0b9c06685470b6e43243718d950f8602e406340cd836202942a380cd02d6153439785870425033602880cc8383130c39241418cf219cc34c8f8c819b0d7c10140a58382029418182f3006e43c43f640a5819a0704052881721e21562052c05111de070417386b3014a0ef43198b1907a61dc2066c1c105d20b9c35c8051028208542be89f506be0bfc18080cd081e0ef20a0c1c10d860504397820f060234d2107c0510282246447783bc828307040a0830304170bcc0b54141806e070417386b300a223bc052869f02822c620e0c0511e0206c65ff83bc82cf07f430f405182ce07d4028832d006e35a43f641a1843a1dac6424167865a00dc34f805102cd05ae01b87ec80a30cb401b87ed03a201420a0c3fb0c6502b65e28bed171e30d43ea8c54814b098c3dd80cf0d322b0c3964051865a00dc333869e808f1a0460040378d861ba402881f506be016c47680370d2217ec023830b014a20448b8841f0cc64a842ac40a580a20d7c0fa804700b600dc37088ed014a285c38d923305a64592023c05100b600dc3488a690bf61b84476835f03ea1b0c0239171014a285c113828f0142108c9828034814b198c01b404780a2) (q (ReplayFast.packedGroup 6 0x40ec0c441e19fea44aa0e0c15f0cd506c60b1935e835706ac17c81e3051e0a1c0478251031235f46fc41ab8fa21f5c87387a31bf206241288a0c834b0e6c27d418b959e06a451c418585a214520b3c0c508d2136c350405186b201420a1c58503c236d209fc0590409049610281d508ad031e89689d880f30cd40e0407588d20dea038c00500f207f403880c700ea04944bd8086824b01d406392491ab628da03ac07500f201c459881310349031e03a80790c0a01c4612867f02622ab2038c0750c0a01c403c8657005607f437492fd018e049409f82dd02860d6412f82030546078c91e87d10fb6271c0b3831303ee0bb4185416784ca0b741b587a70de610c496582f5031a1a0c14c84b501c61c8450e90a2828727441ca89d4827f01c403a8079005607f4598867f015a2a8a092c0750c0a01c403c802b03fa309433f80ad1559031e03a80790cae00ac03881fd17d219fc55e80ad86b2097c101830b054606aa03cc079018e1b3403a865503fa01c4092813f222a1ec42fd89ad142e4104826825108da02b410384130286059c0c28fd720c24d3a0c2cbb3175a1e0c5db4167920629920a1cbd317b22bdc5a9413f8cae181462883ef03162f02092c079018e1b3403a807103fa04fc0a185fb02ce06140d88365024a1efc4a841b1872a2f1a0c2c5fb12b61a0c0c2818b86ca0c720c2c7e3178d059e5ce8bef12aa0db45ec895b03261a0c1289124828701c406380750cae18146288d5d18c5031e03a80c715d504fe03c8075018e01c454f8a6514e2049632b822e818f181432a81fd00e2031c52b8c25168e1a442fd89ad209a256c0568b7116ee0c7c5bf40c780e2295c5ac8b910c862d1a03cc0750caa01c40fe8a4715d61b3403c8b31160e2be40638a170fce081c584407980e201d432b8aeb160e2be41178b3480eb07f403a813f024a01e487281e3010e1b340a186ec827f01e40b3813f0249059e09280790d9a01c4376867f21ca21fc0f287e50d9a29c45328fd706ca36843a880e321c1049603c86cd00e21bb4443807503fa049452381670cfe24e45838aa304be021c151818b164a06140d5c2ed03ed062e33f8aa306b22c8410891f71629059e33f818b15450496038807903fa291c36686ed10fe1f94063cb0715f21c3c0d8863680f32bac03a80c700f1021e1ac825f08ca028404f82a3010e214c4528381019a11a433b40c780e219fc52b8b59155a04c45c58de910fe221c3e987ff018d01e603a8aeb14ae2d1c0388b5903fa01e45bb81251ca20ea45bf412594ae0c24090908280f3295c0f4870b08da2dfc7259239035e2d9c03c902c80eb01c40fe8075024a06ac0b390e503c6080c4e8416780e201d409281ab0d9a01c4376887d0fb60b744e3867f110e1ffc7f081fd21ca078c10189d5157a24240b3420386b2097c8b38465054602844528389053506ae5238b350d9a1bb444387ff10fa3f840d28265160e24dc4998167a3864bbc90681ab135104965c8807100ea2bac52b8b59222621fc44387d30ffe0c84063c12105ee0bec16d81e305fd01d6063812500ea04fe36686ed10fe1f4c48b407580e21b3437688870ffe21fc3f290e5095e29c41c9839101c6299403a8fd6824b031c0928a57168e2e441839112824b01c45ac40c780e207f48e686ed10fe1f9457580c7024a2be431b81b1148d031e5858af10f72031c188815f0d1104963878af8818f1644585409d84be497a038c00500e21954302809d0d9a4bf4725873d18490276038865503fa02741ae8125027e1ccc42c82030d2217ec4ad80c6827f07f4038809d0056049410586c10b0a0ff42a3813f04ae083c12f82a3042a17ec0b386b90d660bb4429851d014221e423242158cae2cc45c58c53188a2a6c61882dd016a33cc0bb8958841f07f4038809d024a082c09f85470b7e095c107821518922f6c62b8cf3186d08561fe85850bf61d5c304860b0d063e947a9867504fa127c11091da841f195c5988c63171631145e089551535082e0fe8071013a00ac10185fb0416083c12f816705460bb442980a103ee1192107c6ef10fe1824305882d0476088c3208228841715fc2368a43088224ec2708ac48407195c514412586ba09941c684770b8e160c39c827f09be1c1c09a8375194e0b4464e80e70592148c26b409d83fa01c4101812503fa1954399820b013a031e34885fb018d082e302846d0f620b9a092c6570056195412e80a5135a2cc45e08a9b186204944f2420384060b6459a420380e241cc43f867f0c161f4c551923d155901c6002820b0d82080c0fe8585202201c459a820f061a2e42107c0710406082c36081fd0b0a404459a8a9f25fa0c2499d420b8406083c1ae82150e660a2410586cd16d9082e1ba820a842b09dc0388215061b22ec872427780e2306c97e8a9f0256082a10aca5b042a2daa107c20306ba09dc399820f05130df4144420f84ee1ccc107835d03fa2c545758b2515f21b34376887f110a20b429e885516421c2c8278b1d0d5621a4813427780e22cd2107c1fd0b0624046ef86ad0d52059c0fe8071166a07a4107425d8e7211fc451420f962a2bac7288af90b262c82101c203034a01c44e8867f03fa1ccc36085851be6275418483b51559029639c83550b061c1c35386ad06fa40943fd927b24f21c9c1d7866f09c606e4052849522c2) (ReplayFast.packedGroup 6 0x4407a8f6901a603b47b28069094a0e6c6fb80fd01e23c2c0888f63090601140e28f6108b23db435288231042434c40c876714d60964086851f0c4e156c1b941c581e23c2c0798f5d00fe03d47b480d3052e063c86e411188a203f61cd8df701ea3da40768f65094a36040e28011073637dc07a8f6909063d8c05f80c5018603f47858837056103f60cf80fc821b034c880809510e20dea07ecf0b06ee3602076c44301fa37dc07480ed049903f666f80c5002210dc7b1853101ea3da4069848301fa3d7407b80f31b0204441178f6f021a0f5c38e8ff2845f12a4268410d9ec603d47b48483011e00440698cdf059a04347b384a3099e171c34892c082233c2c4108767072e0d92086c56b07b63fe494040fd802210dc7b180f51ed2120c0478cdf018a14c415d84451b0203f40e285db0b7a04442548f671ede357c2b582cc802303d47b480c501863dac25380110b923c2c07887c11b0237dc08681c581ea3da40698f4b13b1043600880271eca030c06280f51ed23dac2e48f0b0f820e046fb40278186031407a8f691ed6172478587c11bee03c46c0803901ee3d740138f67038a04347b78299133e3da42418f631eba099413782691e823d6402e8382838b009c7b380c3018a03d47b485c91e161f046fb807f01e2360403180f71eba129c0e282691eb219bc7b782990f563e0c2cd868b104d071606180c501ea3da42e48f0b0f8237dc0788d8102eb031c437402781ea3da42e48f0b018603143e08df701e2360425383cd01ea3da423e84610752206a008cf6b004e3d940088df702ea3c2c078811507163d9a08ac0f11b0200e408a80f51ed2129c77c810d81ee3d740788d8100fe01a407a8f69094e034c241866f1ec63d64149810d21b244ec8988eb1032e08ba086c269052601a412a8f39038a3d043f783a905b2065c0cd8eeb021a3a9a0bac07f00d203d47b4826d022a03d47b484a706d236040798f5d052e0a4c7b08f5906fe208c41090d3103219bc7b383cd08fa13d4256845f0a4a3bac2ad8ea7068e05d21bfc0f51ed2034c267847d06f10da6039819f06bd04567b7837f1eba03cc6c080f71e1601a407a8f69075a4714411881f075e211434381150efe055428f8368875f434c2108aa70a3e3a9c0aa8368875b3c2c03f80f504da3da21bfc07f00d203d47b484a701a60a644ff881f10ae249c0cd822f9dd60f047534011804e3d940348f6b01ea3da407680eb1eba3c2c0088f67010a08bc7b7829904d908be7b380e91b0203d47b48f6b06fe08bc7b1437f894e00fc97c422f9ece02140758f0b01da3d7403480f51ed208bc7ac829304d908be02b8f6701d63c2c0768f5d01d2360407a8f69045e0dfc13e83838c2a08121bfcd811c9a3d02117c3cd010a01a407a8f69094e337c3ac880b1aae455c20d8f610c42147c292863f1d4e1c7c3368024802303b47ae80f51ed2129c70f80eb1e1603a403480f51ed2129c0698823103e434c1bf80af124e00443bf8eeb0836147c79740279ed60e0c0138f67045e37dc1bfc0ed06fd08be7b58383004e3d9c1178d8101e60dfe7ae829905260dfc7b7422f81ea3da4253822f1eba03dc785839702aa394a117c22f10460ea687589d8872f01cc1d4402781ea3da425383971046208487588190ece009c7ae80ed01ee03cc6fb8f0b08fa440472983a98efe14dc802402781ea3da414b82931ec23d641cd8df7004e3d8c4ec843b1b01009e8c2855b0aba009c775439b81d203ac1af439781ea3da406984cf08fa37dc0768e1f1eb90e0e07a8f691ed6129c03d8df701d203b40758f5d045e360403180f51ed2129c069881f124e1dfc79a8eea845f03d470f8f6880f703d47b48f6b094e034c03f807b1d4e01940cd8857070501ee07a8f691ed6129c06980c5018602fc03d8f0b01e2437c6c08f5d007201dc11787628717360401c80f51ed2129c8d3407b80fe03d47b48f6b094e0e2c03d80ae871703d47b480d30707207c2678381890610dc7b1407b80c601ec6c0437b9ca60dec7b3437f8cde3d621bdc1791dd6041c8a143798cde3d9a07ac0f501f20d7a1bbc77f02aa14cc1b4d0051ca50d968808e5286bf3c2c6c0877f02aa44dc729435b99561c1a125d23102d217d40c98261081a092a1abc4ed0256134a1a0d321143502261ae8d4704be269420b8a7b05461acc1a78797098622ac7f9808886730d7412f89a5082e29ec8ee84c30c7e3fcc50d42238352088a0f2c121122e06a40f242e184a20b842b1432d9c5601c48f5432b856e0b146d743298dae1b3c5c9432789760342190c51b18510c7e00f8e22863b2e3c0388b84834338042f591fe82d717d412f81cf0342064c0b5431585ba0dac9644313836a41a2188c1e31ad10c3e09490750b9907fe91881fe861b0bbc35d43098e8a2aba177c1d705dd0c1e03480850956435217fca910352359c5ef429b85362204617420583aa0014102428986b21ccc14442f99cee1adc0d642e787fe073c2fa92090f361dc406284d90932015488e42db81860e0a16cc0d90f15012e07390a321ba099423b804a853722041c54277827e091212ec28f077908ee25e869c82cf160c0b3422f9052387a114c02f003a0812111cecf20b628d210ad20909be21b41ff8b5d1ff108462fa8dae841f0f847c5420b9d7a38020fed08d153907de2fa895a83cb))))) (q (q (q (ReplayFast.packedGroup 6 0x53429b8df7002e3c2c89b8e5300820f04775817b002a43dc01480390a3e036c7b2806900461df47b34023802e3c2c89b8e5300820f04775817b21ee03fc018801d005e00040138f61032a42c47ac82a7004622240dd4027a1ee00a415583a70fee0a041c486e30e6201e200dc1050641005600882b11ec500466fb8483008a0f842668015004e0044021808d1ece12641e483eb000a142c014801b123604dc0948e528087360424180db002e3c2c01c8f4b03b5004600a8d811bee20240084027802a36047ae8df70752120c3b4881b104621bc7c182691ede3d6433790171ecd00566fb8483008a009c00d801d009e3d0422c8f6d0c1a010c7ae90d70f5a1da400a892e808709b42418045002e3c2c20983c715ea0fb43138803113e202c7b58a6b0a4a147c0a58ea6804f11647b680271bee08cc7a084830086201c8be83c704d9010e241804501b61da413a8096807312a42538f6f113e3daa013c0051bee005c78580011eba091c0138eeb037a15448eb83751ca5009e24180db002e3c2c00080271c52135c2688f670b8e129c7b58d910669009e241804501b6208c41088070ece39a404b817b04ca09a47298f59026a0814285860507e1005e1b48d81004e3a9c0a78e53088a114402684551eca3d8c7b483c7094a0014072921b1dd6040c00b8df702f2120c0798e690072035c02c85c90ede278c7ae88291c51005e0138ea7029e394c1b48d81009a11447b184551ed211147b283c7000a486c775810301021164252818d00ca005c02c804321f101661b48d8108a23d8c22a8f69088a3d941e380e508b23db425282331e8245f4403882309a1005e7b6800108ee029c132804304663ea400b8f411eb20f941f381c903d5010e7ae8247009609f4485401784663ea47a08f59009218340e480168073120c347402786d236042288f6308aa11147b48f651f1e3dac0a680e50a3e29ac8698823111900960028134804701fc131866f04ca3dbc04982a5217100463b189d8800300440008df701d20d7a000c0231ed6004478580f51ed2172425380d300fe04342678821103e20943b387a9004a06dc04a8001008600e40578f411b0208cc7ae82bd013100960138e5300223c2c012817901d9009e07a8f6900463dac0088f0b0b92129c069804102fa03cc7b1802722420252013c02501ea3da4062847708fa3b747b3401180463dac00880c501861f0407b8df71eba016472980270f2a01ec132826901fa3d64775819703ba098c0bd8101050501ee0138769018603143e08df701e2360401c802501ea3da406980bd1606025c7b18f6708ee3b72013c0591ca6030c06287c11bee03c46c080231ed6004486981511d4e043c0a581110a3e3d9401384f50229016601280231ed602c47758197002201640eb80c3018a1f046fb807f01e2360401c80f71eba03d47b480231ed6129c4ec80d50eb60a5c14c82930ece3d847b78f590686098c337826516063d9a02cc0c3018a1f046fb807f01e2360401c80f71eba03d47b480231ed6129c7a089d901aa09bc3ad829905261d9c7b78f5916060de2012c55b00f6009477580b71bee05e40bd8f0b1ca603c407b80bf00b2091205fc0110ab601ec0128eeb016e37dc0bd8e530212008c08e8138816f008c00886b90ab6009408e85791dd601ec05f80eb1e1605dc729810900a64b0c239889a804b00941cd8df6804b004403d811302de0d247ac8083068a3d8414e80231ed6067405b8d8101e23c2c0be80251ca502de07a8f6900463dac253803922b101ee07a8f6900463dac00880d3073637dc03f80cb1e1603c407b8d811eba018c01c807b004e3d9405b81111d4e071470c8eeb01fa05d40498f6113661d920e2c3a90f2905d61a280108223043c8b440b78046009c7b28f6b032e066c7758f351d4d01ee0658f0b01e20e6c6fb80231ed6044405b807b07163d9408ac1151ecd044606980f51ed2008c7b584a7073637dc0658f0b01e236040ba80f31ec600442d3851f022209520bac3a9108d032e1cd8df701ea3da40118f6b094e004406985c901963a9c07981c51ec504460118f6b0a4a08ba079c483224239a2065c10f21ed008e0ba81111e1600440748df7004605e40be8eeb1ca6265c012c04d1ead008e0ef8f6301ea3da40748df7090603cc7ae80110046044478582591cd21d943b7879110523e0c7b78025169e0d141b98ea701963baa012c0f31eba004401181111e161adc3598cdf1ec20ee41c78a6d004a3a9c0a28a4e84db11147b241df83be11446c04259831a09565a78ea683bf01cc0bac1110046004435b86b319be00943bf41118046004435b86b3018a337c0788d8102223d8c0128ea702a23f2c2ed8e530a36156422787b28223030c06287c11bee03c46c080bf106e3d7401180110d6e1acc66f80251d4e0544729811104de1e647a0411181ea3da4241817481fb004435b86b30d72030c66f826504d2077a011c02301fa14c47b240fd82223d8c0748df7008a03d47b484830a3e29ac40688190ece03f2011c51f02223d8c07a8f691b0214c40118f64845f10dc7b241df83be3d62088c5331d4e004408880f1038a3c2a088c0111b0205440884139800a04e20e2c14f0223394c00281090641043607a84851ed103f60748df701e23c2c8808e5301a6025408681790ab603b60588eea8023) (ReplayFast.packedGroup 6 0x2edc041895d0db649e42c488408107281c002895d164a020c4e78549181a04060948df4810702042cf8840808301045158005010604042a7810311d622b4464928f1165040e040807f0352048c0c087a1105e41ec49281e512a5020e04183550e6e040c7da8c0c8207020c00283550e6e3ed403f891f129e07944614083946228044c3896b0102020c171836d067a1fac44c91090a9e276a020c08100fe00140818041127a04144c591bd0fd21e8c4728d9d030e26fc08c811f02121b042be90111219042633f8a150d0210244d741058e6600141aa821313c2239449e808100fe3ed477989be808300140208936815f001449b40418db600140408085020a042c0578109026a251493c89610082159c2b28e3282131af4399857d1be62512057c10502120204057410b821201fc0f241098db619fc95588d6820b237c04081050afa48744b088f5015f48a40574105810201fc0848187020a1e82084c12b13750416417903920a20bdc351850f129d040e0028101810201fc59288d32372257207ec25f082e431433b40d781ae2c9207ac0cb037e3cac5df8071157d03ce8f58e3a81db0cb4075cc9f0e0d03a63c289851819039633e8b848083010452881291475036e00280bc81af40545db40d5984a051431d40d3800a009409083ef1539033e5558071155d03362fa8675042218fc1a040cb800a0cc2062c6551ded03063239050817f048c111400d81de003205ec031166502de35781ee816b1afc2f940b1825613b40b18a3d03662aca057c12124d902ae10486a3112d027643288930c0e3b22044ca5d046a119203cc6db235d01be044833880d30d6404e4061a40e0bca009cc6706ce2fb2008c7310b6201b42ab800500260cc40309333002211542a5814d1cb10186008806900c216c4398872b11fe0332030c0691ffa16c48cd86b113623cbc398872b0af615c43378d5f23b20014030806f0026034c07c80f101d60cc42a8832d000639c472e8e651a7e386c7398e6d00fe129c149819b0a4a1dd2034c06100de004c03480eb05b607a452e83bc80df004c85d4069802606ea030c6bf002616c4398857b00c215d42b886b10e5214fc19f8a1280c311cc2bd86bf0e621c1c17981f90026001447f85b10af607fc1b0401391fe16c43988061002622840dc820101a1008e1ff8ff88027018401185b10e624ccc00980790e55004e00984e52665004e009933303d201a42248a1080d3154447f80610046241c7fe85b111561ac44d88f2f0dbe4764999806f0d3e3ff439883bf00e20aa4002845508a601a40858b851ab6489a009d33311fe004a03cc4e5120d01862d8806f0af6018499984b70155018639880c5019e16c4037857b0156130c03c872b0d4e0e7a011c5b100de15ec05780610ae211c42bd85b10e6201bc05780610ae223fc1ae87070d4e1ca401180c10b72228433782d517724cca057c7310af626c4355900e81530ff450840a784e60622051d2b5255d025e0af82f8812b046c885409393f613e408f80270ad101ee1fb88b680d329145428a63228229f202cd31d0c31015e38386ad0695013e80292bd22a501360028aea808b24ec3904043a3d62e6a020c12302422b8201cc1f902d500c60148b1500622c84020887f105a0dd451a4031807200c402182f2806300e435f8029162a15fc2fa846d009a013c018870b202205a46f98b1d02820112027c46d05ce00e2026c03903ee1a0c2bf804f166a26e40268756809f00a401c8b150e162c747ef887f105a409c1f08168809b1624125404587c204bc6bb404383f2086a014c0290436010c0e88b2a8087094c014c029007301c45954029881228cc2fa81cf02d22c840148b250de2221442a804300722c72021ca47139a1e643a582ad166900e64428855081205a45908a4703524b12014c40902d22c840e78a33148e1614360854500522c7472887391be613cc376870715f221fc13d8163107e4b92014cb0700522cd42a28e51163a1024376887d1fc221fc41f81691642167c27992750266157a014ca47034e00a459280390a8a2c7435886af15d601c459584092652454c32a83a0807300a45928545163a3944523803108ee24cc49b86ef225e21fc443883f0ffe0e4c1b182970e5216242d88b2109e63f442b085e509560f340b1816110b22be41ac8aa3057e45d2014ca47035e00a43ae80b5164216245a54031806200e2020cfdb15d500e63988b150e662c1c5928a470072010458e8fdf131a22141f0885516f63f1a020c70b00732c845238b1503f62baa018c73300e22cac2fa8aeb160e1cc459286fd127210245238169035e2c843ae9219163a2be427b86e3081606942fc40298a8e2c72013c053243500969138b32804716c406082b9233500763648328802f00741768e770145005609d812c80231544012400180223da400b8f0b00024642008c011002e3c2c00085e10379004601185c7002a3d942528011002e3c2c0008cdf004e36040708029210a02a47478e5308ee007402b8151099e3d8c7538823078e052c869851f083500a666f8001002e45547854027a2aa43e2011c0171e1600040de4015888a004400b8f0b002a394c2909085086e13340008cdf0046123c8aa40238a42408c24a40159b0205447538537029900460088f63002a3a9c2288d8102a2394c28d8024802b)) (q (ReplayFast.packedGroup 6 0x347205ac6a922ed01f666c82311a1d01ee12d93210515016606c826f0581012e08880050bea012c32a812f23c6078c94a807c8097001402c86f110fe1f4c2fa82f3252a0744025405980b223dc017843880b31ba400285f5006e23dc35f80b500f61dc43338d6900b2185c1ee81e307c222dc4298b6f0d76236c2748b190dde21fc416850d018a049a03dc0b500f62dbc12f85f50d7e00dc33386171dee08341f082ed0d7613a4064407b91ee17d401b86670d7e016403d8616816b00dc08881170d22234444e9209114e19740ea81a1080e213c0fc80b48223001403889aa819b0bac5a240c9828e1bba05bc00500fb033410d406f958e19fc608406b8196343a008c0110221012e0f1804a806f0324035807d016e00da035c06f006e1b1408d806b00e207ca08dc3bd00df00dc17981e303f2033201bc6db171e00dc4c2806e817340f43ed82dd1ada0514192862d0a5501be36d86e3186900de36d8c1900de02e401b86db0d5e0314002811b024f02f48728b6680df074401bc0050db61b8c01b801100de2c5c5b48c0b18261b8463085f1180e35b43e88917150101be0388c10806f00dc0378071182200dc03780c90d8a1bbc43f87d305e6078c91e8b6680df00dc03886e301f601bc275812705e625ec5b841278dc613ac61540fb800a00c2037c06f006e02de00286db00e22aea037c0370d8a1bbc43f92390d5e295c3e9882d0a1a187491e4037806e01bc36d80b70fd901ae35786b300d502de05b86db0d5e00cc22791e2816f1b6c35791e7006500de36d86e3186a1b6c5c786db006e178c36d8c190e12044c36d8c5d0db6032407d858b05ba00dc371925d0dc2318436286671422499c1f083f7176223f47ca80b70c5a188c7bd40fb8db6315201bc6af252a1b6c371925d01921b846308c55171e30d462e8c4705ba17c401b40c98db6036a037c6af0d62256c38e8dfe80d7351c38f8d74808f2a4c49a4003a38204fc0014015808e0744037804700d60054179407d8d5e4a52037c04700d603ec0fa404780e2049c035804700fa1a44037407d800a011c038812700d642a403e835d04fe29a409a80d722e224044d1881102e6053457f803480fb011c093807100d60324037c0050e12044c3748551065a304451a883310621f644429223244e1bc2023c06b0e6601bc34885fb20b2011a037c07100d60014093870902261ccc5c181330d8205f403786ef0b0a21f4807903d0062052403e933d14aa4abc542417d800a01ac3848113024e151c099c07117061ba409983c307de34842e98c4c826701c4374832d0dd621fc3e9882d244628d458941278512001403883550dd21ccc01883bd10b20c745ad8c1081cb198c94e40d7800a01be16b81e301c901ae035817d0dd21ccc002806f06ba3ed4196406f800a01ac08c817d0dd20cb45cc83bc80d701ac2db858900de05f4008800500e21b2c377887f110a1f4c42a80d724464234522406b80de01ac16b81e302fa01c400280e58566442c051c0e516bd01be037835502fa1ccc05181330779028e0c0806f06fa244c1aa821302fa004439980050d2e049c88281870e3a05fc0ec80a2830f05f4037856d1bfe0ef20c0c00502fa0604348922700e22e1416e82130d961ba4069895883030df41aa807102fa1ccc002872702661b8416b922712f62e12037c37d122601ba0bfc0710d961bac43f87d3033e16248168b25181a4b3c5be404b8096086a0bec2f3171a00443748559042616dc27f85f502fa1b8c35f80050c2e1aec1778ba082fb1b8c35f80050c260c346e9417b8352058c0f0416ba41a470c25a836b05ba1ffc3ec875507220e4c91e902901c606440b5414181ce129c0a040b5935a0bb405a41798db20514494409185ba41440ad87d10b121f6c40e919a8097441c04840418082012a0bbc04108f102ce02080b282eb01042cb416f808238320b5c04111a905a602090dc82c301043a0415180821dea0a7c0412261052e02090d482830104888413b80823e6209cc041214504de26487230b8504ce6c6904e825b439c41e816305c234ca08fc7eb066d02761b682e30da613ac2ca809d221104565b9936482273124088c111188e155c36d91af187a1cbc36d800516422f642aa830f181104460028b21022201c45bb8c4107fe28cc08d90e482232fe4148868105e607e4565410f981248e4546410d80e23102037c37d026201ba07dc37d0cce1afc3998b8d0bea37cc77b85870baa06e407d872a802b07c433385f51422050477b80148217083c1888fce821304a483a4105820a12d42538fc4820b3f0c2548fc88207040c135826f19dd040e6668269199d0406318831c81e703cc08085571ffd040639b8f0281e724b439b835d05a221ec6c7821704990336885805a815f1b4c8e84081826a06fc5df80f280c3021c1014041808225ac36686ef00c20202051c85905ad02060208071141d0186002887f0fa624dc030896a80ff097c3fa80cc808301044ce80af11be020403f81a7024205fc3d09039122e25aa042c1290629020e2458ed2808301042ab8a2a808300140418041010a24f403f88e503ca25c2042c0050206040404285550a9e26d4051894e820337d408081231159040e081854f1391040e49589570f0a233a041c041140627a42a789cf09e6020404280050ac62c9442187eb237a) (q (ReplayFast.packedGroup 6 0xec00140838c4201aa02bc00f23fa1af402b806b8cb601c432c405790be1f2c163838d019500fe66b82211a1500ae01e859d133e1d840f38ac0803f1af4361800d18fa02f40738621040e1afc360801f00964bf40388659170a317c42f86ef0f9621f44438fe10fb605ac9498297058d007e00786bf0e061af4361865b18ba21744058c75044231b400f92ed086e0a3c63c89491aa631ea00dc6a90d82012c1958a60801b006c015803f001e1c0c06f8127097a0adc0068083051d010e3068cbc803f31b43068c76801b10f406f80c7024e007c31082b7097a00fc224806b0036195400787010d7e1aa435386ad0d7a1b0436186ab001a427c82089c300ae033c24e80d11af6045c8a79137065a0b5c0218c97193a3254137818a81a3037c09382b7003600ac26e40cf8056020e07780d080af003c63f8d1b19fe1db4691400d81be049c15b84bd0d0600fc07c8ea500ae003404140578e021c0c37d810315b23f94067836300ad033e35f86bd1fca01c4067836d1569040e35e82070d5a1c0c3618adb154a2abc16e861106c60d2c1844083801e040c6458c8704ce322200fc2b7007e003c35487030d7a1b0411d804b058a08741438679003e2b5c04181031916051c6434127803610f409380de818f10f406f801b018e049e32a86a70d52192453040c781be0adc06340f98d7a1b0435f804b0a29037e00d8655007e03e2063c4bb001e1c0c00d802b007e1afc06884e101de097200dc03f001e006c21e844908a601ac68b8c811a0234742ce87591016031c28f919f1cc2188425884b31a56105469640c788a6320401f844900d6003c680859d0eb2202c00d86bd0d82031c2eb8558818f10f42298d1d0892345c1e387010e061bec35e86c11a5612c420e841b0c42149465b900506b6031c25e8fef0572012c24b84dd0ab1031e31086a70d5a1bec0628725056a0f0416291808037006c2298c8080b332041168c748037006c310800f0d521a9c063843d0892114c3278d1d24aa345c68082b7078e037c1c387590ec2202c3e6841d1aa612c46928d2b011a1d0c02c8cc8818f00fc2298cd8803700fc00d84531902336401e8d130bce332421e812680371bec353801b0e5200fc0638a210476114c0078c811a0233646898d2b1a5a037c01e8297033a12d40ba40c78d521bec353801b0e5213643cd874708ee00fc00784531902340466c8c91018e435a0a3cc69214a322209fcc7718f231b420c8c6e8267003c67c8cfb199e106466e40f9801e092200dc6a922ee12ec2c4803f001e006c03584531a2e32046808cd91a26037c14b813301f21774273847700ee1d643ad90eb101620043b390d719221d1c692843d1a3a0c1c29d8d5310e206640ca86d525a504ce00784531a02320401f8cd901be006c0358cc900ee1d843e6824900b3003c6808d13071e0a5c5a8805919ea324415780ef064d049e0c7800f1a020a5c06f8d1d00ee05d43b084b309561f346968d2516a219bc67a406b80d631dc0248c6c8037112c01f800f1902340466c80df007a006c3a185dd144201dc23b84910eb632443b390d6818b2eac67140b5a216009201fc0b50caa00fc35486a7087a4ab401f86bd016a0884361843d018a078c3608126818b195435f86bd018a034a093c12718c204d4097cca50c523262093c6c30d7e1af401280d30d82012c9468650816b1c0438186fb016a03dc1ad811b8d7e1af436086c3065903de36086c30269031635486a7255902d611c803f807e1124682403f807e003c67b8c751a2202d468785a10eb2202c672843d1a0d02d663a803f044a000421f800f19ee037c6888dcf1a0d00fe007803f08a6093201fc6bf0d521b0c0e9803f238209f433c87470bce046a01fc2b703a610f4007803f0cde33dc63a8c8d19e209a414988a8807f0874310800f19ee31d46838d09007e1db2035c03f007a334a007c0b5001e42ec1d8807c801f01ac007823f048231d2007c07300d6003c11f80c480d7003c35f86bd0d821b0c07b807d047a04d41968c9518d6054c0a6806a823731d4064c0c91981031666087010e061bec63a80c502aa401407540f78d524c8435e86c3101e343c07b87010d7e1a9c38186fb0d82034438d80d3026a03aa00dc7010e061bec3618c81199205540a9835b003632da08bc6bf0d7a03b624380710535036640a8150818b0314658400f801e089c03e400f801e1aa407240c98e021c0c37d815502a603ac89b8cb080fb1c0435f87030df61af436086c3026a03b2035c6bf0d7a1b04361832d1925003e0078241047e08d428f8cd118ea00f4229844f0886341c6858add1a09003e35f86bd00fa061400786bd00d5003e35e854b00fa1b04361800f0101031663a81531981003e35f86bd01920b2c062807d18c202d438086a9044e24d42158bab001e08ec261827909361fb2064c6bf0d7a01f428a40c58a961af4360807d0d4e1bec3618c19017a31541878bec80fb01c403e86bf18b501f603e86c30d7e1b0461289c116b6489a03ec0710d521b0402593211b5e03143378d2d019233ac3178d1d087a349c3378d2d0d7e1b2468786ed10fa2e1403e862b0d7e1b043618b2b1822492c11e84ef09e23204070816e8193089c68740c58d82012c35493210a3e1e6c6928673094208ec2638d271a3a0f34062880d103211ec23040c589ea) (ReplayFast.packedGroup 6 0x1c0435f87030df61af43608d0f01a6463c075400980021114228800d001e0024696400f801a0004222925508a21afc35e86c101a608ac8c780c5192e465c65140098002347468b8cd904561064675400380060034000801b000e495422a84510012171c2a585db003e0104007802b007a330a007c00f0d7e1af46578cfb01aa1894630402b808200040158cb1196632d411583ab195900ae35e86bf01a6035401d8c610c4a345200fc00d001e34b465b8d011a4e34746648065031a0a644ff80e7094a20a40a84009800e006c00692550002003c22a84510d7a1b042ac851f003e067c07881c3005634b465b8d011a4e347468b8d0f00ca0a6407384a514d60e8c86980091a2500ae35e800100e61afc36180d3140a0094015815c803f003492a86bf0d7a1b04361801f01a6010401f8135194501060068001001e340c6948cb91a22332c68f80e7094a06341158beb19d900fe000800f007e33dc1158237026500fe35e86bf01a60a6401e80e3007632cc31281770346314a01ec001198e331466084a5078e189411b80431c2d00ee14c86c10d86038c0c68177026a329200fc00d001e34b465b8d011a4e347468b8cc9053212a403280e714d6063406c401b888a0002001c00300360034007800108a2111468a8cfb1a3e32cc68d8d19020a0a64032819b01ce05a42418041191d006e209914f0d7a1b042ac800108a2001c37d87010bda007c209800d24aa453c35386fb0e4a000435e822b018a318461888b90dde22143c6801b196e1494695401f801a003c6888cb11a1a342c6878d0519ee0a640cd80e702ed003600f800d2515007e00380f7003d00ae0848788803f000403e822b001a1c0435486a70e061bec35e835b08aa111422889d7025e3182006c00d033e007c360804b000201cc35f86c300e230545978b89025205743c79102803f01f434187571fca007c0ce8001046e003c121822b1a023364675845108aa111414b8067038e345c6938d1d0092039c2538141078e053c855816126ce03fc87b8cb6803f01f483988850f1a003400dc00108a200040cf80730d7e1aa435386bd08aa11144eb80d302b9003600685890d061d5c360804b0d7e00aa006c00108aa03dc0068001001e1c0438186fb0d7a1b04361844508b215648a7813d0236327464a8ca9194e32941ad85c907562c945128b7e801b000438086fb08aa17b2003c4590001000e22a8001803e000406480010d7a1b0c05e800f001a007c8fe801b00061afc38186fb0d8200f414a8e07071a0efc163831d06c61f2c16e90eb21da0e1c03b8007007647c490886d70fa21f6c1918153026a325201ec00f23fa339c7038cbf001e1aa438186fb071a0efc92c803f00ee1d843b187cd10520b1c8e591c5017633b467484d50ef21c8c20a85c701ca4b02000c00f001a007c8fe801b00061afc35e8001007a0e341d1831d00ae099402c8ce1052e0b1c3e590eb00ee00fe01d803e80b31afc3618295058e1f2c875838700ee00ec07b8c97194208a418c90f71925015e00791fd00c61c0438186fb05921f2c3e390eb070e01dc01d803f052a245407b8c97194e328411c831901660d6c6498ca91b1204ba01fc6c10d8604d464c403d9c0e000600f801b0006000435e86c3017a1c0435f87030df61b0407b80eb00762f5433f8e2c803f007c07b8c6a803f1af436180bd0036000c637829500ce003463e80e70d824a2c025803f007a129c00f8fe5033a05a43408138803f31d400f80030d7e1aa435386bd0d06072c02b403d8d821af436180bd2516012c01f8c75003e000c35f803d0eae015e0698c81088608e409f403f8252306a01ec6c12516012c00186bf0d521a9c331864b0d061d5c015c07118bd007e00d801f00ba00ac634803d000631bc14a800d18fa039c35f86c105861f243b3803f03da015c23b847d13961fbc63d40578e06003c015800d18fa006c073801f18d2017401e800318de0a5416187c90ece1f3c414803f051614b47c184a3190619bc63d403f8d7a1b0c05e86bf0d8226045638ad708ee48e404c403d8d7e0994134820518e100ae00f91e90056003463e894918f6128c00f801b000631bc14a80e70d7e1b0429682c308ee1f2c65d90d307a231e43148d528057252400f805d0d7e1b0c1328124803f000c00792de803703dc007811b1939000e001801f04ca1afc35e801b0a29007e00182c5001e000c381801f050e1af400d8ad6803f000c35482c5132a19d2001c00300b2198c007800d007e007c00186210e06349c01e8d2d0c8a347422d8d0f044200aa01fc01f000600fc02b86390c8a34b401ec03d19b20884687403d807a0a64138899e80af003401f8219003e000c31086bf0d86198c68e925508b6250466c803d0b3a1d644058d531a4a19bc8528cf4807f000c02c402b851e33644a4803d0b3a34948bc9156803f000c00786631a0100260cc814a800700240078003044233da004c00f000631cc0068cfd0c42333c726876110c201aa001c01f0c420034001829900560884035800f23fa188442e886310161d8c03b8387001200fc66d88750c8a3352015c0030532188400f800d1a16020c688885d10c6191440587631a0e38d400488748007188400f800d0d7a086436180bd001e47f432a86bf005600fc02b824f0106217c43187cb0ec60b0c71a89d904ca)))) (q (q (ReplayFast.packedGroup 6 0x1ac02080bc80eb04340088589000a155c091806b00ee01d403d80b701a20b8c1b6811c80eb01dc020c0210fa2026418b80868077155c16880330a96155c01d82d101d6197c10a403b80760b4401fc557006500ee2ab803f002203d400281230b0601ac0208ffd010601cc03880750daa13cc80a803b00dd020e01f858300823ff42ab80d5007e160c020806b000a155c00881230e72020c05b8163016a0b8c092882b20f6000c0594125816e13cc41e90e720ae158c19d858908ba09441e24083802213cc07a86d500d6048c092808300764142092c01109e603d4091901505be1f443ec8635025a016201fc2d10aae049409380330caa160c16882cf007e499c98f8210824f04945c68125000a048c2fa8135223e199c73a41258aae0b440754123800a15441ba411d828a173a08dc10300bd02ae2ca836b0155046600180ec81471714051400982be002202dc05b00bd045e08180a1001315cc00441138aea0022088c46d0011043e2398008821b16bc004410b82da0022082c57b0011040e27f8008820304c4080404593120112080c359061503fe0e8805881f70254054836d00f903e636b835681df0b7c16e8082814316dc004408d81de02f40188021a02a021a00cd2370041005e1ac8007011a028424680350032041c00b40f78cfa016602c8c5c80570164015408180b20202009c059002503d602c8c6081e3016451640ef80b24bb2019c059006503b602c87ec81d7016428a40e780b22efa072c05923d5038e02c8c6481bf016497140d980b224fa06bc059180d035602c8c3481a701645d740d180b22c7a067c059173d033602c8bec819301645fa40c780b22d8a062c05914f102ee02c8a9c816f016457d40b580b22bb2059c059162d02a602c8b68814f016462a409980b2319a04ac0591839024e02c8ba4810f01645e2408380b22d2203ec059175101ee02c8b3680ef01645c7407580b2299a039c059149101c602c8a8880df016452c406d80b22a02031c0591831016e27c800880b30164031805b05e6078c00180b680b3018c02c805a80c7016c001807103a2035a02dc05b03a2044202dc06300da016c031406d85e6078c88580fa80b72ff402d406380de018c09480fa80d7160c01f40678b12019637b800880331614997801880c7404c07d405f8ae2002202ec11d0011016600183bc80af269412f86770f2e01d2029c4f315163dcc449815f107e0c1417c4051834e0484053404f8246490c470404b82562aca024c583005d0006000900e80870004408404180020e7201fc0010add00f60008284806300046d2402f8002377a014c0011be5009e0008fea803f000438340038aaa000a00ac6d90f0d000e0548005005201c400f8547005e005401380031aa22ba2017c5470aa200a403886cb005e001400483fd0b0a03b4377887f0fa620fc018403b81721f42014c5470aa2007c0178009178a2a7462a817b1869009e03880030d962d0c7848ae8803f15440178547004e16fc00f84870052032c5df81bf1e5100a600280010a8e02a400f802f004e121c2c28355034a37cc1fe800900760ecc1d2803d22a600a452e8514807b13a435c834d02be158441f8851005500ee1fe8547009e00bc24385bf02023afa00fc02700e20ff4017854714224bfc00485850536007c43f87d3107e0014018c2e5205e133424a845d0abe3f443518b1b26762a12013c5510062005403880270fea00ea013c551006200f4000803f0dfe16141fe855100624cbc00a80050a8e43e402781a5019606fc72c851700a6009c429814306a20d3433887170d7500fe2a88031002a001401783fd0a8e013c06581bf007a43e472c831f213a400c061928100da08745088276807b01c400a83fd00be114c7c5803b80062e12018c03b000a0ff42a38a11006100ee2a88005005e0ff42c285470076147435888e901962efc0df83331c7500ee0178f87010e1e640284031965a2e1c6278c2d0f0a2a62017c3fd000a024a015c1fd18a900a60298027111100962bf8008803f41cc5e7401b8252042a006c0ad152635d403d869c801300242a8801b021e003200dc0090aae311a004c01b000a2c845d9800917b22a343218112803730f40028b2102262ddc546801b0012007c3328bd905ba06bc1b5831105e9007e5bb8a8d0012007c1ca8bd6803f007c3848b7705ba2a3400481af06d60bd433f829103c6080c565401f80122f6200dc005151a2ddc6238d5b0061003e00087f080130024007810d188d003e0048c47001a02545bb400d800a2c82004c5550aae153c08987090b7e00141a98135065e095c7394003800a000c0388a6f1ab62c12003c603005e0984066819302e1000e003804b0a8e000c003800d001e1ba4025800907fa006c7ba81190aa21164065804f0ebd006e003804b000a00a2004c003000e003c37480090095003e00286210dd200946ad83ee801b0b5c0f180050006003487282b2801b078c31086e90169000e038800318be000c006804b0a8e1ec422e804b000a01c42a8800f148a2a3c5428fdf221621fc0f1883f05ae3f4c2368112801f0014366800f23e62c6a007c005001e356c592400f835e0ba2006c071000a2ca46ad8a948013154407a400780e2317c001c00500e21ba454b83950179000600380030002003411b8008801b0034000844524aa) (ReplayFast.packedGroup 6 0x295a01ec985184d0046010800500260042014c11100c5002e01487c50079000e001800a801b000c0064067800602b2000c1790001018e00180fc80c3000c034405f8006022a02ec0030711016e00192fa80b3476400040578e5e000202ac7350001014e36d8000809f000c5e9404b80062f32024c003179501160018a3e8087000c1c2404180062f9201fc003160d00f60018b0a806f000c56f403580062d52019c00316b100be0018bde805b000c5f7402b8dea0002014c0030ffa4c0a013c003037d00862ab8000803f1534000401180060dd40084019803200b2001c001065e000a00ecf8b0779000e000854f0006007c009801d181a30145b3878514fd0076000854f00060074013802116fe2e446c28b7080430004013866901e6004c00f854f00060b740748be115920f8433f8020804f000400f81290a9e295c9008a868043007c0108a97170a045461540238cd20002010c0012556199491a401f8002002400280130aae2c9458e8b15148e06a40278aea803b01e400040138aaa0002008c005037e0bfc09a8e3a80172c745838b3501562baa004c54f000300045c68118800f13ac368874c8003007c00e800117fa016403180eb00ee035404c86d109d603c400480250222001c01784df004640040668087013e0b8c00584410cee03d4128811f0c69002e1718683241a02bc449815f10e6044c2f788e30cf1001e088802501320354053809d010e001c02b81ad082e1ad409b805e8013026400480a7013a021c00380530d06015a004c0990b0600bc01180e3010e2bcc05d4001800a02f40088005017a2ff4075800b00ee004c2c18001004e008c0668087017603941cc80088027026400280bd17fa03ac0538013000e0b440108a5c80272ff40758077000a02f400982d1010e0db400580bb01ca06a40d54013819a02ec07292568013040c05d80630022004c39d804b021a0022010c08f0041008e0038731001d00760028011017900662c4858f00c9004600c800300321cc400f8011001e00ca008c00501ca0064008801d006e008c00f80050052034c18180428053007c2c180110e6200140588071060600f2011c07d179a22d40364019805200640118063006e03ac0538289061e0332014c0050e66032c040401980c604a400e8037003e021c80a80190fae1ccc42a80d501ce00ac05d933900cd0066094801f202a1f4487380d5030600940508019022d008e00f87f50065007628f85590e62007c2c1802309be17b40148005026a0394398801f0b06008c26f85ed0b120074031801f0022278c22e886d01d50076398801f0b06137c2f685890a3e004406f8031017628f403e80cf034e00747224023833e007c2c18731000a039401a90cf10661e3c3d287d902ae0514037818905f6023c011808d00b1008e26f8022806b147c00880df006e0244054401d8b8e11dc8a090cf13c620ac419845d094620f43c787a50fb221b482b815702ba0164070923b099e20843c9876702ca21bc0c4401983821ca2003c03f00324bec00e800d04be0a7c02c83590082459c50d8055000e0a8c42980351cee0404083810b01ea17c40659271017a02ec03b80f900c5010601f801d22360184076403f80324bcc52e4019882e26942618019002f0a7c00b825f15de0bb44d2841709860d641a780451c163fcc0888a1a802f097c57782ed06b20d3c0248416801b097c14f8359007e1adc1768679001a0d3c02080170093026c705810f10a5010612f86b70cea2a4c00cca5d1fe60b4c022400d84be00fc35b8675152619e414f835925f60d141508fef00ba005c2328a5d043e003404482fd12d9005e00b8018807f097c1ac80691a8e030c97982b91436297433b801788d6005a00ec0db05e2026405e835904be1fd403f915b003a033434181e3086201da01dc02502221252019c0eb17fa00ca01cc06502221624105402180ee029c0f280ba803f03b40e88032803b073c146828705a61eda001c0050aae02f401d85830e72007c1aa80390002155c0208123004203bc3e887db00ee000c01f801d01ea0354922897301f62f24075401d803a035201fc1230b061ce400f835500421f5c4188545007e154c031403f8222046a00ec01d0fb603bc922897301f600fc088805a80070104000803b0b061ce400f88bd02ce22444558003006d00fe27980b8807700fc000c0010073155c05d4001800a155c05e803b02461ce40398001202a414401c800f018d00e602480928003001405e835d02461ce43e887d721ce1e8c0008049020a03b40358039012501ce2ab8005017a048c03987d120a201da039c5570076001405e81230e7201d40398105000101d617d8a09004101ce873835d0fae1e8c0358087007203da035c1b1239e4222020c557000a02f42ab804100521624091873900ee01ac06290510fa220f413f80010192041427690cd147a158422e8097012501ae2ab803b008201dc16e835d0b12048c39c827f000204142ea83bf06c641443e887d700e61f6c41885b312e601ac06b40738fa21f5c7f0883100d6419404a406b89da0c0407f40418aae00cc014c55700ee01d42ab8589000a01042d9802901b201cc06886d9028a4b4c0b180a5016d00a62c187390052048c041806b00f6034a041c07100f713cc0ad406b824628f42a880de808300142ab85890246)) (q (ReplayFast.packedGroup 4 0x1c00a4019800e0054004800f000e0c4c5b8401580262d9a007c00700022e42003c00f000200b4009800f0096001c3e892ce800f004c369800f00960b743ed903d0032007c0278007028a25cc00a84eb134e14a41b8836f039a14ac3c485a30c5a055c0ac80dd027500660098fe10da6003c02582dd02120304922925110a2013c1f080190fe60074024867d00810076032803b0b1213342e5802e8033007401c805e801f004c000800f003200a418a8c0d003e3012014c0130002003c60d4019802641443e887db028a3a0c2818a82801f41443eb8831219e00240008021007a021461b40018026014c02b8021001200a40158019000241443e985cd001e3032000c01305ba013c02590cf09d6000200cc033004200645bf402b802600a40048021000a2c94015803715c62b840da805920f500ae0028021164a00a4004802a808b06a40224059906620b43ff885120da16246cb80588057004c58a8b1d248200fa014c013000a0dd2000c00110550066009800500ae014c575830f16cd000e38481b50032000a008c02b0021003e01e8b7e801b19fc3028005155a2bac01280a3001e2dfc019870914ae048418d8b47001a00a405f8b66804b028c0078b7f00661c2452b812106362d1c006803116ce02fc012400f806601540078b470c86) (q (ReplayFast.packedGroup 2 0x2452e825f06b20a7c00b805b00ba286c0338fee8013297412f8359134a19dc02d8a1b091e00440184003800a00840008007164a2a8c59a803f0d022c34001804c800f004c004804b001e001c006801b00690026003801916fe015400a8009001e001c5b8801d03a2009200ecaad14ae23848258050802b) (ReplayFast.packedGroup 1 0x23000a004c1ba8007000a00040018043001600840098b25026a009c71e81b50089000e0018001053e002416580610d6e011a004c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34673 : (runProg 6 (evenMask 217) (s34673,get4 s34673 0) p34673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h76 h78 h79 h84 h91 h100 h108 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34673 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z907,(R (R Z4663 u56 56) u120 120),Z907,Z907⟩,⟨(R u100 Z1751 100),(R (R Z5750 u56 56) u120 120),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6995 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,(R Z5019 u78 78),Z1116,Z1116⟩,⟨(R u54 Z1936 54),Z6022,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7160,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4228,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1320,Z5344,Z1320,Z1320⟩,⟨(R u121 Z2123 121),Z6526,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3205 126),Z7383,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z674 u46 46),Z4402,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1594,(R Z5493 u91 91),Z1594,Z1594⟩,⟨(R u126 Z2386 126),(R Z6808 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3425,(R Z7646 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3690,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z998 84),Z4702,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1790 u36 36),(R (R Z5793 u56 56) u120 120),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2613,Z7047,Z2613,Z2613⟩⟩,⟨⟨Z292,Z3967,Z292,Z292⟩,⟨(R u7 Z1146 7),Z5194,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1977,Z6134,Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z7200,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z452 12),Z4276,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1363 u28 28),(R (R Z5394 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2200,Z6654,Z2200,Z2200⟩,⟨Z3256,(R Z7445 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u12 Z764 12),Z4464,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1637,Z5520,Z1637,Z1637⟩,⟨Z2415,Z6863,Z2415,Z2415⟩,⟨Z3454,(R Z7738 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1015 84),(R Z4944 u78 78),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u100 Z1851 100),(R (R Z5825 u56 56) u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2656,Z7075,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z319 71),(R Z4082 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1203 u20 20),Z5246,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2018 71),(R Z6310 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7255 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 Z499 12),Z4310,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1479,(R Z5424 u91 91),Z1479,Z1479⟩,⟨Z2235,Z6739,Z2235,Z2235⟩,⟨Z3319,(R Z7491 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),Z4584,(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨Z1657,(R (R Z5578 u56 56) u120 120),Z1657,Z1657⟩,⟨(R Z2451 u79 79),Z6893,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3522,Z7818,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨(R u117 Z1067 117),(R Z4972 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1894 u53 53),(R (R Z5866 u56 56) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u84 Z2701 84),Z7112,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4112 u56 56) u78 78) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1244 57),(R Z5317 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u100 Z2069 100),Z6414,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z3055 121),Z7301,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z603,(R Z4348 u91 91),Z603,Z603⟩,⟨(R Z1547 u78 78),(R (R (R Z5461 u56 56) u91 91) u120 120),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6761,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3357,(R Z7588 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z859,Z4615,Z859,Z859⟩,⟨Z1712,Z5636,Z1712,Z1712⟩,⟨(R u108 Z2493 108),Z6923,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3641,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z932,Z4672,Z932,Z932⟩,⟨Z1755,(R (R Z5765 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u54 Z2572 54),Z7022,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3866,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5027 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1952,Z6054,Z1952,Z1952⟩,⟨(R (R Z2848 u53 53) u56 56),Z7174,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4243 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1331,Z5350,Z1331,Z1331⟩,⟨Z2131,(R Z6546 u28 28),Z2131,Z2131⟩,⟨Z3211,Z7405,Z3211,Z3211⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4412 u56 56) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1604 u79 79) u91 91),(R Z5498 u91 91),(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨Z2401,Z6815,Z2401,Z2401⟩,⟨Z3433,Z7673,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1002 84),(R (R Z4722 u56 56) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u100 Z1794 100),Z5800,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2623,Z7054,Z2623,Z2623⟩⟩,⟨⟨(R Z297 u78 78),(R Z4057 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1161 71),(R Z5209 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1987 7),Z6158,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),Z7218,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 Z456 12),Z4282,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u84 Z1431 84),Z5403,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2212 u44 44),Z6686,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3260 u125 125),(R Z7450 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u12 Z771 12),Z4532,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1641,Z5549,Z1641,Z1641⟩,⟨Z2425,Z6872,Z2425,Z2425⟩,⟨Z3472,(R Z7748 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3754,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1019 84),(R Z4950 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R Z5836 u56 56) u120 120),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2660,Z7080,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z326 71),(R Z4087 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5282 u56 56) u120 120),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u71 Z2023 71),Z6342,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),Z7266,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R Z4318 u91 91),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1490,(R Z5429 u91 91),Z1490,Z1490⟩,⟨(R u108 Z2271 108),Z6745,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3325,Z7513,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z817 1),Z4591,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),Z5586,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z6898,Z2463,Z2463⟩,⟨Z3546,Z7831,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3822,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R Z4978 u78 78),Z1079,Z1079⟩,⟨(R u117 Z1900 117),Z5954,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z7122,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4118 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1271 121),(R Z5321 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,Z6438,Z2083,Z2083⟩,⟨Z3071,Z7320,Z3071,Z3071⟩⟩,⟨⟨Z623,(R (R (R Z4358 u56 56) u91 91) u120 120),Z623,Z623⟩,⟨Z1559,(R Z5471 u91 91),Z1559,Z1559⟩,⟨Z2330,Z6773,Z2330,Z2330⟩,⟨Z3375,(R Z7592 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z885 u20 20),Z4623,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1732,(R (R Z5644 u56 56) u120 120),Z1732,Z1732⟩,⟨(R u108 Z2499 108),Z6934,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z941 u20 20),(R (R Z4684 u56 56) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1763,(R (R Z5776 u56 56) u120 120),Z1763,Z1763⟩,⟨(R Z2584 u58 58),Z7038,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z267,Z3881,Z267,Z267⟩,⟨Z1129,(R (R (R Z5039 u56 56) u78 78) u120 120),Z1129,Z1129⟩,⟨Z1963,Z6094,Z1963,Z1963⟩,⟨(R u117 Z2862 117),Z7188,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4254 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,Z5375,Z1339,Z1339⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6566 u28 28),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7417,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4430,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5507 u56 56) u91 91) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2405,(R Z6839 u28 28),Z2405,Z2405⟩,⟨Z3441,(R Z7691 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1007 84),(R (R Z4727 u56 56) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1808,(R (R Z5808 u56 56) u120 120),Z1808,Z1808⟩,⟨Z2642,Z7061,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4062 u78 78) u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),(R Z5221 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1995 7),(R Z6194 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z7232,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z4294,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R Z5409 u56 56) u120 120),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u108 Z2220 108),Z6718,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u126 Z3293 126),Z7456,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u12 Z775 12),Z4550,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1649,Z5558,Z1649,Z1649⟩,⟨Z2430,Z6885,Z2430,Z2430⟩,⟨Z3500,(R Z7757 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R (R Z4956 u78 78) u91 91),Z1023,Z1023⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5842,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2664,Z7095,Z2664,Z2664⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4092 u78 78),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u84 Z1219 84),(R (R Z5300 u56 56) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z6362 u28 28),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u57 Z3030 57),Z7280,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4334 u91 91),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1498 u125 125),(R Z5435 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6752,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3333,Z7533,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z830 1),Z4596,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1689 65),Z5616,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6907 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u54 Z1089 54),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u117 Z1911 117),Z5982,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2764 117),(R Z7132 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4194 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1288,Z5327,Z1288,Z1288⟩,⟨(R u57 Z2093 57),(R Z6454 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7334,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4363 u91 91),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1572,(R (R (R Z5478 u56 56) u91 91) u120 120),Z1572,Z1572⟩,⟨(R Z2342 u125 125),Z6785,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3382,Z7599,Z3382,Z3382⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z4639 u56 56) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1738 u36 36),Z5652,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u57 Z2509 57),Z6940,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z947 84),(R (R Z4697 u56 56) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1782,(R (R Z5786 u56 56) u120 120),Z1782,Z1782⟩,⟨(R Z2608 u118 118),Z7042,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨Z271,Z3886,Z271,Z271⟩,⟨(R u7 Z1139 7),(R Z5045 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1973 u118 118),Z6118,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u117 Z2866 117),Z7193,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z440,Z4262,Z440,Z440⟩,⟨Z1358,Z5381,Z1358,Z1358⟩,⟨(R u108 Z2175 108),Z6634,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3245,Z7435,Z3245,Z3245⟩⟩,⟨⟨(R u7 Z722 7),Z4450,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5515,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2409,(R Z6845 u28 28),Z2409,Z2409⟩,⟨Z3447,Z7720,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1011 84),(R Z4935 u78 78),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u100 Z1847 100),Z5816,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2649,Z7070,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z315 7),(R Z4068 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),Z5233,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2010 71),Z6230,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),(R Z7249 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4304 u56 56) u120 120),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5418 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2226,Z6733,Z2226,Z2226⟩,⟨(R u126 Z3306 126),Z7474,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z804,Z4570,Z804,Z804⟩,⟨Z1653,Z5570,Z1653,Z1653⟩,⟨Z2441,Z6889,Z2441,Z2441⟩,⟨Z3506,Z7776,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1049 u53 53),(R (R Z4964 u78 78) u91 91),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5852,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),Z7104,(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4100 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1232 u120 120),(R (R Z5311 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u100 Z2057 100),Z6394,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z3034 57),Z7295,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),(R Z4340 u91 91),(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R u126 Z1535 126),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6756,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3351,(R Z7568 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4610 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),(R (R Z5629 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u108 Z2486 108),Z6919,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3570⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3841,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1105,(R Z5010 u78 78),Z1105,Z1105⟩,⟨Z1925,Z6002,Z1925,Z1925⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7146,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4216,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5337 u56 56) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2115 121),Z6502,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3119,(R Z7359 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z654,Z4386,Z654,Z654⟩,⟨Z1579,(R Z5486 u91 91),Z1579,Z1579⟩,⟨(R Z2347 u125 125),Z6791,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3388,Z7620,Z3388,Z3388⟩⟩,⟨⟨(R u84 Z903 84),Z4647,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1743,(R (R Z5729 u56 56) u120 120),Z1743,Z1743⟩,⟨(R u121 Z2542 121),Z6965,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z908,Z4667,Z908,Z908⟩,⟨(R u100 Z1752 100),(R (R Z5751 u56 56) u120 120),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6996 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,(R Z5020 u78 78),Z1119,Z1119⟩,⟨Z1937,Z6026,Z1937,Z1937⟩,⟨Z2825,Z7161,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),Z4232,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,Z5345,Z1322,Z1322⟩,⟨(R u121 Z2125 121),Z6530,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3206 126),Z7386,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4409 u56 56) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1600 u79 79) u91 91),(R Z5494 u91 91),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨(R u126 Z2388 126),Z6809,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3427,Z7654,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z999 84),Z4704,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1791,Z5794,Z1791,Z1791⟩,⟨Z2616,Z7050,Z2616,Z2616⟩⟩,⟨⟨(R Z294 u78 78),Z3971,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1148 7),(R (R Z5205 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1981 7),Z6138,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z7201,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4278,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1364 u28 28),Z5397,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2206,Z6662,Z2206,Z2206⟩,⟨Z3257,(R Z7446 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u12 Z765 12),Z4466,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1638,(R (R Z5539 u56 56) u120 120),Z1638,Z1638⟩,⟨Z2418,Z6866,Z2418,Z2418⟩,⟨Z3456,(R Z7739 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1016 84),(R Z4945 u78 78),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5827,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2657,Z7076,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z321 71),(R Z4083 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5265 u56 56) u120 120),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2019 71),Z6318,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7258,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4314 u91 91),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1484,(R Z5425 u91 91),Z1484,Z1484⟩,⟨Z2241,Z6740,Z2241,Z2241⟩,⟨Z3321,Z7495,Z3321,Z3321⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4586,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1658,Z5580,Z1658,Z1658⟩,⟨(R Z2452 u79 79),Z6894,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3524,Z7824,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3800,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,(R Z4973 u78 78),Z1070,Z1070⟩,⟨(R Z1895 u53 53),(R (R Z5867 u56 56) u120 120),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z7113,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4114 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R Z5318 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2071,Z6422,Z2071,Z2071⟩,⟨(R u121 Z3056 121),Z7308,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z609,(R Z4350 u91 91),Z609,Z609⟩,⟨Z1553,(R Z5462 u91 91),Z1553,Z1553⟩,⟨(R (R Z2320 u46 46) u61 61),Z6762,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3359,(R Z7589 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z864,Z4616,Z864,Z864⟩,⟨Z1720,Z5637,Z1720,Z1720⟩,⟨Z2495,Z6925,Z2495,Z2495⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3642,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z935,(R (R Z4681 u56 56) u120 120),Z935,Z935⟩,⟨Z1756,Z5766,Z1756,Z1756⟩,⟨(R u54 Z2573 54),Z7024,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3868,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5031 u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1954,Z6058,Z1954,Z1954⟩,⟨(R (R Z2849 u53 53) u56 56),Z7176,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u65 Z422 65),Z4246,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1336,Z5351,Z1336,Z1336⟩,⟨Z2136,(R Z6550 u28 28),Z2136,Z2136⟩,⟨Z3230,(R Z7413 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u7 Z707 7),Z4415,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R (R Z5500 u56 56) u91 91) u120 120),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2402,Z6817,Z2402,Z2402⟩,⟨Z3434,Z7675,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1004 84),(R (R Z4723 u56 56) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u100 Z1796 100),(R (R Z5804 u56 56) u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2626,Z7056,Z2626,Z2626⟩⟩,⟨⟨(R Z298 u78 78),(R Z4058 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1163 71),(R Z5216 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1990 7),Z6162,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z7219,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z459,Z4283,Z459,Z459⟩,⟨Z1433,(R (R Z5405 u56 56) u120 120),Z1433,Z1433⟩,⟨(R Z2213 u44 44),Z6702,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3261 u125 125),(R Z7451 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z772,(R (R Z4544 u56 56) u120 120),Z772,Z772⟩,⟨Z1642,Z5550,Z1642,Z1642⟩,⟨Z2426,Z6873,Z2426,Z2426⟩,⟨Z3488,(R Z7751 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1020 84),(R Z4951 u78 78),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u100 Z1856 100),Z5837,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2661,Z7083,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z328 71),(R Z4088 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1209 84),(R (R Z5289 u56 56) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2024,Z6346,Z2024,Z2024⟩,⟨(R u57 Z3021 57),Z7272,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4320 u91 91),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R Z1495 u125 125),(R Z5432 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6746,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3326,Z7516,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z823 1),Z4592,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1669 1),(R (R Z5605 u56 56) u120 120),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6899,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3547,Z7835,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R Z4981 u78 78),Z1082,Z1082⟩,⟨(R u117 Z1903 117),Z5958,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2757 117),(R Z7128 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4119 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5324 u56 56) u91 91) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z6442,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7322 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z625,(R (R (R Z4359 u56 56) u91 91) u120 120),Z625,Z625⟩,⟨Z1560,(R Z5472 u91 91),Z1560,Z1560⟩,⟨Z2332,Z6780,Z2332,Z2332⟩,⟨Z3376,(R Z7594 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z887 u20 20),Z4624,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1734 u36 36),Z5646,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2500,(R Z6936 u28 28),Z2500,Z2500⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z942 u20 20),Z4686,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1765,Z5777,Z1765,Z1765⟩,⟨Z2590,Z7039,Z2590,Z2590⟩⟩,⟨⟨Z268,Z3882,Z268,Z268⟩,⟨(R u7 Z1132 7),(R Z5041 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1965,Z6102,Z1965,Z1965⟩,⟨(R u117 Z2863 117),Z7189,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4256 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1340,Z5376,Z1340,Z1340⟩,⟨(R (R Z2161 u46 46) u58 58),Z6594,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7420,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4432,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5508 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2406,(R Z6840 u28 28),Z2406,Z2406⟩,⟨Z3443,Z7699,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3715,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1008 84),Z4730,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1817,Z5810,Z1817,Z1817⟩,⟨Z2645,Z7062,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4063 u78 78) u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),Z5222,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1996 7),Z6206,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z7235,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4301 u56 56) u120 120),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1447,(R (R Z5415 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u108 Z2222 108),Z6725,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 Z3294 126),Z7459,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u12 Z776 12),Z4554,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1650,(R (R Z5563 u56 56) u120 120),Z1650,Z1650⟩,⟨Z2433,Z6886,Z2433,Z2433⟩,⟨Z3501,(R Z7760 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,(R (R Z4959 u78 78) u91 91),Z1044,Z1044⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z5844 u56 56) u120 120),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2665,(R Z7097 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z334,(R Z4095 u78 78),Z334,Z334⟩,⟨(R u84 Z1220 84),Z5301,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2054 u56 56),Z6370,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3031 57),Z7281,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4335 u91 91),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1499 u125 125),(R Z5436 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 Z2280 108),Z6753,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3337,Z7543,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z840 65),Z4598,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R (R Z5622 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2481 108),Z6911,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3564⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨(R u54 Z1092 54),(R Z4989 u78 78),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u117 Z1914 117),Z5986,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7134 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4196 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1296,Z5330,Z1296,Z1296⟩,⟨(R u57 Z2095 57),Z6470,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u108 Z3107 108),Z7337,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4364 u91 91),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1574,(R Z5479 u91 91),Z1574,Z1574⟩,⟨(R Z2344 u125 125),Z6786,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3384,Z7612,Z3384,Z3384⟩⟩,⟨⟨Z895,(R (R Z4640 u56 56) u120 120),Z895,Z895⟩,⟨(R u100 Z1739 100),(R (R Z5714 u56 56) u120 120),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2535 121),Z6950,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z950 84),(R (R Z4698 u56 56) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1787 u36 36),(R (R Z5787 u56 56) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2610,(R Z7043 u28 28),Z2610,Z2610⟩⟩,⟨⟨Z285,(R Z3899 u78 78),Z285,Z285⟩,⟨(R u7 Z1141 7),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1974 u118 118),Z6122,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2868,Z7195,Z2868,Z2868⟩⟩,⟨⟨(R u12 Z441 12),Z4272,(R u12 Z441 12),(R u12 Z441 12)⟩,⟨Z1360,Z5384,Z1360,Z1360⟩,⟨(R u108 Z2177 108),Z6642,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3246,Z7436,Z3246,Z3246⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4458 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1633,Z5516,Z1633,Z1633⟩,⟨Z2411,(R Z6846 u28 28),Z2411,Z2411⟩,⟨Z3449,Z7721,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1012 84),(R (R Z4937 u78 78) u91 91),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u100 Z1848 100),Z5817,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2651,(R Z7072 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z316 7),(R Z4070 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,Z5234,Z1182,Z1182⟩,⟨(R u71 Z2012 71),Z6270,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7250 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),Z4306,(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5421 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2230,Z6735,Z2230,Z2230⟩,⟨(R Z3315 u120 120),Z7476,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u79 79),(R (R Z4579 u56 56) u120 120),(R (R (R Z805 u76 76) u78 78) u79 79),(R (R (R Z805 u76 76) u78 78) u79 79)⟩,⟨Z1654,Z5571,Z1654,Z1654⟩,⟨Z2444,Z6890,Z2444,Z2444⟩,⟨Z3517,Z7782,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3776,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1053 117),(R (R Z4965 u78 78) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u100 Z1867 100),(R (R Z5854 u56 56) u120 120),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),Z7107,(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4102 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,Z5312,Z1235,Z1235⟩,⟨Z2058,Z6398,Z2058,Z2058⟩,⟨(R u121 Z3045 121),Z7296,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),(R Z4342 u91 91),(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R u126 Z1539 126),(R Z5441 u91 91),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2295,Z6757,Z2295,Z2295⟩,⟨Z3352,Z7572,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4611 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),Z5630,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2487 108),Z6920,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3572⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3854,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1107,(R Z5013 u78 78),Z1107,Z1107⟩,⟨(R u54 Z1927 54),Z6006,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7147,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4218,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5338,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z6506,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3200 126),Z7364,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z657,Z4390,Z657,Z657⟩,⟨Z1581,(R Z5487 u91 91),Z1581,Z1581⟩,⟨(R u126 Z2377 126),Z6792,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,Z7630,Z3390,Z3390⟩⟩,⟨⟨(R u84 Z904 84),Z4648,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1746,(R (R Z5735 u56 56) u120 120),Z1746,Z1746⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6971,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z915,Z4670,Z915,Z915⟩,⟨(R u100 Z1753 100),(R (R Z5758 u56 56) u120 120),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2560,Z7003,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3863,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1123,(R Z5023 u78 78),Z1123,Z1123⟩,⟨(R u54 Z1940 54),Z6030,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2842,Z7162,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4241 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1326,Z5346,Z1326,Z1326⟩,⟨(R u121 Z2126 121),(R Z6538 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),(R Z7401 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4410 u56 56) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1602 u79 79) u91 91),(R (R (R Z5496 u56 56) u91 91) u120 120),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨(R u126 Z2391 126),Z6812,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3428,Z7661,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3692,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1000 84),Z4706,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u100 Z1792 100),Z5796,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2619,Z7051,Z2619,Z2619⟩⟩,⟨⟨(R Z295 u78 78),(R Z4054 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1149 7),Z5206,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1984 7),Z6142,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7209,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z454 12),Z4279,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R Z1365 u28 28),(R (R Z5400 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2207,Z6666,Z2207,Z2207⟩,⟨(R Z3258 u125 125),(R Z7447 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u12 Z769 12),Z4468,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1639,Z5540,Z1639,Z1639⟩,⟨Z2420,Z6869,Z2420,Z2420⟩,⟨Z3458,(R Z7745 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3750,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1017 84),(R Z4946 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5829 u56 56) u120 120),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2658,Z7077,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z322 71),(R Z4084 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1206 u56 56),Z5266,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2021 71),Z6322,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,Z7259,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z503 12),(R Z4315 u91 91),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1485,(R Z5426 u91 91),Z1485,Z1485⟩,⟨(R u108 Z2269 108),Z6741,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3322,Z7503,Z3322,Z3322⟩⟩,⟨⟨Z811,Z4587,Z811,Z811⟩,⟨Z1659,(R (R Z5584 u56 56) u120 120),Z1659,Z1659⟩,⟨(R Z2453 u79 79),Z6895,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3525,Z7826,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3818,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R (R (R Z4976 u56 56) u78 78) u120 120),Z1076,Z1076⟩,⟨(R Z1897 u53 53),Z5868,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u84 Z2707 84),(R Z7118 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4115 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1268 121),(R Z5319 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z2074 100),Z6426,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z3058 121),Z7309,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z620,(R Z4352 u91 91),Z620,Z620⟩,⟨Z1554,(R Z5466 u91 91),Z1554,Z1554⟩,⟨Z2323,Z6763,Z2323,Z2323⟩,⟨Z3372,(R Z7590 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z873,Z4618,Z873,Z873⟩,⟨Z1729,(R (R Z5640 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u108 Z2497 108),Z6926,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z938 u20 20),(R (R Z4682 u56 56) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1757,(R (R Z5771 u56 56) u120 120),Z1757,Z1757⟩,⟨Z2576,Z7025,Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3875,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u118 118),(R (R (R Z5033 u56 56) u78 78) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1957,(R Z6062 u28 28),Z1957,Z1957⟩,⟨(R Z2850 u56 56),(R Z7178 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4247,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1337,(R (R Z5370 u56 56) u120 120),Z1337,Z1337⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6558 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3231,Z7415,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z710 7),Z4416,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1606,(R Z5502 u91 91),Z1606,Z1606⟩,⟨Z2403,Z6823,Z2403,Z2403⟩,⟨Z3437,Z7676,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1005 84),(R (R Z4724 u56 56) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u100 Z1797 100),Z5805,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2629,Z7057,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z302 7),(R Z4059 u78 78),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1992 7),Z6182,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z7221,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z476,Z4284,Z476,Z476⟩,⟨(R u84 Z1435 84),Z5406,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2214 u44 44),Z6710,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3263 u125 125),Z7454,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z773,Z4546,Z773,Z773⟩,⟨Z1644,(R (R Z5556 u56 56) u120 120),Z1644,Z1644⟩,⟨Z2427,Z6882,Z2427,Z2427⟩,⟨Z3491,(R Z7753 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3757,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1021 84),(R (R Z4952 u78 78) u91 91),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u100 Z1857 100),(R (R Z5840 u56 56) u120 120),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2662,Z7089,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z329 71),(R Z4090 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1210,(R (R Z5295 u56 56) u120 120),Z1210,Z1210⟩,⟨Z2030,Z6354,Z2030,Z2030⟩,⟨(R u57 Z3022 57),Z7275,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z4330 u91 91),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R Z1496 u125 125),(R Z5433 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 Z2274 108),Z6749,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3327,(R Z7525 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z825 1),Z4594,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1672 1),(R (R Z5614 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6900,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3550,Z7836,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3824,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u54 Z1086 54),(R Z4982 u78 78),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u117 Z1905 117),Z5974,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2758 117),(R Z7130 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4120 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R Z5325 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z6446,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7326,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z644,(R (R (R Z4360 u56 56) u91 91) u120 120),Z644,Z644⟩,⟨Z1566,(R Z5475 u91 91),Z1566,Z1566⟩,⟨Z2334,(R Z6783 u28 28),Z2334,Z2334⟩,⟨Z3378,(R Z7595 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z4637 u56 56) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1735 u36 36),(R (R Z5650 u56 56) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2504,Z6937,Z2504,Z2504⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,Z4687,Z943,Z943⟩,⟨Z1777,Z5778,Z1777,Z1777⟩,⟨Z2602,Z7040,Z2602,Z2602⟩⟩,⟨⟨Z269,Z3883,Z269,Z269⟩,⟨(R u7 Z1135 7),(R Z5042 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1971 u118 118),Z6110,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u117 Z2864 117),Z7191,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4258,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1352,(R (R Z5379 u56 56) u120 120),Z1352,Z1352⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6602,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3242,Z7421,Z3242,Z3242⟩⟩,⟨⟨(R u7 Z719 7),Z4434,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5511,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2407,(R Z6841 u28 28),Z2407,Z2407⟩,⟨Z3445,Z7712,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1009 84),Z4732,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u100 Z1845 100),(R (R Z5814 u56 56) u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2646,Z7068,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4064 u78 78) u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),Z5229,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1997 7),Z6214,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z7242,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R (R Z4302 u56 56) u120 120),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨Z1461,(R (R Z5416 u56 56) u120 120),Z1461,Z1461⟩,⟨(R u108 Z2223 108),Z6731,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u126 Z3302 126),Z7462,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u12 Z777 12),Z4555,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1651,Z5564,Z1651,Z1651⟩,⟨Z2435,Z6887,Z2435,Z2435⟩,⟨Z3503,(R Z7766 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1046 u53 53),(R (R Z4960 u78 78) u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R Z5850 u56 56) u120 120),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2666,Z7099,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z335 7),(R Z4098 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,(R (R Z5304 u56 56) u120 120),Z1222,Z1222⟩,⟨(R (R Z2055 u36 36) u56 56),Z6374,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u57 Z3032 57),Z7282,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4338 u91 91),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u126 Z1530 126),(R Z5437 u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6754 u28 28),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3339,Z7552,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z843 65),Z4602,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z5624,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2484,Z6917,Z2484,Z2484⟩,Z3566⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3837,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u54 Z1095 54),(R Z4990 u78 78),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1919,(R Z5990 u28 28),Z1919,Z1919⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7135 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4199,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5332,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2097 57),Z6486,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u108 Z3116 108),Z7347,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4366 u91 91),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1577,(R Z5480 u91 91),Z1577,Z1577⟩,⟨(R Z2345 u125 125),Z6787,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3385,Z7615,Z3385,Z3385⟩⟩,⟨⟨(R u84 Z901 84),Z4644,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1740 100),Z5715,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6953,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u91 91),(R (R Z4699 u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1788 u36 36),Z5788,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2611 u118 118),Z7044,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z286,Z3911,Z286,Z286⟩,⟨(R u7 Z1143 7),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1975 u118 118),Z6126,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2876 u120 120),Z7196,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u12 Z443 12),Z4274,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1361,(R (R Z5387 u56 56) u120 120),Z1361,Z1361⟩,⟨Z2187,Z6646,Z2187,Z2187⟩,⟨Z3254,Z7438,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4459 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1634,(R (R Z5518 u56 56) u120 120),Z1634,Z1634⟩,⟨Z2412,Z6850,Z2412,Z2412⟩,⟨Z3451,Z7722,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1013 84),(R Z4938 u78 78),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R (R Z5820 u56 56) u120 120),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2652,Z7073,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z317 7),(R Z4072 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1184,(R (R Z5244 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u71 Z2013 71),Z6294,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7251 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z493,Z4307,Z493,Z493⟩,⟨(R Z1473 u61 61),(R Z5422 u91 91),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2233,Z6737,Z2233,Z2233⟩,⟨Z3317,Z7477,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u79 79),Z4582,(R (R (R Z806 u76 76) u78 78) u79 79),(R (R (R Z806 u76 76) u78 78) u79 79)⟩,⟨Z1655,(R (R Z5574 u56 56) u120 120),Z1655,Z1655⟩,⟨(R Z2449 u79 79),(R Z6891 u28 28),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3519,Z7784,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1056 117),(R Z4966 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1871,(R (R Z5860 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u100 Z2695 100),(R Z7108 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4110 u56 56) u78 78) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),(R Z5313 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2061 100),Z6406,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z3046 121),(R Z7297 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z4343 u91 91),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R u126 Z1541 126),(R Z5442 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2310,Z6758,Z2310,Z2310⟩,⟨Z3353,(R Z7578 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4612 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),Z5632,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2489,Z6921,Z2489,Z2489⟩,Z3574⟩⟩,⟨⟨⟨Z194,Z3858,Z194,Z194⟩,⟨Z1108,(R Z5015 u78 78),Z1108,Z1108⟩,⟨Z1928,Z6010,Z1928,Z1928⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7152,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z386,Z4220,Z386,Z386⟩,⟨Z1317,Z5339,Z1317,Z1317⟩,⟨(R u121 Z2119 121),Z6514,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3202 126),Z7371,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z663,Z4392,Z663,Z663⟩,⟨Z1583,(R Z5488 u91 91),Z1583,Z1583⟩,⟨(R u126 Z2380 126),Z6800,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3422,Z7631,Z3422,Z3422⟩⟩,⟨⟨(R u84 Z905 84),Z4654,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1749 100),(R (R Z5740 u56 56) u120 120),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2547 121),Z6976,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,Z4671,Z917,Z917⟩,⟨(R u100 Z1754 100),Z5759,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u54 Z2566 54),Z7010,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3864,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u118 118),(R (R (R Z5026 u56 56) u78 78) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1951,Z6046,Z1951,Z1951⟩,⟨Z2843,Z7173,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4242 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,(R (R Z5349 u56 56) u120 120),Z1328,Z1328⟩,⟨(R u121 Z2128 121),(R Z6542 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7402,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4411 u56 56) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1603 u79 79),(R Z5497 u91 91),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R Z2396 u78 78),Z6813,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3430,Z7667,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3694,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1001 84),(R (R Z4721 u56 56) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u100 Z1793 100),(R (R Z5799 u56 56) u120 120),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2620,Z7053,Z2620,Z2620⟩⟩,⟨⟨Z296,(R Z4056 u78 78),Z296,Z296⟩,⟨(R u71 Z1158 71),(R Z5208 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1986 7),Z6150,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),(R Z7217 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 Z455 12),Z4280,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R Z1366 u28 28),Z5402,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2210 u44 44),Z6682,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3259 u125 125),(R Z7448 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u12 Z770 12),Z4518,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1640,(R (R Z5548 u56 56) u120 120),Z1640,Z1640⟩,⟨Z2423,Z6871,Z2423,Z2423⟩,⟨Z3469,(R Z7746 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3753,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1018 84),(R (R (R Z4949 u56 56) u78 78) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u100 Z1854 100),(R (R Z5835 u56 56) u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2659,Z7079,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z325 71),(R Z4086 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5274 u56 56) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u71 Z2022 71),Z6330,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3019 57),Z7263,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z519,(R Z4316 u91 91),Z519,Z519⟩,⟨Z1487,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1487,Z1487⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6742,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3323,Z7506,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z814 1),Z4590,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R (R Z5585 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z6896,Z2454,Z2454⟩,⟨Z3545,Z7830,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3821,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R Z4977 u78 78),Z1077,Z1077⟩,⟨Z1899,(R (R Z5872 u56 56) u120 120),Z1899,Z1899⟩,⟨(R u100 (R u84 Z2708 84) 100),Z7119,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4116 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1270 121),(R Z5320 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2080 u120 120),Z6430,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3069 u91 91),Z7314,(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨Z621,(R (R (R Z4357 u56 56) u91 91) u120 120),Z621,Z621⟩,⟨Z1557,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1557,Z1557⟩,⟨Z2325,Z6766,Z2325,Z2325⟩,⟨Z3373,(R Z7591 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z882,Z4620,Z882,Z882⟩,⟨Z1730,Z5642,Z1730,Z1730⟩,⟨(R u108 Z2498 108),Z6932,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3645,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z940 u20 20),(R (R Z4683 u56 56) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1758,Z5773,Z1758,Z1758⟩,⟨(R u54 Z2579 54),Z7037,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z247,Z3880,Z247,Z247⟩,⟨(R Z1128 u118 118),(R Z5036 u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1959,Z6074,Z1959,Z1959⟩,⟨(R Z2851 u53 53),Z7182,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4248,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,Z5374,Z1338,Z1338⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6562 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7416,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4420,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1614,Z1614⟩,⟨Z2404,Z6833,Z2404,Z2404⟩,⟨Z3439,Z7677,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1006 84),(R (R Z4726 u56 56) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u100 Z1799 100),Z5806,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2632,(R Z7058 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z304 7),(R Z4060 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R Z5220 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1993 7),Z6190,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z7224,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z486,Z4286,Z486,Z486⟩,⟨(R u84 Z1438 84),Z5407,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 Z2217 108),Z6713,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u126 Z3291 126),Z7455,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z774,Z4547,Z774,Z774⟩,⟨Z1646,Z5557,Z1646,Z1646⟩,⟨Z2428,Z6884,Z2428,Z2428⟩,⟨Z3498,(R Z7754 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1022 84),(R (R Z4953 u78 78) u91 91),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5841,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2663,Z7090,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z332 71),(R Z4091 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1213 84),Z5296,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2052 u36 36),Z6358,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3029 57),Z7278,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4331 u91 91),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1497 u125 125),(R Z5434 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6751,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3328,(R Z7529 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z827 1),Z4595,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1675 1),Z5615,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6901,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3551,Z7852,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3825,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R Z4985 u78 78),Z1088,Z1088⟩,⟨(R u117 Z1909 117),Z5978,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2761 117),(R Z7131 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z364 71),Z4192,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1282 u91 91),(R Z5326 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2091 57),Z6450,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7332,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4362 u91 91),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1571,(R Z5476 u91 91),Z1571,Z1571⟩,⟨Z2336,Z6784,Z2336,Z2336⟩,⟨Z3380,(R Z7596 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z4638 u56 56) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1736 u36 36),(R (R Z5651 u56 56) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2507,Z6939,Z2507,Z2507⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z944 84),Z4690,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1779,(R (R Z5780 u56 56) u120 120),Z1779,Z1779⟩,⟨(R Z2607 u118 118),Z7041,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨Z270,Z3885,Z270,Z270⟩,⟨(R u7 Z1137 7),(R (R (R Z5044 u56 56) u78 78) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1972,Z6114,Z1972,Z1972⟩,⟨(R u117 Z2865 117),(R Z7192 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z436,Z4260,Z436,Z436⟩,⟨Z1355,Z5380,Z1355,Z1355⟩,⟨(R u108 Z2166 108),Z6622,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3244,Z7428,Z3244,Z3244⟩⟩,⟨⟨(R u7 Z720 7),Z4436,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5512,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2408,(R Z6842 u28 28),Z2408,Z2408⟩,⟨Z3446,Z7718,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨(R u84 Z1010 84),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5815 u56 56) u120 120),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2647,Z7069,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z314 7),(R Z4066 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R (R Z5232 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2007 71),Z6226,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),(R Z7248 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4303 u56 56) u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5417,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2224 108),Z6732,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u126 Z3303 126),Z7468,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z782,Z4562,Z782,Z782⟩,⟨Z1652,(R (R Z5569 u56 56) u120 120),Z1652,Z1652⟩,⟨Z2439,Z6888,Z2439,Z2439⟩,⟨Z3505,Z7770,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1047 u53 53),(R (R (R (R Z4963 u56 56) u78 78) u91 91) u120 120),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u100 Z1863 100),(R (R Z5851 u56 56) u120 120),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2668,Z7101,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z336 7),(R Z4099 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1225 84),(R (R Z5310 u56 56) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2056 u36 36) u56 56),Z6382,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u57 Z3033 57),Z7293,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z4339 u91 91),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R u126 Z1533 126),(R Z5438 u91 91),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6755,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3341,Z7554,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z845 65),Z4604,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z5626,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2485 108),Z6918,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3569⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3840,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1103,(R (R (R Z5009 u56 56) u78 78) u120 120),Z1103,Z1103⟩,⟨Z1924,Z5998,Z1924,Z1924⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7139,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4212,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5333,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2112 121),(R Z6494 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u108 Z3117 108),(R Z7356 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z653,(R Z4368 u91 91),Z653,Z653⟩,⟨Z1578,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1578,Z1578⟩,⟨(R Z2346 u125 125),Z6790,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3386,Z7618,Z3386,Z3386⟩⟩,⟨⟨(R u84 Z902 84),Z4646,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1741 100),(R (R Z5722 u56 56) u120 120),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2541 121),(R Z6961 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z997 84),(R (R Z4700 u56 56) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1789 u36 36),Z5790,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2612 u118 118),Z7046,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨Z289,Z3935,Z289,Z289⟩,⟨(R u7 Z1145 7),(R (R (R Z5055 u56 56) u78 78) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1976 u118 118),(R Z6130 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2940 57),Z7199,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z444 12),Z4275,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R Z1362 u28 28),Z5388,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2189,Z6650,Z2189,Z2189⟩,⟨Z3255,(R Z7444 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z758,Z4462,Z758,Z758⟩,⟨Z1635,Z5519,Z1635,Z1635⟩,⟨Z2413,Z6857,Z2413,Z2413⟩,⟨Z3452,(R Z7735 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1014 84),(R Z4939 u78 78),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u100 Z1850 100),Z5821,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2655,Z7074,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z318 71),(R Z4078 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1196,Z5245,Z1196,Z1196⟩,⟨(R u71 Z2016 71),Z6298,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7254 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u12 Z496 12),Z4308,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1476,(R Z5423 u91 91),Z1476,Z1476⟩,⟨Z2234,(R Z6738 u28 28),Z2234,Z2234⟩,⟨Z3318,Z7478,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u79 79),Z4583,(R (R (R Z807 u76 76) u78 78) u79 79),(R (R (R Z807 u76 76) u78 78) u79 79)⟩,⟨Z1656,Z5576,Z1656,Z1656⟩,⟨(R Z2450 u79 79),Z6892,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3521,Z7785,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z87,Z3795,Z87,Z87⟩,⟨(R u117 Z1058 117),(R Z4969 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1893,(R (R Z5861 u56 56) u120 120),Z1893,Z1893⟩,⟨(R u84 Z2696 84),Z7109,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4111 u56 56) u78 78) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R Z5314 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2067 100),(R Z6410 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z3047 121),Z7300,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z599,(R Z4346 u91 91),Z599,Z599⟩,⟨(R u126 Z1544 126),(R Z5458 u91 91),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6759,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3355,Z7582,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z856 65),Z4614,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1706,(R (R Z5635 u56 56) u120 120),Z1706,Z1706⟩,⟨(R u108 Z2491 108),(R Z6922 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R (R (R Z5018 u56 56) u78 78) u120 120),Z1114,Z1114⟩,⟨Z1931,Z6018,Z1931,Z1931⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7158,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z387,Z4224,Z387,Z387⟩,⟨Z1319,Z5342,Z1319,Z1319⟩,⟨(R u121 Z2121 121),Z6522,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3203 126),Z7377,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z673 u30 30),Z4396,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1588,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1588,Z1588⟩,⟨(R u126 Z2382 126),Z6806,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3424,Z7637,Z3424,Z3424⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z4662 u56 56) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1750 100),Z5741,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2548 121),Z6986,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34673 ok34673)
