import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s37522 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819754097556504628) (lf 7674728336952530599984) (lf 90117)) (node (lf 1351717) (lf 837764094731173932) (lf 1351717) (lf 1351717)) (node (lf 112163810721930) (lf 1117019159881777254) (lf 112163810721930) (lf 112163810721930)) (node (lf 1859763) (lf 765686708141637640) (lf 1859763) (lf 1859763))) (node (node (lf 106507) (lf 1035945568885194763) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 963869282344288308) (lf 1433647) (lf 1433647)) (node (lf 48933972369477) (lf 137998641971220) (lf 48933972369477) (lf 48933972369477)) (node (lf 3260687) (lf 6272586616372495335436) (lf 3260687) (lf 3260687))) (node (node (lf 11879456909) (lf 1116978477548503068) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930791) (lf 1116994970222919738) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232909840411) (lf 1130514568285077542) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211591) (lf 7453367392674450538516) (lf 3211591) (lf 3211591))) (node (node (lf 50029859676187) (lf 13690830920) (lf 50029859676187) (lf 50029859676187)) (node (lf 1597507) (lf 8486529206778466173004) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219110) (lf 1130517869235929162) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424633) (lf 828746998529589274) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1138823) (lf 918834388602028086) (lf 8191264197013148352568) (lf 1138823)) (node (lf 1368103) (lf 9150539918246993887276) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 1103483072902791176) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130791) (lf 8781478916191355863048) (lf 16712130791) (lf 16712130791))) (node (node (lf 112710479126669) (lf 1117015861950873696) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 1026919678201331764) (lf 12819226795) (lf 12819226795)) (node (lf 52232775720983) (lf 1130507970141470742) (lf 52232775720983) (lf 52232775720983)) (node (lf 3440925) (lf 6789167508031340363788) (lf 3440925) (lf 3440925))) (node (node (lf 10403111059) (lf 85770363551772) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 1035930177333149754) (lf 135802505322647) (lf 135802505322647)) (node (lf 105784551419033653416149022) (lf 1130504673351368752) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178833) (lf 6493992586751244533782) (lf 3178833) (lf 3178833))) (node (node (lf 837756402512576650) (lf 13691240524) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55531042086981) (lf 9150593983432754987092) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545429098570) (lf 6493884492663606050824) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 837755296490422283) (lf 7674674287159932289060) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 1409392645) (lf 1035930177937129530) (lf 972891874627551302) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 8486529189186280128556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 1130534357481406472) (lf 7449862223) (lf 7449862223)) (node (lf 8523800687) (lf 8191291192222633558024) (lf 8523800687) (lf 8523800687))) (node (node (lf 385035) (lf 100066027552796) (lf 385035) (lf 385035)) (node (lf 11879686289) (lf 100064014434358) (lf 11879686289) (lf 11879686289)) (node (lf 1108004270019068054) (lf 1130511268944838682) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3326251) (lf 7674755338759085572108) (lf 3326251) (lf 3326251))) (node (node (lf 117110136348821) (lf 100067638165556) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622837) (lf 117654858416200) (lf 16711622837) (lf 16711622837)) (node (lf 15101321433) (lf 1130517868027969592) (lf 15101321433) (lf 15101321433)) (node (lf 3473755) (lf 792716002487304214) (lf 3473755) (lf 3473755))) (node (node (lf 6375596055) (lf 15301640282) (lf 6375596055) (lf 6375596055)) (node (lf 56630151028807) (lf 1026938369899003990) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911055) (lf 8191020976244990836744) (lf 16040911055) (lf 16040911055)) (node (lf 12483387450) (lf 7010591501604692099110) (lf 12483387450) (lf 12483387450)))) (node (node (node (lf 73735) (lf 112157300195339) (lf 73735) (lf 73735)) (node (lf 1351104630041640972) (lf 954862082686779444) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448525) (lf 1130534357749841932) (lf 14027448525) (lf 14027448525)) (node (lf 3350935) (lf 7969660049559096819724) (lf 3350935) (lf 3350935))) (node (node (lf 1302663) (lf 9150359765465805717532) (lf 1302663) (lf 1302663)) (node (lf 31339638579237) (lf 1008906378532306998) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526426865737) (lf 1130514568150859812) (lf 66526426865737) (lf 66526426865737)) (node (lf 3359035) (lf 7231862348601457147924) (lf 3359035) (lf 3359035))) (node (node (lf 963870385950048390) (lf 117659958689846) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638576148511) (lf 136347898544200) (lf 34638576148511) (lf 34638576148511)) (node (lf 195719848542276) (lf 138001863196740) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391851) (lf 909809593067552790) (lf 3391851) (lf 3391851))) (node (node (lf 1843357) (lf 1032298) (lf 1843357) (lf 1843357)) (node (lf 48933166948361) (lf 8486529217773582450784) (lf 48933166948361) (lf 48933166948361)) (node (lf 811059) (lf 6493992579054663139336) (lf 811059) (lf 811059)) (node (lf 868359) (lf 7231916403891613597738) (lf 868359) (lf 868359))))) (node (node (node (node (lf 155659) (lf 954862086377865268) (lf 8781623053369664536624) (lf 155659)) (node (lf 125905692565667) (lf 918828887084433452) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921869) (lf 1103463281693196296) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007269) (lf 7231916385199915925512) (lf 2007269) (lf 2007269))) (node (node (lf 1155211) (lf 123154631229530) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 9150548929844295155764) (lf 7449485359) (lf 7449485359)) (node (lf 1531270608053633044) (lf 1103500665894404116) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211543) (lf 6272631652368769122316) (lf 3211543) (lf 3211543))) (node (node (lf 14026940553) (lf 8412670146501176623132) (lf 14026940553) (lf 14026940553)) (node (lf 34638307581975) (lf 918836585679126586) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 1130525563401519142) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3342663) (lf 936830091722801172) (lf 3342663) (lf 3342663))) (node (node (lf 50031738740763) (lf 15033172040) (lf 50031738740763) (lf 50031738740763)) (node (lf 5570617411) (lf 1035940072937799756) (lf 5570617411) (lf 5570617411)) (node (lf 16040911015) (lf 1103500669920936016) (lf 16040911015) (lf 16040911015)) (node (lf 3187075) (lf 6789149506826970382372) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 1008906378532012043) (lf 8191327247407931654200) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 8412679162496524402732) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062962225558880396) (lf 1103489669972656136) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577781943) (lf 7453367386077380771848) (lf 16577781943) (lf 16577781943))) (node (node (lf 112711552835717) (lf 1117018060974129252) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 1116991671688314932) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 137998776188950) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195173) (lf 7231916387398939181068) (lf 3195173) (lf 3195173))) (node (node (lf 14161240211) (lf 102266124582956) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 963882476215304264) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025162911) (lf 1130514568956166192) (lf 123710025162911) (lf 123710025162911)) (node (lf 3375445) (lf 7969732112650693017622) (lf 3375445) (lf 3375445))) (node (node (lf 1279038238836817932) (lf 125358553464916) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907840311491) (lf 116556689129556) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941733) (lf 7453115184498247565320) (lf 1941733) (lf 1941733)) (node (lf 1116978477548142599) (lf 7674728330355460833316) (lf 1116978477548142599) (lf 1116978477548142599)))) (node (node (node (lf 4630814725) (lf 102263910547514) (lf 1071978764487606342) (lf 4630814725)) (node (lf 102816082665643) (lf 1116987273641803820) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 1130488178260787212) (lf 14966972619) (lf 14966972619)) (node (lf 69826438225983) (lf 5534689831825006821388) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 385055) (lf 117658213859356) (lf 385055) (lf 385055)) (node (lf 3959857203) (lf 8486421108292781178934) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 1130522264061280282) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178801) (lf 5682272796012252938260) (lf 3178801) (lf 3178801))) (node (node (lf 954862087519248530) (lf 117659824472116) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638576050203) (lf 136347495645256) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 1103512762938409016) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 7231952421693516349462) (lf 3318163) (lf 3318163))) (node (node (lf 1564831) (lf 1032282) (lf 1564831) (lf 1564831)) (node (lf 98531217785703672605851654) (lf 117656200757334) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960177) (lf 6493929528659879837704) (lf 16040960177) (lf 16040960177)) (node (lf 14228185172) (lf 7674674288259443916838) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 1122439) (lf 963886874261880843) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 98964502806580) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206673) (lf 1103472078591655956) (lf 15101206673) (lf 15101206673)) (node (lf 3227913) (lf 6051207673089068548108) (lf 3227913) (lf 3227913))) (node (node (lf 1695903) (lf 810733700873879580) (lf 1695903) (lf 1695903)) (node (lf 1387137825643986964) (lf 1008906379203444790) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8120967257) (lf 1103503965503078436) (lf 8120967257) (lf 8120967257)) (node (lf 3506491) (lf 7969741118750436147220) (lf 3506491) (lf 3506491))) (node (node (lf 3825393685) (lf 126456051843126) (lf 3825393685) (lf 3825393685)) (node (lf 11732696719070564040734) (lf 954875279644983372) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 195719848296484) (lf 1130522266879852612) (lf 195719848296484) (lf 195719848296484)) (node (lf 3285391) (lf 7674755344256643710998) (lf 3285391) (lf 3285391))) (node (node (lf 2617548835) (lf 7896017206044386557996) (lf 2617548835) (lf 2617548835)) (node (lf 50032947060803) (lf 1035951066711900256) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056437) (lf 7674584199774221926408) (lf 2056437) (lf 2056437)) (node (lf 16644104312) (lf 7674674290458467172394) (lf 16644104312) (lf 16644104312))))) (node (node (node (node (lf 548883) (lf 98965375369268) (lf 7674728341350577111096) (lf 548883)) (node (lf 125905692565637) (lf 94566456295468) (lf 125905692565637) (lf 125905692565637)) (node (lf 12248998395249496195084) (lf 1130488177992351752) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523817079) (lf 7969786148149640167432) (lf 8523817079) (lf 8523817079))) (node (node (lf 1155085) (lf 7114276875) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 98963160776756) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 1130534358286712852) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326231) (lf 738667309400621068) (lf 3326231) (lf 3326231))) (node (node (lf 1204243) (lf 85769021243420) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 963872583295090746) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825498701911) (lf 1130507971483648042) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195211) (lf 7969930269934786052116) (lf 3195211) (lf 3195211))) (node (node (lf 85232590957989897477251082) (lf 16643981384) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235326147) (lf 963886874530332756) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846502) (lf 1130534362313244752) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473791) (lf 7453250307880231714852) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1597587) (lf 100064887291958) (lf 936856480001867844) (lf 1597587)) (node (lf 819750800901554310) (lf 1008900880974168108) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465223) (lf 1103492968507588616) (lf 5436465223) (lf 5436465223)) (node (lf 1693419988264353848) (lf 8781532959386884407304) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 7527046280383705464964) (lf 126452293746699) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1369121227842879504) (lf 837769592289312822) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 119311441748119) (lf 1130525562327777302) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227943) (lf 7453313345080875483148) (lf 3227943) (lf 3227943))) (node (node (lf 5704491029) (lf 117659287601196) (lf 5704491029) (lf 5704491029)) (node (lf 1515577) (lf 1117004865827602504) (lf 1515577) (lf 1515577)) (node (lf 123160269275294) (lf 1130525564072607792) (lf 123160269275294) (lf 123160269275294)) (node (lf 3490133) (lf 747680006213517334) (lf 3490133) (lf 3490133))) (node (node (lf 86322065875085) (lf 14228111444) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311429) (lf 1117010363385856086) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676909) (lf 6051198663690790535176) (lf 15906676909) (lf 15906676909)) (node (lf 11543085067) (lf 972867685371658276) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 13221568645) (lf 123154362794056) (lf 8781650092559614853200) (lf 13221568645)) (node (lf 837764100167843978) (lf 8264961099116549947444) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1712209) (lf 1130500272888872972) (lf 1712209) (lf 1712209)) (node (lf 991329) (lf 6272559594774731063308) (lf 991329) (lf 991329))) (node (node (lf 1187979) (lf 10469851164) (lf 1187979) (lf 1187979)) (node (lf 12148170915) (lf 8265096208204882935862) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348809) (lf 1130496975964553252) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326257) (lf 7010438369321756573716) (lf 3326257) (lf 3326257))) (node (node (lf 1237015) (lf 126455917625396) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 1117015860944044104) (lf 105015911276715) (lf 105015911276715)) (node (lf 7181492323) (lf 138001460543550) (lf 7181492323) (lf 7181492323)) (node (lf 3424613) (lf 8191183113528157863958) (lf 3424613) (lf 3424613))) (node (node (lf 14966579355) (lf 136354475212896) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 1117015860944044122) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941713) (lf 7674521149379438624776) (lf 1941713) (lf 1941713)) (node (lf 1138778) (lf 882796791127900198) (lf 1138778) (lf 1138778)))) (node (node (node (lf 4899020805) (lf 1117009265149542484) (lf 4899020805) (lf 4899020805)) (node (lf 130304007577765) (lf 8486421107193269551156) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107603027) (lf 1103478675661520916) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 7231799293808627335180) (lf 3195149) (lf 3195149))) (node (node (lf 1140957193) (lf 7822239228152575868956) (lf 1140957193) (lf 1140957193)) (node (lf 99517816152213) (lf 1035927976967716918) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930391) (lf 1103478676869480486) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244351) (lf 7231952420594004721684) (lf 3244351) (lf 3244351))) (node (node (lf 5973155863) (lf 12482838586) (lf 5973155863) (lf 5973155863)) (node (lf 12819292335) (lf 1008918473160212556) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 138002265882694) (lf 15906676933) (lf 15906676933)) (node (lf 3359091) (lf 8191327228716233981974) (lf 3359091) (lf 3359091))) (node (node (lf 11476967587) (lf 8486313016404165951532) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 123153758896224) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056439) (lf 7231871349203642138632) (lf 2056439) (lf 2056439)) (node (lf 1032203) (lf 7674728333653995716650) (lf 1032203) (lf 1032203))))) (node (node (node (node (lf 1138821) (lf 837769590141796363) (lf 936849882932101176) (lf 1138821)) (node (lf 1026915284114751620) (lf 8486421102795223040044) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082829) (lf 1130494775062216712) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800663) (lf 7453313342881852227592) (lf 8523800663) (lf 8523800663))) (node (node (lf 81000834017446539126980612) (lf 9060728922) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 1008905279691817012) (lf 11879702695) (lf 11879702695)) (node (lf 1098995421161226388) (lf 1130496975025029142) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3277083) (lf 8191093036038052151308) (lf 3277083) (lf 3277083))) (node (node (lf 10134659219) (lf 9150611967044938924060) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 102263037837370) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364451415) (lf 1130517867088445482) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342667) (lf 7010456384819777716246) (lf 3342667) (lf 3342667))) (node (node (lf 6862900449933387776138) (lf 125358016593996) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1613893) (lf 1008922871206723668) (lf 1613893) (lf 1613893)) (node (lf 2040037) (lf 5460866824533992112136) (lf 2040037) (lf 2040037)) (node (lf 810733703893778460) (lf 7231916400593078714404) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 872488965) (lf 963872580610506763) (lf 7969930296323065118788) (lf 872488965)) (node (lf 8486322024707295297670) (lf 8412724198492798189612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 1103500665089097736) (lf 6375989323) (lf 6375989323)) (node (lf 2056379) (lf 999873890375745544) (lf 2056379) (lf 2056379))) (node (node (lf 253969) (lf 136347898544139) (lf 253969) (lf 253969)) (node (lf 11879702701) (lf 837769594705231926) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068439) (lf 1130496975293464602) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162411) (lf 7674728317161321299980) (lf 3162411) (lf 3162411))) (node (node (lf 117108525670547) (lf 126455380754476) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639541) (lf 1117009263874179144) (lf 8120639541) (lf 8120639541)) (node (lf 53332690018385) (lf 134702523007032) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490135) (lf 7231889371298733047830) (lf 3490135) (lf 3490135))) (node (node (lf 2080595991) (lf 14362165334) (lf 2080595991) (lf 2080595991)) (node (lf 1026932878448541828) (lf 1008923971389489238) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61030076833871) (lf 7231790284410349322248) (lf 61030076833871) (lf 61030076833871)) (node (lf 12080734260) (lf 8191291207615796346916) (lf 12080734260) (lf 12080734260)))) (node (node (node (lf 11074183301) (lf 963882479503720524) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 819754096684089396) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396576851988690042896) (lf 1130514566540247052) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3227907) (lf 7231790286609372577804) (lf 3227907) (lf 3227907))) (node (node (lf 1695889) (lf 7527046286976412385308) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 963870381855916086) (lf 12282388627) (lf 12282388627)) (node (lf 8120901719) (lf 1130507971080994852) (lf 8120901719) (lf 8120901719)) (node (lf 3473717) (lf 7969669061156398088212) (lf 3473717) (lf 3473717))) (node (node (lf 118209782145171) (lf 102266795671606) (lf 118209782145171) (lf 118209782145171)) (node (lf 1126004372998013082) (lf 125352782102600) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15504007363) (lf 1130522266477199422) (lf 15504007363) (lf 15504007363)) (node (lf 3408231) (lf 882787995034877974) (lf 3408231) (lf 3408231))) (node (node (lf 1302685) (lf 15301853284) (lf 1302685) (lf 1302685)) (node (lf 44535120453641) (lf 126450951569498) (lf 44535120453641) (lf 44535120453641)) (node (lf 974947) (lf 7231817306008113594376) (lf 974947) (lf 974947)) (node (lf 15301640203) (lf 972868784883286054) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 79174032212100) (lf 117657073041494) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062946280693907620) (lf 8265096207105371308084) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916691) (lf 1103486372243030036) (lf 14295916691) (lf 14295916691)) (node (lf 3326221) (lf 7969669056758351577100) (lf 3326221) (lf 3326221))) (node (node (lf 5435957257) (lf 837755301054070812) (lf 5435957257) (lf 5435957257)) (node (lf 9002839869819446395028) (lf 918836583665827898) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136354006221012) (lf 1130507971215212582) (lf 136354006221012) (lf 136354006221012)) (node (lf 3547567) (lf 8191183112428646236180) (lf 3547567) (lf 3547567))) (node (node (lf 5973155849) (lf 126456320278586) (lf 5973155849) (lf 5973155849)) (node (lf 1564857) (lf 8486511192379956658252) (lf 1564857) (lf 1564857)) (node (lf 9003074083391570215076) (lf 138003205521478) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506547) (lf 6272640667264605274138) (lf 3506547) (lf 3506547))) (node (node (lf 12013854883) (lf 8264961094718503436332) (lf 12013854883) (lf 12013854883)) (node (lf 113813212455107) (lf 1117018059967381604) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056419) (lf 7969741112153366380552) (lf 2056419) (lf 2056419)) (node (lf 918828887084204043) (lf 7231952435987167510576) (lf 918828887084204043) (lf 918828887084204043)))))) (node (node (node (node (node (lf 155653) (lf 98960878764043) (lf 936845484885590064) (lf 155653)) (node (lf 55528894341157) (lf 837764095804915756) (lf 55528894341157) (lf 55528894341157)) (node (lf 113263322349706) (lf 136347898544234) (lf 113263322349706) (lf 113263322349706)) (node (lf 1728691) (lf 7674611221371986198536) (lf 1728691) (lf 1728691))) (node (node (lf 221195) (lf 117656804900950) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 8265105214304626065460) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 1130514567077117972) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293455) (lf 6493947545257412608012) (lf 3293455) (lf 3293455))) (node (node (lf 14026940557) (lf 85770363273244) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930775) (lf 102263037689914) (lf 34638441930775) (lf 34638441930775)) (node (lf 1558297154224275530) (lf 1103496269055787046) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227975) (lf 7674728321559367811092) (lf 3227975) (lf 3227975))) (node (node (lf 50029725442067) (lf 14227767368) (lf 50029725442067) (lf 50029725442067)) (node (lf 4765294659) (lf 1026932872340865100) (lf 4765294659) (lf 4765294659)) (node (lf 16040911075) (lf 1130522267282505802) (lf 16040911075) (lf 16040911075)) (node (lf 3449251) (lf 7674674281662374150170) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204359) (lf 954863182198259723) (lf 7969930289725995352120) (lf 1204359)) (node (lf 10846928735012479320070) (lf 954857687458938924) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1062963875027697860) (lf 1130504670667014152) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16712130775) (lf 855758700689211400) (lf 16712130775) (lf 16712130775))) (node (node (lf 112711552868493) (lf 1117015860944044043) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 1026919679543509044) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 1103489670912180246) (lf 48934106488855) (lf 48934106488855)) (node (lf 3490077) (lf 7453250294686092181516) (lf 3490077) (lf 3490077))) (node (node (lf 12013723795) (lf 1116978477951549468) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 102263037968442) (lf 135801968320663) (lf 135801968320663)) (node (lf 105785658228184424664121374) (lf 1130507971886301232) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211601) (lf 6789140491931134230550) (lf 3211601) (lf 3211601))) (node (node (lf 1286173) (lf 117661971955796) (lf 1286173) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 1008922873220038740) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1630363545429098538) (lf 6789032397843495747592) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 954848891969896476) (lf 7231979450987862016036) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 2483134469) (lf 102263910383674) (lf 999913472794427462) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 9150611975841031946284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 1103463281961631756) (lf 14027448523) (lf 14027448523)) (node (lf 8523735135) (lf 8781587002582412951560) (lf 8523735135) (lf 8523735135))) (node (node (lf 647179) (lf 102265050841116) (lf 647179) (lf 647179)) (node (lf 1450129) (lf 7822338321638029361206) (lf 1450129) (lf 1450129)) (node (lf 1108007568621101206) (lf 137999044624410) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3375405) (lf 8781559983183671934988) (lf 3375405) (lf 3375405))) (node (node (lf 117110136283269) (lf 12080185396) (lf 117110136283269) (lf 117110136283269)) (node (lf 136351858475188) (lf 1117010363385823304) (lf 136351858475188) (lf 136351858475188)) (node (lf 15101321425) (lf 1103500668310323256) (lf 15101321425) (lf 15101321425)) (node (lf 3490139) (lf 7453277321781414592534) (lf 3490139) (lf 3490139))) (node (node (lf 6375858207) (lf 15435874394) (lf 6375858207) (lf 6375858207)) (node (lf 56630687899719) (lf 1026938371241181270) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911023) (lf 8781316786604770230280) (lf 16040911023) (lf 16040911023)) (node (lf 1105992) (lf 7231952430489609371686) (lf 1105992) (lf 1105992)))) (node (node (node (lf 188423) (lf 1117004866834595916) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 1008905279020531764) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206735) (lf 1130485979774369812) (lf 15101206735) (lf 15101206735)) (node (lf 3449251) (lf 8191020978444014092300) (lf 3449251) (lf 3449251))) (node (node (lf 1433735) (lf 774704906270769180) (lf 1433735) (lf 1433735)) (node (lf 31339638464533) (lf 1035927976699183158) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385289) (lf 1103496268921569316) (lf 5973385289) (lf 5973385289)) (node (lf 3391803) (lf 7969732111551181389844) (lf 3391803) (lf 3391803))) (node (node (lf 963870386419851398) (lf 12214550582) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 69823216705591) (lf 8265096220299510841420) (lf 69823216705591) (lf 69823216705591)) (node (lf 195719848542244) (lf 1103496271069052996) (lf 195719848542244) (lf 195719848542244)) (node (lf 3441003) (lf 936831191234428950) (lf 3441003) (lf 3441003))) (node (node (lf 1843345) (lf 16644030584) (lf 1843345) (lf 1843345)) (node (lf 48933703852041) (lf 1026943867457142880) (lf 48933703852041) (lf 48933703852041)) (node (lf 679987) (lf 6789140484234552836104) (lf 679987) (lf 679987)) (node (lf 1106026) (lf 7969786166841337839658) (lf 1106026) (lf 1106026))))) (node (node (node (node (lf 286731) (lf 963869282075574283) (lf 8781650074967428808752) (lf 286731)) (node (lf 125906229436579) (lf 954857684640268332) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336231399437) (lf 1130484879457419272) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007253) (lf 792708305905909768) (lf 2007253) (lf 2007253))) (node (node (lf 1269899) (lf 125351037190155) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 963869284760207412) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522401300) (lf 1130522263658627092) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3227927) (lf 6789140486433576091660) (lf 3227927) (lf 3227927))) (node (node (lf 1450129) (lf 9150539909450900865052) (lf 1450129) (lf 1450129)) (node (lf 65424633159703) (lf 9150503897146556252218) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 1130534359494672422) (lf 1826911) (lf 1826911)) (node (lf 3457353) (lf 972858889278636052) (lf 3457353) (lf 3457353))) (node (node (lf 50031738707987) (lf 15301640264) (lf 50031738707987) (lf 50031738707987)) (node (lf 6644359235) (lf 1117004865827848268) (lf 6644359235) (lf 6644359235)) (node (lf 16577781927) (lf 1130522267685158992) (lf 16577781927) (lf 16577781927)) (node (lf 3219847) (lf 7231871364596804927524) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 1008906381418037302) (lf 8781650079365475319864) (lf 1335435)) (node (lf 127005338427555) (lf 963864885371519020) (lf 127005338427555) (lf 127005338427555)) (node (lf 1062963875027648652) (lf 1130511267736879112) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16577650871) (lf 7674728314962298044424) (lf 16577650871) (lf 16577650871))) (node (node (lf 112711552966797) (lf 1117018061242564708) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959783715651750) (lf 98964503085108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151174) (lf 1130514567211335702) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227941) (lf 7674638245168773726220) (lf 3227941) (lf 3227941))) (node (node (lf 7748434236364146507923) (lf 11543314476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 112156226453576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269340878) (lf 1103496269726875696) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391829) (lf 8191093041535610290198) (lf 3391829) (lf 3391829))) (node (node (lf 156132597465100) (lf 126458065109076) (lf 156132597465100) (lf 156132597465100)) (node (lf 125908377182403) (lf 1117009264277127252) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941709) (lf 7674476113383164837896) (lf 1941709) (lf 1941709)) (node (lf 1116978478823964700) (lf 8191237164420267802660) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 9463472261) (lf 116553870278667) (lf 8191291228506517274698) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 94566456573996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 1130493675819008012) (lf 16040714443) (lf 16040714443)) (node (lf 14093884494345342271550) (lf 5682263784414951669772) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 647199) (lf 10469720092) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 918834386655871030) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603593) (lf 1130525562596212762) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211569) (lf 6051207677487115059220) (lf 3211569) (lf 3211569))) (node (node (lf 954862087049461892) (lf 12080332852) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414164371814629418) (lf 8456454216) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6913040483) (lf 1130534360702631992) (lf 6913040483) (lf 6913040483)) (node (lf 3514795) (lf 828744799506333718) (lf 3514795) (lf 3514795))) (node (node (lf 1826975) (lf 125359358771296) (lf 1826975) (lf 1826975)) (node (lf 98531217821732469624815622) (lf 1117010363788755030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958097) (lf 6789077433839769534472) (lf 1958097) (lf 1958097)) (node (lf 14228217940) (lf 7969822193439333613606) (lf 14228217940) (lf 14228217940)))) (node (node (node (lf 1237127) (lf 116554273030155) (lf 1237127) (lf 1237127)) (node (lf 130303739125925) (lf 7896125296833490157620) (lf 130303739125925) (lf 130303739125925)) (node (lf 1008921229322190992) (lf 1130493676355878932) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293449) (lf 6272568601973985820684) (lf 3293449) (lf 3293449))) (node (node (lf 1695919) (lf 8412526031313100505116) (lf 1695919) (lf 1695919)) (node (lf 1387139475112755220) (lf 9150593966940080570422) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 8120901705) (lf 1130525563267301412) (lf 8120901705) (lf 8120901705)) (node (lf 3522875) (lf 6494019607249497178132) (lf 3522875) (lf 3522875))) (node (node (lf 5972877333) (lf 12214681654) (lf 5972877333) (lf 5972877333)) (node (lf 96114251522628260181950494) (lf 8265105227498765598796) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789637) (lf 1103503967650562116) (lf 15369789637) (lf 15369789637)) (node (lf 3309935) (lf 8191264178321450680342) (lf 3309935) (lf 3309935))) (node (node (lf 2885984291) (lf 810742496966901804) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 9150621011627589025888) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007267) (lf 7969732104954111623176) (lf 2007267) (lf 2007267)) (node (lf 16643981323) (lf 8191183124523274141738) (lf 16643981323) (lf 16643981323))))) (node (node (node (node (lf 548899) (lf 1008905281906409524) (lf 7969876246530466807864) (lf 548899)) (node (lf 125906229436549) (lf 918828888023990316) (lf 125906229436549) (lf 125906229436549)) (node (lf 1495239061920104460) (lf 1103472077786349576) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121147479) (lf 8781442887394336833544) (lf 8121147479) (lf 8121147479))) (node (node (lf 42334217805837) (lf 9329000538) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 98964502954036) (lf 7449468967) (lf 7449468967)) (node (lf 1098997070630109380) (lf 1130488178931875862) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3408153) (lf 7453223273088327909388) (lf 3408153) (lf 3408153))) (node (node (lf 1543675923) (lf 1116978477548650524) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 1008908577555562554) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690001951) (lf 1130511270018580522) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244363) (lf 8191291198819703324692) (lf 3244363) (lf 3244363))) (node (node (lf 85232590957989897410068490) (lf 1032264) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 8265105231896812109908) (lf 14161633475) (lf 14161633475)) (node (lf 1892581) (lf 1103503968992739416) (lf 1892581) (lf 1892581)) (node (lf 100064618266635) (lf 7674611236765148987428) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1597603) (lf 102259413696523) (lf 972885277557702724) (lf 1597603)) (node (lf 1035923583015338118) (lf 1035922479141044268) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 1130514566271811592) (lf 6376005711) (lf 6376005711)) (node (lf 16712130777) (lf 909801896486158344) (lf 16712130777) (lf 16712130777))) (node (node (lf 7527046286980976582794) (lf 136348502524010) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1369121227842879504) (lf 8486340043499488362550) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 122610110881943) (lf 1130534358420930582) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260711) (lf 7674674273965792755724) (lf 3260711) (lf 3260711))) (node (node (lf 5704687637) (lf 11543461932) (lf 5704687637) (lf 5704687637)) (node (lf 3825655861) (lf 112158642372680) (lf 3825655861) (lf 3825655861)) (node (lf 1008928926440472734) (lf 1130534360165761072) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3539285) (lf 7674593214670058078230) (lf 3539285) (lf 3539285))) (node (node (lf 10537312397) (lf 14362034262) (lf 10537312397) (lf 10537312397)) (node (lf 125908377182341) (lf 117656200626262) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906480301) (lf 6124985639985762959368) (lf 15906480301) (lf 15906480301)) (node (lf 11543863340) (lf 999889283538534436) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 10000375941) (lf 9060728904) (lf 10000375941) (lf 10000375941)) (node (lf 837765199679471754) (lf 8412535051706494795828) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523156041) (lf 1130504670935449612) (lf 44535523156041) (lf 44535523156041)) (node (lf 3162371) (lf 6493920523659648335884) (lf 3162371) (lf 3162371))) (node (node (lf 1187975) (lf 136349911810076) (lf 1187975) (lf 1187975)) (node (lf 12148170899) (lf 8412670160794827784246) (lf 12148170899) (lf 12148170899)) (node (lf 6510288983) (lf 1130500274499485732) (lf 6510288983) (lf 6510288983)) (node (lf 3375413) (lf 7231799298206673846292) (lf 3375413) (lf 3375413))) (node (node (lf 5838725143) (lf 12080463924) (lf 5838725143) (lf 5838725143)) (node (lf 105015911211163) (lf 123153758814280) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504023779) (lf 1130514569895690302) (lf 15504023779) (lf 15504023779)) (node (lf 3457381) (lf 855766397270605846) (lf 3457381) (lf 3457381))) (node (node (lf 12819095703) (lf 15033417824) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 123153758814298) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941681) (lf 7969669054559328321544) (lf 1941681) (lf 1941681)) (node (lf 15033491552) (lf 7674728331454972461094) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 4899086345) (lf 116556688949259) (lf 4899086345) (lf 4899086345)) (node (lf 130304007577741) (lf 918833287144243252) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 1130500273425743892) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 675616914617319436) (lf 3244301) (lf 3244301))) (node (node (lf 3288473613) (lf 9150404801462079504412) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 1035927978309894198) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930389) (lf 1130500274633703462) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277119) (lf 828743699994705940) (lf 3277119) (lf 3277119))) (node (node (lf 3825377289) (lf 116560715481146) (lf 3825377289) (lf 3825377289)) (node (lf 12819292319) (lf 1117004865827717196) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 134704133701702) (lf 15906676901) (lf 15906676901)) (node (lf 3391859) (lf 6272631660065350516762) (lf 3391859) (lf 3391859))) (node (node (lf 12013838499) (lf 9150395803058917769260) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 1117015861346893920) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 747672309632122888) (lf 2023651) (lf 2023651)) (node (lf 1138814) (lf 8781532978078582079530) (lf 1138814) (lf 1138814))))) (node (node (node (node (lf 1204357) (lf 837769595577647158) (lf 972878680487936056) (lf 1204357)) (node (lf 1026919682161262724) (lf 9150503889449974857772) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130305886871749) (lf 1130496974085505032) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523800631) (lf 7674674271766769500168) (lf 8523800631) (lf 8523800631))) (node (node (lf 81000834017453136398098442) (lf 9329164378) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819243183) (lf 9150593965840568942644) (lf 12819243183) (lf 12819243183)) (node (lf 1098997070629994644) (lf 1130500273559961622) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3293467) (lf 8781388846397831544844) (lf 3293467) (lf 3293467))) (node (node (lf 10403094675) (lf 1026906485403975708) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 1008908579568877626) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451407) (lf 1130522265135022122) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440973) (lf 693636810684973078) (lf 3440973) (lf 3440973))) (node (node (lf 711654513434574986) (lf 126457528238156) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 46734412161093) (lf 116556688998484) (lf 46734412161093) (lf 46734412161093)) (node (lf 16644882660) (lf 6051162634893771505672) (lf 16644882660) (lf 16644882660)) (node (lf 810733698323546123) (lf 7674638258362913259556) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 1409359877) (lf 102263641817146) (lf 8191291225207982391364) (lf 1409359877)) (node (lf 1400875) (lf 1008900881645305900) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 1130522262853320712) (lf 7449731147) (lf 7449731147)) (node (lf 2056429) (lf 1071931485487415304) (lf 2056429) (lf 2056429))) (node (node (lf 385041) (lf 136348771008632) (lf 385041) (lf 385041)) (node (lf 1450159) (lf 918834384642572342) (lf 1450159) (lf 1450159)) (node (lf 1108007568621101266) (lf 1130500273828397082) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3195179) (lf 8781532961585907662860) (lf 3195179) (lf 3195179))) (node (node (lf 117110136283283) (lf 11543593004) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639157) (lf 116556688949320) (lf 12416639157) (lf 12416639157)) (node (lf 6510338137) (lf 138001057890360) (lf 6510338137) (lf 6510338137)) (node (lf 3359067) (lf 765694404723032086) (lf 3359067) (lf 3359067))) (node (node (lf 4228112411) (lf 136353804124246) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276495052932) (lf 9150593984532266614870) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826438324303) (lf 666607516339306504) (lf 69826438324303) (lf 69826438324303)) (node (lf 12214919222) (lf 8781650068370359042084) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 13221666949) (lf 112156226453515) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 9150422829054728552500) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502292496) (lf 1130517865075179532) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3252619) (lf 666609715362562060) (lf 3252619) (lf 3252619))) (node (node (lf 1302667) (lf 7822194192156302082076) (lf 1302667) (lf 1302667)) (node (lf 12550824099) (lf 8265105215404137693238) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 1103489671851704356) (lf 53332287332425) (lf 53332287332425)) (node (lf 3506485) (lf 6125012668180596998164) (lf 3506485) (lf 3506485))) (node (node (lf 118209782210711) (lf 12214403126) (lf 118209782210711) (lf 118209782210711)) (node (lf 1126002723126591642) (lf 126452293746760) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15504007331) (lf 1130525565012131902) (lf 15504007331) (lf 15504007331)) (node (lf 3424615) (lf 7453367393773962166294) (lf 3424615) (lf 3424615))) (node (node (lf 1843359) (lf 136354877866086) (lf 1843359) (lf 1843359)) (node (lf 48933166964745) (lf 126452293746778) (lf 48933166964745) (lf 48933166964745)) (node (lf 974931) (lf 693629114103578632) (lf 974931) (lf 974931)) (node (lf 15301959780) (lf 999890383050162214) (lf 15301959780) (lf 15301959780)))) (node (node (node (lf 79174032212100) (lf 1008923973335646294) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062946280693907596) (lf 8412670159695316156468) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134467) (lf 1130507970007253012) (lf 14430134467) (lf 14430134467)) (node (lf 3162383) (lf 8191029985643268849676) (lf 3162383) (lf 3162383))) (node (node (lf 5436219409) (lf 918820090991411228) (lf 5436219409) (lf 5436219409)) (node (lf 1098977826827436180) (lf 102260621770810) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136354476007638) (lf 1130511269750145062) (lf 136354476007638) (lf 136354476007638)) (node (lf 3178821) (lf 8781478922788425629716) (lf 3178821) (lf 3178821))) (node (node (lf 1261056277933637652) (lf 12483117114) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1564849) (lf 1008918473831350348) (lf 1564849) (lf 1564849)) (node (lf 1892455) (lf 134705073340486) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 6789149501329412243482) (lf 3252619) (lf 3252619))) (node (node (lf 15235080355) (lf 819749698637578284) (lf 15235080355) (lf 15235080355)) (node (lf 927853687049044106) (lf 125352782151780) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 8781397851398063046664) (lf 2056403) (lf 2056403)) (node (lf 1116987274648551468) (lf 7674674293757002055728) (lf 1116987274648551468) (lf 1116987274648551468)))))) (node (node (node (node (node (lf 286725) (lf 954862086109429812) (lf 972874282441424944) (lf 286725)) (node (lf 10773132750418740527108) (lf 9150422824656682041388) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1679437) (lf 1103458883646619656) (lf 1679437) (lf 1679437)) (node (lf 9224480056518695862450) (lf 8781415865796572561416) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 352267) (lf 117656200593419) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 8486466143189543338036) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522516036) (lf 1103496267847827476) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3326223) (lf 6789095450437302304780) (lf 3326223) (lf 3326223))) (node (node (lf 1187977) (lf 9150503880653881835548) (lf 1187977) (lf 1187977)) (node (lf 31339772698647) (lf 918836584605384762) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558297154224275482) (lf 1130517866820010022) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260743) (lf 7969876226739257507860) (lf 3260743) (lf 3260743))) (node (node (lf 50031738724379) (lf 14362001480) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 9150611993433217990732) (lf 5033730115) (lf 5033730115)) (node (lf 15504007335) (lf 1130525565817438282) (lf 15504007335) (lf 15504007335)) (node (lf 3473785) (lf 8191210137324945391642) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1335431) (lf 100061598367755) (lf 8191291218610912624696) (lf 1335431)) (node (lf 10847144907794593103878) (lf 963864884297777196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 936861435992506508) (lf 1103486371437723656) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712130743) (lf 7969849198544423469064) (lf 16712130743) (lf 16712130743))) (node (node (lf 95118293049477) (lf 123153758814219) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 1035926877456089140) (lf 12819226791) (lf 12819226791)) (node (lf 52232641470535) (lf 1130511268676403222) (lf 52232641470535) (lf 52232641470535)) (node (lf 3522845) (lf 7969759128750899150860) (lf 3522845) (lf 3522845))) (node (node (lf 14161207443) (lf 98967589650476) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 1116994970625966138) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105785658223678075989245982) (lf 134701986136112) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244369) (lf 7231862349700968775702) (lf 3244369) (lf 3244369))) (node (node (lf 15944730714125) (lf 14227816532) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 9150611997831264501844) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630361895557480490) (lf 7231754255613330292744) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 954848888546885643) (lf 882795691616272420) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 4630618117) (lf 1116994971229945914) (lf 1071971067906097222) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 1026915281496997932) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966989007) (lf 1130484879725854732) (lf 14966989007) (lf 14966989007)) (node (lf 8523735103) (lf 8191327221019652587528) (lf 8523735103) (lf 8523735103))) (node (node (lf 253959) (lf 10469572636) (lf 253959) (lf 253959)) (node (lf 1466419) (lf 918834385582129206) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 1130514567479771162) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3457325) (lf 7969930265536739541004) (lf 3457325) (lf 3457325))) (node (node (lf 810733704834072708) (lf 112162266251316) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1531963) (lf 117656200593480) (lf 1531963) (lf 1531963)) (node (lf 15101272273) (lf 1103503966845255736) (lf 15101272273) (lf 15101272273)) (node (lf 3539291) (lf 7969786155846221561878) (lf 3539291) (lf 3539291))) (node (node (lf 1302683) (lf 868442) (lf 1302683) (lf 1302683)) (node (lf 56630687883331) (lf 1035945569153761366) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407076245678) (lf 6051207670890045292552) (lf 131407076245678) (lf 131407076245678)) (node (lf 1138760) (lf 828753595599355942) (lf 1138760) (lf 1138760)))) (node (node (node (lf 319495) (lf 1117004867103031372) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 1026919677798449204) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206733) (lf 1103466581033435156) (lf 15101206733) (lf 15101206733)) (node (lf 3178761) (lf 8781316788803793485836) (lf 3178761) (lf 3178761))) (node (node (lf 1695879) (lf 7527082315773431414812) (lf 1695879) (lf 1695879)) (node (lf 1387139475112869924) (lf 100064014581814) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 8120901717) (lf 1103500666968145956) (lf 8120901717) (lf 8120901717)) (node (lf 3440955) (lf 8191093040436098662420) (lf 3440955) (lf 3440955))) (node (node (lf 7896026205551422750854) (lf 123157516910646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11732412989545260630046) (lf 954875278302806092) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1603336999258325028) (lf 1130517868833275972) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457387) (lf 972859988790263830) (lf 3457387) (lf 3457387))) (node (node (lf 123155906789520) (lf 810742495758942252) (lf 123155906789520) (lf 123155906789520)) (node (lf 12101460473106039095364) (lf 9150612004428334268512) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1666396739890462770) (lf 7231862342004387381256) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 868363) (lf 7231952432688632627242) (lf 868363) (lf 868363))))) (node (node (node (node (lf 548875) (lf 963869285632622644) (lf 882806686732550200) (lf 548875)) (node (lf 99517413499013) (lf 1026915279751938092) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388872717) (lf 1103464381204840456) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007221) (lf 7453277314084833198088) (lf 2007221) (lf 2007221))) (node (node (lf 1400971) (lf 126452897726554) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 1008905279020679220) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530437) (lf 1103503964429336596) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277079) (lf 7010501415318493364236) (lf 3277079) (lf 3277079))) (node (node (lf 1712273) (lf 954848891365916700) (lf 1712273) (lf 1712273)) (node (lf 93696104730989123407855638) (lf 918836587021303866) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332690034775) (lf 1130500274902138922) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490121) (lf 999880487445512212) (lf 3490121) (lf 3490121))) (node (node (lf 85231410240267290920763402) (lf 15435874376) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624713411) (lf 112158642618444) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 1103503968455868496) (lf 131407143526567) (lf 131407143526567)) (node (lf 3416479) (lf 6789167521225479897124) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 1035927978913873974) (lf 7969876249829001691198) (lf 1597579)) (node (lf 127005875298467) (lf 9150548925446248644652) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 134699301781512) (lf 1695823) (lf 1695823)) (node (lf 1117028512710705334) (lf 7969876220142187741192) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6346382602072256233604) (lf 1117019160485757030) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 1116991672091082804) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 1130517865746268182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162407) (lf 7969786150348663422988) (lf 3162407) (lf 3162407))) (node (node (lf 1220629) (lf 112161729380396) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 1008918473160097864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008928926440472734) (lf 1130517867491098672) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3424597) (lf 6789149499130388987926) (lf 3424597) (lf 3424597))) (node (node (lf 10537361557) (lf 14227947604) (lf 10537361557) (lf 10537361557)) (node (lf 125908377247941) (lf 1026938369496268886) (lf 125908377247941) (lf 125908377247941)) (node (lf 1941677) (lf 7969624018563054534664) (lf 1941677) (lf 1941677)) (node (lf 85771236130844) (lf 8781532974780047196196) (lf 85771236130844) (lf 85771236130844)))) (node (node (node (lf 10000343173) (lf 117656804573256) (lf 8781587038866296668234) (lf 10000343173)) (node (lf 783720904639398026) (lf 1116987274044571692) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 1130494775330652172) (lf 16040845519) (lf 16040845519)) (node (lf 1040505) (lf 6051198665889813790732) (lf 1040505) (lf 1040505))) (node (node (lf 647215) (lf 123155772080156) (lf 647215) (lf 647215)) (node (lf 12282405043) (lf 918834387998048310) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882133) (lf 1130534358689366042) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244337) (lf 6272568606372032331796) (lf 3244337) (lf 3244337))) (node (node (lf 7822230220957683957892) (lf 123157382692916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414164371814629402) (lf 1026943867054456904) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181475939) (lf 1130511271360757822) (lf 7181475939) (lf 7181475939)) (node (lf 3375461) (lf 7674674279463350894614) (lf 3375461) (lf 3375461))) (node (node (lf 10671579287) (lf 126458870415456) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768226848774) (lf 1026943867054456922) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958065) (lf 7231799291609604079624) (lf 1958065) (lf 1958065)) (node (lf 14362402902) (lf 8191183122324250886182) (lf 14362402902) (lf 14362402902)))) (node (node (node (lf 1368199) (lf 1008922874092453972) (lf 1368199) (lf 1368199)) (node (lf 130303739125901) (lf 8265060178308352278580) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 1130494775867523092) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 6493929530858903093260) (lf 3326217) (lf 3326217))) (node (node (lf 7600842271574581133446) (lf 9150395794262824747036) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101716973740197) (lf 1008906380545622070) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509781) (lf 1130534359360454692) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162431) (lf 6789194534027151147028) (lf 3162431) (lf 3162431))) (node (node (lf 3825393673) (lf 136351656640566) (lf 3825393673) (lf 3825393673)) (node (lf 12819325111) (lf 8412679180088710447180) (lf 12819325111) (lf 12819325111)) (node (lf 15369789605) (lf 1130525565414785092) (lf 15369789605) (lf 15369789605)) (node (lf 3342703) (lf 7969930271034297679894) (lf 3342703) (lf 3342703))) (node (node (lf 2886000675) (lf 8264952087519248678956) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 1035951068054077536) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007251) (lf 6272640657369000624136) (lf 2007251) (lf 2007251)) (node (lf 16644137080) (lf 882798990151155754) (lf 16644137080) (lf 16644137080))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026919677798285323) (lf 8191237175415384080440) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 8265060173910305767468) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1495237412451287052) (lf 1130493675550572552) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147447) (lf 7231952413996934955016) (lf 8121147447) (lf 8121147447))) (node (node (lf 80999653353768227677749252) (lf 136348770959450) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 8412724202890844700724) (lf 7449600047) (lf 7449600047)) (node (lf 1098997070630109332) (lf 1130493676490096662) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3522841) (lf 7674584201973245181964) (lf 3522841) (lf 3522841))) (node (node (lf 1812111379) (lf 9150593952646429409308) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 1035930175722438714) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701855) (lf 138000118366250) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260747) (lf 8191327227616722354196) (lf 3260747) (lf 3260747))) (node (node (lf 102815008792731) (lf 116561923440716) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235375299) (lf 8486466160781729382484) (lf 15235375299) (lf 15235375299)) (node (lf 16711999717) (lf 1130534362850115672) (lf 16711999717) (lf 16711999717)) (node (lf 117656804573195) (lf 7969759141945038684196) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 7158066364012550996100) (lf 918836587893719098) (lf 999906875724578884) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 94565114265644) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449747535) (lf 1103496267042521096) (lf 7449747535) (lf 7449747535)) (node (lf 16711884985) (lf 936823494653034504) (lf 16711884985) (lf 16711884985))) (node (node (lf 7527046286980775231620) (lf 136348770959466) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 167129056133136) (lf 837769593363054646) (lf 167129056133136) (lf 167129056133136)) (node (lf 135804250415255) (lf 1130493676758532122) (lf 135804250415255) (lf 135804250415255)) (node (lf 3309863) (lf 8191183108030599725068) (lf 3309863) (lf 3309863))) (node (node (lf 46732801187861) (lf 123156845821996) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136309) (lf 963886874261880904) (lf 66524279136309) (lf 66524279136309)) (node (lf 122609909481630) (lf 1103486374658949176) (lf 122609909481630) (lf 122609909481630)) (node (lf 3408215) (lf 7969741119849947774998) (lf 3408215) (lf 3408215))) (node (node (lf 86321998758028) (lf 123159664394326) (lf 86321998758028) (lf 86321998758028)) (node (lf 1026937276964839618) (lf 8412724221582542372950) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1957999) (lf 6789068426640514777096) (lf 1957999) (lf 1957999)) (node (lf 12080701492) (lf 8191264186018032074788) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 11074117765) (lf 8456306699) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 8486322028001467220020) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 1130507969470382092) (lf 53331750395977) (lf 53331750395977)) (node (lf 3187075) (lf 6789068428839538032652) (lf 3187075) (lf 3187075))) (node (node (lf 1302673) (lf 10470015004) (lf 1302673) (lf 1302673)) (node (lf 12550856883) (lf 8486457137089800208438) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882121) (lf 1103483074781839396) (lf 66526426882121) (lf 66526426882121)) (node (lf 3391797) (lf 675621312663830548) (lf 3391797) (lf 3391797))) (node (node (lf 5838921751) (lf 136351522422836) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078634) (lf 125351439925320) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15369789635) (lf 1103496270666399806) (lf 15369789635) (lf 15369789635)) (node (lf 3506533) (lf 7969849206241004863510) (lf 3506533) (lf 3506533))) (node (node (lf 14966579351) (lf 15301689444) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 125351439925338) (lf 40136939708425) (lf 40136939708425)) (node (lf 1712305) (lf 8191029983444245594120) (lf 1712305) (lf 1712305)) (node (lf 15033524320) (lf 7969876236634862157862) (lf 15033524320) (lf 15033524320)))) (node (node (node (lf 9740205138888510980100) (lf 117656804606038) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 9150503893848021368884) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 1103483073708097556) (lf 14430150867) (lf 14430150867)) (node (lf 3260685) (lf 7453160222693544607756) (lf 3260685) (lf 3260685))) (node (node (lf 5435957261) (lf 819740902544556060) (lf 5435957261) (lf 5435957261)) (node (lf 1098979476296319140) (lf 100064014712886) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123159866687700) (lf 1103483074916057126) (lf 123159866687700) (lf 123159866687700)) (node (lf 3309887) (lf 7674674278363839266836) (lf 3309887) (lf 3309887))) (node (node (lf 5972860937) (lf 12482986042) (lf 5972860937) (lf 5972860937)) (node (lf 860289795624386718) (lf 112158642487372) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369543845) (lf 138002668585030) (lf 15369543845) (lf 15369543845)) (node (lf 3424627) (lf 6493992588950267789338) (lf 3424627) (lf 3424627))) (node (node (lf 15235063971) (lf 810742499382820908) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 1035953265735155812) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023635) (lf 7453232278088559411208) (lf 2023635) (lf 2023635)) (node (lf 837764092583575559) (lf 936842186350706730) (lf 837764092583575559) (lf 837764092583575559))))) (node (node (node (node (lf 1335429) (lf 100064618414134) (lf 999900278654812216) (lf 1335429)) (node (lf 8412526040113556504708) (lf 918828890439909420) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 1103478674856214536) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798679) (lf 7969822176946659196936) (lf 7986798679) (lf 7986798679))) (node (node (lf 95117487743109) (lf 1026943869671735392) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040468655) (lf 1008905281033994292) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 1103483073842315286) (lf 1761367) (lf 1761367)) (node (lf 3375389) (lf 6789149493632830849036) (lf 3375389) (lf 3375389))) (node (node (lf 12013707411) (lf 1035913683316555804) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 1026922978078392378) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451359) (lf 1130525563669954602) (lf 69825364451359) (lf 69825364451359)) (node (lf 3457357) (lf 8191048005539336503318) (lf 3457357) (lf 3457357))) (node (node (lf 837756402579759242) (lf 13691076684) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 55530505183301) (lf 8412724220483030745172) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076604459) (lf 6124949611188743929864) (lf 61030076604459) (lf 61030076604459)) (node (lf 810733704162213916) (lf 7969786163542802956324) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 2483101701) (lf 102260621656075) (lf 8781623064364780814404) (lf 2483101701)) (node (lf 58827831877675) (lf 9150593961442522431532) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 1103503963624030216) (lf 6375989319) (lf 6375989319)) (node (lf 2007277) (lf 7674755336560062316552) (lf 2007277) (lf 2007277))) (node (node (lf 647185) (lf 94568469331996) (lf 647185) (lf 647185)) (node (lf 11879686289) (lf 954863182198407222) (lf 11879686289) (lf 11879686289)) (node (lf 999917878962176150) (lf 1130504671874973722) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3244331) (lf 936825693676290060) (lf 3244331) (lf 3244331))) (node (node (lf 99516339626117) (lf 136350985551916) (lf 99516339626117) (lf 99516339626117)) (node (lf 136901614297269) (lf 117653784674376) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510338129) (lf 1130514569493037112) (lf 6510338129) (lf 6510338129)) (node (lf 3391835) (lf 7674611229068567592982) (lf 3391835) (lf 3391835))) (node (node (lf 6375596059) (lf 14362329174) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172895966150788) (lf 1008923972731666518) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13503516619794991923246) (lf 7674512142180183867400) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 12214255627) (lf 6789167522324991524902) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 13221798021) (lf 1008918476045942860) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 837768495193604148) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 1130522263121756172) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3293443) (lf 7453151215494289850380) (lf 3293443) (lf 3293443))) (node (node (lf 1433739) (lf 774704903854850076) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 9150548930943806783542) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 1130511269615927332) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522869) (lf 6493992585651732906004) (lf 3522869) (lf 3522869))) (node (node (lf 819742003734659206) (lf 112162400469046) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9224227823600260169882) (lf 136347495776328) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1035953273856082082) (lf 1130534361105285182) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457383) (lf 7674728322658879438870) (lf 3457383) (lf 3457383))) (node (node (lf 1286289) (lf 15436071014) (lf 1286289) (lf 1286289)) (node (lf 48933703852101) (lf 8456585306) (lf 48933703852101) (lf 48933703852101)) (node (lf 974899) (lf 7674539163777948139528) (lf 974899) (lf 974899)) (node (lf 15436144742) (lf 7969930279830390702118) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 9664798854) (lf 1008923970718318603) (lf 9664798854) (lf 9664798854)) (node (lf 1062944631225090188) (lf 9150539922645040398388) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 1103489670777962516) (lf 14430134419) (lf 14430134419)) (node (lf 3211535) (lf 6051225687487578062860) (lf 3211535) (lf 3211535))) (node (node (lf 9731940489) (lf 954848888547246108) (lf 9731940489) (lf 9731940489)) (node (lf 1098979476296204436) (lf 1035930175722291258) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 136354476007636) (lf 134701315047462) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195205) (lf 7969849205141493235732) (lf 3195205) (lf 3195205))) (node (node (lf 1269787) (lf 136351925076026) (lf 1269787) (lf 1269787)) (node (lf 1515697) (lf 9150593979034708475980) (lf 1515697) (lf 1515697)) (node (lf 61029808136231) (lf 138003608223814) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375481) (lf 7010528444612839030810) (lf 3375481) (lf 3375481))) (node (node (lf 12013887651) (lf 837764093523214380) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 1117018060370149476) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056371) (lf 6494019600652427411464) (lf 2056371) (lf 2056371)) (node (lf 1116987274916986924) (lf 7969849220534656024624) (lf 1116987274916986924) (lf 1116987274916986924)))))) (node (node (node (node (node (lf 548869) (lf 954862082686615563) (lf 7969930285327948841008) (lf 548869)) (node (lf 99517413499043) (lf 837764097147093036) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388921925) (lf 1130480481410842632) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040053) (lf 6789194527430081380360) (lf 2040053) (lf 2040053))) (node (node (lf 614411) (lf 123151745499147) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 963869283418030132) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522515988) (lf 1130517865612050452) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3162391) (lf 6125057699778824273932) (lf 3162391) (lf 3162391))) (node (node (lf 11879456905) (lf 918820094346887196) (lf 11879456905) (lf 11879456905)) (node (lf 30239992635415) (lf 8486421110491804434490) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224209946) (lf 1130522264866586662) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293511) (lf 8191237155624174780436) (lf 3293511) (lf 3293511))) (node (node (lf 50029859659795) (lf 737352) (lf 50029859659795) (lf 50029859659795)) (node (lf 5033746499) (lf 1026932873683042380) (lf 5033746499) (lf 5033746499)) (node (lf 16577847527) (lf 1130534361910591562) (lf 16577847527) (lf 16577847527)) (node (lf 3539321) (lf 7674728324857902694426) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597575) (lf 100064886997046) (lf 8781587028970692018232) (lf 1597575)) (node (lf 10847144912193109417990) (lf 8265105209906579554348) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1062963875027697804) (lf 1130507969201946632) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16577781975) (lf 882780298453483528) (lf 16577781975) (lf 16577781975))) (node (node (lf 112710479093893) (lf 123154631475296) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 1035926878798266420) (lf 16040452263) (lf 16040452263)) (node (lf 65427317907527) (lf 134700241305622) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178789) (lf 6789194529629104635916) (lf 3178789) (lf 3178789))) (node (node (lf 12013756563) (lf 100067101294636) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 954875276826345544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025162959) (lf 138000521019440) (lf 123710025162959) (lf 123710025162959)) (node (lf 3342673) (lf 738672806958759958) (lf 3342673) (lf 3342673))) (node (node (lf 156132597514260) (lf 123159530176596) (lf 156132597514260) (lf 156132597514260)) (node (lf 117111747289283) (lf 1026937271729553492) (lf 117111747289283) (lf 117111747289283)) (node (lf 13355938164155175485482) (lf 630578719320277000) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 954848892238331932) (lf 7453367401470543560740) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 4630683653) (lf 1116994971498381370) (lf 999917870841004102) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 1035922480751755308) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 1130485979237498892) (lf 16040730831) (lf 16040730831)) (node (lf 8523604031) (lf 8781623031379431981064) (lf 8523604031) (lf 8523604031))) (node (node (lf 647175) (lf 116558702215196) (lf 647175) (lf 647175)) (node (lf 3691421747) (lf 8265060179407863906358) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 1130517866014703642) (lf 1777753) (lf 1777753)) (node (lf 3522861) (lf 8781587004781436207116) (lf 3522861) (lf 3522861))) (node (node (lf 954848892909928580) (lf 116560312827956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576115755) (lf 123151745499208) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709958062288) (lf 1130525564609478712) (lf 123709958062288) (lf 123709958062288)) (node (lf 3277151) (lf 8781442895090918227990) (lf 3277151) (lf 3277151))) (node (node (lf 1302679) (lf 16643981402) (lf 1302679) (lf 1302679)) (node (lf 98530627489893313900199942) (lf 1035945570495938646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958125) (lf 6124994647185017716744) (lf 1958125) (lf 1958125)) (node (lf 13691314252) (lf 7453313359374526644262) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 581639) (lf 112159515197516) (lf 581639) (lf 581639)) (node (lf 130304007577771) (lf 98963160629300) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027432081) (lf 1130488178797658132) (lf 14027432081) (lf 14027432081)) (node (lf 3211529) (lf 5682272791614206427148) (lf 3211529) (lf 3211529))) (node (node (lf 1433759) (lf 7896017197248293535772) (lf 1433759) (lf 1433759)) (node (lf 1387139475112869908) (lf 8412724203990356328502) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 6510288969) (lf 1130522264732368932) (lf 6510288969) (lf 6510288969)) (node (lf 3473723) (lf 6789149498030877360148) (lf 3473723) (lf 3473723))) (node (node (lf 1543675913) (lf 125356540198966) (lf 1543675913) (lf 1543675913)) (node (lf 11732696719070832476190) (lf 9150539935839179931724) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1603336999258325028) (lf 1103500669115629636) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506539) (lf 999881586957139990) (lf 3506539) (lf 3506539))) (node (node (lf 1335331) (lf 7822230229749414133804) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1026943868799320160) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 738665110377365512) (lf 2023669) (lf 2023669)) (node (lf 1138794) (lf 7453313361573549899818) (lf 1138794) (lf 1138794))))) (node (node (node (node (lf 286739) (lf 98962086723595) (lf 7453367412465659838520) (lf 286739)) (node (lf 125906229502117) (lf 1116987273641525292) (lf 125906229502117) (lf 125906229502117)) (node (lf 1495239061920104516) (lf 1130485978969063432) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023543) (lf 7674638242969750470664) (lf 2023543) (lf 2023543))) (node (node (lf 1663115) (lf 126450683035659) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 1035926877187555380) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530389) (lf 1130525562193559572) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293463) (lf 7231862344203410636812) (lf 3293463) (lf 3293463))) (node (node (lf 14027202705) (lf 963856088204754972) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957927) (lf 963872580879171642) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701915) (lf 1130504672948715562) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162443) (lf 7674755343157132083220) (lf 3162443) (lf 3162443))) (node (node (lf 85232590831888008332066826) (lf 868424) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 1117004866230616140) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 1130525566220091472) (lf 135805726941351) (lf 135805726941351)) (node (lf 3383707) (lf 7231889378995314442276) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 1116992772475125814) (lf 909834881834991684) (lf 1335443)) (node (lf 127005875364007) (lf 963864886713696300) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465227) (lf 137997836664840) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 8191237149027105013768) (lf 2039929) (lf 2039929))) (node (node (lf 7526974222789667537028) (lf 126452897923174) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1369121227842879504) (lf 837769591081353270) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 103367511405016791359471638) (lf 1130522263792844822) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211559) (lf 7231952416195958210572) (lf 3211559) (lf 3211559))) (node (node (lf 3557007381) (lf 116559775957036) (lf 3557007381) (lf 3557007381)) (node (lf 9076653868811560468630) (lf 112157300195400) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269340830) (lf 1130522265537675312) (lf 123160269340830) (lf 123160269340830)) (node (lf 3473749) (lf 7231871356900223533078) (lf 3473749) (lf 3473749))) (node (node (lf 10537361549) (lf 136353669906516) (lf 10537361549) (lf 10537361549)) (node (lf 117111747289221) (lf 117654858448982) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676941) (lf 5534689829625983565832) (lf 15906676941) (lf 15906676941)) (node (lf 11543085063) (lf 936838887815823396) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 11074084997) (lf 6040387595) (lf 8781650089261079969866) (lf 11074084997)) (node (lf 837765199746654346) (lf 7822239241346715402292) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1071978771065200842) (lf 1130496974353940492) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1040481) (lf 6124985642184786214924) (lf 1040481) (lf 1040481))) (node (node (lf 81605370723245044590002182) (lf 125354795368476) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550840499) (lf 7896161326730020814902) (lf 12550840499) (lf 12550840499)) (node (lf 5973401685) (lf 1130494776941264932) (lf 5973401685) (lf 5973401685)) (node (lf 3309873) (lf 6789077440436839301140) (lf 3309873) (lf 3309873))) (node (node (lf 954862087519248516) (lf 125356405981236) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1414162721943142426) (lf 123152416637000) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6778806339) (lf 134702925660222) (lf 6778806339) (lf 6778806339)) (node (lf 3391845) (lf 7969822184643240591382) (lf 3391845) (lf 3391845))) (node (node (lf 12819095707) (lf 15033253984) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768159698950) (lf 123152416637018) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040730801) (lf 675614715594063880) (lf 16040730801) (lf 16040730801)) (node (lf 14362435670) (lf 8781478932684030279718) (lf 14362435670) (lf 14362435670)))) (node (node (node (lf 1122313) (lf 1026937269984591883) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 8412634130898297126964) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 1130496974890811412) (lf 5839167571) (lf 5839167571)) (node (lf 3178765) (lf 6789077436038792790028) (lf 3178765) (lf 3178765))) (node (node (lf 1187857) (lf 810733703289798684) (lf 1187857) (lf 1187857)) (node (lf 101716973740181) (lf 1026920779055136822) (lf 101716973740181) (lf 101716973740181)) (node (lf 136903762043093) (lf 1130496976098770982) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211583) (lf 7969786154746709934100) (lf 3211583) (lf 3211583))) (node (node (lf 5972877321) (lf 12214845494) (lf 5972877321) (lf 5972877321)) (node (lf 12819325087) (lf 963882478899740748) (lf 12819325087) (lf 12819325087)) (node (lf 125909316706469) (lf 1130534361507938372) (lf 125909316706469) (lf 125909316706469)) (node (lf 3482023) (lf 8191291199919214952470) (lf 3482023) (lf 3482023))) (node (node (lf 11208532131) (lf 8412526040109193527340) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 1117015860944126048) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007219) (lf 6789149491433807593480) (lf 2007219) (lf 2007219)) (node (lf 1106046) (lf 7453367404769078444074) (lf 1106046) (lf 1106046))))) (node (node (node (node (lf 1106053) (lf 98964502642699) (lf 909828284765225016) (lf 1106053)) (node (lf 1026919682631049378) (lf 8412634126500250615852) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912724082885) (lf 1103473177297993736) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523800679) (lf 828737102924939272) (lf 8523800679) (lf 8523800679))) (node (node (lf 81000833945388945089052676) (lf 8456454151) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 8486511179185817124916) (lf 11879702699) (lf 11879702699)) (node (lf 9002984002601856041108) (lf 1130494776001740822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195163) (lf 7969732107153134878732) (lf 3195163) (lf 3195163))) (node (node (lf 1812127763) (lf 1008892086894460956) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 102261695660090) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909938767) (lf 1130514568553513002) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293515) (lf 6272586621870053474326) (lf 3293515) (lf 3293515))) (node (node (lf 102814874558611) (lf 123158993305676) (lf 102814874558611) (lf 102814874558611)) (node (lf 1017928978064244931) (lf 9150548947436481200212) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 2040039) (lf 1130534363252768862) (lf 2040039) (lf 2040039)) (node (lf 10470121500) (lf 6789194542823244169252) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1089541) (lf 954865381221548043) (lf 1071964470836248644) (lf 1089541)) (node (lf 1035927981531652230) (lf 94566456442924) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302214727) (lf 1130517864806744072) (lf 5302214727) (lf 5302214727)) (node (lf 1121531563521802424) (lf 972852292208869384) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 139275) (lf 136348502573176) (lf 139275) (lf 139275)) (node (lf 167129056116752) (lf 9150422830154240180278) (lf 167129056116752) (lf 167129056116752)) (node (lf 122609976631447) (lf 1130494776270176282) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326247) (lf 882782497476739084) (lf 3326247) (lf 3326247))) (node (node (lf 99516339626131) (lf 125355869110316) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639543) (lf 1008922871206674504) (lf 8120639543) (lf 8120639543)) (node (lf 1843297) (lf 1130507972423172152) (lf 1843297) (lf 1843297)) (node (lf 3424599) (lf 6494019608349008805910) (lf 3424599) (lf 3424599))) (node (node (lf 1302559) (lf 125358687682646) (lf 1302559) (lf 1302559)) (node (lf 954875284410613892) (lf 8486511197877514797142) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826438324327) (lf 7010429355525432049672) (lf 69826438324327) (lf 69826438324327)) (node (lf 12080021515) (lf 7969930278730879074340) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 13221601413) (lf 954875276826345483) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 819754095341912116) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553310987325458780586000) (lf 137998105100300) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195139) (lf 7010429357724455305228) (lf 3195139) (lf 3195139))) (node (node (lf 1433745) (lf 6641602571436743295004) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 954863185017077814) (lf 12282388643) (lf 12282388643)) (node (lf 5973401673) (lf 1130504672546062372) (lf 5973401673) (lf 5973401673)) (node (lf 3424565) (lf 7674521155976508391444) (lf 3424565) (lf 3424565))) (node (node (lf 84023517546408279781031942) (lf 12080627764) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1126004372998078618) (lf 1117018059967332424) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15369789603) (lf 1130517868430622782) (lf 15369789603) (lf 15369789603)) (node (lf 3539301) (lf 8191210135125922136086) (lf 3539301) (lf 3539301))) (node (node (lf 14966841503) (lf 136354743648356) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852103) (lf 125352782102618) (lf 48933703852103) (lf 48933703852103)) (node (lf 130857723101360) (lf 6789095448238279049224) (lf 130857723101360) (lf 130857723101360)) (node (lf 15301927012) (lf 936839987327451174) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 79174032212100) (lf 117653784674315) (lf 79174032212100) (lf 79174032212100)) (node (lf 792728653582860428) (lf 918833288486420532) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 1130504671472320532) (lf 14295916739) (lf 14295916739)) (node (lf 3293453) (lf 7674521151578461880332) (lf 3293453) (lf 3293453))) (node (node (lf 3288473609) (lf 9150422815860589019164) (lf 3288473609) (lf 3288473609)) (node (lf 1098979476296319124) (lf 1116992771602710582) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1117015867454570708) (lf 1130504672680280102) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3350935) (lf 7969822183543728963604) (lf 3350935) (lf 3350935))) (node (node (lf 5973155861) (lf 123157785346106) (lf 5973155861) (lf 5973155861)) (node (lf 12819308721) (lf 8412724216084984234060) (lf 12819308721) (lf 12819308721)) (node (lf 130307497435301) (lf 134704670638150) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473779) (lf 7453223280784909303834) (lf 3473779) (lf 3473779))) (node (node (lf 11476983971) (lf 819749696221659180) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 1035953267077333092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 7674593206973476683784) (lf 2023603) (lf 2023603)) (node (lf 837764098019508268) (lf 8781650071668893925418) (lf 837764098019508268) (lf 837764098019508268))))) (node (node (node (node (lf 1597573) (lf 100060390408203) (lf 7674755362948341383224) (lf 1597573)) (node (lf 1026919682631049348) (lf 8265096202707324796972) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 114912724033677) (lf 1130500272620437512) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986667575) (lf 8191183105831576469512) (lf 7986667575) (lf 7986667575))) (node (node (lf 95118293082253) (lf 123154631311456) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 8486529193584326639668) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 1130504671606538262) (lf 52232775721031) (lf 52232775721031)) (node (lf 3391773) (lf 8191102043237306908684) (lf 3391773) (lf 3391773))) (node (node (lf 14161191059) (lf 1116978477548781596) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 1035930175990972474) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364418639) (lf 1130534359763107882) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490125) (lf 6272631657866327261206) (lf 3490125) (lf 3490125))) (node (node (lf 837755303000948874) (lf 136353133035596) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 55531042054213) (lf 1008922871877861460) (lf 55531042054213) (lf 55531042054213)) (node (lf 58830516477995) (lf 6272523563778688778248) (lf 58830516477995) (lf 58830516477995)) (node (lf 819740897712504843) (lf 7231952429390097743908) (lf 819740897712504843) (lf 819740897712504843)))) (node (node (node (lf 4630585349) (lf 102263910252602) (lf 936859778536783942) (lf 4630585349)) (node (lf 58827831894059) (lf 1008900882987483180) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731143) (lf 1130525561388253192) (lf 7449731143) (lf 7449731143)) (node (lf 16779215084) (lf 7969930263337716285448) (lf 16779215084) (lf 16779215084))) (node (node (lf 253963) (lf 98966515908636) (lf 253963) (lf 253963)) (node (lf 1450157) (lf 1116992771199664182) (lf 1450157) (lf 1450157)) (node (lf 9076798002144061571222) (lf 1130507970409906202) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3309867) (lf 972854491232124940) (lf 3309867) (lf 3309867))) (node (node (lf 117108525670533) (lf 11543756844) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 1008923970718318664) (lf 16711622839) (lf 16711622839)) (node (lf 123710025179345) (lf 1103496270263746616) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440987) (lf 6789194535126662774806) (lf 3440987) (lf 3440987))) (node (node (lf 4228112407) (lf 15033172058) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276964839556) (lf 8486529212276024311894) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13503584176538181550126) (lf 7969660047360073564168) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 12214951990) (lf 6789194543922755797030) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 1105927) (lf 1026932871938015243) (lf 1105927) (lf 1105927)) (node (lf 1351106279510458404) (lf 918833285130944564) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12396644407632368042000) (lf 1130525561656688652) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3318163) (lf 7674512144379207122956) (lf 3318163) (lf 3318163))) (node (node (lf 1695883) (lf 8412490002516081475612) (lf 1695883) (lf 1695883)) (node (lf 1482805) (lf 963870384271835190) (lf 1482805) (lf 1482805)) (node (lf 6510288981) (lf 137999715713060) (lf 6510288981) (lf 6510288981)) (node (lf 3359031) (lf 6789140490831622602772) (lf 3359031) (lf 3359031))) (node (node (lf 963857191810515078) (lf 116560447045686) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564735) (lf 8456585288) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 134703328313412) (lf 1876069) (lf 1876069)) (node (lf 3359083) (lf 7969876227838769135638) (lf 3359083) (lf 3359083))) (node (node (lf 15100780689) (lf 16643981418) (lf 15100780689) (lf 15100780689)) (node (lf 44535120437257) (lf 136347898544218) (lf 44535120437257) (lf 44535120437257)) (node (lf 811091) (lf 6272631650169745866760) (lf 811091) (lf 811091)) (node (lf 15435874315) (lf 6789194546121779052586) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 9664798852) (lf 1035945571099918422) (lf 9664798852) (lf 9664798852)) (node (lf 1062946280693858444) (lf 954862085505450036) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 134700107087892) (lf 1744981) (lf 1744981)) (node (lf 3244303) (lf 6125012663782550487052) (lf 3244303) (lf 3244303))) (node (node (lf 1187981) (lf 1026906483658915868) (lf 1187981) (lf 1187981)) (node (lf 1499191) (lf 102261695512634) (lf 1499191) (lf 1499191)) (node (lf 52232909905947) (lf 137999849930790) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162439) (lf 882786895523250196) (lf 3162439) (lf 3162439))) (node (node (lf 32437673631771) (lf 12483280954) (lf 32437673631771) (lf 32437673631771)) (node (lf 12752191664) (lf 1008918475173527628) (lf 12752191664) (lf 12752191664)) (node (lf 13208400242012121219142) (lf 138004682096710) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408249) (lf 7231952423892539605018) (lf 3408249) (lf 3408249))) (node (node (lf 15235113123) (lf 7527109346167288709164) (lf 15235113123) (lf 15235113123)) (node (lf 113263389532298) (lf 126452293779558) (lf 113263389532298) (lf 113263389532298)) (node (lf 1859795) (lf 7231889363602151653384) (lf 1859795) (lf 1859795)) (node (lf 94567329153068) (lf 882802288686039088) (lf 94567329153068) (lf 94567329153068)))))))
set_option maxRecDepth 524288 in
private def p37522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43dc04491450bae1184058913b192a450466b513b84ae326489d8d0ea28b326c690816918e543de04481b321ed450e31d82790112325466b9141015a06cc89f514180a644fe0b48c6a8d0f1e24343513d80da01da6a5c4a902ad1a661898230845b1da434c407b803a18ec1528089057a09e403680bf0bfa17a46a58313063e08b417a912b00f644e464c8d0f01fe02b40d9913b82d231ba4eac1c901d901ee895801d011218ec2fc85e912a6175c08180b1083e01ec4c7857919ba080c4ea4cdd99ba30541ea8cdea27318e411e897f0b6e25e2895c93b127e16dc49c4d4b854a18e40e48374857b18e489c40bf8c7618e405f912b0112352c15e82a506f609e489cc1f704a544de2bd83ce857b352c6768d0b03d2019405f82550c7618e415e80b9019206dc1bd8d3304f20a841ba910b85fe44ba15ed10b1a96342c8958089017e095431d8639055a09e41508253003a00bc8888ccd01060af489a80fb01ee36448318c40857b18e4150912b0112094c01282bd085a43d407681d71b2d44d6142913180ca43f26a5c1c91a95443688686aca1f343e487e8d9121ea0312879c2a50655352e8959133199a352c17f80bf04de34cc8988c4101ee01841348d1f0506021404482bd04aa0dc41bc911521e603b432a842d0d5a43f435c81b91a160c7c6595133835e4462879c0f70d920aba6a5d12b017e09bc6999131188203dc03082691a3e0a0c12a863921e60dd41bc82a51a96342c0f682af0d9219543568223060a32cc0ae811902e63242898d12b00aa01a415e8076a25f0abc8498222a25b1e24356512b817e44a61bd9124a24f1e2c34b51258c7618e413d827f011a0a8435942bd817e18ec31c80d101ae0af407f827b224709fc359c1f104a502fe8828d1f017e0dec699825918c203fc8828d1f06f634cc05f825918c2022412b8ced00aa0de488a8d4b015a06cc648805502e61aca890c6550e421162836c405083a10646bf8d6f1b22019c218838307a244746cb84490a6214d429b849d20d9447e3c486fea23b10c403381bd019e19ec33f86550cb61c8438184570a1a0f1a88dc6970f1619f288cc639222f022c0ce51158bfa17c4035806d065643ca889c0fd00ed44460e790daa21f04640ae46b380ee3102346c68d0ed21aca886c7890cc9442e1bd8d32a213013c03b51078f1e1dc2882c63911bb023446e50d788320ffa841c08f2105430e32f86b4817f17ec2f8893f1266430c05f81d71b2e14642628930a153012c03b47618f1a1d8205fd0d7127618e449487b32152347c11f80bea1af1ecc31c8929126622f40ce90d6a1871ecc0e990ff21863332881c31502b9440635a80cf0cbe1a0a87fc63921fd430e49d863912521ecc8548d1f047e24cc0c280bf117942a631c88dd8542093a05fc7af0f6224cc49f80bf06f60784699893521f2143c10fcd91018b419c6cb40bf8c72031406481b7220233340dc8cb3017e430c1ba86c905fe0c7c32a8d0b0d5a088c46e81e71a3e1ecc8544217842e007410f5101836e18e4045819d034206b400d8121192232cc0b390771881430e06480b906f60abc69948dd8192031435cc1ed044502fe0db80dd01d60a9414d82a12202342c6998d1f1b2e07b429881b7019202fc05c90c3055e333436486550d720784120818902fe2372861c6392185440631c81c1037a32cc66690ff8242068287ec2af21f7033c36487890cf543e607d82af0d92195433d80cf086235fa87bc053015943d621e8d7ea1e718e407080e306e943c649e864d127d43be8728ceca1db18e4875c0d521d3035c1ba50e780da0a94872c1ef0461438e248814aa1c301b415281ef0465437e00f8033042943760289062a1b718e486cc08b0341435e0c28ccca193432437050d58c1613bc31b41fb83f207ec30240a1814210aa869c77f0dab1e3436a50d18c1a4342255c61d078612aa868c2cd05ed433e3128607067e18da866d0870069432e303847509de050424a46df8f1e1b7a864c78f0da5431e2388486861b055418647758eea1792862c4670bad430e0f0819c8e5b1e0c39650c1888a043407647438a0a0d343a1874b0dd142fe39490bd8f1e1cea331c7370a06198c39f50bb8bca1cfc3c18774a17304bc17350b78c720d5c1ac82db049942d617386a10daf1e0c36b50b385860aec07650b188e61412857c02f00621572856c61f09a642ae0aa84aca1530a8412550a7853e0932852c5af075a108a851c4cb214311bc242509f803600c41db41f383e607c41ad509d86ae0d6c84dc08d03e20a8412650998232051284bc145005e086a84ac2b121271ab43c486c886b718e41ad46ed8f121bb2848c0d901d20792847c10500f11c1638287690d19423616782f4a117072c298508981be039401a508783e607d43025085811e30fc841c4490805420631a84fca0ff1134076507d839614b283dc42f08b541e60e381e4a0ef04148375075a0ce14ba839c119028d41c6034810700f541be034807aa0db0f1c22b906b8dfe41a63c487208987130c2fa84bc8a5f30cc2808c3e87f7023c1c683fa8a5714bc074852aa0cf072c2a19065888a14c2831c069021201e21fdc41708860fea830c5fb0bda18fa82fc77f0e9f1e343a7505d8b6618fa82dc3eb0a114166094819aa0af11dc23c8034a0ab14342398502a0a7134422a83c307c9) (ReplayFast.packedGroup 6 0x1cec19882e5040218ec64981c52266311c1be8c9b04fe097449d473b8c721f9c8fa873b192607140d0801b0236318c0b99077181d1cee16f89c513c217a42f88d21067247f44ef87290c6e1e3c8eb873b135a04cc2388c670a0a04640a4850f03c2273a370c63912f60b244f085fd0be21b7436986f90f1e1ccc37091d5069a25ac1af91fb065247d469091fd938a17a42f8833913be18dc26391d7135a04cc86351d7938a278427984ef139e14ac8eb51fb93c218e44bd86d30f1e1b848ea896b23e70cfc8f951f998ce3044026908ea3ef324c8e58c62a3eb327c6908cbc8e571e3439551f38c9a277a8f8c64f139d47be16482e6a3db0b241a651eb84a634428f4c0650c721ae411191691971479e31d91e588ca175a8f1c2c905c94776045863923b947863268aa8a3bf073c1ba51dd84a2093c01780e721b5295e690808b0bd217f42f886390652295c17b91db838a046c0d051d98ca22fc28ebc50f199534860e68d208363022c31c811b0362067a8eac2cb06c60d32895c0ff21ed1ebe3d780bf127e44ac8ea516b9972167466247b38a5e30423d7d105039217c42fe82a90c720dd41bc91d7065634848a091d1222a24fc49489330f661ebc8ec85c501da15ec07781dd03c645ac45e85310a36061466551d9885a112c223844d0a3a43f407d8d8f1b021404663451d8312147466551d78c720aa40e483750be217ec18f85890b8a1134262893f126624c449c85191afa0f0c49551d58c9a24f28e9c44701d94746141828519dd44fe22685309a97018c68e8d15227e07046a551cf870e00528e6c43d19fd45f607e917ca397046c88851c991c61934470510380d6074c881515ba2b6171284ac2a9050a019489a842d0b8a15ec84a9166a38f0bcc10a51ad8036423a8cdd1ad2336313a8e2c04f20ed470e034810900f9470629f84c0a37f01941448655819e19ec32a86c9056946f604682a10c72093c12a9134a3770ffc8ce84050072025a8dcc0650d72089c2be8d14a36f033c8dac3970d7146ce3bd86b0a36332646378167183546be07b80f3180d44ae2cb912aa35b097412c8cd0a3571dec33451a98b3a340283ac063019e41d40ab51a781f6033a8d2c78f0dc1468e1c6842aa34303dc079913b21ae301a8cfc0e906e9467604783ff18ae10646ba51558d764554158519b84ae312a8ccc6390bfa17c40e4837906560dd28cbcd010afa35c28abd157013146563c58670a327341486b8c4ca3230bfc35c518f996e15f466151078bca441c3a6518d8c862f728c5c055015946263c586ba872f0e5c358518780ca459a8c2cd011866459c07b9094a307033c04b91818cf61e24337517f80ae02c28bec089009602b203cc07922f7012c02681b4a2f300e432f8075044a199400986550dfe0f2286bc44321ad452621d843f1ae1198638480cf0cc21a1232fc6ad0d6a195432f86650e0e452232dc65b22ef19fc0675175819e19ec33f86550cb619943819149a29201d28b9c77b0e0545ae0e98d210c720dd417f82b50d92195433d86ad019e089c8b5517184d2093a8b7c6b50e921c1a8b6c06500ce33fa8b5c189196d45a60f38252a2cf07b411250d78112435a8b2c38709520f3a8afc0650c72088c35c81e71a1a45761508252a1ff16741c3850107ed348604590fe98a7021412c80f3228901ee03d9125220a0a94036863906f2314c68781c906ea0c7c64c816d18360414690513f8222045c8888cb89a4305a403b804d18dd314e69080bf00f60de489282a500da18ec31c81c906ea0c7c89f8c53188e457412b8c4b22be175a8b1c1052211457e086816d22c2301a8aec063051e02148ae915f18b604343d9893b01da16742218c58a2c3013c837515f81f610d487e515d8c7607048a68c5ea27f0a3c042806d0c760964079913f0f6624cc49f915d0a3a32c486085d6a2bb24ec49f87af0b7643f289fc0f304b20a3c042806d227e05f48ae515b885a43f289fc5fd0bd244fc65e90db223206b400d802f03460bdc10a915b19ad44fe079806d227e457631d87b3127624fc2dd91450bae43048a5513f8bfa17a486d9119035a006c01781a305ee085489f915b81e6010c8acc095055e455e33891558f161b2a690c379054a18e40e48375063e34828a9c63b2299348664d8d2102d205b46398c1f0d33013483b42bd811e110c076407b854a01b403d81ef0d32072415e51518ef61a2a83ac68b072f1dec33f42bd854a03fc03d805501120af403680bf0c720dd4076831f22660e5c12a9074a29f0acc367c65f0d9d41d631d90752296453683385d6a297451c66581c11925451e0dc81bd196141d683a91471935452600383c8a28f3484036807702da307a83ad141085a451407b907520de306a83ac0f700da01dc608913b088641d4619859d1389451614490fd00c6019c65451438b3a32aa8a0c083010a32e289dc0fb01ee30da1cbc1ef00aa17f42f490f705ee085203dc2a501120af403680bf0c7618e42fe85fb0bd209e403d81c906ea0c4c18f82f501fe03b489990f7025644ec8a1892522820b8c6878c9f1a4232f41478396a28317f42fd812b18e6318c6338289072f06e41cb50898b6e27c21cbc083085a02242fd85f900c643f407d80f7211205a46a083971845422604485fb0bf2302c64383978096110c0589089083e0e5a89dc63b04f2)) (q (ReplayFast.packedGroup 6 0x117291dc43d1aa147a68f48293052a33e28f4cd0b052235728e6d24d1ad9463612a82b0a1f3175468c4ca59a22345c324850117b5314e2be924c955f072c55781c5036e039c0308c93192e32c40418c532476329464c90f919660a4c8c6910101ee03c491e8c9aa31b15f465450f9955e071464981cb196203a40738c972476314c04181b700c217142bd90f922020a448cc8ca0a20344041124ca5955e072c658923b192e314c0e28c93010606dc07480e700c20a2c6528cb30b8a15ec11286b50e921a0c06790f981ee03e464d85cf195932965578c970516072c658923b038a324c6528cab19af14042ce918c994b314c0e28c93010606dc07480db00c20ffc2018ca9080a00c400f8381071a15f4652803f07aa0f2437f87010e061e243c5877b0df6195c33f83a3002a033c23f811501e2318c62381b3028d314e07380db0c72079c0f6825319312abe2fe85f102a24734629835f06120cbc8f490f919ae03c40e58aaf02da497a557c11706120a4407380db00c218e455783492486088c0f381e904a61acc6688c4f24c707641375243836e1ad435887490ef61a3c378815706d2144428c81db15c1335e18491e9022e020c14881b700c205b40e5925f19ae07a411186b50d621d243bd86830d1e1bc406781570a3e0da287cd1cd18a60c240a885fd0be20d7c19791e90522018407b926321f2072c6cb8083052218e49218d1d06922562921c1b701d2039c06d863904a6093c0198255080643f421d8d84a1f30184148830901ee498c8f48083038a06dc07380db155e43e432484412485490692080cea1f318e487c922d04aa093a931c0e901ce17142bd9261a4ca089a8f4c291038a06dc07380db24b247a435686b10f121dec36486f106d2192466685cd197603dc15a525f9a8e0df46984cd781ce2abc1a486b306fa343c90b8cd6955f18e45578ab098a707149308cbf239a05442fe85f1065e039c0e5925f24c60c146298d36a31716746884c53838a32fc04191eb036e035407380db00c218e40ec837d247203dc14292671aba110487e8255049e3444629825718aa462c66c5267850a03a407385c50af60894932d09305691dce3c687730bc9498e8f58117036e018493182230d6a1d24347815709523542931c0e901ce036c31d8639050a0a2c1498d231a2235741299225006631542e784031aae109c6a9840912b949860a880e72331497e8cc8d5aa4bb07b41a482550481496e29b845ca4b3072c6654aaf822e020c0db86391572146c28c907500e62aba8e6c1cb1a1247340738151233233e40e28cb7010606dc06d80610c724964677824f04aa0afc67980f7050e43f292cc0e702a2466467c828d039634248e681d924b233cc1be816d19ed49660e28cb7010606dc06a80db00c203dc87e825504b2095c626918b199d47ae07380db0c72079c0f691eaa4af127429b852aa4ab15ec2e252539a3e485c6765251851a0a0c691524f852a347a66ec0e901b601840378ce10806337c1c0838d095233741e3513781d2039c07080db1aa6100c6a88033070212a489b8238a1cb039c07090e4a1df0bfc07380e121dd49361ea83c8a49715ec119524981d2039c923c5890b89491622090f4872f0e5c1135243819e0da4920c681247f1da4379523da44a311a91dc43d195148e669183091935477e31c829b23bd48de34182410d7f1d2435f523586f63442359c63919a6343404686b2a45b48b4666521783e2485a919c7890e421172918c703078d48be03581d50966057a916c3491a3d31ce0b38c72a44706ec0419222a45707c413d5229852e33ba913c6f70e114896044863904ca093a911c365031a1bd43a4869aa443193448150d3a1a6478a8c0d181019d487e02a826903e2085290ec67d019d446e1a480cf2236063290dcd0d0692348a90cc08d23f9485e31c808d04c6094290ac16718ed484e8d58672a4230d24120520f8ca22d4a906c4730a1a1412905c06d0f0148260428240a40f18ec31c827f04fa481614b8252a3fb18e48fe46e38f1a1b8a901c37d065148061be83268cf31c9c37b86788cef1afc3a4867684df0224080826f231547fe1bd8cbaa3f301a48fc51fd83ee0a7c12951f9820a01f28f9c5e90bfa0cec17b51f18d7e005432ec7490cb9476e65886491965476614c823094af476460147e58116476a3f1c06b02321f860e3815c8f030a64872473d83920dec2f485fd2396444489982f7005e006c89282148dc31e3439e419d833a1e0465f8379197a1b843f1816d02d247e20cec9e10fce18e40e2819d03c247c23c0c6e102a218e44bd89e10bfa17c41af836312d647cc194473b8f061e02370c63912f627144f087e30bd217f42f886e112a61cec8fa82f705ea01643f08c6706c625ac52b8329038e0464847815f182205e466484b31996143c4e781e109da41ca3f0c6e112a617f42f4873b05ee0bd402c812d23ea18e44bd89c513c21f943f187e10fce0dec0e491f7239604648478cbb02ba057c60882ff06e20c7c0bc80f7196e332414291e909661ad4665851d0e92146c8fdc683019d1cee37089530c7225ec4f0873b06f2319e65f8d2119411cee1b1833b12d51b8631c897b138a27842f485fb05921b8439d833105ce04b46338d21026604bc4d688d1092a07844e7850f1996475e259852a98cf18e44bd82c90dc2) (q (ReplayFast.packedGroup 6 0x18e40398afa81770724557878101ee03e405d83491aae48642ea921a81772abc3c080f701f202ec87f92191a3e072468881cb1a3a192466b8073169543fe69385cf1ae9335e05d80e90f0203dc07880f9233a335c6c090ef8baa34a266bc5010f0203e40e58d8f01ee175469840bb839607240e3878101f203c455792190be218e42fd84c524de02ec5d990ff06922c5c5878b19239a16743248cd721de32c28e6cd97095232ca87fc5fb0be213146ad8ca11aba355c62a84a921ae43fc5d74bb38bf617c42628d111932347468f84a90c922eca05dd26f0bf6072c2f881c7098a07243c080f901e203dc5579219226e47348f8834921de335c28080bb1a6143be90190ef24c7317c86b8d8ea1df18e4877520398c2435c6c84cd79b0e3614324928281772abc90c878101e203e40e59137039247c41a481c7239a045c93780bb038a45041c385011b2e317c2ce8cd724c633aa8f8cd5b1aae31542809270a39b48ec62390d7195944de68e8c4f1a32140486b8d1699af018401e81eb23e2091a3c0c1c50f02330c3c08cd7038a2abc90c9141036e018489b81c70392072c90191cd019e19f43c58697195234546a8811724eb0d240c946858d0a033a89bc78119ae07145579219228206dc07480e701c2036c03081c90396354490191cd019e1a043b486f324de44da92cc64906d60bfc11b857b0b7d45161a48639228948ee6588501195544de90c8d15069235fc6be85010c9235c41b5840305fe44da901d203051a3542901d2191a2919663bd8658a3b7493c8ed51cda39a49146be51cd8b9e35f42198d748f0307145579219228206dc030926f24761e046668cb9252e0a3c06750ff8b3a354a3c0d0ff0f0249bc55792190be217ec0e481cb21ea34446ae91cd194213142548d530b3a14045d751db9a220a3c6ae50ff8f0248ec93781c5155e48648a081b700c205440e992751a22357414780cf0cfa1e2c38891cd21fe354a8e6c1c5155e48648a0923b036e01843c0926f1aba344414780cf01d2039c07080db192b100c924838d1a991e0691d926f19ae07145579219228206dc070806106be493c067867d0cfe1a043c5877b0ed21a5c35d87030e8e4a3c94b81c7039633743c091cd031a4a640078115022e09046318255240644ac64a825b188d47360e581c7155e48640e280e901b60184916834924b2346464c8d1d1a2e0f64254840307020f1a66ed1410c72337458c8193022e476a66ed22d0692326468e8649095214923c0c1a3038a2abc90c9141247606dc030926f249e033c94b81cb038e4a3c34087690de619fc3bd87030cfa1e2c35d869719ae03840c29299239a4a343c09285253609541208cdd03d6325294dc0e901aa036c31d80ad0166007c02b840308454a162fd85f1098a18e49428c6121de311a3c0d219249e09bc3c0928518c20bfc324836aa51b17ec2f884c50c7202440d29285192243bc6314cdd838a2abc90c9141048209140f58ced19d6167466e51cd83b603840738aaf24de071490c9141247606dc92781c703964a342fd85f1098a4a3c8e683db07b2362c6b29289892213d28e6c1c5155e48648a0923b036e0184937924f019e1a043b486f30cfe1dec38180e701c24a242bd8367079a14648e652998bf617c426286391a3e32648778d1ca40717f42f892030f014a5e91d926f155e071407480e701c2036c93f840324920e346605295892213f2949c40507fd4a462028456a51f175466b528d80c2033c34087690de619fc3bd870307aa0e0c1e4928b8af64a2611b82ff06c94a1e00e8232a50b32c46478c5f022e06940c652838bf6142c2f884c50c722c645888501250312a4655527f955e48640e2927d833a45ac666527b8b3a0fda92cc1b7038e072c64c8d1d095219242808524a49f0a3492752498cfe1dec3818381006601841ea924b079148ee937843f087a072c6cb51cd80c20f341e4849d070e14ac8e651758806345a87ac1cb0392356a66bcaaf19ae43d4691924900f543d666b90f51a4d45162ce864516450fbe14683490022004c0c983ef048d43d60e28cd719762abc90c8d0d0692492487a8d32a26f00cc11850f58be218e42fd81c70396326c2628d3121df12a43248b1099af2abc9248cd6a1cb01848ba4cd7838a2abc90c914100c201ec93690e5039632fc6ae8d111ab6071c650811719ae44da872caaf243201ec93690ef2476072c557807b243249b487781c5228206dc03080cf0cf61a043c487690d921bcc87a864924b234741a4836505fe439493c8ceaa1eb07145579219228201ec93681b700c2033c34087690de6071c1b390f519320d2464950f5838a2abc90c914100f649b40db8061019e1a043b486f306d20bfc1b3867b0f121b240e390ef0c7643d48728279055e466c0b3912b18dd43d60e28aaf243245040db8349033a08f48a250ef838a2abc90c9141036e018468f922d0396365c87a80cf0cf61a043c487690d921bcc1b290ef24f3095c15751cd81d2036c0308d85080635f41c0838d239948ee220843f039635f289bc1b72476033c33f877b0e0644dc17f8d5124ef12a483a5149a29235fc21b8d86a4eb356c0ea8ca0a4e719ec0675271a1ae354a937d249155d49b692882871a212abe0e38aaea4d717346985269a28232e4933c1ed2201497e21e8cc2a49b173465d523d87b2) (ReplayFast.packedGroup 6 0x363c07c842f013e0a0414e82a91a62356c0dd8654813f062c6c28d8f085e03e405d80610c72061c04f8d1d19d603240dd91471ab60dd41bd82ff063e34c49328d0899d717142bd818b1b0a49ac6ad8ceb1afa06062178061070e0602935c5c50af610bc07c808300c20a34067867d0cfe1e2c3bd86970d761c0c1f78d7d236f01840c0c3d90791027e0c58d8f01f2008404180bb00c218ec31c808d23fa093c1298d0904aa00940f880ed058234c413f828521fa027c0c088c2830f062c6c28d8f01f202ec030863901be03646be838707b24a946ad837505fe061c68e91b70192451c18f8d0906f634c4932d2650d7146de1ec818b1b0a03e4010808300c246dc141926aa36f10bc9514ceb9b0a10bc07c808300c21c0c3bd867f019e0a0c9474187817618e41ba82ff1b1e03e4041806123fa094c68481e703e233ac01e80750cca1e243298015030e46da952c18b1afa0f6406c80df085e03e4010808300c206ec9508d1d051a4a8e067867b0cfa1e243c587210d76116420283eb080e10241228d6d18be45fe12a917ea543018431c91fd04a634240f88291155e33aa0c5c5cb03154a66030843d0cb64a6294ec0f701e2314294cc0610e061ac41e483d522ce33ea3fbc1bd0106018489b8d151a2603c401c843d2539062e0c5829d050203ac06e8501037a020c03087f707fe100c2028381071a4a646968d751aca03dc21e803f253b0f543c0c781019d4a660de808300c203e42199271019e358433d83df22414a361ea90e48fef01846c08d2901f210cc32a418b8b9602ec31d92990316023c3fb418ba53217140c5928d0a0206f40418d53253a4a7e2c49198a533062c9468501037a020c05d8639085a112c6b88d53253a36041ba923b01f20bfc08b84a920ea0a0c937528d8a0206f404180bb25321714946808f07fe4a1420184051a3234540138381216649c4686858923a14a366a98d811a2e03e4219808d25194a6604180df085a112c6a98d811a2e03e4946d1fd1a0246f4937c37b1a51062e2e5818aa2eb023c89ac403004e4a6269ec639011a094c012928c831702ec31d818b011e112c3fbc3ff0806009c950418b83160a343fb8501037a008404180612476360408b80f90866033c33d867d0cfe1e243c5877b0e421a5c35d8703031a4a7c6c0843301f2037c07280d91ae20f648ba91350481062e28081bd0106062c69e808f0896009c20147f78a02008405d863b0c7201ac93784470b9e4a3494c8d171a520434076808918b209ec12c87f6a533023c94c83fea51b18ec31c808d049e094c07681f1251949be0358021017618ec69e828d254614040de808300c2360407c8433019e19ec33f87890ef61c84381926f253f17142bd8d71253710cc07c806107b2117428683cca4df020c2808d8101f206f40308433019e19fc3bd87030cfa1e2c35d86970cf61e24390806b0176037c06c8d7107b245d41209135031a0444008924b878e473e24e815ea2eb01840f3801303da0f249258d00a26b068c31d8255226a02b40598057084544d66c084330c7618e42138c5901262c3428784569a7b14040de808303164a149378d14831736042198cd71ae100860c4818b226a34f401080e30552473c6ad4021996200846ad837902da351a010c6390692473c68e80250042094a88ec02701d934f62e59175010618ec69e808f08960ffc201840507020e34215809125360a0415491f1223a354294dc63b1a7a023c22583ff08060e342158027253d49fe12b87ae9a7b45d428091352476354c1bc816d1a7945d62808639069249fc0128021004e038c072825322e944d60c581890176018431c806b226a473c6ad82a906ea0bfc18f8d09254a111c2e285cf0af64a6c69852a581760aa431c837505fe018431d8d8f01f246dc9518d84a36f363c041842f254a46dc68e52a59b1e10bc04191bd251f0dec69851cf810602ec31d86390692347404691fd0546093c94282531a1236140f381f1052233ac01e91cf1b1e111c94751cf80c203e421780cf0cfa1e2c32b91cf1af944d62e59134a53703dc1429260a26b01ac93f929b1aa20aa405d85010312020c31d9135253a4a8e047844b07fe100c950c0ed071a03fc215529d9b0210cc94e5135a53601ac93f8501031244d468a8433250a360294dc5cb03121404035927f087a4a6c041863b253a023c22583ff080610141c0838d085602449508281055249c48f852a18c76020c0c48501087a4a74047844b07fe100c1c6842b00d64a7e05d9296a53b02ec03086391aa6360415480f906ea0bfc18f8d01236f0a2c8db529b8b9644d294cc46701d944d603580bb0c7644d4047844b07fe4a142018d11071a0aa4215929781fe03b289ac0830c72345c6a98d81011a0a848fe824f01f2340412a9135057e34a293fc501069249fc68a92851ae14a3e07685cf251b040c13f52858c724a0e04682a304a600cc2258402a4ff0d240c485cb24df10f42808083017618ec66b808f08960ffc201840500660e041c6842b24de03fc93880ed0546346266bc0610c72345c6c0808d23fa0a8c07c8cd6a4e3020c88ec0f907b24472937c63905020a1c07682530202343266bc25307b234040f8829119c22abe067803d0f0319fc8d58074817707143c080f701e203e405d8cbb1892331c86b85cf24fd02ee05d8cd70f02)))) (q (q (ReplayFast.packedGroup 6 0x314c07b80f101f247c414d8b1098a7008404f809b0df62c8432d808f01d6100c1c68381050249140de808300c2033c33d867f0f121dec332870318a60a6c95392990afa492467d4c538042196c0308d5119f2314c6a64b21811e03ac201838d07020a042f885f90b2249140de808300c218e41a4906d019e03c407c919d24061924590857d232541b631c906d0c9225fa836c67f0ef61c0c92280611afe35bc3fb83d50a320f1a37dc09f0df641b407b80f101f247c41bd8b10a0db026c01086fb0cb60a3c04f808f248a06f404180bb00c2033c33f877b0d6241b495392b7251a110c89a52b78c764ad622885d6a54f196c67f91bf1a4d41b60109245010606f404d86fb0cb60a3c03080cf0cfe1dec35887030cf61e24390809f017643bc95392b520d94a8e2be92a2a0db020c0de828f00c2033c83692a2a56b061c88e52a7a51a35d2836d06d22394a8e1bd8cf8a0db1a0c3a4876b051e41b2877c08f21dd4a3614780bb00c218e46828d5703da15f41ba82ff045144761bd8d508df700842f8809f0bf2164404d81bd010602ec31c8349051a44743248b2124e24a3407c86faa51b19249228061254549c62219174a3730e3489bc1010855447688e80f101f2480a88ecd0b03da0a34047924500c2033c33d867d0cfe1e243c5877b0cca1c8435d87030482447469992b104b20e34630841d080144766bf808f248a02ec3fb81871b2243be221810f1abb4474201418780c20f640c347f78c7225fa0c3c08f0a32143c1e3845707021014200409b8042026c0c39219254a34420c3c0210136196c04f808f248a06f404181870fee03ac14082a1052e100c6a88cf91a460e342be80f7251a35323fbc1870042026c32d809f25561fdc8f4828905260dec67947f7811e18e41298033080210142018443049e095492281bd0106018431d80cf0cf61e2433792a68df734142be8d748cb702fc6ae41878136027c0109245037a020c0308d1f19de344414986fb2556196c0c346fb8042347c67782931a2a027c04780eb07fe100c2028381071a49c43fb41878d620a4c05d863906ea0bfc8dc409b813e023c0109245037a020c030863b030e03ac14083ff08061014019801f07020e3404d9219053234546898d0d24e200fc1ea80f7226e033c048867b04f61e2433786fb01320e948cd855f0431026e04f808f030e03ac20180330502038c31c90ef052e094404d8b1b81ee03e4588d29d21ae34b204dc255004217c404f808f08060e3401883ff248a06f404180bb00c218e42fd80cf0cf61a043c487690cca1bcc95886492566114486b809b06d60bfc2328b1b0a1a2c440ae84c48137020c03080cf0cf61e24337808f07fe10140c2809b237631342be818aa56718ec2eb52b180c235fc6b79249807e0f5403a50ef813e023c0c380eb08060e041ff84050502008468a8d1f24e243bc0789136830f027c0478021248a06f404180612556061c03692191a2a493c06792af07f6110c689924908054abe90c8d1907b2491404181bd00c2493c06786830e921dac33d87890e42347c32485bf0af601b4047823300664ab6200840508b14aae04780bb0c7203bc07b80f101f244dc129802501da110c696922518b5061e010835f23d2027c0479245037a020c030863b0c72033c33d87890cde061c877824f04a6095401984030802110c20292a78bae489495392a980720262953cc5b189a315c1ec926b8afa4392877c6490042491404181bd06be47a403080cf0d061d243b58d1519de41b62be85be830f023c04180bb0c72347c127825304aa00cc0f8840119da1014836803d0132318204fc501004249140de80831b0e027c8778d53054a0a6c0c392a8a1df14048778d17013e0a040108d87248a06f404180610692192493582991a5203dc951d2a3019d49ae01085011b0e19248778d17069249aa951c6810ed21bcc1b3526f893a058a877c021248a020c0de809f0502018428082971a5203dc06e91fd1b0e0a846a98649232e062e06786830e921dac2df418781ee49ba04fc0210a02361c0c58d17051e027c92281bd010601840c380cf01ee43ba0c3c0210a02361c0c58d17051e02ec31c867f0ef61ac40c38d5306ea0bfc35e92a51a01061e34087690de6061a935cd870bf217c431c92a6831700842808d87248a06f4041926b01ee03c4694922518b1027e01085011b0e49140de808300c2360407c809f0502033c34087690de64a8c68b818b1aa60a9414d92a99a0246fc69452a78b22465c59052a3a48a020c0de8d8101f2018414080cf0cf61e24364829720d70ad4694409f8a02360407c80211b0e49140de808301760184835926b1a2e0a3c067867f0d021dec3b486b10de6027c03692a31aa64a961bd807aa547361c31d86390692192442480ed0216175a04fc28f017618e4680809f1aa60dd417f86bca4d7018431c808d23fa094c68081e70526465c880506b8042113a35ec0610d71062e28081879b0e027e1a481bd051e19241b34021810602ec03080210316027c047844b07fe4a142018d7d080a34741c0838d1ada00fc1ea81871b1e435c62f80f119d60a0414e82a71a62342412c81ed048201d48d586bc99d7023c2259134830f020c03080f90862061c14082a91ab606ec3c04187886203e42e2857b08b241ac8db409f8b96062c6c2808300c2) (ReplayFast.packedGroup 6 0xd7c03086390df647f4942825323d20a5c067867b0cfe1e243bd86650e064ac4675926f19fd33ae03083c7079e0f542be8cfa8df702ec22485310a6e023c201838d07020ffc20280611a2a344c37d83d50dfe1c0c3c4877b0e4219fc22b80cf1a320a04675924e8d4f00848b886a7086a10ec8338d808d4f45c414a81bb0042020c03080cf0cf619fc3c4877b0e421c0c35392191a2e3454947d21900c20e1c94786fb8176018429a8531093a0f1c1ed83d90df54a3e2228d1907b2341e1e3849d24b614aa353d171052a06ec010928d013e1a9c0dd808319fe0a5403080cf1a0e038c937c08d0cfe1dec358867b0f121b2414a80bb00c218e469390e304aa094401781e704460bfc184815d1951438e14a82b09a0f023431c824f04aa19ec3c486c9052a0abc69346a7811a0a5404181bb00c2033c33f877b0d621c0c05d86390d4e34048cb8225044e079c00982ff0612094c1e78cab01c649ba353c08300c2033c33f877b0e0602ec1c381870d4e03ac29a8531093a0f1c1ed83d919bf341c29f8d048d4f023433e878b0cae19ec3c486a70cca020c0308639049e094c12a801d005e079c0f88ccf007a00541028075022a0b7c1ed83d518da341c8718cfa830f0e1c0468061019e19fc3bd8703017618e42be83cf093a14d4075825303ce440204fc08d010601840678639052e485c28e824f04a609540f3809f030e35c2625c10b01d9061e33e878b0cae19ec3c4866f0106018466f8c57007a061a04fc08300c2033c33e878b0cae19ec3c4866f189600f46b68d01189a0e1c04f4d6d80c235b2625c67d0f16195c33d87890cde020c0308ce118960e1c01c809f813e0252946c295010606ec03080cf0cfe1dec3818d1719de345405d8061070e15f41e78181093a34642228534a2e300845908d8722e210bc931d0671b2145c668f808d23fa0d7c8f481bb01060184067867b0cfe1e243bd86650e0635fc05d838722e20f6c1ec8d951b224966222853f0a6145c604680bb00c218e41e38075093a00e401e853518c233b40759170a4ab19fc3bd86b11a3e02348fe8d0b06be47a405d80610c72494c14b81e904a6088c012802f05fe0c240ae8cb2964311345909247854e491a590c5cd18a62c84912d2251ae210bc924c5cb1ae9489621b843119af172c6c04c53850e0a446794b21889a06ec0418061019e19fc3bd87030d622c8468a8c5305464952629c0610c7233fc68a808d0546094c0f38224964302ec2268535093a14c403083e9070e0f3c1e3857b07b60f642e282a30df7346429f8d1a87d3172c66b409b822e0c2483a40218bf217c431c80210136365c1f48d7d0df62c844208d5b18a606241bd807b1a1216442be897898a7365c629828f087e020c03081ed1adb15f488048419642020c0dd834910812c8607880f924c521066cb828f1afa10fc0478061019e19ec3c4866f108234c495b8d8f21ae110c5908c5e908335b46cb8d7d087e0a3c03080cf0cf61e2433f877b0e061ac4420806d0d021da4379867d0f161aec39080bb053243bc6c79225236e15ec119823703ce0bfc12385b706d548960478381255921066cb828f1afa10fc05d80610bf217c431c8d090b2207b42be822910820f3417f8309093a058c65846fb8042026c6cb83e91afa10fc04780831a3a47f468482930afa492437d8d5b03764892924c09b1a3a0fa407b92ab052e34c2912cd6d21ca35f26b6cd7d07aa0f646b683fb1b1d0fa604d83e901ee34c407c85d51b1d47c66848d970bf217c431c8d7d2327164489ac57d163d147614b922487d3008404d8d971b0a10ec1f48d5b0df634742ce851d18a74a94684451d8042026c6cb808302fa18e41bd8d3113c246fc28e897a8df702ec0308639011a47f415091051a12094c1ba82550526079c17f82230d5a1e2436482af251d0fa6010809b1b2e0fa490c91451a390fa6010809b1b2e10ec04181bb00c20a54067867d0f161aec68483e91a3a16741a481ed048d0fa604d80211b2e10ec04181bb00c20a5406783e91a620a5432a43e9811a19f43c586570cf61e24337809b0106018431c8297244a093c1298c5f04aa079c01c8187a55202541f4809f8306005204dc021013e026c37d818718a603c407c92a523e1314e04d8021013e1bec0c3865b051e023c92281bd01060184067867b0cfe1e243bd866f0e421c0c89a807b1a4635443418d5718a647c2590c259164144d60109245010606f404d809f0df6061c32d828f00c2033c33f877b0e0619ec3c4872101760a648778b1b223a1a0e04780610d0541b61ec808f00c244d258dc37b1aad1fde067867b0f121c8433f877b0e06023c341c3d908ba11642868405078e0e042004187837a020c1a4818705322c6c047818701d6100c0198299051a491403080cf20da1a0434186490ed21d24379876b06d616fc17f806d0af608d20c3c18701e203e490186490fed061e14680bb030e49c49595135a36e0f341c0850d25221002836d245051a0184067867b0f1219bc31d8d33256a023c9018d9118a709642218b21a5264aa20c3d24500c2033c34187490ed61a043b486f300da496405d90ef248a018406786810ed21bcc33f877b0e0619ec3c4872100da35fc6c8818706d60bfc588857b046d2c4603080cf0cfe1dec381867b0f121c8494d46fb8136027c01086fb1642)) (q (ReplayFast.packedGroup 6 0x496c15485c50af6172c9318d2d079e1c2638482b50dee1b42931c381070e48cc6c0525b9aae14fc6ac4189804202ec04f8535093a020c030818924af033c33d867f0f121dec3328703078e48d600380748313062491a5249855248f68338d56a46b18e44b851bba23a008405d809f0a6214dc29a849d03064adc8c9c3d9086201848c982a915fe0f1c1c083872466354a88ec0210306447458d5137863e0dd288ed1bb0176027c83d8183226e018404f8021017614d424e85310a6e0f64218911ca32710c42e2857b232546ee0c1802123762c6e8338b1a99bf10fc05d8535093a14c40308cdf07020e1c91991971b060f32919c08f0805480e88a80ec99bf10fc05d8535093a14c403083c7079e0f6c2be8cdea377060c2e6865b2546018404f8021017614d424e85310a6e060c2e6865b07b210fc8c9caff079944761c38d07878e2bfe91986fe813f008431d8445089a175c0c1911d00421134222863b0bae060c01084451636008422684450c76175c0c18021089244dc68381830042113432d809f07b218e42ce8afe9a0f008422481831a0e44de1bd8d529a0f10b404181830042113432d809f051e01840c480cf0cfe1dec381867b0f121c841ec83871a0d027e010844d088a18ec2eb8183013e486491a409f83060084226865b0892111407580df0bf217c42c8809f23262bf489b818306f6315257ec63b012210242138afca32718e4584cd17160f0afc1274afd8c722c2458685b7160d027e0c18021085a020c0c4818515fa091404f91378a3a48d204fc1830042113432d8449085a313c04f8c4c95fb060c010844d0cb611242168d171a02027e149809e848b00e41c38409012e19cc338877b0f161c0c39186fa830700840c180f9048a41aa55ac3090b3a2ad222fc4451ae90916010818301e203e48c9808901ee45c489b834901de02ec2fc85f10c72117c298919d0b9a0914901859121ae0ffc682841d0a8215f43568afca33b01b414c80ec88bf0084224845ea327419c62d42458b9a419c6c08d910b3a09128b8d0671a5944de8338d6998b6147468c4cd79a3e1474630445f830603e407880f70042111467d8d811a5a316c28e91451a3109162fc85f10c72464c6824183848a060c22f46a7886a491c6bf445f811e00842248403071a358405d85310a6e0ffc202906b007e01841ef80750cd21dec392845e8307060c010824508921a9c21f843119ae491c329c08f0892100c1c683810062009c05d853107fe119432946ad87b60f546b44653851a020c05d80611a0a35940f6803f07aa01d433287890ca61ab400a86b9022e0bfc0ae8cac99af498c0104183804202ec12284490a6214dc29a849d011e100c1c6838107fe1014353828d0376020c03080cf0cf619fc3c4877b0cde1c843818cd71ac200fc0c18cff20f6349c89b919d04b2026289bc3df08ad41ee0478403071a009c1ff863b053243bc89b80ec8307091404780210892100c1c680bb0a620ffc20283810a6a1274353828d010606ec03080cf0cf61e24390867f0ef61c0c66b8d61007e19f43c586570cde14dc0f6809b002a32a40c184b3237635e41f1845699af018437d83c707b60f546b4853f1ac909161228cd71ae200841228cd7085e41ae8338d7499af10dc2188cd722910916353824520d645146b8506b848a00846c58d7f248e35c401080bb1b1614c429b86a7051a020c0dd8061019e19f43c586bb0cf61e24390834919fe07b412383eb1afe41ec924409b8376020c04d4d8b889a35fa122c6a70692008405d8639048a45146c585311b0619145814d8387b60f646c1853f1b01362e353828d048a45146c58349004211146c083d901d601b404181bb00c2033c34087690de619fc3bd87030cfa1e2c34b867b0f121c848359157a51646da835c083002206340d1925b2121362e12286a7051a020c0dd8061228a3404421d19724cd09160108843048a361c6b7c44d248d0916353828d010606ec03080cf0cfe1dec381867d0f161aec34b802101760fbc12280eb054e14d4298849d078e0f6c1ec8d6e9087210c353828d010606ec03080cf0cf61e24364906b0d4e0a3404181bb00c2033c33f877b0e0619f43c586bb0d2e19ec3c48721069208ec1af802101760fbc8ab8cfb21c614d429882ab093a0f1c1ed85cb0a82362a421c6a7051a020c0dd8061019e19ec3c48721004202ec8b88299048a361c22685cb0a62360429b923c848b01b4353828d010606ec03080cf0cfe1dec381867d0f161aec34b867b0f121c841a48021017618e41f790e307b2060437d83c70af610141f58409093a4a1c42182450a6a095406c844d016231828b8d1710b9a361a8b8c6a7051a020c0dd8061019e19fc3bd87030cfa1e2c35d86970cf61e243908349004202ec1f7915719f6438c29a8531053a12746c883c70a7e36561ed8d94a2af02ec03083d90df60f1c1f5849d048e14d40f6844d1a15438e05d806119f614d4298849d078e0f3c1ed857b0b8a35be6c8853f1b2933ee222844d1b211bee03083d9078e495c22b46a78376008404186390d4e023c22483ff08061014019838d0df633ac942825304a20a5c12a8cfb1afe349c6b08435007e46748ab90e299f710fc2188d6f24064ac401f9213013133ae68a843120ce346237dc0bb089214d424e808f08060e341c080270066) (q (ReplayFast.packedGroup 6 0x31ec0b98d369af3062490c85cd23b600840418061019e35e433e878b0e2243946ad865b0892354c1c3928aa1cb062490c85cd23b6020c03080cf0d021da4379867f0ef61c0c33e878b0d2e35e414c806d004236541a481930022455a6cad2191a3a11246c5c67f0ef61c0c33d87890e4248649478d169af30f642e68189053201b40418061019e19ec3c486651af2362c2bd823303de336401e80749b170f648724d7988a2142c22783d9004218e4924845103120a649574b07853201b418b91d9046e00bc2bd8165093a0f3244cc1bb037a356a449c0210c72060c1a485111631027e33f877b0e0619f43c58697030246dc04f8d5283130dec0c44397872e033a446c28b0d710fbe046918b112506260c483ef0baa355a1f7c189004202ec1f7888d0b9a41ac21680bb0a6200840be8639087e45246c890ef07f614fc14b86ad245a2bea446c42d0b9a49146cb843f25350fbe1f78189111a06ec04180610b9a47a4067867f0ef61c0c44c8cdf20d5226605d8535093a14c40308d911afe14fc6ca911c911b00842fc85f10c72037c0758445089a112467d845f1a0a36042c8857d17b21674583928c87df062401080bb0c7235e42e683ef1a1234146858649021e2c6444c889b01da0d2491443ef8376020c0308d790b9a47a40678021017617e42f886390b224a6c1f7857d111a2c545ed83490c924a4c68e4d798b9a47a492d81bb0106018406786810ed21d1c01085f90be216446bc8d091a1619242928bdb07862d2a6bcc1bb01060184067867f0ef61ac407580df004218e46bc857d162a2f6c1a483630c9234748b482289af306ec0418061019e0fbe01086391b2e49541e2c3490c8e2c620c4c3ef078a33e40c480bb1af214d429885cd093a14dc6a883d915fe0fd26bcc021010611342248d510cb6354c2be838703024a2c6b0c70119bb1e2c38843c5878a0fbe21884350b9a35fa1e2c18907de17348f480bb0a6a12742e6808303760184067867f0ef61c0c1fa867d0f161c4433d87890e421994298853719fe35fc04d8ca9096635e41f18457080a0f146b886fb811e0ffa1e2c02101060f14204927b18ae147468a43f580c20f6488e43ef83760624010808300c2113422491e9019e19ec33e867f0f121e2c3bd87210e221c0c1f78cff1a02342c1c392630df50fbe04181bb00c2033c33e878b0e221aec33d87890cde112407580df004218e41f783d91b1635c466e83f507e216740038d6087df020c0dd8061019e19f43c587110d7619ec3c486650be211342fc85910892039401083ef1ae233741e283f087df020c0dd8061019e19fc3bd87030cfa1e2c34b8021017618e41f7834903262c540888011022e15f41e391cf19650fbe04181bb00c2033c9359254831306241f78d50a54710cc6be43ef87de062401080bb0b9a4a6e31c8d7d1afe192458c889906923454949c29725254a6603080cf0cf61e243328075000a4402949c639011a093c948c2c101d90fbe0c483ef1aa14a2e93d83f11a22102428e8c5487df0624010806107de496a937c64924bb14f429145258c92149292dc0211afa35fc91ac64913910fbe0dd842d01d6037c0418639089635c467f8291019e19ec33e87890f1619bc34b86bb0e2233741f8800707de358668a851d049e315c12a809899bb0a4406c80df0106101420384091ac2315c28e80571a2a497405843c580c248d20c4c021010601842fc85f108620f640c485cd23d216441e28d5b19f2196c0de857d019e2f6c33d867f0f121dec390870308ba144488e43c5831217348f483d908620084041817d017601840dd80cf0cfa19fc340878b0ef61da434b87030e8e447424e810b078a023c2018027006203b414b815f19b90f1633f877b0e0619f43c587110be217e42c884310042020c1e291b724b6465c2be83f124c749ec204926199de1474626525b80420f6431c925524930d2457d43c5870e0f146c28d87237719245ed511d878e0f341c083872466465c6c3418987b210c4010808300c217e42f881891ab633e40de85cd0cb647a42c8857d019e2f6c33d867f0f121dec390870308ba14441e643e998aa1474688418987b210c42288083017601840dd85cd23d2113c06783e9093a062404181bb00c2033c34087690e8e19f43c5869701d6037c010817d0c7233748e692a104a612a40f38d6d192d0fa633f877b0e0619f43c586970cf61e2439081bb01b2037c1ec84310042020c05d8061078e0e040088401031e10140d184570a6e07920c4c0e50bfa17c490081628307018433e867f0f161dec34b8703078e027e0dd8021010600441c3819306920fa2010c0210306027c07b80f9247a0dec8b8409f813e062483580208e13172c32d409f813e447492391bb00f61c228ddc37b0e114476228863b223a1c241bd85d6a23b06242e6911d1a4e45d61428cfea23b027c2e681890e12359605d80610c720aa41ba85c505fe15ec693926119fd1c260c481831aa10626010809f030644748dd8189248e01ec91e4189a23a00848a991bb223a008405d809f0a62060c9378189086e1c241ed83d51b06496c047840305520e348ba8d648e13027c88e91bb004202ec29a849d0306492493780610b8a15ec2e58d2d24c61c241e5526f8b9634141428d2c831346ec88e80210176027c29a849d0a62060c030818907b6) (ReplayFast.packedGroup 6 0x5fc31d809f0bad1a2e041818980c243f204fc09f017618e40c482a906ea1a2c189831f1a751a2e0bf8d270d1645d46b2468b817618e4154837505fe020c030844d19fe35f414281bd237a033c8da8d148313027c583809f0312354222fc7730eb1062604f845f050e062222fc17f1a4d027e228817f0c76027c2eb43f78be217e42c88d2319e634cc69881838c9215f45ed409f813e0f640108183055217142cb8b4b0c9a2d220c1c09f248e02ec0c181bb113214d4298849d0a6e464a0c1c09f07b205fc04180bb00c2060c92880cf0cf619fc3c4877b0cca1c0c35883f7069233e494c86b900ea15ec17f80070b8a0f1c071849d02aa058c65043f7804218e457d423f810601840bf9251019e19fc3bd87030cfa1e2c34b823b004202ec31c921b1076064c0888011022e0f1c8e78c9a830705fc0c1823f18a60a1467c423f8306062604180610ca9060e0bf8d231a1a4a14590845f1a61027e228817f0c76175c0c480eb017618e4226809f113244dc8a3409f889611340c4921901d60f640bf8021017601842f886390bf6027c1ba82ff06260c7c262818307ee0a0c35e8baf047e2c3a1fbc3d902fe020c03080cf0cfe1dec381868b16261af41fb8d4702da32c21fbc3f725011af669884a91935060e68e8d1719320e1c6a584a90d22489c1e3409f889611340c480d901d6039406f83d902fe0084041806103064944067867b0cfa027c3c4878b0af61c8434b928708ba116420286bd1b0a356c204834918be06440d180ae8d7b19fc3bd870307b2008403088931aa60e1c35e83c68307112c226818924320f640bf8021010601846888d1d1a1a0a1c067867b03061e24390845d0d7b14445a5418988a205fc31d81890bad1ace6918d831a650626075817f0176018431c844d031203240de88991a1234c41ba82ff0cd2499468e466981d6037c31c8253049e079c12a912e83131134075817f010602ec030863903120dd417f86691a1234c414280cf236a362a334c17f0cd208ec35991d1051633ca359c669017603ac31c818906ea0bfc225817f01060184067867f0ef61ac458d83f70d7a34021fbc08300c2033c33f877b0e0619f43c587110cf61e2439083d900420e1c0c083f7078e15ec24e915b047a117429b89108cd318e407581890896037c1ec817f010601845578253049e00bc0f882551b161acc1428ccf007a01d4334877b0d9a0ada359c0eb01ca05fc05d80611a521acc1c3803d00ea19943c486ff078e1274254815f1935362e07580df0c722abc127825500c2033c33f877b0d6243f458dc0bb01d618e41ba82ff01be457c6794aaf80c2343467782850ca9062622680eb01be0f6401080830c7206246ad92a11a3a09161a48974831303ac06f83d902fe020c0308639048a062412981f108be33e46918cd9050a2aba22fc3d902fe020c0308c53019e19ec3c487210a7a1172122c44b01b2037c1ec817f0106018492880cf0cf61e24390845d08b2224c2028d531a46102420390fd18aa45fc6a6418981b205fc04180611a1a344414380cf0cf61e2433286c900ea0ac401c803b04aa313c87b8c6e82ff02ec156818902fe091422f90ff248a41ac6be445f848a10b414c843707de43bc2e7914887df41ec6c04245885a10c4217907b1ae105fe0bf824503760dec58d8898848b0dec122817f03120a6490c806d055a008405d845f21fe43946ab865b021e43bc1f780ec88bf117c68a8d791aa235f46c1c6390692192458c4d799afe20fe2238d74848b0dec1224713819e337433e424582fe062414c92190042020c05d8061048a17348ed80cf0cfa19fc3c5877b0e221c0c87c87131af22104298907b1b16360c1c38d3721c51c4e0c4829902fe09142e6806d004202ec31c871306922c6441f864901da043c6c8424582fe062490c808300c2091464a91db019e36546ab84451ab5365633e878b0e2205fc64a8189243200840418d95108211142248cfb1a6e360264ac44d088e363a122c17f03120a6490c8021010602ec030824523b6033c33e878b0e22325487ccd111aae196c8778d371aa532560108639078a1c4e0bf8189243243e2122c639088e355c1e28d1882ff062414c806d0042020c05d86390e2632540dd837b021622640768089011e20fc6a88c551aa605fc1224c9586f61c4c0c48c95248e43946a843ef87de354a872d219004202ec31c8d7f20f634541a48b170b3a35c264ac713031248640108083017601841ec8c950b9a476c067867d0f161c446bc8d110cb634dc83d8d529af319fc3bd87030cfa1e2c3888697031248640108083017601844208535093a41ec1e38d8b002249d2420c0210106365c68e88411a6e361264ac71303120a6490c806d0042020c03085cd23b6033c33e878b0e2235e4688865b1a6e354c0478c949af31c4c0c48299243201b4010817d017618e408580ed107e226c324922c8e270dec3894d3b995205b469d4d37870e49ea589c3c700220e1c0ab8caa922318e458c8b130a222c3a389c71312222c1e0dd8d5092231c4c6a88189243217348ed808300c2033c34087690e8e1c4c01086391afe49bc68a8349162e16746be84491ae11c4e2e681892432008404180bb00c218e41ec8d79037606e444c8d110cb632842248d53070e16749458b170e2605fc3bd824512221c0c62a81b3160e))))) (q (q (q (ReplayFast.packedGroup 6 0x47a4341819d017601842fe85f10c7203e466f808b1a42068441d832f02360a5c5838841010a033c33f877b0e060fd45d984a92285337e07c91490042333465b8cc50afa027a41dc63910753246010927c8d071734010819d017603ac3418ccf047e324490c924f19f635e468a859d19be35c267dc0eb01ca173490c8ceb1a4218e406f80bb034200bc0888ccf085a476417f8cfb21de1a9c6c78cad1a3212a467fc08520e933ee2ea844e99d700840ce80bb198e3334877916a992300843418ccf01d6037c2e680bb0c7232446618d21034200bc08d82531906337e8778d74999f03ac06f8021033a02ec31c844519f611246638d810342167401782531a3132462f885cd0bf2164434180eb004202ec2fd8c9121de36446638d051b1e15f46908649195a1314658c4a9178d3246010823f0b9a47a407580df017618e46488d21034200bc08d8c9584a6320a583c5f10bf2164468e8b13160d324621680eb01be00840ce8639199a32dc662916b010e14741298c4903ce03c46b646838d06037c05d86390fee323e6908c878342046c640cca902ce3202641c021033a2c445d98b178b3a2c62588c06f23611fde0108cc28d0703ac07280df0b9a00840ce80bb0c721a0c69081a1005e046c129924f0d6608cc2bd87f70892320c59047f78b9a1a0c69086b301ca18e406f80bb034200bc07582330af6094c927803107b203e4228842d0042018411f844f0802101458b8451089e008411f863901d6037c05d8683034200bc129924f0236348407c842d00c21fdc04280cf0cf619fc3c4877b0e421c0c83688408fef18e407580df01761a0c0d0802f04a6493c07c842d004208fc2fd8d210be2131468f8d1d19321924254888516211ace31c80eb01be02ec0d0802f04a6046c6908021033a1fdc22486b3190706fc6598cab17b3167464c46b3a49e00840ce8b2116261acc2be8bb399662ebe0b38c90964303e4216809f163332ac0b38c828fef34842fe85f1065e18e407580df017606840178253249e046c01883d901f21144216802100c208fc2278401080a21043fb8b17976602140624b15a2663182420ccb102ce323a3fbd24f01f201844208b13010a1fda589cd1f0afa33ba420c5f10bf2164492780f900c22c1c0428840960f347c6778c990c920c24579468381f210b4010819d00c2333414a8b07243245048b58449047e332c06786490cf619fc34087890ef61da439087030e8e1a0c92e4b078042333414a83d901f210b40ce85f90be2164465b857d160e45ac2248ccb138a46ea583c02100c214748bc8c48938b00846668cb70afa17c42fc8591052a03e4228842d00c208fc2278ccb0c9222c4420c0cf0cf619fc3c4877b0e421c0c836483b811606840118c4a8d4f008405d80f101f2316c8998cc68cc3059c64342458042113411f844b085a037c05d8639048a33146c28d011a4206846558111061249da329cd21193218e404580bb0342046c2e7c16718dd0fde1e383efa23e1992122c021033a0fac0bf423f837e070c6588d21199505fe04383d900c2031606791210cf5027e03080870cc20602010c0bb0042027c07780f701f203140bf929d1a5a022435382a9088e0de4901417f86f60312066ccf90cb617e42f885911aa215f45ec40c58042027c07b80f9018a03348b88d231a6648d469840cd8176008404f80f701e203e406285d50bf217c431c8d2d1aae36446b483491b062c5c58c8d8f0b3a16dc6c08b1508920fbc2c840c5818a111c2e7809f01ee02ec31c802101f208fc1228d22818b027c07c80f101ee008431c8d2d1aae09146b4409f804205fc06283f70b9605fc04f80cd018a194c21680cb0042020c31c8d2d248e341484a8975047a2712329c5b506be10b405d823f0e1220ea062c0cd004218e44208653248a2c4c5838349162e2c642dd80c4960f03343299245013e196c5838d5a8ca7172c3294b1b84b22802329c841013e355c6ba80cd085a491c04f8437087a36043298d8e9083033442092451626031421f90671af92c4e0669245013e36446c78b07887e41aa420c0cd107e345421e8ceb1a3920fe9429224847f34b468682a31a7903360bf8021047e03341fbc0bf00f617e42f889c9138a16dc1fb466980c219a241dcd19054220ea066c23f019a027c05d863905520dd44208283160e172c17f80831a0a0c7c9238cad107e325408b81b924ed2c1e0668841050602ec11f8aaf8c72270e154837505fe224e0309264908308fc15480cd013e172c41dc0bb0c720dd417f80611a3202348fe910504a6341412a81e7050a44ba388c49d0a6908fe11f9219013e1a2c0418061019a05fc93686548d6746a4685423f813e08fc345808300c247a4067867b0f121b2415a80cc8d1706ec91e8898847f08fc2e5809f004218e41228d56847f172c066809f0c72341468c8d5705220234151824f0376095434540cd82fe008411f80cd0d4f349c03d8cf31a6617e42f8857d07ef16444e1423f82fe349c0bf8d230376020c03080cd1a660a54067867f0ef61c0c33e878b0e22027c696802101760fdc90c8d0d047e1acc1ed884124b234ba1fbcd331a5a0fdc2228cde819b05fc04f85cb1a59027e0bf809f085a033421884351afe1a9c6b28435086210bc6bf92a3004218e46a88d71250a0914675475986920c24558409f88a2) (ReplayFast.packedGroup 6 0xdd206fc37b013f008404f8c67197e18e404580bb0d05027e1fa80210176018404f808f01be01b490c8661030e062405c80cb047e112429a853124660ffc488849d07020e342028d210966330c3568543078e331c37f90690b9d06260478021017618ec31c821f1986068401881890805087e04780bb00c218e41fb821f03421ae4018811b080610042168443080a09140678085010244cc62742458cf61e2439082450b9f0f6422c421f804202ec0308cbb1926450466680f7087e033c33f877b0e06087c9198381071a33041ea83c7093a12a429a8cca87ef008405d80611a4232ec8a08ccd01ee10fc067867f0ef61c0c10f923300620e041c68cc107aa492a10fc63b0313110c2eb41878896491a06fc09f004202ec03080df0172032c11f84490a6a48cc488849d07020e3469084b31982330c356803f07ee01d206fc09f011e008405d863901be323c66140df87ea027c629817f011e02ec2fe85f10c7217ec06f8d2103420cbc01884030d66110c2248cad1a0a36446c784c5061219242548ade81bf314c0bf802100c2333465d8cb7231e10fc07b926901be48cc1c68cc107aa4a6432f800b0449037e0108ccd087e463c65b85f10bf21644221844901be331c4e2888e82ff008405d806108964a149198031071a436c6608cbb1986450401f83d501ee01d433287890cf6033c21885cb198d027e04f817f2432324431c808b0176068408d8d211632027c0bf9219192218e404580bb0342046c6908021033a48642e7417f813e0fd4010863b030e05fc3fb8639011602ec0d0811b1a422c6404f91e907ea05fc3fb8655031210e421d842f043d06268ee8639011602ec0d0811b0d72348435e808703111af66398c9a8cab22c4420417f813e05fc90c8c910c72022c05d81a10236348464145cf8caa173c2ce8bae8cab2f6465941df9a5234342ce8d3282ff027c1fa802123d205fc69081df047e24443598cce83bf0fd404f91e902fe18e404580bb0342046c01785f11a4217ec57f883b013e47a41fa817f0116348431c80bb0342046c32a809f07ea47a40bf8d21108618e404580bb034204442fe85f1065e1ae48a481df0d7a47740c4c2550311210e2fd85f1098a17e42c880871b0e32ac6c291970952220235ecd292472326c35e808720e9077e0bf8d210d72452403081df160e2104042884295ff18e40758c9482ff17c42fc85912292008431d8ccd1922331465b817f030f453411f417f8afa021c0108cbb01ee061c665864913b9037e046802100c218e4075825303ce4404112823f0cbe0f64667409f813e1fdc0458d21017618e4643409f81be491c06f817f1a4224441fa86b90c72022c05d81a1023617f42f8832f013e0a8c0ef8b189223008405d85f10bf608fc41dc535115e14c235cc0bb22664a720efc387086e021c6298639011602ec0d0811b1a420184067867d0cfe1e2c3bd86570d62194c0ef8655992e059c63641df8c72022c05d81a102360444690806103da005401d8c6306121ae204fc639011602ec0d08023005e446469085c501da094c2bd80ef0b96027c0ef8530813f314c01085f10bf608fc262809f1a0232ac6c284a90612258204fc061010e10dc04f8d1924ce34120bfc0df004233141c3843707ea008465d80f7017605fc29886550a82332232ac0bb0a6214dc29a849d004201841ed83c715fe419c663417f804210dc043828701ee018411f865481bf0fd405d863901be20ec69081a1023632041fa863901d6037c05d883b034200bc072817f0d4f16241194661a4a249b4686417f8c72037c05d83f51076068408d8d21088e09140bf8b18848b1984656417f870e10b41fa8c530042113411f84470d4e018431c80eb01be02ec41d81a1005e094c690811b16220214067867f0ef61c0c2f885fb098a44640ce83d9164209140bf83c70af6102435e915b047a44cc0f0891118bd20ee010844d047e111c353842d01b203ac06f8061197633146638cc3050e021c0bf809f080a101c204857b1982312402b80b104aa456a1fac021017618e41fa8cbf18ce022c341c1a10236059c63d43f58b9a02ec31d868307ea486414c883b19d63244228808f07fe100c8dc919c87eb1a0c01080bb0c720fd458a808f0806330c01881a0962b0fd42e686830042067405d86390fee022c69081a11076046c14b8bb3162e345c458c639011602ec0d0811b1a4200840ce859d1621210631c808b0176068408d8d2117650fd62e691e90d06008405d80610c720fd429a849d1082023c201803300620e0486d8ccd196e463c21f83cf0e0e1d2435a9205004201848b38cb890831a0c05d83f50a6a127429885cd23d217c42fd88411a4222be2a084c0908345240108061199a32dc6628c910afa0e1c90b83cf196a1c1c0f487490d6a08921fac5f10b9a17e42c891e90d06008405d8061047e0fd4047840300620e041c690db19823334665918f07aa10fc32483c911621c0c3bd867f019e03c435390d718910fd62f885cd0bf216448f486830042067405d85fd0bf645241fa88411a4220ec19784c5052e2c1c04288af0b3a465c6c28cab0c9232c2457c639011602ec0d081111a42008411f8cb3239a342c184907501e22c52420c5f10bf2164401080bb198e333465b8ccb1922043c324857d011a0a5c45780ec87eb17348a48021047e)) (q (ReplayFast.packedGroup 6 0x27fa2dcc0650376020c21785cf18a2317407d80cf0cfe1dec2dc8c568b9f0d2408280690c7210244ff825904b6442466945bb889a14d424e8c530376020c6868c4f1a32346c079842f019e19fc68a877b0b730e1c1eb92308a3b0f141f4c04b00d2444a1e2c63b0c7209ec21383c506920fd41f48d2d1b1e09642808a0087eb18ec13d863918a2317c280830314010fa631c840913fe2c1412c85011a610f1631d827b1a1a313c68e8d190a0210245098303a38a466a066cc530376020c0108c19186e306c60f806501f610bc1a481ed019e19f43c586970d76090412a825904ae301c60a808900aa44ac07f8c0b015a04540d1818c80f3008431c807901b6039c0db80cd197e33146088cb7010e0194148830324fa333490b851d049e094c21d8cb51892095400e804307d2091407a83c487d300846088409078b418c6634303855a4932027c04f20e1087e0108c19181e31043d98c3f06120fd206fc309022e0a440328639069207b45588ab90452146406f86b4819b020c03c916d0b9a452410f8d5319f2196c6a891eb070e15f40e38ca1022e03342ce8d1107d2485c66c8043002a195c3c5870122ca43d2066c5cd019a14040e58d5a843f17542f880790b9a17e42c880e701b617f431c821f1a02361c8cb81c7065e32ac1848ab306922c2210fc079039617f42f883c5065e01e42e685f90b2245b407380db0c7618e410f80bb0a3a093c12984270b7609540f385cf0c8a1954181837d19ed0f160e38078817702ec68e4079878a008403c8c10878b0f140108c2700f301e40468639052e16e412946558c76109c1848cad188e32a42048afd0afa0d8c5c446458a3a08ec322865924c2195468246458c8a2b8a32cc57d1aea315c32ac409159616dc566464595e20fac56445cf810632cc6c88cd724a635fc08b85ce878b020c0dd85cd229245b431c8079011a0a5c1298025049e095428e92170c8a194c2dc83c48ca7043c22280ec8c8b173431c8079011a0a5c12981830b73041c2dc41838be217e42c880211832310461787b3030630fa2e7c3870086102407a8099002a196433945bb8c76109c31c923b195a311c2048b0516ea0d8c56243c580420f1461945b9804a100e00e8076878b008460c8c37182a301c1488043081203d4122d1810131037e3a4868f02ad01e61e285cd24fa17c401085f90c72164406f8c271aa633e46a8865b00d2041c2be859d00f2033206fc5f10b9a17e42c883c524fa17f406f832f0c720d241228d011956361c8cb8309156509161e285cd24fa0d242fe85f101be0cbc12283ff820e0fde034807c848b008431c8c19181e2ad4620421f869217f42f8832f0bf613141228501043e365a1e2c5cd0bfa17c406f832f1a2233bc64c830907890fd63248ae4878b347c2fc85f11a2a1644589864515e5091631c8ab1161e0df40aa8c970602327a0c4c5fd0be20cbc01086391832303c61387b30eb1037e06f85cd24fa077c03585fd0be2062203ccb1f030a01e448e421f8b3a47c20efc0210bf217c431c8c19184e30cc62083490b3a164489a8c2e83130df419391ad02b905fe28080210c720f1461340df8042306c083806b00f902ee68f85f90be234542c88b13194901fe028807e813f012c8894021813e0dec05d8021048a027a05dc09f004202ec31c82a506ea0c4c90c818901be44cc892817f0f5e1cf48cd417f8042027c06f807b0176062404582a500da446431c837503ba03b4226831f02fe326c0e08d308313027c01080bb0c720a941ba831f243205fc8a58d6f1921008604f80bb0c72062404780211a420684018840301d64662010c189011e037c0bf80b90192027c01080bb0c7232dc65d81df19720a841ba825305fe00cc334840283bf037c0108cbb196e0624661817f019602e4064809f033a01842fc85f103be02fc2c8918f227224e48b391250cbe435c1ec8cc683bf05fc05c80c9013e02ec5574189813e02ec31c818901160684017915d031202ec06f809f0042067410f80bf03be44cc89287af0ca6167412c8c58843f027c69082a92331062606f817f0172032404f80210176018431c8cb71976062404691050542094c12a837503ce442a0c4c02102fe02e4064809f017618e464889c3197105fe04f8189043e05fc06f8245830e01ea10fc09f048a0dec35c417f8312023c05d863902fe0684018840301d6087a0bfc18901be027c01080610bf217c465b8cc319760a140bf80bf0b2210fc2be92690fbe46f20c4c09f03120fd48e5809f017618e4152837506260fdc0b6921487ef027c05d8639054a0dd418f8313004247dc0b991f487eb027c0c480bb0c720a941ba831f0626008465e816d1925062604f85fd0be206241228d210d72477c1bb832a848b03dc04f802123fd062604f8189050209146909198848b027c0108cb7050a47fa0c4c09f017618e40c4808b034200bc8ae824501be027c010819d00c201bc31c83f5017e077c21f843b0b7216ec68a897f047a46121fac245085a062404f8d2105524a7c2e242458312027c10f82a1048a02140438d16848b00840ce80df013e062410f82a10552077c05f86530b3a46fc680421f9a42466404f418981be027c1af80211976331465b8189087610bc3848cc6831300846628087013e02ec0308639019e46f433f8c9119721dec15486b12322) (q (ReplayFast.packedGroup 6 0x67e045819e8d8b0f9c0d040bb811a02ea11fc1bb047d1af6306908c8d7704248b0405180a241da35cc02118811ad60108c3e8d67008461d46b1804230da356c02118651a9e0108c2e8d2f008461546838042308a340c021183d19fe0108c1a8cfb008460c467b80423052338c021181d19a60108c0a8cc30084603465d8042304232cc021184d16ee0d985ba8cab0aa48e9464580d6443a2f4c76f0d89173e2d7863e8b7703fc04480af20ba02b2292c06b0fc114862d982788a3b1c8422d451b8a32145c920836a88a7072c2a081e4880718d427d43f58e921bd21e2c6b10ef61bc2181c021181e308c1828c1884831444512421f8dee1c620d0c37b00ed033e04080f304ba010c04a4079802a197435a407780ee01e404580210c7207140d080230036423c6198c27010e071488c81ad034644cc6908021183e303c8d78c0718160a1c03181bf0082087c04a86710f1619f42dd80cf186e10e48338c3e843f008412a825923ba306a05dc639240901de03c8639011607140d0801b004644640d6810b1a420df403b8021181e302c0b48c2280fb018c0328c9680f301e403e8cc51986019c21b80bb197632fc1bf80211822041490c8cb9051a450403691c500ee32d400d80370096014412b817f1892330464980f3081606fc12240bb80fa01e490c85cd24f901f603e80790176348c0108c27020a48646888d5300da18ec8e2807719b209e4026804b22f6014412b8c7b18aa087c6a640bb80420904613407d8176041403e807882ff01b40e3831702b902ee1818349017601e490c817f00f20fd400e83c482ff008431d8c41229a05fa1e2d219078a03fc0448021183e01b431d8639054e0fd40f78c1504f2095c0568a0103b241fc3d943f5854e0fb603686a6878b008460f8c330c7618e413d8c070caa09648338a031402109c2e74303817601e403692190042306c0828d171a1a18ec8e2807704f20134025917b00a231bc627919b1a26087e21481a50816236205dc0790b9a02ec10f8241821601f6036807c843f00846199145188102ee0858079243201b40108c1b215201e490c8c4f0042306c68b85e90bfa18ec1be8d0f0312334417a80bb009a45ec0288c6f1a2610a40d282e3081623920efc1c701d9062603691628177042c89e409f83de086203cc0790176331404f818924fa00840c18c10831332dc0e5844d0a6215046648535093a14dc65d9067198e03ec217806503be330a04fc0bb198a021c03c8cbf196e314c65f823f19760194665925f0042304403491c5196a0c0c04f8c48817701e431d80bb1aa6087c8a68188843f33e469181890396113491e85310a8235642268535093a14c429b80fb085e01946a881df870e0f5c68341899ab614040108c27238a060c6918cd90c76344413c82571265033615185c4817701e406691530175060e0828069011a18e48e2824100ed05fe0108c1b0f66360c61f40bb819a01e462981bb0106008405d8c331a0234a46c28069238a01949228ce10606027c62c40bb80f2033401080bb0312060c60c8d0900d214043248897013e05fa0c1c18900ca05fc1f4818282ff10ec0ef808d18a606ec041863b0c7205fc07180d701ce087c8e2827f08060942181c25d01e643f210fc0210f6630fc8d78649019e1a043b486f30e8e0da429282ff093a058c10f418983be314c0dd8083004231046cb8069238a49140c4809f18c1062667680f304ba06220efc08d004218e460f8105238a077c120c01d0096481c12841df804241bc60f40bb8482033403c80bb03be0fd428e424180f2090406683ed017509060108c1f1a1a191428e4189a262342a0bfc08d0c7618e4891824e81bf11142eb40cd81be18ec03c80cd011a0a8c31c824f04a607c413f80ff03ce009462985fd0be203a40e385c5065e15ec85481cb038e008460c8c3f181e019411281170612490a06fc63b00f2033404682a30c72093c12981f104fe03fc012801d18a606ec041883f01da111c8b680df222618e4151808d049e095489d90fc81bf00848898c1e819b06ec2fe85f1019a039c07485c50af605fc6808d17038e072c1978cab01be36120bfc0cd01aa03840e381cb02fe090485481888483035407080212152306a0bfc07902fe0fb40c48645078905fe31d827b0bfa17c41978021183634346778d1d19321404184830313ed033603c8c530376020c01080cd1866340468b806503da0d241f48d171a5218ec31c827b18b209640798a010482281c35d878b0cfa033c28d8d8520ce360421389ff08a627f2066c079019a419c290864507da0fa40bf43f58096418a0bfd067004205fc61f43ed869201e462981bb010618ec31c827b0caa0fd412c80f314021fd4501850107da342406781ed246d195601086390f662c6c60346458692043483380210c7618e460f8d3100d214048e2827919a6280412d90a918a114868338c530376008460d8d0d19de347403284390a020fa40108c1b20ce34740868083189e03cc06786810ed21d1c32281e50a6e15142908d1b093e3452322d17b20ed16e634080ce819b01e406685b919de0d241f48cf319de341431d863904f6109c626840904b227fa2dcc079019a14741f485b88b7710bc8d345b9889a14d424e85310a820194629863b0c7209ec21385bb069216e46968c5b04b2280c50085cf87d6) (ReplayFast.packedGroup 6 0x39f47b982591ee9341e044808b036a0bcc1a148bb811202341be8276905f02340458d07105e22d411e83791ef920be45d882e9a0f20bc16587fd1a0e22ee1b188ba9a0f0224046834d0dca1d2c1be827b04ee16c410088ab19f222d257ec0db15f934162c186049a0316b413d4cfb91360d8c4134cf98a9a158a679c02b04311eb632687ac99df183431f4ced8a1e1412418c64d106133ae311863699c30a7c0fb823299bf33640f785930431336614c8cd099af015c05841ff935226541ce898283fb07f40ff860499a7021414191fa99a307bc1194ccf8a8214ca665c43b070e15f41e74cc98522070c8bb4cc783d2081220dc41b0c7d33060858cbf839603b265dc29704c607c41254cb580d6130a613c475184d32ce2a68566996310242038e58995b39840b78e489957043407f8e5e95ff2bfc763843b1d8132a601c8409012d329628083f08cef096433b4ca187c60f7c7af4aff885e2bfa64fc0590295326e33780948cef025433b9208993316741f94c97811a0a840764c958b5a02c2649c05d006932462ac86290c09323e2bc85af0b6202d2643c28303d6095c1214c83839a04840b24c818c4a0cf431b4c7b84e604040584c7386da0b541aa4c6f8a96158a0a7c46f0992121a0a4c14f003605221dfc74b0ec50ed61da801f077d31b602b841d071a0eda633c6dd05c9318e167835a8bbf1cac3a785610bbe1212630c2cf05f5317e31584c498bb18ac1944c5b88ea125a62cc75d0b49315e23a84948d871d243614c55875a15e2629d0c923dd314639686e4989f143c2834c4d8106021c61184710e7e1cb424347238dfa1c8a09fc13f093131262ab85550069311e15c92909883050417d4c3f8e3a1d0261dc2bf0bad30de164834e986707c41264c2f810e0214615c54d0b49309e0a08494984711c42844c1f80ca1c1c8b990c322ee002c1124c1b810e10ec3874c1981124a5a2c0c01b0429117e22f8580982b015c057436b86920daa608c6fb234648ca607c2f300b2086a605cc0f0372302a607cc0f1e3207047c24c0f837e06ec0e18f1c981706f40dd8f56980f46543804bd981f203c407b8eaa87df0f241f780748ee3072c860470580c612a43b8870502ad2ece306860904352ebe02580ae964304842924b1f820e01fa58dc21704320b4417b4b198b9218fa58bc60b0c7d2c5604481b4962716b431f4b11a44e0f1a587c085051a446a584d10d04452c1e16682f4960b0bfc1a2837495ff10d47614afd80520572579c02f02892bc6336872708b92b8e2e9863e959707540ae4ac9803641ba0efc06b03bd2b162a58566956b03ac2354ab38a8a4202558c34903760632557c36f01d9194e14d81d70ca527fe0eb89fe944b051c0a7811d05e9284e1c183c6940712740af4a018b5618fa2dec6b70dee16f232ac1d300d619524ffc2a920fd27f62b6860493ef0b241a549c5881a025a4e1c033043524ce2e8863e923b166410b49118e82415246cc033077122c6303863e912f12a40ab4893805e0872447c4b302c520fe07b883e911b46ac03a48818cae1b4a28ec70f0a39210e1c183c8907f0964141883e8e731ce42f24841a29e19aa41fd155048520ee1c8838f0c0909d602a8275084202c23fbc5ab01611fd6210863e8fc3013483747b3850a1e0e079804304ba1e0a3c7c10d08d51e362b9863e8f171e240af45bb80a616ea3c4c62b064d0cb613a863e864b0c942fb832c8f0702048ac4245810209123bdc06522010e5e03283968ef30a14449465f80ce197a3bbc08524211dd60438d3681370a4404d4771887245923b7c059212d1db631c909c8ed710c48db476981024aa23b2c0210f651d7e02c91c68a5f0084297407580c201d20c6c0830319088e03282228133020404c4243810a090a0c7c083031d064e04181928797019c1e543c980ce0f2204ac08101290fce04383f2878f019c1e343cf80ce0f3a1e6c06707990646041819084530194114422580ca0892113c065044d055e031815687e3021c1f840978102025a123c085048d1d6e3c187748ea31e0c3ad47378f061cda3a5c7830ea11a7e3c6869e8d571dec355470f8f1249ca37cc7890e1d1bae37c86ea8dbb1be436e46c78df21b1a352c6f90d491a5637c86948e731d2c39c47318e961cc238fc74b0e3d1c363a5870c8d471d2c351475d8ede1d923acc76f0eb91c763b7871c8e171dbc38547538ede1d4a32bc78f0cad1d263c7875e8def1bdc3b647278dee1c9a3a3c7490ed51cf63b48746802b1e2c00a46fd8f161bf2354c78b0d5117963bc85e48e331ddc2f246578ee2179200ac65700291c261a481bb051a0d92381c06511191bfe03691d88deb188c86a46f3811a429a05ac089016902c604480b085f3183417c42fb8c1a0bea118c06d04610ff604783fc8803023c200423980da08e211ac06d046908ce0368232846f01b411b4253811a094a125c08d04950936046824c849f02341274251811a09421abc63906ad1256305849482bb01ac0ae416380d6058a0b2c06b02c902be04480ae815b022405640b3811202ca0b0c06b02c1057e035815e8af318242bc449b8c16126a24bc60b092d124e30584928933182c24c42f78c1a0bda17ec60d05f90bd630682f48c6f181c31b435d8c720d721acc63906b10d5631c83548de3022c82c419b8116066a0ccc08b0331)))) (q (q (ReplayFast.packedGroup 6 0x59c42e481d903a20861ec83df1dfd20760348dbb07a236e23e4c8530c6a1f7407280e109de14cc4288d6500d601a41ec83d11c3e37547178169092237023dac8530c6a1f7403587c90f6a1f0c1ec83df103a05cc0b68ed509223d6240ec06b1e9640340b384911de51ed642987c909de1ed440e8d6910991ed642987c909de18d43ee80690fa611543e68d691042165c2d5882d07861a9c70b8cef0f6935a60aa885309de0394070806b00d214cc6ea47c99ad235bc4298027002e16641dd86350f8601ac03487bb0f921f5c1cf8e15060a37326b7c7dd0b32214c31a8027002e0eec3e183d907be40346b7816d00d63d641ec87c29adf009c00b8d789ad3214c31a87dd0c0e01b403580690cfa35a424e8d6f1aea35f40b68f2f1aff35b431f4d7d80da009c00b8fc31af316641dd4d7581f20384069806d00d60f7c01f8d751e5a3f140b3843107063b9c1e381e503661c040d18e9d232a27126bac03f07be03e4036806b02da3cc403a8431070635c6332911f078d35be03680690cfa01ac01180171be637bc6e3843102d236cc0a581470366068c6ce8cef01ea35b46f883d10706011420683c7180f301c04b4d6d804e005c2b883ba9ad313d44294d6580d601a480e8e3902da3d9a6adc5b10c7d214e42987c29a8f04cc245485390a61f746a380691c8a0f6482348538fa6134c42986230f993566312833d0e71355e036806907ae0f8c6f94d5391020b926a8c2e71a9b211c2b048838f8231ba429c7d310a6134c44187cc9a6f34dc43d84e71099220e03584750981214e3e984df0f911f766a387dd110601ac26188531ee20cfc696485390a634de26987d290a701ac44184c310a51f7644186371106353403584c30c4218943e687c30f761f741e18d369a9b03940708ceb0a65220e6a388829a9708a434681569a8f039407085309a7b05cc0b38f4c910701a435a860700d618d449988829a77387c7a881671df1220e8128f6f02da3902429c8830c9e21ea428c8530c9e214269bc06d00d640747b383051fb534ce09991ef0db61cc43fe4d319a1647ba697c2d5065d34b63e681550f751ed63dd83330f691ce6036806b059a0caa30ec61d0e7212aa694c2850ef5197e32f82249a4f094c16a83569a470e0c1e983c69a4307a468fc29304493476249814a9a37115c446c88d0e49346606c80d70b8919de1c683fc8ceb07ec11840038692096433a818d0006003c33b46758d3608b435f86750eee001404a4d178a02064a33bc2830ced34560dc811702ad342603181c123f5341e1bc83549a0311ec1ca860494f7047400e82d1028924261458228900b06fc0ab45bd8afa16740f685bd04491e1e36e87870c611e8e3d1812f026624223d1c8eb026229ea3ccc8050f3204cc3d14805826204bc4024cfb80da08cc01580ec992f15342a88b8098cf18e431f4bb388ea2bf6315860491770e7c45ac54d0ac1176e2ed85dd1a1d22ae1ce8560914f072464b489f8a961584207889d8e3e1d5244dc62b09752256169813b05f52226287850290f316cc055827a90e3015c05a486d9f7a3f1c2ce8fce90cf1534432c5630f83319c3ab47a78f4e1f0242ec1731e9120c609887fc9057182c50047a78f4e1fb430388010c7e1e5c06e80db0ba60dd41bf47ff8ffe39dc2038e708fff10242058f5c8f5b3ad473d83051d3d1eae2788cea8f4f20c440087970ffe19443d387ad0c9a229c3cb8afd0c9a206c44d8867030a0374044802b0116024c1188e851cce0c1473f47a783c220ac3d387aa8bcb1794409c73109091eae0f0886d09ca20ac1658615011200a400c808b036a04b40a5860d101a227444f886d0a9a222423884870e6217923d3c1e1011e0224046808b0c1622240da8141066e1e9c44f823d1fce0fac2e7885c8f4f204c00c808d0056227410e82031f1a08f444f47978f4e1eac3cb88270fff19343ff481b8b56206a424c563108f1d4c36c48278112023415f8d008fab0b1c85c47d1858e0b9a3cbc7a70f561e5c32688488f7f13b462b479795fa1e9c3d5825510020064015837d06f21e5c3df88271a122ecc42347bf81ba00ac118808d01163c5c7bc8f7d06121efa3cbc7d50f2e06143e848478c7e006401585a9043120be36a91e2904f0224045825b04ae3a0a40dc08f01121194213480181ba036c047837500ed1f560f086510fa91e9e40087a6901b16a431f480183c21fce3ea864f0fe51e9e3d3879706822002404c4ef18ad200609787b88f4f1e5c40683410662206c40082c905ce1b6c35181a7030a209a3cec79d026204bc404479d8f3a04cc3d3480d901a1f02408c82f02de0c24774480d805200641a0814501a2036c0f28afd06620d0406e802b04622034068801920de13c457e80dd01b602340458375108e20447684847811620bc184884719f520be6db816f1df92036165808d0116203417386d3105e20440aa830910f2211e0c28eda90233b341a48ec8901b022c408880d030a0554764482f85961b7c8d2834d030a21e4186c61f06191ff623784cf090d1eae423882f0ffa1eac0c288948ffb341c45d87fd011e02240168019011a022c0da8379068601dc30681410c7e21c444a85a90b5622ac1de8865116a0e8411e83eb1fdd344e2a6823d07d61692688c47109be04cc687c4871a1b0b9c685c6dd0e653426044808d0116) (ReplayFast.packedGroup 6 0xf7c1358cfd1fad09ae63e826b004235a463f863e9ad3008473d863e9aaf418424c483f8c4e1312135cd0907be31f40128d571ad220fc0f681e90ba23fd41358fae9ad317447844d579a120f7c3da85d11b1d20fe68483df18fa174c2e8883f2005026612e8098907f038c0698017004a17442d585ad0b8e35e412680b1207e41147fa883f1d79342663e80210f6a357c684863e84d709ac3af4d0980da3f4407180d3002e00942e985ab0b5a171c6bc8fff049a02c481b902f1fda3adc0f6883f8b3a20fa63ec7b507aa0f6463e8e7b004201ac68489331eb934266848e77061534261ec83d50f6a342463ec02118fa24cc7814d0987b20f5401087b5004a39ec6db90111a12365c31f8fa90b5a1d7a684c30b07b20f543da806b1eba07040368fd3202239ec21e838900be008c00b84ed028e052c1798fa9004218fc0d681b30ba63e1c75c8bd92002020c12e8cb5850a43f2653c57505f51ed63da83890616142c0358ca7092218d427c8cb50bf617c42624cb58712355c653c0690cd221ea450c06b10ff17fc2f984c490f735b46b447b59ada01a429cc6831ad1127e39986dd05d50e2e1c58e1707c240321c5c3db07a638521c4c30b0a1632d4036806b00d200941c4849f1c8a39c41c58539087a1ed47088e3f1ba637e407d828507a212a471687951b2234246f590c303d2088c18483791c491ed62858cb50a8e34da29cc0690a1632d40358e351c6e373c29c84a10a8e21ea1c5ce450a1632d40358ca707160f8c43f8f6287171ed42858025208240141ef90331b220e2c2a388a0994f3914285802507aa0f6c1ec9039200e36447db85471b29127e653849f07b636ca67eccfd1265329e24f802100d6388465389329c43127c185850b196a21fc0108d77126536ce01083d51d0624ca43fc4a10f99127e185850b196a01a46d98e171c3a127c1e98e151a6e01b40348def1c2e009c00b84650b960ee443f8e209d5701a461c86b30c7d36ce7558db29d6b01a4353863e9b8703940138dc29d5703940138e7b1266370e9198db986f201da6d9c30b0a1632d403580691b7636bc6df84a907a636e469b806900da36cc6dd8027002e11942e583b91b8621fe2c9887e87130e242ea8e719ce23aac78583e31e113aae1ed83d91e2139c60348e711b7539de25487cc90ff15f443f4e459c8a39dc1ed83d9204539de80d83e320310e2673d83889b0f35dc1f08d5e876f35cc1ef8d5e871339dc571430b876e0e241858d869d3f07b43bd4e8584060bac6cec8470ad1361e1ea83db1d06361c6ce4e839ada359a6cec3db07aa0f640108d891ad240e21c4c30b076e01ac1c48d9d07c605bc7b14d9d804241046bb83df1ad240ca6bfc28b230d0e261db830b0712150c01090471af60f8c4999042876f0c2c03483b71afe36747418e371c6a0f747138069185a35a2741c069076e35fc7418c391c7e0f446b48e2c9d0701a41db8d7f07ae0f4c7158069186a35a2722c0691c2e38741eb8e1a9b3b0c2c1db8d7f1b3a35b449946cb8d521b2a6cec93300d230e461683d3185135fe07280e100d617ec2f884c10a6935b601380170c1618241dd43b780d238e472283d71ada3902185c389076e0c2c29f80691adb1ad461e89329aaf12446b6430b876e0c2c0348027002e35fc6ce86b51c820f446ab8e2e9b3b15041c44d6d9ada367273fd27f0cfd16f621880691cfe37fc14585c71af238c42de8e289cff038c01285ad049935b62488d6c9cf7008c00b860d0c16052a73bc0e500d2009c91986c58d8a1ab26e0ce3d081636aa6bfc069076e0e242a08e38876f0e246bf83b69b0f00844994d7f87aa0f7c0108d7f0a7e35ec4994d7f8a82410a1dbc30b076e0e226abc4911aad0ede0108027002e35fc24883bb076e173e30485ce9aff35fc1ec8541206935fe2a285412075355e1dd83b70b5e3672697c62b1a5d228607080d303ca068c0d987b31d7d1ed60368fd91aae3f5a1c5cfb107c63eba185c30b0713361c3e9430b861601a46dd83891e120f8c78685411e150e26034830b18fe0e22185cd8706161f4a1c4c66912650c2e18583db07b20e2478a85451e250e262a185411e210c2e034830b07121ed42788dbf07a60e2c6dc4389861601a46e08d8700d20e241e98db9071613ac450438b80d2302433487bf1afd0e260348c090cd236fc3e987bf0a7e36f46bf881c861701a46e0830b0f6a34dc27d8dbe861701a473b4011a2ee45cc1e7801107160e2483a830b0c62195c3be4e778a82150c738cdbf07ae36f26c3c5371b0d399e4998e349b6f17446db4dd59266386a6e3c5ff0be613026dbcd9d0c1624ca6cec023002e33bc0a54d9781c2034c0368fd303ca0df40d981a320021ecc75c4d9580da3f7414280e101a607940d181b30f063b126c8c575181d31f601380170c1618241dd8c7c9b1f40646c5c3d52021361e3da86510fd136160b38f4a901b18244064d838c7e16ac1dc4d818b6602ac2154d7d8c7e35e6072802710b935d61c383f09adf080c2b44d698c7e359601380170b5615c41dc485d8b560ff2429c7c91c2d2146009800507dd20b62a585608fbb0f7c7ac47c987b20f7c80647b590a61f74303806d00d601a401180170c6a1ed46ac8325222a1f240a588510c7e35b440e882d109a0f4470b81691b9d213603580691c2a05a46e6482d87be)) (q (ReplayFast.packedGroup 6 0x21c3ec80b49a5f1edc2d68d1f0b52348c10b8081010e3a4c2d487b09a53113415180ec9a4716a436184050106021c05980b100aa1f660d78f770f631f6410187b09a3f1edc36184051a3b112437d4d0981fe02c2680c57d0b221f7a430c5950fbd217e10182608ff307bc11846c38b521b0c2d5885e8d8716ac2d68081010a1fe4101886104c21b0c6174cfd85aa0c9a651c1330ff932762798636992b1d2c2b14c7f805e006c10d4c7d8b56315c1da4baf83de08d25c4c6030655214616783568cbf214432f4b5b889a075e0eb8530921307b44844ab3874232ca558c1771b5d22861d0839f130121ee5ad839d171121d60f48291044503f607e8bae90b307c410c484d81ea10d412247f78ab600d2379c1f70de51f7622485308f6b22f44678203117d1c8e00f838d1a020b3468e45eb82320c440ae45bd8be617ac2fc85ff03f614e614c82328807015c05643b79b7e05b476c43a387ba103402280f508620e0c1db8d230e0245cc37e87250746137c22b43b787ba103402280f5099e134c1d1872308ad0c1e26784d304d713645d0418d8afa347a008c011031a09ac18383d5076e01ac034867112650ede0358d6d19450c1e0358069002219c40c68c0d0c7e359463f426b802206341358d65031a0044135806b00d235b4338863e84d701ac6c783d507b23d72089c5450c16038630384fc802309ac0b387b5080609ac1db87dd0a8a09ac0c683b708061ed43ee80e100d61504008805f8bda179c262401180d206343da840304d60edc3ee8541002238bc1e88e40802309ac0c683b708061ed43fb87dd025a03843df86351b8618fc00885f70c4e07843cc82fb0ae6166a008c18d0f6a14e403485d318fa0a144268d91010203cc2e3818d0f6a14e40e0826b022610f41db84030fba038424e9075060e150445080690c6a131c036805f0b7a16442be801111592136069801719291fde6e18a0081c318d46e1806909f2182c2a2854101c20f4471784a9140221d41e880e501a601a4013801710b20ff471484090a0236446ec87f5835e02ba070c54101ca038403480270046390471584a910ea280442c83fd1c7a14042058ddd1b2206bc0cd47dd8c6a13ec09686351b5613f23dac3b71b8621ea3d9c47109091e560f48d288f2714fc29646ab842a15e22e4d2090d7e334a2dece4307a238c229cc06d00d236546f8440384d6059c135816b00d230e4359818d080638b41e889331c7d100e6b28eaa876f09ac0348683031a01ac1db8dcb193a0f644998d3c876f09ac0b383b700d230841358683031a21341e88dd4876f01a41358167184214e2185d02b204216747f5418d84d601ac1858d85031a09ac185816700d605d47b2418d880635b4135830b076e01a4353806b126616f40b380731ec63d0479383791ea61aac73985c9031a06bc08a8f1a8d5701ac03681671e6200ec069805f010209743d981a3025e114c6638f670d5610cc664418d80d601b4798828500d21a9c6b689331ec6034c02f80170b9206bc0c68f1b0d3608b404181bb0d9e16e421782b11ec2095420e80b08b93034c00b87f5015d063603580690d4e038c01281a3035e3c6c0dd8ab1031a3cec1a2824b04da18fa2decd6d004e005c2ba8d8288070c2c135840302ce01ac3ee8f628807100c2e88eb48807182c5598d86876f100c6b685d5076d100e03486a715c50c2e034826b1c2e0c2c03484031c6e01ac6e78113185a1a9c733806900d6373c1bc8e23037e01b46f9837d1c160a1418485bd01f6172483a809b0102376c0d78da68b9301a461686a7085e35f471945bd80da01a46f9806b1b9e0384069802308a6079471c837d06f215140e08e0b1c4638d414280fb061210cc04d90751bb61e4c3ca8d2f03311286315832e880701a4035816b1b9d0c2e034806b1b9e12741858e37094238e407280e10a690c2e03484031c6a0c2c0358dcf1c2e30b4353815502a6150471c86350c7e16b4219806d00d237cc3da85bd050a0a4c70585c91c7516f667e806d00d237cc071805f004a45dc8d985bd0fed33f60718069004a02143fbc24d1c011ed60698069002e03d43fb8da68b7b07b414582290af616a42cd4403861601a40358dcf0a86151471c84a11c6d0c2e034830b1c2d0e262ff8498861712740348d37080638da135c30b07121ed413585bd1ad217446cb8cfd1d6a342431a8db71b6713f427d8dab88ea12626cbcd6904d601a43418c21126535a613587b500d235a470b8e1507a2386a6b4c30b0a1601ac13587b51ad20e2407085bd01a6079431a908109f6123c0a084c50c560d0a6cac3d11bed36466d583d11b4931f670483d11c1d16f613587b507120c2c035806900be14dc63e8cfd0b7a1a9c7138dcf1b76151431f81c11c6a16ec2198da7010203d420685d31c160a1428e45bd99fa01a46848d910a8a18fc2de8e2a9b2315141c183d11a1210f467e806900be35a46c781c1095218fc2dd8dab0ba6383c6c89227079e15f42e38e429b23020414280f30d09363e03580691b9a35e61e88dd09ad301a440e8dbc9a13142c07280e100d601a401380230bf617c4338923321b61314254876510e933f60348023002e1834305814b181131fe03580690ce230346e683d11266374263ec26b0f6a01b40348df31be20f446fb806900da305c33e893284d701b40108c7d1a12) (q (ReplayFast.packedGroup 6 0x3c743b1872d0c9a290c506839b2146122c2448a29098e11b473848eb8ece16ac53b8a711e3a1d8c3a588bb14bd1d9e2d585a914de2a8c54f88eb1e3a024c3b3871f14c93f6e312833f064d3e461d085609f0f29dc3268a7494cb10541cd8a649f0b1d8c3a8857e877f153410183be9b4f15442db8da69efb0b1c1724f79908e0baa6c1cd831e393af648b8ebc9eef1bcc67e4f75829231a2424c54d109106ae04881aa9ee7343465143bf877e16827b8c4650a8d1a56399869502f53dbe12d8c2a9ecf42244fa4f61953a16dc54b489d882a22742b34f578ea622d27a9c5b50bad219619a88649ea31f045594f4b8c9a23b27a4ca4d0c9e28f277ecb871dfa080c36c875319663cee1cf8b329e631a8c0d34ec384060e847614f27970e31cc2a6820310923bf26a6c64d026a291450e8c730a9a0e844fd8d4d1b291aae019801f0d553c762a885b70b413c6e2db859713e13c6604984149a2f194468b4f158c9a2a8a789ca230c9e287a48bc651122d3c365bd864f17193ba65258ee915e93bf650e8acd1dd3080c16382e89db72df43278b8e97cb2ff43278be493db27d432789ec9dab29dc3278a6c9da32a8c3278a949d9b0b541b683568d570e541c686aa9d9301540574ec78eaa1d5c36e873105d2178c2444ec58e62122a761cab3113a105268fcd1f0c9e19445d54ec18c9e2fba75ec9230c9e245275ccaad0c9e2a6a6d7c4431b5d227e22a889e9d6f110c1fe48e791ca239c1d090a09d6b00947494eab8bde319a749c639057e09e413d8db7065a48cc2f7803106b60d540e7819a9d23023c82b8493092a0e3409c80349d0716dc7114d2fa466110c21540c1811e00d40a280c0827f0ebc09f44678ec61d2c45a4419828a1262012c025015609247208e7b21b23a0c0da42498492119a012cdd51a5e3904941808f057e30ec6db8419246600946e1827e9d1b03a40ae4e898c7222c2743c6430a053a0e64f814b04fe007414b82529cf700bc018825301d648ca720c0e701d239026e1c01f0435360664f90d903692abe09682e681cb009c072446788ce0afc5578db7004e48ca233c639011e112c9198027071a360423380ed0c7e06546e14d018c723402072c0e5246539de1ca9232955f02ac04782bf187636dc20b8467155e06540764e7389e239c631184ba9ccf1cc43aa4d2f8c12359420282551cce035c07380eb05020a8414b82a3222e48cc018801f072a0e340a6906f0af209a469784511266197433486b522da1a0433091a1248a1a2c02082449ccf094c019923308c239162258c3a9c83094c01992329c770ca471cc1cd0242066a719c77f0daa1cac17385e3090d053e82a90bf029d38be3b1872d0ea2122424383d30afd388e28c83c32091388628785111721222623888889c1711f43024e0988e2308c85f84849c0304c44764ddd88fa056462f4ddb81f603126ecc4651821316662c87409bab092404782bf1b6e48cc0138031071a36ec6ea8aaf8c7218fc21585ef08ce2abc1ab4dd5857e36dc31c808f014603b431f8dc386de17bc1ab4dbb838a066a6dbc4611b5f112c2eb4dab986e43248f14025804a07c4623827e9b4f0f0c2bf45a78aa216dc2d34d9787863c2a6cac3350fa136461d88d8f842215e26c3c2c71b071d6c3b14d7da3c22aaa6b6cbe70c9a2f921dfc3bf0ac5127e24f848a9ad329fc3268a7c9acb07dc14f82528993136c26e84c9168534be2eb82a30b261712691c1f10435347e5d08d1b8c9a2e8a48bc64d122d345e3268a9c9a03182431f4ccf8bc60b9a666c6110c2a2962664c0f91a35000e1438002961f06ec5874c7d8b5231f22ddc63b0b75227e1ce889e998f03ec15a4cc580ca3322382c1c10e090dae146836a8ef303dc3bc409980860262661c1bd1a2d2ece3058bb2997300f466349c581ea27123eec1cb199d1dde14687768eeb10dc3ba41d183a21f7265bc1c702bd1da6078876890ab008484248018106021c6628cc3010a32e490c8cb7250a33342fc85f11a011f6631c819f0062445c0749233039e01da071c0e300d6009c072923300da466403b47b7859e0d522dec5850b791ec631c88008d873fd47f883d51c05030e2d685ab01860364058801f0801030e2d586fa816f348c05b8081010e16b42d487b71a5e085c74940c1871a126205bc7b70b5a348c3618405010202142d480b701b2347c1fe8033003e030a05bc0b71a46020404287b70b5a16a410b80c081870874060c7b11d1102de3db85ad0d86101431e863b018224cc05b40c1803a007c12680eb07f902de83787b70b5a1b0c20280b700661f641fe80eb049d02de3db85ad0de616a469180b701860304040824d043a0a8c3d88e951d223a6c6cd8e8707b234f23ecc7b70fb216b469186c3080a020c040803303e20ff42258d651d2a3a4474d8d9b1d3239f41ec83531d1a192442a4d658b521ec43db4d3d8afa197a691c7b71a7a03fc2d68d229a7b1edc36184051aca03641fe8033003e16b468f87b70d86101405a85a9043a34f26b2c6c3080a16b405980b1003a007c02a83fd01d6093469ec083010a16a43d881af1ee534de0418085186d347e06b80d9049a00cc1fe47d98f6e16b42d48d1f0fb2085c04280871f2234be2d485ad0f611f6668f87b70b5a34bc06b824d003a07c42d4808701021f643d88e928fb316a436184050106) (ReplayFast.packedGroup 6 0x4cc28c8f068c832f545c18bc117ea2d541cd86408ecf2a445508aa5150e299c53986418a320f0c81a44838802007c019821d0f5a2aaa061c0250b56100400f80310f6a1bec5f6814b072639cc2d680eb006609342d4821d071a03a43b387ad0186237c10181e10a9a0f9c0cd835b058a32543b185630b421d4c32086430e323eac2418ee491bf16ac37d85970886151c26385ad07ce28241d088b50e9a1d543a487311e3a12142388a3281871ed40f083e7004a16ac37d87b508022fb42cb87670b5a030c2d4801f006608741c98e730062052c3d688df01d609341c680e903361e8c1ad8a9f058a233c473839b01263962473ca5f1702185c53248df83c2237a3d6c4010b2e0e343d688e7040604cc4508ee091cf04cc75547ad948a28745178a4714220e841e181331dfd1d9e2d586fb01d210040188443072639cc0af844b0b2e151c26385ad01d600cc2d480c3011e0f9c4fa87670a9a279450681e10472066c47590b707420de445a874d0eaa1d2439885a10f5a239a4f2c59713d63c6c4f489e51c4627c23b3c5a90b5a27bc0f0876697db00942d586fb08861ed42a385ad01d61004019824d072600c407481e118e6066c0ae835b0bee131427c4bdb82663b82551c3791ca927d653b8aa313ea2a4c1d08471090a1cbc3a989ed8e3a1d745598f6f08291ed601285ad0b561bec07584010066007c2d4821d071a112c1f38bdb0b2e1ed40a6891f13da3c343278a0d074228ec5f4823904063e2c7d6857d1f4927b63278be28f6b00942d584010df6112c5ed85970b5a03ac019824d003e16a410e838d01860f9c5f687b50c9e27b45068a3904062ff41d08fad0c863eaa5fecb79165a16dc1cf8fac93db193c5e68be1141a11c42a886171e3a361c57347b58f6a1d343278ed113da3b547b083a115663fcc12d8eba97db16ac20086fb0896165c2d680eb0066007c2d4821d071a110c1f383bf13b2283411c888904062ff41d08fa51f563ea47d68f8b0a7a15f45f64bfd82663bf25edc53b004a16b42d586fb01d61004019824d0b522ff452a864d0c9e31cc5f28edb1e922f44575854d0742080c23882c70c362f6a674c2310b212ff637d80eb080200cc126801f043a0e342218a55165e31cc5fe8bf3171e29341d082031f5614f47d44bfd8a9a194451f8bd316fe2bb4101847107420b1c30a8bdba20e32ca597cbfd154f19445f340259d120092539c3a1073e2cba48fcaa1153229cc552889f14cd05365fd8bf1171a2ffc44f8b5e804b05340128aa717b619340f0891e99b704cc2434bdb83c22482553c53b004b3a24012491997a62dd45a5889f17b5222651f8a11148e227c50e47b5a17a1d2444443bf953a2a8c53b8aa7113e29a2012cd01029a00941df87b51227078468647b5877e1bec20080eb0066007c1c6824d043a33a468b8cdb18e607843da88f3120a244c48c8ab3058e186c238854d220d336e31c8b8f17fa336c5264d178c9a078446a4cdb8742080c66d863e99d307845c5cf4b11dd0efe31c8a550c7e0efc22183fb246600cc00f821d17163d245f2820319b60e7c671cb6117f3193c5a84b8b8c9a19445f38b53147e080c1cf8cda877f18e431f8a5507ce0efc10b8a971e922f941018ce914ae338a54bc64d14e319444e943bf94e23d241df8be494e319343288be7077e28fa52bc53d0c862fca52acd171d71009615f8daf004a1bea524c44314e1290638d840e939f41545b745df8742177a124c24910f1009675a802510f105360d18a411c8a053435584010b32343429dca570c9a3b020a6ce451482068c0a68a0d0a76193c4e78d0d14a914ee0d183e717ba2fec5558471026a3ba436986db217a1cc42818487091214ec1d08bf11a1a2e320a6ca411c8a068c6be8135152e19343278a4917f22fbc68686fb080205345c54a97948239146be813503462fec5258c030ca22fc468686fb08022e340a6c0d90062007c1c683a1012602cc0a68e5894e3119437d4a4183460f9c54b81351a9a39145388d0d1482164c2cc89e30c9e2fac5e88b510aa216dc30b8f1d08e238ba520c1a314e239146868d4d152e3b0c32783e71d8a283451c89cb040629041cf89889473193c51889f9147211c4163861b0a9a1c643ad875d0e7e3a1c2d04ec58c9e3d245f2820314820e7c5a84ec3834629c47228d0d152e04d41f3893f13b215341018a41073e2d4c5a5856308e21d343aa90bd0e62140c29d848694ab1bec20080eb01d200cc018824d03362952755cb8717862fdc5ac83c307363bfa6a6ca97034619343288e451a9a34344e94d4d8c9a04d41f386fb080203ac01986ab049a353479380931d862762722c1a31d6a1bec2218e449a1b023c6868c6701d603a46db85ef06f642dc1aa819b005e09326ecc0ff01592a5e5478a969b0704c42434d0da466007c6ec81e301592a5e31c88b112a929c60d186fb080203ac0748443089600cc018819b1876093452aceab06b51eb63218f670b6e29c452a80930f592a3e326895691133c745478889152d325e11d8c2a96db34342454a9f8b52262a537c72d1945299664b8d831701297e236846f1ce62db2520c1351d8e32ca514c13314333b143aa4a17874222d2506c2d518e60db4312833f0de60c9a504c5ab0b5a286450e8f1d0ec61d2c45d8a0891bf16ac2d485ad142e291446f8a41026a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe84238861b09c617941628c969b0f32cc1ce8b36946b0b5451a8cfc97a72f4c5bf8c971745065e01781969afb11cc30f82031aa52dc65b8839d168d35760478d5c81cb28340724d69858e0ccc09982e69a9b28bc1018c9481cb188c23a84ef092a04e40728acb09811c3638687549a5f0b3c1a08b55035a0bda16ecc8302c200bc16e8a2a97d342ec82a4a8b951629dc23983eb17062fa268bc4df192d34461cc85668483143c1204d0d8a9a168a684c20310cd1a4e36a8692818303042564d018912399c45a4ced858e0ccc6884c3b89b60e7c09983331875325e1f583a10f663824397817d0eba325c1ad4ce990760ee261dc203093d300685e874c97fb2f4c3268a5697eb2fd45b84bf7953a294454181550a323daa5aac2cf06822d525facae1151a2d1c19984e315c22a345a382c702660e6c5b64bed80a6052a242c48515812fae3278ed5155612145344be99516296453990ac829f0fac0a74be189ce134c59a4bdb89c6133c59f4bd589ce2ce25e0c12502c12e0e0609054970311ec3024b7988861bea5aac76d05e92a96552805703692d3e239850d21592d36379831306a92cbe0998f72962b11241fe448588e20fac26d839b08aa1214207871d0e5d2abe3968cda95532df42648bd120b62fba552cd0903692a865508c23171e0fac6014aa188e233b2053c5af003e029c1d88910953f137c2718b50899b13a45d143c5878a0d9225ec7e3097913265e8847117410c1e2448ba084d709ac26484e9060e2e5a135c26b099a2a7a135c26b1725133626684e1167d2a7e5a884cb17752a467a78e1d02ce3bda0cacecd06da0654543c15f06492a0627d849294e729cc549850d151529ce288850f15010d661ab8359011a27a2533c08b011a0d620cbc197145527d626c84eb167d14b606c852c93d30b6c16e8034939f022c58a491f8df63a34262491987d63daa488cd2f0851227e1998ae89113184c30a8ada90f711b42f18aaf0931219623a84ef09251eb6639836d1eed1d4685682e50aa31b5439a43bf842e3caa0a6c38d0801039623a886481831cdc39f40b180a602b2012c02501ca03042a880b1029a27d420083e704920efc5548597123d05364fa86fb0896110c320814c8aa327d43a8414d93ea10041c9801f006602c401283e7049208741df85510a76165c327814c8aa32f3c5f78a3b17c62fc4432859704062ee45f48b4f0a320f0c7d943bf81620e56317853a81630094058839509e629242a34395816200941f389f10df610040748443089600cc018801f07260e542cc859710ca1eb40b2821b0aa20efc32789e9139a153478e87630e9615841ce8988877f16642a8854d12320efc4e9888910f62f1c7ab8910911319044448203192a29cc39f889f139d15465338bc316b20efc5f384d10aa129ce5608b450a1a05547954a678c9e2d345da8be11d062f322a8cbd717862fdc5ac8aef17ce14342398551058e18724f4cb6b16f227a45964a45840624d2432c4ef1ce102c601280e5016203064f88401006600c400f8393018102c652a89f50df6112c221864113ea10041ca8393003e00cc37d844b01d62194072802507ce092412680b11d222f9476d8f4918e6080c5228a670c9e300444f8b6094cf15345758791058e237c3b14a5797a2193c5ef40b193ea100400f82490066087437d80d90162112c221886517ca3b6c75e8f490126080c74c8e9b14ae3a52532c031003e051252fc6290ab61812523c5190a1e2eea432c9f508020e4c00f803100662194072802501822952522cce90c4e13ea51ac6f306a928ce51585f70b2233a437982a506b128ae1ad835705420932432c0e5004a27c420080330062007c1c9886501830784060486593e2100401986fb01d6110c2258641049a31cc00f84ff01ca219474884c70c9a19445978a3f15da080c16383350c2a1e1c172486593e213fc37d844308961904200803301d6093401880e903363b341ad82c50c9a19445978a3f15da1534101886494130cd44b349f5804a27c630589ef8b56319a46fc6d70e960ba446f856693d70b1c0978333216a06a24f4c6190a9a16dc78e83c31f0927961ce8b60935b417c3184913873a2d4a475c6270c09239e7bc8cb291bf0e6409684989027182c633479197e63c745f546ab80ba016424c42498b521aaa012c025049226b23a8c6fb0896110c320464b8c7215fe2d588b0849315fc2d58e89049115fe124802507ce1bec20080eb01d2110c225803300620e4c2cb8641049a26c432789ab0aa216dc30b8f1d0ec61d743a88791134e15fc0f08e7303360d641ad835f058a192c3ad84a513451ed62d68c668f5b181c31c82d50c4a1812124c2490ecf18242d48c6689ff16a437d84010886112c61d86aa8493009427f85ab0492244c68f42498b5609246ea8e9284930afc2d5824889ff009437d840101d60364221844b006600c400f8641043a09340588d6909fe2eac5d28b671442080c68f81e11216024c74c86431d3513fe221844b18e635a406c864101620874074864d1a3e2e6c5d38b6914462b5c0f0854d04060b1c19a86150336243417280930da639f474c84ff0cad19062d68c3a890711bc061c39f1176204c3aa4025804a16b42d485ab080200cc018801f07260e3410e87b517da165c739814b0186120c3b3864114e62f6c1018a351456) (ReplayFast.packedGroup 6 0x247a08fc11d023e1812183c611060d247e16c8326923318d480848df88aa0e6c26d9038899f237c27184cf16850fe62138c1107f2420a489c4e509d6282a46fcb9709ae2ce244fcc330f6d222616382030fef367417247c1866e2962331cf5d1b9a0f647ac45a18c3e11cc1f585190cc616823c8c4c1159612ea3b1c54d11551d4602e83b88e97112c6ae45a18a32168238dc1551e9d190e3bf86308b4311cc85540e58742039229dc1e10049132630689ee88db1cfc3a58cf8860f186430d8adc8183146423980c085b7036429a40e5873e2cc2012c0e50ece11b40128d6c832b282419b8a5281cb009429d82db060e065407282d5058a13243268a3f15da27c4101833516fe244c1dfcc3f05c90b6e183854d032a039416782c50c06009451e8a9b0406237c38d873f0ec62fcc4f88b7d17a20fac2d087910b6a190c16d8507093205f41cc83bf03690c1e2648307032a039416a85ef058a00943268d1f147e2bb44f78203066a3d445bf44c981ca0b3c0128a5489130454911440f9a3a247a0cac65103290b6e16a82db0c0206b45194195860e039416a82cf004a1322072c0e5004a14ea072c40f032a11b4012854d0ea21934072847517fa28fc19c89f1040612245bf876307d6169411d8c7315da0b1c17286d90ea622ac5a940e58ea219342a6846d081e1f040728a3e8f8300946398ecd047605f45de8bfd13e211cc5bf83eb18b2416a072c19504061d442a6846d004a22243268bbd17fa2bb423980e48ea311b401289d08a07189c30284858ab21fda207c307004a103c2728d1e881f0c1c0ca82df08da00943b3864d090a28fc4f78203042e13f46724195881e19342368bf10a06103c2368195153a131c236814118ae13645de41958a9a140c207846d153a11b40a082f705f60cc4100819515da18544d685628a07103c2368ba3153a18344f784e5090910561d38498881f11b4012876717de0c1c54d814105f608043b6817d17a22fcc0ca89f115d62df43258a470a061054207464b88ea12642e4c05d0772154601982188a07186c5dd8a47146d11b6328846c8993193c3058af7155a300c52682c70666153410182e50db21d4c4f7856713ca2e3a244c74b0dae0bac172812d0bc2344424c446d804a193c4f14415898e0e6424d440f99660fac3a690bd0a0d0c1e012876717ca00944e88025060e3d221dfc09108290c1e2078307004a295429d864f0406295c1df8af71d9a05f42448edb08da2a82244cecd004a29543b389ef042e04cc0d68c68877f009452b830714aa33b42074307804a103c306853b1e92153424489ef16fa0e845fe83eb060e05f41df8aa889130b3c012853b0c1a103c3278bdf13de345c5c7446d98022aca0cbc5ab0855065616781970329119e23d8c90881f009468f419598e60db419d86f3146a18ac0ca43bf8e7e1d043a589ec860f0b3c2648bef06b61db411d82fb0b4a04b43b1872d060d0b762338d0c829f0a0c2e440e5858e0cd46a940c18c3e1d42012c02501ca1d9c1df89cb0ece34bc1df8ed1141a193c577840f174d00961df8a0d0ece18e4060855105ba14ac0a78be315ce2ed45f38bcd0afe00940aa851912322dda0a7c6390c9e2f0c5778bfb17ae0554286857f004a3dac1f58b8681830efc50687670c72053c5f18ae7176a2f9c5ce864b08de15fc5bb80c1152a2f341f585190a0629bc39f40c188de0efc506876715ce2d540be8155099e2f3428c80c0829f0efc50687670c72193c5e18aef174e15fc5c3814f1da2103e6768bd6829f2fec167834105ee04b40a78bd6877f122407284890aa2103c506876705ba14ac2368a3b17722a645748bcf17e2080c0aa8519077d11b6244852b141a0b742a8840f0ece18e42a6857f004a227c52087c108da178c2398a27177a2dac10183eb11be1d8c2d0864317d11f063e08ac713f22bb456d83eb040614645f447c18a9a29143e0489f94622b845468203058e0ccc17286d90ea62dc465947c1858e0ccc6a9864b8c36187c5de4489881e2834697864b0f8228ec5cf8b7b15322ba444f8bcf040611c41d082c702660b9468584888f831d9c697864b081e28341da8a6314a21f042388a39143e2b1a51cc3eb192e080c51c8a3e943f0b1c59683331a1d1f065b18a1f15a2080c19982c70f82361a531cbf51731220644082e8948329b41f58bf6946f11cc3a8c155018112165e98bf0881f121407284850aa2193c50686390afe290451b840f14962bd45e48203058e0ccc28684730ea1103e327840f159a2b7c56083eb14f1103e2a6864f058e2aac20783331665103e163854d0c9e0fac22a839d14c6103c6a6871a96670b1c50e8d7d16dd2aae3278b331baa2d12545c203127d28de5ba8ae517ba28dc163833304060b9436c875319660e745a54a4195562a2c54944858c9e283431c8d2f0afe2fac5cd8a4119da2b342428af49483193c7898ba916d22cec101854d07d611541ce8c9514812e6e5728a37173630ec5a54beb8c9e29fc5f58a929bab0fac5314b2f858e0ccc5974d0f8266138c6874c9788e20e841f58cb30e9a42f4281850b004a325a6c3cab31b0d325e1d083eb042e3e9a61fc84719650306060850497d3085c7da4a7988aa0e7482a8c3f081d298e30f847317d11546167814106820bda256c2e70aa212b2528c54d14da29e454e8a5114c6)) (q (ReplayFast.packedGroup 6 0x38067008e0a8ac3441c2b04e018c0e183427281331c013886051827e877b10741de4e0f883e3052603c0f5177210246034e0b8c0e182c3068a7d025e242a648c90b026623b21e2c0fb1921089e1488309078a089a704c2c9047a0d3a33ac2a50ce937a66f483db1f5d236600e88d89bab014c01a81390169373608281e496f70eb42494a3b947600d2365c44d16f50abe31d82790491081607b828303d600f412b82af0d9608126e4c1ef181d367654d838d00ed36463df84ed1b0f016c249434b86c60b2c1a54d8188ca108a6bec2a5046134f621f8d3c95f708f457c83eb15f503c607880749adb0a8c1294d5d83aa14d26a9c9d712aa080c49e4d4d8b020512697c23704660c640fd4d179e8a37241ed8f409a2300b41dc4d0f889219da686c1f707d933b632689bc998f16143024cbb877200c40a24cb38fb21972598c2910e1d283e2d685ab141e024c5984ca78cd218fa636c01b18d90d36165834c992f07540b1499b9336024c49c4c95810a020c7404c91851243ec5d04c6d80620ee262cc0850506095c87e4c5583aa419261fc1f7053e08c20e6c121039930ee10b809f18070b3419d805905ed3006006877b80261dea5fec5ad04f12fde08c816097eb0a9c11b4bf183a6058a5f7c1350fa12fae2178458843b017410e4be99436193450e4be786e20dfa28fc51f0b712f8e23e84c097c30cec8684bd786762c1a5d5c54d0ea61d745d5856297ab420c25d4bd380ba1d2a5e8c06b06b2048401a4bcf887210cc220904c979b03ec22c478180c21e025e1c1fb04691b4639386d0977b023414f80ec977310dc1c383c6912f070444b4bb581ee01d25d8c2c90cad2eae6868201047609e25d1c60b0c0a123c17d47398c521ce243ac6fb0b562924608407983d201e443a45bb8c7a16ea5d0c289198d0dae0dd836a973f16cc6c84b9b8b5e315204cc0f301311c8e08c8cb687270e4c391481182ce20425ccc57d199645bc11347878f0e47ba5cbc05b213e051a5c7c12f23dd2e063a785688a0b11cc0c2850496fb0b4c17b4b7b853a3302214c089011e10a25bac15909812dc60ac832a9477289c51d4b6b8bea17dc095400381e6000a2c7c58f0c092d5683b86829667100403b4b2d8b86094a57ed12900ed291e0e290d88297016c0a54a0b948e282c5e84aed8df601da575c62b17010ae613e827f0572094a1fcc3f90a8d097e11e825e842b016410a47af8d021ebc3304ae994b201da573c94712860e6c4a24adb875611dc24c4ad18c4e382a550c08b011a0d6a518cfdf1f1a0974750474b811e2b42135c26b1fc63ab412d8f9c84d709ac12b825d1d4909ae74b82591f2909263408077154219ea11fc4450a65084612483fc839b07340af417783c205dc2d4860904d6319c31f874b04aa0afc171912504f6084410480772432094c9428e7b20ee39046d7916d05021ae486c86810cb21a9c298843f100246bc11f90fc8e9718242d4863f0bf6319c0d181dd03b20fdc3308a310e961a043d7807714b236bc1d692330932050412447afa20a1ebc12c867e8e97020415d8cbb06f601dc32c874b1aba49c492786a7085a11243588067047e03d42ba921d0d2e46544e2c045138928c62fc867b18aa2b1c03b837b15421a02135c1770b52182456d8c670c7e09ac10782bf224a09ec03b8e411cf63602135c1d909fa09ac8e286b30d02198451882590cfe2b860f8825084d717c42fd804f05860aec1bd80770d663574135844909752a461db8a90959719345654add859e0bda1dbc3b702e605a46e9489b8a62226a2c0c02f0b012b6e0bb85a90c120b8c633863f03ba13f41fb86b30cc219ec518825d04b61a0433f82bb049d2b461c6803495970ce44ab4ac7880215541c68578891329bc154919e85c70afc13f417782ee12240f082e2891316a430481410c7e17ec2fe8ca709310b8e0bb83e90b5218240d984fd0c7e1acc83085f10bfa47cc13582f709820de41be852500ee00c46d7923282ef16a43048c670c1216a40bb863f0bf2122462a84ff00ee0fa433d837903661a0c33482e31553255c3268954891318242d481770c7e17ec0d98575093105de0f086090b5218fc24483e9036613f433481770d6512262448aa89567040451a4aab8542094a266c4cd0c9a2822554c5a907d2182431f85f90d0615e46368db89543237473f448983c2122254fc59d048512261f485a90c12122431f85fb0be213f464f86b302321304135448987d2487c02a85a90c1218fc341867f0912085405584ff1b71122633481a303de19f41458a9f0cba0de41a1865905fe122254fc033005e436488880e9153748cc03b4a9986560c9c0e9815e85b7035416d4a95851a122253cc2a5046512261a4848894df0aa42e24a6d859a2bf23c5c78b0649298e707900107aa400a52ccdaf0df5295e327898894a718a4513860493eb13a44fa4a51865629060928604947b26c43d989c8947718ac7054a39826e00d251bc2d105a600d2513c2d7144d28d668c85d6946712c43024a3192262822513c2d90069287e222846a802300443e14a0b8a222ec24fcce2113f1282654f8bd51741137644a82fb05a200d226dc14105f9133626d84dd099912865ad85310a56075425044db96c22eac26d8bf289bb138426e8b5293f32e4c28c8b9893db137c5f049e58a22143c4d949ad8c4a) (q (ReplayFast.packedGroup 6 0x3dc6cc4181885a163472781211c960fb40c081bd1cc6113422291f91cca396c72f8d990afa074432f4181988a310c0c08031005e093482e84009d7303643b58eb883030484725808307da10b42c68e4f00ca16e4116873d1cca45dc8b980d90222006c0178e5d04a60d146618e63088a396c72f857d03023ae239ec111005e11342258e631cba3d0466145238242392c0918111005e0d7c2918f21045a3d24226844b0e7a398a7a4c523024a048c6228c430b0e1714291473d9cba330c1a4873c9e373c6c72e4f218a461c540908e4b03761634727806501060fb42dc8f210862396a790c5230242392c0dd808307da163472780650e2a16e4014802303f210b43baccab01d91c56011802903f203bc77080ed088e397a291c1211c9606ec1af81230222008c014802f03f2399479080ef1dc203b472f84450886396c7318e5d0c92140429187150eea1cf62c78e508a473b8472f84451cc6110c72e8501017a08b439e818f0a46068c29b90909e4339940908e4b03761634727806501060fb4762917722e63c8424e8e5b0afa1dee3bd83ce9e430484725808307da06ec2c68e4f00ca3b148fd90c31e4215f472d4f2186be16347278123024200bc0fc858f1ca2242417f81628b1f0d5c129458d8242392c041812502460fb46228c431e420bfc18f8e570376396c0338f2b0b1a39942c78d65087e39441a48f490e1347ec1fa87089e9335947288023005207e40778ee101da397c2218e5d0b3a25ea7a0c34504a5331e3138cc69e5700bc1194f21805e08c21f6cf21050200bc1188f2107da399414a8e57063e0c4c7248e551e4f05b437b458f85b2048418f835687db3c84140802f07d916362c6858e9e43393c1428e5305223c761bd8e569e37112c9194f1383f2057a787c15f1c913aee14984a90afa3aea54fc435052a45da147c28f153d3c3686189089dc303e437b41f99cb607e47704a13807e39622dfc3d1142507e62df8e5f086207e472791f9038a072c0e48d991c96398c72b80f90952026a2dfc5bf1b3203541fb45bf8b7e3bf62e58e6481ef03dc2ea8e529dd307f41294ee581ee1bde8fc8d9883f347e40fc8e650b7e36620fcc6f703de07dc72881f9038a0724725835d1cae0d242e689299ca23934729827704ae24a2770c1c71c911bde07383ec8b7f3b140e381c5039607247248e4b1cc6395c2df8e4f0dee026c2548e5a9d8b10fc72d45bf80c616fc37bc0f701f23b1472945bf8392395c14a81cb1cc6192422081c51c96020c0db80e70b721a1491f86f70b7e15ec11b8ce105fe0dac7284edd801a39441e7857b19c13b5661f80851ca13b4617f82309d8b175472f41df8216077a669c4310b96397a3a3c57b0452397c14f8e510532394c1538e6500c60a0466987470b7e3b0e07580e70c92398c2a1853284530a7c72880850532394c1538e6500c60a0407580e701f610d434286f70b7e192429a8e62801f06fc03183091a9645dc83a91b3001e08a26a5c0090016352a743c0fb05020a941508e4f1ca23a1c7268d7f212649e2760c28105320a6c7278e5703da0c2475dc2290d1a345275cd06f1b313ad613b825712553ab67248eab863e395a520c12314813a960ae8e4882cb127425481649d4307040de8e491642392a74fc3d907b6397c29f8e609d330a9c0fb824d0f6a35b274bc085051a45da649c83b192534360bc922f1cc111761408283050a0a247288e4f1a1a3992158ce5301f60a2467082b104ae3942062c0c508b93a4e0828cab1b32074401e851282cb0594724451381f201d20e8c3d907a236640288e58818b0f6421f876b03020f340628e5d0a2607447314e918b3a0a0c643825722a93a360428e9e9d0f2c548e28d989d0715f421f917323660f24009818c962b03ec14983d91a7914f620b8e5888373114621863e83a306dc07d843108360f248b98725179a11742028537162a07440188e4b037606e472b8e49063e057220dcc4518860e041c18b1508363962062c00d051203ec21880670d0a0314393845d080a0e1c72e8381162a14f47314e818a4a048472581bb1cff0de472b4d058afa0e0c21f83ce915f22bc26245878b0e341273ece7d1c5a0f6481c4e7d87a20f5471f4e7385ea4344738c059028d39b67a4864d147f194451f4e699cd2096c12b8e6c9cd339a412c8f2093cf289c62e48db82b618ac25f48d793ce236c09988d693cf04bc09889e6996332c4781488d911a3c3c2058e5e911b10342038e5c8cf303e444686789c1716442cd4beb9c1636221dec0570c12182c1c683bc8cf3101c5f5435b8cf211620e7c35b039e0d52733c133026223ba6fdc47511d5273e0a089ce9bc316bc6f04d8388e2360a6f0c3ad085100ae00c802b0435368612d82591db9367e044808d04f6022400c808d005616c410d82769b37367c6f08d9b04ae36826f0c25904b637826f6cded0b3a37ea722c47509da13026efc4910775318e046808b18c5367e6cf8ddf04ba37f2720c5ad11610e261d683891735363e2d883b31b1d38be2ab82091735388e303860b09f1382e1ec8d769c03068c6034d1b857e085a530c0f901ee34aa522c64d1361270e02e89c30775282652289ca91fb178417244e994121394274860b11fa078468d48fd94121394275860b0c1a23f40978a6091fb182c47e4a098c0e182c70081e11411) (ReplayFast.packedGroup 6 0x392408882970536394472b830906ba225a1bbc18d1ca6049472481c11cb612a41f68111053a1c54114837720e908a60188228831b063437b43658afa03da0c6cee5024a39240e08e5b09520fb401880f70afa39940c68229810e3c6a0c6c1251c920fb40e0816d1caa396c2548111078241d207bcc1f18020f3a04dce5b024a392403183ed010606e407b8e4f088e394c1fa8ee50af6026c73184a9087a1a14913877a813706347328e5b19a6026c72b8029088e394c1b2802303f23b9422180ed024a05f4018801b0a460bfc1ba89e90451148e04180f71c9e049472481b9088e394c77283f50af60fb41cb409b888e394c07b8e4f024a3924184809a888f06347328023005207e414e87151896110e0c68e65024a39240dc80831cb6018c1f6842d0896113422386851cba398c72f92270a450fd60c68e65024a39240dc80831cb6018c1f68e531dca110c342922707ea112c22684471cba398c72f8523870e12a40e883c687eb07e40c68e651ca60d94014802307e9110e7298365031a3994011802903f210b41facd1901d90f1622687dc81370d94772818d1cca03dc72781251c9206e40418e5b00c60fb4011802903f20f1490e809b0b1a449c24e84a91ca2398c39e82db85b603b21e2ce5b004600a40fc842d08621dd21b2cee5031a399407b8e4f024a05f45b58e491cb607e407582a90546395c72883090b1a10f42188e631cbe14d489f847d2381063607b8e4f024a39240dc8e5b07da15f421f818d07ea394c772836506120f1472b43f5831a03ac72d80f71c9e15f40928e4903f20a5c14d8e511cae07b476083091d76127425183651cc6398477087931cbd063672d80f71c9e15f40928e49031a3b940c083771ca5063672d843f01ee393c2be81251c9206e4041806307da47ec34290c3244e0d940c6801302aa0f3a1bbc3051caa0c241bb8e5686cb396c21f81251c9206e41f6808301ee393c2be83968303396c0928e490222008c01481f901de3b840768e5f088a110c73187051cb903de01780f703023b9429c8e52830305f407b8365005e0fd414f82a51ca2395c0c0858c87eb03dc79543659cb604940118029005e07e4216843f087a399473182a7047203b416c8229825611f416d40f7805e03dc1528231062639540928f271c9103de07b857b1cae16142c485231cb6399421f812502fa2dac72481b901060fb408880310036008c014802f188a310c83a849d094639841148e530dfe0b64529832920ae18d427c4229824a39242bd8e570b12399429180631cb610fc0dc83ed010647ec1fa811120ea1274114802f0b1a39441b283450496095472d843f024a39240dc808300c60fb487e4365824a392404181b907da018c8fd83f506c916360928e49010606e41f680630e1108a60dc829f0452394472f8ec306d5148e72d8e65087e049472481b90106018c1f68111006200bc0fc82ff048e394c7728231187e487434280eb1ca2449c9138349246639741c38cc3079e1c4473143c585360a847298e511dca3a321e0c3091cfd043e0928e49004600a40fc8653021e395c8ce83091c9d0e9672f8c45188624ca1b3cbb5000a088a1aec68d1211091e14c802f1da1064e83a818185fe08d2092ce5b03020d9c73282a71c9e0f141518e510e060bfc0fc816303020d9c73282a71c9e0a8c72881ed07da006c14e8e5300ca048472582a91cae0d24772812306ba148c0418125022200bc6228c431252091c0c9869b045a1afc2dc8777087a09547318219097227f2123c01b0302035c1b38e65054e393c14e8e53054639441e281ed07da08948378d9900ca3b9429181211c96020c1238667243a10dc21883c11cba397c5da83fb1425091e0c083671cca0a74154812302420a8c1ae8e4b1cae39441a4801b01ae0a9c727892903da0fb48378d9901d600c401791890dfa1ddc1238255043248cc2af85751cba39641c383eb07aa00fc1d243c583020d9c73282a71c9e01940908e4b053a394c772852301d6020c1f68031236645dc21b83c486cf1634357818106ce394c14c8e4f052e39440f6818d1cb516360908e4b03020d9c729829b1cae0a5c72883490532393c0f680eb07da00c48c482470b3a0f169198e5c86cf396c0908e4b0302163472782a51cae0a7c72883490a463b9404183ed111e3664030843f0b7248fc1b383c50c922c1672f8ac9a0ce398a447c18101ae2b222c6cee50b1a398c220852300ca0484725808307da45dc8b991fb218607e472d857d031a0e5c00982ff079e12740b1458d9d8a3b9437b852300ca0484725808307da45dc0fc8e5b0afa3a0c1cb83db05fe223c7304523830203ac06b81211c960fb40118029017206f40dd8e631cae27fc8fc82a51cca36647278e5b1a7a0f6c73084b31ab9060672d85231cca00a401181f9030203b42c68e4f07da03bc8fc8cab03a234f46cc45238302148c72b812502463114621858714dd19561bb8e548303396c32a8e5f0b1a393c07b81811ca210b42918e5700ca0484725808307da04440fc8eb91cca11342258e631cba06f42dc91fb045a430c6618b050e053ae60f6842d0242392c1f6801b031a15f435b8e8d244e06f475c8e63070e112472e465581ee0604728842d01b2148c72b858d1c9e048472583ed005219542228e5b1cca398c2be81bd1d1903de7708e5f23f2)))) (q (q (ReplayFast.packedGroup 6 0x8820abce5b1ca607e4006815d063a064c315849d188a310c0ab857b0b0a054c30284b71cc5055e37691f91b3207e4006815d062e395418f8e57050e0bfc00780ef01ae01846218cd11c9a055c730922f1cc610f40948c5906d239443248e991cc9055e8fc81791b31054e21e911f001e47e46cc83cd07b232aa007c00f1cb5031601f83df0a2500de8fc8d99001a07e40bc815d06223952007c00d03f2003c0658156801f00340fc800f05fe3a940e0800f018a395c01b8e4f060a2a8a007c1c1001e397c8fc8d9904523b9401b8e4f050a08ac2e58e650cbe0f5472c8153173208ba0a9c00d03f212740a98f0e838300340fc815782ae280c0e0422b8afa3bf20e0c22b086e10f472e81c11cc508ae0078e5f045200dc72782851dca0d9477e41c1801e397c22291f91b3207041ea8e9f0a7a11aa0e0c00f1cbe08a401b8e4f050a47e46cc8ee51a7a3bf20abc00f1cbe3bf48fc8d99045200dc7278e49001e397c1428ee503f234f421f836507b612742548e611cc614fc11f400580c245dc3c09257236600140aa8222801f00dc72791f91b3208a458a800e818b06fc72480371c9e0bfc1808298806f08a40628281054e39940ab8e5f1cb607042bd8036838347e46cc82291dca03141538e65053e39440ab8e5f1cb60f640e08e4d0456396401f91f91b32088433586cf1741070601e80750cd61b3c14141579cb607040ab822f87f639720abc0c5053e39441538e650382055c1148ee504563a44726422b83de01742ba8baf0b36086c166833d05ed07068fc8d991cb20f540ab80c5053e394411482ad03822ebc75a8e4c838347e46cc8e5907aa00fc06282a71cca10fc14f8e51010a0a041148ee523f236643c081291591055e06282a71cca10fc14f82a51cae0a0406e806d04523b948fc8d990af6162c117822b02ae39741fd8e59007e0e0c1ea83ee82af399421f8e51010a0ab48fc8d990b3a25ac4c783d51cb2055c726827704ae24ea0abcee523f23664030800d188a310c02e85751926086c10c82cf04aa25ec1b090fc818b01b40fc80c51cbe0af472e80c51cbe01b40fc81571cc611145de80ed1ca2172c732859d0fcd055e0628e5f045200340fc85cb1cca055c1448ee523f236640308c1b0d920a2415a41578252070475240c58452396c0ab857b0b1239941448037818a3b948fc8d99044200dc003803f007a1dac72c8e4d0e0e15d40f786cf231a0862062c43123f236641ec8ee50cca19b488f87270189055e72d8229055a47e46cc81f919a2393401e82210cd61b3c158823302ae33ea141c28324f10a6e01f83df0cf108a61148e5285333a0472a424799b2482c2c98c3a8473164c66c4229988a310c571422187b2144a0fdcaf10a25079e0fd8232832700347894181a2e6280c1e3416588620f4442141579cca112c72e844d1cc607441c3808703ce019c770842d001a07e411081ef03ee3934728828304ae055c8fd9177029e1afc8b98c87078e0f242cf8165094e1294254845f1c920d1c75541579d4204a60e081c31d59049e01e80ef00e904960858e52821f0bfc0ae400d9cb6003404dc43d08622c12006c00d001f39942e3841a801b043c0068e630252394c09381251c92026c727818107da396c2be800f1e3904a672d809b1c9e0034731810f004600a48fc87711b322c5472f410f824e026c7278e5b024a39241f6810f025239942be800f1cae0a6c1508e531ca23a1c6bf8e5f0d6e489c6658d051cba0fec72c410f81d6049c04d8e4f001a398c72d81251c92044405c8ee11dca397c729810f053a0a5c0ab8e651ca21a3c2be8f0c8253049c04d8e4f024a39241f6811105520a8c72b8e51037e0c2467f4127801a398c72d81251c9207e424e84a31cc2049c77081811cbe03ac3c941279cb6049472484a31cc2127404d8e4f001a398c0118029024e06fc72b91f9078a366473281290ee2397c58a837b1ca504a607587dc824f049472481551cb6049472484a31cc212740068e63024e0f147324127824e026c7278e5b07da15f41cb800d1cc6008c01481f9010e397422482da824f003473181f901d614d204dc193024a392411482991ca63b941528e57037e026c7258129024e31146218cc70e8d064e0068e6304520a7c728808507da0a647298ee5024a39241528e57037e03ac088802f03f21c440c942298136392c09480310036008c014802f188a310c11882330b0a294a0c6c44920f90606011802903f203bc77080ed088a397a006c02f031a393c00682a51da20634727800d054a049472481c11cb612a404d8e4b07da04440c09075010a39441a98d64830300bc0c0400d831a393c0178e57048e00347728e53053206060c0857b0465003672b835d1cb604440928e49048e225c348922722a2063472781c10952026c725812700c60fb401790751d2e003472883cf053e15ec11482391cca3174324888486bb396c08881251c92091c44b8691244e45440c68e4f038212a403183ed06ba41d474b8edc86bb026c7258129188a310c7728e53053234bc2bd8180848f063472782471ca63b9417f81251c920704285809b1c9604a40178235046220fc3a3418d824a39240c683090782395a0c6c18d1ca6396c1bb8e650afa0d740928e49038212a41f681110302352c83a43c1831a394c0928e49060a19521aece5b024a) (ReplayFast.packedGroup 6 0x3d47fd488f886a110421d904a90a7095c7454005880a0012408c62b0982371c2fd86031021184630986109087021404080871d4520fe82b849890232bac51d436b83760dac1a486ef224e06423ffcf371e8e16747a142db8ffe0b6c73a840d1ed120160e585468fef11a42eb47f589220522121c1ed0516090a3f3c08d1a511ef67c98e9504b23e6a3d7ca9d0a322a0a3c9c50f0a1a2d123c5d0d30c611dee54589568eef10d46ed47759b4200023b9d1c505f91dc624e89f509a62d4221bc4371ac22ee23b5c3a114323e423a3c9f51686139c5dd473d806248ca213c4270806108a38dc54b11551c565bd85ff1735134626884730a1a1872388c0191a211c3629488da8e13243427089028e0f399c486812f14fd1c160a4865f02891c0e0ac812a81bb0374513862b21e6279a122c40904891bf623a8492848b10bc12246f7992204c40978a7c8ddb03cc1224071873e01c2148c291051a3ef235bc9e30c9e274234dcd0b05d11a4e2fb85ef0bfa180c77446118c2a184456f4691860e187c57b468f94162f7a346c60b1bf50abe31c82ae8d0f10d45e640038376000a21bc4371ae916fe21885be8d0b44943d746798b563602333c2bf17f903c601c80f085c716b41714277836609da141c1ad050519960408c948cbf11d46c846558206383a1c9c62b0725194e16c8a5089431134250406f80de2042124c6390491133e3068a6c87df0fbc26745eb85ae297a2dec5ab1b6d16e659e8b4b0a222d1a2cfc0ff1829163607f87f48a7b0164866453980ae0e3420e83b88a6b0a8c61943dd8bea2e220c5c1c30c92062a062c0c51cfa0f6c1eb83d31c550316062853507c20f7471a4535a0620f8c71340c5818a40ca299c8532031148e3869052894f13bc0ea86f4894b16b458b44a3888a009224fc1f11ad90dde1bb82e28253072c094445f89e6125222ec5b3162d111e28c86b4888b16cc633444389b21c6a21cc4e31e09106e2cc83b4818b031482043fb840631ba1fac78b02b90fbe27584d909ca2cd21f6c9ed17b62cdc26b8b92879f016c6ef4091812239a473543cd8aa623aa1e5c4c102321e421e4c2c905d10f06194832b054a079a1dbc34105ea17dc31b41d588ea315c249805b077200c41c8838d097613040ea910302ba17ac03b8bb2875f0b2c3b943a5886211621cbc2030e9e1b5447e856286ef085c10d85ad24550d9e16487f686cb16245fa4361889205c2002c43b00090d7671584091c510b6e3ff8f5a83ff0b6c0ff8998812302447348f1f04ba3cda1a3c09104b228c218ec039008601146f24319803a00bc0a341ff83fe0b6c1cd898a861f0bcc64f430184ba09647c742db914207fa059c0ff01650af609a849e856310e465242a9844210c46b8429d87423402066c0cd14de0d5214cc11b03350a0e08d8dba84ef03fc11fc053015d05ee097833302f61a4c3e8422f8ca22dfa115c60d146e2a6c302422994162fca111ce071ff60f7c7fc41f9805e006c10c41f7923240e20e8c3af093107066018bd6832716cc13f418d859a2f5c19d8be106fe0c9c02c8cde82e30e34919416b826204cc4744165811e112465f415782ae3b5c7a681731ba1055e0ab8dbd02da3bd20abc16902ce386a0a9ca91001a054c76781751b95054e0b7816b1b6904a68488532824f18246ad412581ce08ca087c2bf06fd031673e83df1c6d026e3038625219e3f6c194837f0b7a28cc0e640758592080c704823d10be06941744071826a34c4245403f8b6215e201bc17d186d004e106814305f5003e08180ac801b0edc0b881791561002e21981c30e1d002615489d4800f10740a64005870a3262000c001001e042c22e8e528003000404d8e5a800300048fc8d99000e39240b68aa28003003c092800f01de47e46cc8061000e392472b81bf000a45dc8d9870f0cca0004727830906ce0e9403882211cb5000600080071c92395c0df91f91b32018400780ef000a1c3c33280d70ff2002c72640058002001c7248e57000a393c18487bc800b3b54000ce570002393c00280131cb200340428e5103ee021c72e800f01a62f4c726800905fe001c72491f91b3232b400586650d0e201424e8e5b112e398c2a0818c8017002c0074013800a0214728800f195600dc88f801319c100de8fc8d990cca0312002c0071c9206fc00780ef23f23664030870f0cca0e9400280c51cb1004e72d857b02c900160038e49037e47e46cc8061001e03bc387866501a603440068c45188605b472a830f06320014726800b9d26396a002c1ef1925000617f80071c92395c0df800f01de47e46cc8cab0216394c72d83d9000a00040058b091769001e007810b1cb6394c0948e4f050a064c24e80070cca447c8968037007e08ac1128013079500fe0c9849d000e199488f80371ca604a47278285225a00340fc8e5f08620f1c009810f044500de00386650252393c0c9849d23f236641ec83db1cbe398411584b302a6398a003c00d03f205748fc8d991ca604a47278193093a003c07780d301a200346228c4305fe18ac0038e63096e12cc73083db024e01d4726803f006e421c6498e58800f0a148fc8d99001e10f465581d104420d9c0038b110d6d04a67298193093a003c07791f91b32018400681f902ba0c7c18b8e571caa0a1c72d81570cca3434731843d025232ac0e892570002)) (q (ReplayFast.packedGroup 6 0x135424141d183a20bda240c48111692f6e31c84a48f6f439c61f87b691d7136c0a088eb12512f4e2fe8cee967f2c5c2fd86830d32126257dc12f05d522ae313847509da2cfa3eacb9b1bc22bec1c441d18c060742161c5ab05851a463098690848f0afc123470d91562f921a7c70d069d1a4e19987d4882b0d4434940bb88ee1052025c04b22f5013631d827f017609f2025c01b0fb218e4025804d1411026e19f809a80f3019403c439380620e4a253c623094d1dde1668e72868f0a243bb42a987b20aa2156c2ad068d27a604489e8844f06fc1134bd194ce2f425e6c05b14492ef65fb8b7d02c12d961ce8b649713180c1778b88976b103c03b4baf8c1a004c6744b9998c60b3c56e813b14712e4e03b836186c213125c4c41503a30b4434e81d113cd110e19b844288f305845fb84790929294e31c8a5296f716b456f41398bfe04e44f64023806600c400f821900452dd619c833712812dae30182d30f212d8617a82fd027a279a3e3c7c713ce0bda0c5c44103152d7617a82f703f239c21b7c0e7049a0dba41fc2d1107d0dbe1b787b695bf2b7c13c4b59826a2db25abc0ff04f52d461d983ab00691bf63df8a650df92d1e1d582d10d390d3e294834e9473182c51c4b4582063b2259fc3cb0f7d2cf60a48000857b0e6c15e4b3994ae264a59bc62f1a3d227e073836f113d2c564ab8b118c9e2532584c64d12dd047e08f8146960b1b746674b0381b202b21eec5b107b92bee2aa85570d392bde50989808e1b11d4276870c95e3240c03b413982721262575c62b16e92b7e764827a908b18e44224ac98066007c10c4ac188ea1312553c72306492a8e166833b17ae30ec1934a9d987629f640e832a8a5b035429649038d8a1a1240ec2cd062a057c08c82f68d3b050c34e475b85aa20741ab474388c603b237ec65f0df91cee6c384948dfb0ee437e46e989d62d12351c2d506da38ec766469d827600d2321c1cd065d186e08c832a8a17194c54c450786e603b223dc47b0a05046e08d814685970d345b08abf0a0e2fe44808b0116c22d5c2858b4905960d8c0c291d50dd21a8c30d8b430a3211cc3a1461b8f7e04b40d3450b92022ce45a482cb0c36061423891d50dca1d6c2a68b5c8a0f0d345b081e117f10d3651d834c897b072487481e4869b19341a6434f88ea0d3a1d7c4ed0df90d3e3df84ed09790d3653e8a9d154e483c3058b030596240c1d784c7069a0d7c26c8b4508ea1efc55186fd025a12f45a5850b0a4e36740d386a10d3a1b5c85e91a51b2a141c1a78a6911fa28045088afb16bd0d364818b0309b20d345a243af92062c0c30a83af0f7e2a8c09681a70d421cec31843af96b22d145a58b030c2a11cc32183af0a9a2d7a1a6c7bf154604b41a68f310dd12ac664b8f4e954f2cec272890316761854321872b1b062d2a551c18516952a760f08a918c9a483a546c5b90a1e146459f4a838c9a2c0a53ec64d158129ce560864d157d29b60fe825080eb153403a42c38586431203ac0750ac5297e0aa8e6e94a712940124a5180ba22a2520c4d90c261e1e097878694770cdc4ad4a3988ea140a095c12b03a200d251bc49901a611e423b820d040e00d2519c1c702c5289e1648d08886f140421b44ad8c3e0ccc2564a1385b60d740b68a13080f289c20484071d5d289e807840d1d61086e843821a86bb0d746e08407081a36a2509ceb3203e102c8084a09948e06d24ffc9ff1285280e101836693ff080c49549fd84ba24aa41fc31905f50046008883e8fcf00443f348118022204229ec0110a79037600880dc82cb00440b2448580221212281c0110a0508ae008822a8013004400449ed802231224f4c0111ba91b2e00886ca8e9700443a549e7802228da26ec01109b927560088a2686b300441ac48a78022229a4ccc011198125ee0088c46916f004460c48b3802227fa456c011216503b600880ec806b004401a48a98022415a431ceff1e0e12a47694845962614ea40ec1cd06511fee2d98cee8fdf0c545f845df8bbe190a3f4c5b311611f5e637898c8d3711c4099869b19b51f4e0c28d8318a20d323b8c5b3015609f2072cb3901ca2d5a3a3c7710e8d1f362d7842a8f8f004409e8a388f87275c3ddc339129d1e6608c815e8ed729040af435d86ba369239cc3d51fa50f76107827e81c716bc67740d393320bea036c14113323102035c14113aa3102034c5ab19dd009e27281310ed5008e0a382fa802f374c1848e24802300443e9864f0fdd00463e180110046005c19b87e8802f0cc407186070f5628042cc87cd09ae1f1c17f8d2d00d6009c00b83b90fae0e747af82ff1a5a279a011c9e90f761ce4071880d0f8600440f0833100d601b41ee80e301a601a40138023002e051400684530a8a25ec0ab8e2314020ee440e84990f311ce60358011066201b4192836d0f86038c3068d590e72280445b8845115a218c47e880d0ff622a4459839d0b6e08f416e49e98c9a1fba4f3c06b00d2151433144ad82aa0b1c25649d58c0612524e8c141093126663018498832702ac0c9497b80da01ac1ee8c5e9253050448cc499121b180c17b49098c4218da47ec5ad19dd01d63a68757234a1b1c36e807491d7017458d469385421a4a474c5c11b39236e20487689157193455348a1941225323d7ca730f5e2a3244bc8971d6603ec753489781e6) (q (ReplayFast.packedGroup 6 0x178451d89908bc3283c318877f0efa1d3c34f86df11fe158c67c85e1061a2d0247fc1a711fd283e4808b43141e297a181c5a9101a2cfc1818a3b157d198e630854509e61ce429989f5060a125e3318c51092d27d6584896c93cf009c221824717c244ac4f3849107f215d42e443f98b560fe24f3c02717c204ec16689e7101a164c2f88997932e2a624f3c247004e279c24985f5153a06323ffc6d10ffe088c620886d07be1de47f246d1988e0d746438cbf13ea03ec15a86d108b527d66498e0c8fff05b43ff89f507be3cbc3bc8f3893eb3ccc3bc8f3c93cf009c22184f3048e30ec53e859a93c7318c3d34997a1c233641bf444388862f5c17a86bd0bfa33bc2e98c488ea3284c4ae44979af2373a221c99709f6125c359880d004e265c27d84970d6620ac1238ac90ea2265c2cd8247004e13ec24b86b30886050c178809f14fa1a541bf8c97050607243b68374932f091c01389970c6e16642fa85f10bee2b242bf82f702860ee42494997848e16640fc8997004e1054319860d13ce14ac2dc86b513ea16644f149e78b321054319860d1886279c4fac01d210e123c58d49e78b3210544f1c219028624624cbc5970baa0dfc64b9091196e1e3c87091990afd1d1e3278992892f125c3a3490d84160eac2c3441580ba124458d4247882a091a310c9970c9e268220ac027041e105431085ad162e17c464e859a8c5b13ac4f14621882a16ee15f85ad021e07240f2810d1469105620a808f0b760afc2d6810f1b5e29240f180090bad16ee20a82bf004e081c106808f0b0e0e3445484930b7618ec1bf81c90c41161e4f38c18882b083410380270c1a0afc41385ad021e22a420a8b1718ce078c2fe8aab15be0bdc3168678882b07242d68c972122079445b810d04f644a42eb84150b0d18b61d3869c8c430834103860d03ca03442ac8a3711520bc424986050c4213ea2ddc02709f618841bf8c972122072445b827b22522fcc555449793ea2eea221c90d092d05e67168dad081a38fa0b7c1791f9605bc796417982f205b479a411b9f8a0f647e44027a3f2009c41f860d0c5a110c31c86bd02360d0449984f915f1110e3168027107e2f5c30682510b760edc1f786b308860df440683ef0d660b2c45e826b140202ca3c9c2350b260b2c4998a011835110e01385bb076e0fbc316883f04a22f5c64a82fd22561e4c135893d124e110c49847938d661a563068ae28b7718b4013883f04a22f5c26384f909ea0d042cc8545177a333c17e8bcd0b7616ac2e385d3144a0dfc00f84010f2624ac0488d9b14262cd45a98abb0d2a2ca23c9c2fd144a007c5e6853319561e4c64849819bd63edc1ec8fb092770bbc02d8023077522f649b893b117a286449748fb927e193c49a47d385ea174c5e9462d804e091c1a084f907de1acc47e42478cce043c20a82f4804f4714123862d11f62cac3e985a90b560ed4062898b132223144c789831302153401347d3848e18b447d87d298370ed40624b2b848e18b447d83ef0d662c9e306893295f3031466148fb86823342316c2470b5a18b43e9c3ef0d6633ba316c5ad048e0d0431b85f119dd091e12384c709f213d41a085970b32151464a837f18360d7c316909b199e2d742d585c7059e0b4405983b5043203ac00f83fd1426334c47d8abb15f22c9c3e98b2a99a70ed4299879319222672316c60d0b5a319c2448640848f183415f837d06f6174c1238c95064a333c66883ef0d66054c02c83190432164c2b6862d023d33462cc86370bee2d72667c4f90b322d742fe88b09997273432789dc95232a446714cc1998237e2663c059210e181429e85550431330e4c9864d132133067ea83df1fb932fe14582931c0932b67c48e9d04b63ef2546cdf91fb20f647ee47398e722a32655c6bd17ae03ac9198ca5942626722a8c5510775326621586fa98c3482c873837e82370b3c6308a2b00b6046a64bc0d701ce079264acbbd059a2fe253ec2cd0c520c9c1b982cd0c5229f25a9c331142605b4048892c951b32546fb479383fe325a2dcca8d0b721e4c5a94c9782da198a64acdf107a237ca649ce130b3a37f2648c1ff18dd1ce639c83df07b23f4239cc7391fad321e6f68df498df37fc718859d1c51317e0b6866318a30f7c1ea8f6298971a141bf4c49897a0dfa623ce431c7a16747014ba19c7e38445d08e4693c7135c4dd47978676318c3cb45a1937625b44f185a1138d311634c91c500a2034a621c6b10d2e0f4435347c98ae20eac1d9857519de137424886b28a6714cc3e48d8b1c35074624883a703a12eee27384d71775137619d84dd18c21e5a620d027203e16747f447738d321dca60fc5af162d29ee90586ff05ea29ec17e4bf38c1a318c1678add0ab22fca54ecbd7059a0dcc54e4c1b86822f5c166862506e20dcc6688a7c8ab318042ac855b18331a7417b4c0382aa26ea5facbf520252cd655e8155166930064af815513451a560aa88c5106204c434a4a19826222ee1cf8a1911752ff630c8da68f931f241e88e1481d703ac8cf4bf985ea0bdc02c907297eb38741ea901a97e7123c3024bcd979a0bf256dc9ed13aa2eca09ccde1075a04e2081c3891bc20eb42d78adb122201540088e2f015a0364081923321490fe623283f897cb0234044827c97bf2b6c06983b309b922d61f48b1f04fd15862a685608907) (ReplayFast.packedGroup 6 0x148449d402380f2008c17d86030bee0b4c19d80270a4a22ba011c2ef02fa131c05a83b5107e01e43cb83410676089416583790a82078c0ed87e304ee15143f28c0b05c6008c12884010cca01dc67785c7089e03b414080bd076a07fc45e8d9b00c22f648fd86cf056a3e64754825b1fc105f619d802702fa04aa0e8c91303a105f61a0833b004e166c313817d0bf60f2a0bec0b5107e01e43cb83410676009c3068cef0b5a17442e38547100a05f4293837903c61e4c12882ab01d907462718a20816b01e4013833b068222ac2cd4079868202d403c87d509fa133435980e281a717fc30085f307960bea03cc0b500f20bec2fe806880f301e402d80d3028e050e01883ba81a701e405a8379212236744154079868201e427e84cd0d6601a405a407985de02d43cb833b004e22540a18379192e42443f1824513e220ac3f2865d0d2e2a6c33d86710cb219f44008117070201241848078816b1e5c1a0833b01a60bec2fe85f70c020b440e884fd17be02d40f9c1f319dd074619d802701a604ae17d85f716d5034e3cb83410676009c1778379025613f494a814301a622540e84245846208dc0198a9b1471074623a859b0c4e2ed451c412ba1221e3c13b833b0fc6325c1bc83410256133441f8b97016a07441ee824d04d624bc49a892d11be24aa0e8c1ff205a3d7c7ea830912ca19444b6412b804e11d409584930ae242441bc802708ea124c6ce8cee8257009c1a0859b0c4e0752036c80d0b35009e036802703ba0fda063cf6d1942374a035c3b50e2223640a0806b14a21252036c12b018e166403680270256031c1118341139e050426d81d105ee17242fe8e40825701b4013812b068218dc2cc85f10bee15fc17b8141076904ae036802702ee09140a0806b02561252122c02702ee01b41f783b50d6601a2036c06d004e031c1a089290447078427a40c7804e078427d406d80da009c49481e107da1acc3068933018a2ce2036c06d0c1a009c19d834105e605dc24d83ef018d01b6306802700da2f5c1db83ef02ee031e35988fd1266078401280c5059501f62cc8176804f009c622807c816b325c118407d818e1e5c01380b505e6004403e84c7092a126c095c5fb08ee017441583b88023082c2ba8213002101f606380b505da0bcc3cb83410676009c2cd822300ba01f410382bf11fa22a43ec86b309f6089c1d3812b23ce1fbc4744227829a01dc89290ed1d9101f601380c706760d043cb80b5044601742cd81f90b92027c42c8161090a10144f8882b00fa19f433f819f0be2200432e86b30ce20a2c11381b909f614dc35386b10be210c42c8851d0b9a44ec3404223818e0d0405a82ed05e60cec013860d04460b2c3da82450931088e01380c7016a0bcc1a0833b066212642fd882b044509163b6889f0de1089e2e58590816b02d40638341198508961bc828310a105f61678a2b06de0a62069c31d02f902d606383410c5a02d401380c706761e5c1a0833101a612443e482fb1712088e123899f0b42277a069c0b5004e1acc11188fd01a5088e415880d11b1034e05a8027112a031c3cb8b51004e031c3cb82230d6620ac05a8871067622540b083410c1a0b7c2cd857b0e7633bc4998495006a174c2e382ef107626042c58a8d03d2089435791b30d521b345d08bd9197209ac128824d068a0a0415082b51a2e089c7fe40b5804e183405a84c7092617ec06940b5804e031c05a801d006613741a0833b0c1a095c27d82db048a0b8c47e8401047e43b403b42458c1a031c05a803304ae0d0427d82db048a10043628248848b183405a8033004e031c12b834109f60b6c1fc82d1063a166c2ad833b112a05845d1860f092e0c2c198824487f324cc2ea8eb704910c762d485570af1095e359860d01a724cc06240b5818e1e5c0138223016a131c24940b5818e0d0401387970446183405a82e3092613ec16d827701a502d60638341004e1e5c1118a81018e0d04013879702fa225419d860d01a6050c16d80b504ae0c7458b8c670cf61a5c33082510cfe096c50d839d14850c760b085d1092e0c2e60189f485b728042328c4284af0cc4123c611048b18c43bf874f048905f62d485790c0215540be42259a4208941429008848b19344ec89e10ec62682111c60308ee05f634e82fa818f1dcc06340cb839a0c92063c17d17ae0bf4013824713c60bd40638b4709220edc2fe8cef0c0217dc301830b03e5031e1fc8027088605f417a8603092613cc2fe8cef048e2f5c5de84070a82151440686bd17ae0b2c30682f50bfa280417e912b0fca076c1bf82d104a214dc2e380eb06ea21d414080bd018e088c65240c7994a0b6c3ff40bd819602f40638aff111e2f3c18e8fbb20a23fdc827900b04ae0912203c17d0fa50fe60be82f50c0617f42fb8bd70617183453d867506fd046e08d8dee8447088c44b88430da221b41858c4100c20a141ef84070a3a06f47bf42db8da20cdc0b682db120a2c2c50d8b73047a061478b417d848e279c4f18027088605f402e8415121a01742e48b1b22560fe220ac491082a0bdc181c5fd101905f64f38c61004e05f424985f50bf617fc31b8b17101a07ce2e38e0a82fb110c1238027123244ac178813b028604b44f38c6113c62ef4100860d098e13cc24786630606086442c82cb0c7207cc6338355198e05f41af860f14e6))))) (q (q (q (ReplayFast.packedGroup 6 0x39c12681ce806b00d45d2839b073e2e1201ac39d073e2d9a013cedb0c9a08ba00bca0b04521a3c2868bca800747e400b803500062f840138079057e04ea013c03500fa005c47e8bd7038233cc01a801717c204dc013862b059a07045eb80030c1a01a4675809f198e12c41954069804e005c31581c117ae086404f81f503e5005e01a81e1006a000c01380690bfa0bdc0a0806f0b32000c01a80690bfa0bdc00b82bf00f306cc6254017804e00d403485fd00060bdc0a0813d05ea17c431d85fb0aa22b240d98af11222005a037c4fd00dd01a647e806880d72d84103820d0f8d01a601a807d0d2a000c1bf802713c600d40ec802506ea0a940ee80eb001201ac03490cb0afe0ed423585d700f20bf458d8ac900aa031203cc00306fe278c01a81dd004e0094075800908d6175c86583b503b20dd415288a700d606cc03c82f51592031642e80c5023d01e616f82f1076a01e459c4069800600d40ec806b059601a447584fd02a501a601a860d028213f403489331835047e1fe8af681c72e741cd8b7680db0e741cf8b62806b000c01380350f5601b42fe82f705ea038c08f820f057e043c89281e303b60dc42cd823f116e17048f3411f81c6000c09f806c81c7000c03685fd05ee17c42fd8035004e1f8c457406d806a000c013806d17ae038c31582cd0ff6083c08f877717f211f4457411f975e0eba071c0350006038c1bf802700da18ac16681c117c22f5c3068179065607bc0be8a790aa61a3408f417d80da2f5c013862b00060b3401a817918760caa0bcc02717ae18ac16681c10c1a2fe423a83af1766421c2b7821881c7009c036862b059a2f5c01a800306f6076c071818d075e1fec1078bae81c718ac16681c117c22f5c3068777023e2fe4014832b19b2154c43f80e30a4e25ea036c60d101a2c4c01a80030c1a280403681db00d6009c2e483af02f101b601a800303b601ac013806d05e905e65ae806d8c0617dc457403580da000c01a813f057e043c89280ff06e6079209fc5fd05ee44ac625813b86f617f417a85f1064e08e4551412b8c7601dc6ce8c9880db000c01a85fd05ee0bd402c8639004e3124362806d0dea424439e814680db000c01a85fd05ea18e4624826f05ee009c3d885f10c7617ec5788017004613f4248842b08c201b462540e3859a2d72069ca970d6d031e2ea842a818b14cc39c8497060a1d4203cc5330e72125c0958305124d00d600180270c1a00d431186f50b2e01e4166877717f211f41e04079806a000c01386230b321bd403c82bf16ba278c301909100db0aec03688ac80f3000c01a8597004e325c2cc86f500f216ec5ae407980060dfc0e482cf06e901b60e38999098900d634a800306fe0724013860d03ca034401a84fd08ea01b45eb8be103820b343158bb3210e04ec2ac89ed0aba23f4564406d80060dfc25e8003004e00d427e8add0d7a01645cc806c806b000c1bf81c903ca034484880270c1a00d45eb8be103820b3403c907308ea226a03cc62b065607bc408403580060dfc0e48c97006a0dd2035c7e316fa057201ac00306fe0724848802715ba191484584c28007000c0f0806b006a000c1a0802700de13f40a085fb09320e9c09f85f90be21e5c1bc837d00ee16f4115406f984e1334359406b806a0cec01385fb0be2005c6dc403580d2000c01a834102ed00d60018035076a31b4013806b09da050452988fd148e2a9201ac003006a0d04013806f03c213f2037c47513a100d60018341164e078419d80c5059623f4012400386fa000a011c79100622f5200bc40f00621002008c5290a4e22b2001c00300460bcc1a0833b004e005c109820f0aea15cc00885fb0be20de401a803115362c0c48840358a4a1e444578db2802f000c1a0833b004e166c31385ab002217ec31c82cb06f201dc6d792331b3a00c4621852520ce1312008c0690007008c00881e31d920de41798035041e005c31c87d90cba1a0433486590cc22b840d280030cfd005e0118017006b0de401a863b15d100d61a0859b004600d41768797004e183403780270046004401a834105e61efc1da81e31d920cec0fc8ac90a4a01e461f87b706ca10041658497076a07fc069835d18de267203cc0270682166c31388af0bfe07ca01ac3790c1a24cc2e88ae8802f15cc677401180460bb43cb8341004e183464b90910f1e004427e84cd0d66005c109820b0ada15cc01a8078802f1acc011801105e60bb43cb83410676009c306859b002e01be103820d0c82160c01a4017876a1fe41bc81f9159202cc619852507fa341c00b82ca80230bcc3cb801100dd01e62e285d680df009c23a82f305da0d0419d859b0c4e192c24c8227175d005e0638cc1002e01bc0b3807912b9005e0bc801712b900d6568847b0069034e0b388211e060f5478440b5887a10cc71a4079911a32c47804023804e1834011807901c616bc3ea8c670bf617c42fc85fd107e15e417d83b1028e04641b0807715560aba03cc02300f2034c05a412b9b3604ac1ef83d91ffe3fb41028fa48257366c53186c3040a1ef2069c02701a60c0c17d40d38b5213b45cb80bd8af217e440640b5804601e43cb833b004e16a40698579016a2e5c09540b58b520d3c5ef8b170c8a17c4722402380f20d0419d860d016a20fc0118a01099211942fe91e70b360b2c17d8b2d1886) (ReplayFast.packedGroup 6 0xbd449641698abe0e820adc17302d23712010c3310042189464b909106f6077c19483250b2e0842010c331192e42442cb90cf044e13d40108dd9116e0074119815a8043157c86784c7044e0ec45068c97049e47e410b86071b3600841208a01076a07fc7cc83011d1d09060a4836100021dd412e8eea844f0cc42cb8a0d192e093c84891f90abe189430386f505fa0dcc537812903ca22dc625810d05860c7437d855f042e18841ca8241073215a43a68749044e193c0488934848309041ae8fb91f560a6c7da43958abe085c1ca8091127d0ec645e892a87432284327877a82b70dcc0ad8324872b157c1b7c64f11410bf631282fd046605e60bc830485fb00bc16b82fc86cb193c4ab436191ae05cc6cd434f9b6205b47654345825e238219bc4730c3908a63d6862b04510cae16c8b70863b32dc857876a81370b541b6809b1d99090619885b918be284c6cd8a1d04822852185c64f119902ee53280ba861309ec13f81f104310c164d68a868123366c0b68090860713cc86742fd996e0ca2112c1e104490bee2ff86030a150b8623885e50f660b8439787530ac90bd61ce85230e3501d61018074818711bc26580c2839f0b240e742f3830a2c02178c5190a090bbe2d9827105750bb623e870285cb042421542dd80062b2a16dc0ed12f62f9a169c36d0eb50a661b68cfc814304240504293853235da126c0331b85090e54b81e1023d067610b80e2823f193408f819c84171afc12141cf8a9613420cec0030c9a29c40e7820b0c160674326862f052616cc31f844505b60b4c163861510ce080430585b30c7e153415f824d23ce199c36c87190b6a08ec43d839905b90b4e30585b30c7e1f642228ab911ea0b4c57242db8fb218bc4778a5d15260b4e0c2834319790a4e547820b033a19340e789f1052627ec5138ab884172914169819d0c9a2354326820b05d90b4e3268a7f0c9a333427282db1525082e16386150a9a2fbc10586d90da61d4c240865685270b1c684893e833b19340e782d30b660a4c49089f10c162c8c31f819d030a2f72149c9530c9a2ea4149892085a70e5417281cf08ca254c4f887a70b5619341698f71100a078c213844902ca22b42eb8af51496170c163820311062ffa169c4c709da184416986310efe0e5c5038a41145d0b964a9864d05ca238c1498a2285cb19341cb877f05ca0bb430a81410c610bb61498ad685cb0e5c3bf88f50c2a1c2431842db94fe18c43bf872b0e0e431a169c8e311de23e430882030f1509362d982bf08ca09320e7c55f039d04fe1cf813e839f000c0e74227927e27244f08d1312fd073e0e782d3044e073c15d820105b60b1c326886717190b6e3268acc844f073c3268a76839f19340e78226850701644498144844f193416d82bb0506085c15f85ad162e17ec113876f0931087646c821c85070aec100828313610b6e32682bb0402085c16d895319f21d4c3c282bb057e33342d68631162e131c2fd822709250b6e6668a7f0bbe29a42708a7e85a7251419a895c85770aec0718bd715950b4627686fc857704ec07142a1892a1cec65d849283a7074c15042ab893a1a420c5c29503150a9615f8b7a854320745f8429d8e0e3222036c65100d90a661ea8d6685171934383426b89c2082a123c2c705922562071ca9703c21934071824717b625fc46a85ad05c62c5c07e8cb3030a2722123c26b0c9a091c4d088d51362278409a8a17053a2c143ab428385be0e842b487570dba0a0a123ca8f048e038a126c6410b6a2eaa123c2e3048e09dc17d42478b5a2f4a071c24d17ae09ac326828b05322a2c0718a1d072e1dfc3288b7f048e1d5c36e82e505d6177409686310f7e13645b7424799f22e32071c64d14e207841268bd704d6193414582991516038c1cb877f048e1d5c36e82e505d6177409686310f7e0912123ccf90ad2158c1cc85d9075e091c31840e39516238c07187570dba2bea14cc24d17ae2a3a145c95715160a2c5b482990eae1b7409982ea85333cec2b4428b92ae0a2c51f8b37074204cc742428b83c2255c1458b69120e0a4e272820a85172a2c14186d90ea615a41d089b085071c1c175426b807e095e32689d8849b000c01f864d127e27644b789570c2a0e5c3bf863109d6264a071c569073a2842036c06d01c5092616a864306ad091e3268bc909aa2d7a122c4d90dd108fe2398bb08473122c3d9816a842731cc7668ce1042501e63158078845f11d457583b307562b6a115c4ff034108a616a836d18e61bcc03c42139c720c9201fc03f041f18242d4821282f3071c192403f807e042c03f814d0d8a203201fc179041e16c413f86090c7e17e401f421185ae08ca107c003042216a4304820f042508462d48daf042108963df82218cbe11d42768aeb028908661b68aaa807f167c01f42138af217e431f420f80a20924406420d830a2352105c1350bb638cc3184107820e09fa102c0930cc218fa0fac62f068647e40f9c6831019073e19c87c0831b0a4c426417d8c561814260831500ed05e63178176828313ac2728b3a827f13843d9413b8c9a047e19b896e8203193c4e540e587d62272009c01305ea081c2c340cb806a0392062ca2116ce024c48540ad91b220ec2ae400f9222014c00780ad0846036473b403d807a0882037c0ad020201ba03cc0cb06ad01be68c87f680d3)) (q (ReplayFast.packedGroup 6 0x1f4202825504de002486b86bb20ce01dc34b8cb30cfe1ab435a85cb00f60e1415880bf0cfa1c5c2ce820a8013028c03e826f0b6215d421485f9173e09542118189030e41bc8b68cb30cfe1a0435886a7227619f435c843103da112c0048659069206ec0a741898b6201f41378f52830f061c0c486b8818f031c13d418b95da18fa0a5cbe106763384553412b98d218fa084c00d12ae0ccc4b740e78c1215e431d860480f3135c255404f8922052a016c01d15e5007e1b682d500f20a62002c01f005a00cc31c8109009e039c33e812b00ee1ab436290ed01d62aac001867f055e07b412690df0012095433f86b9051e15d42cc86c10d2e05dc10f8005054904ae33e8065003e00c4019874b0d4e310c86b86610baa172c04086810d0a1ae48d086590afa062c83386b481cf18ec90c82351afa1bfc118867f0af6196403b86811b5e039c153808514b2468435c85d70d4e1194033853103161ad2027c2e1003e18e402782cb0b2e256c00f8109131a18e44b8898f132616dc1b1865b09121962084c63907d241bc06c810921d604aa027c6390b322d240bb890105e6013a170c639003e18bc1a68177009e18e4541862f0c720d340bb82e1030a4882170c64d1695013e2fc8cb3009e41bc16dc5931a310b4e006833312b50b0e23a84ef0c460f2c24a429b8466043a145c77f040220ba127c9811bd20f8c1eb8de6848316646614239848a0ebc0a0423380060d0a027c5a9009e15e486e8b1f0bad013e35d804f0bad08ae02e805705710096012824e844f17042c842259c32387c2808dd68427000c10b421184062b12103c3d1074908165e0849483bf16b40cd41438036050a0ecc96502aa26d20cdc3e9020e0fda034c069033628aa0e7c0d7156905ce1c58bf482db01840338e1681130e2401f40198bea0bea009cfc5087a3f32006c00d0026023c03b80d1011200648378902802705b400983310c121e34583416d801a05b43dc83390fd905b62cc801380261f6c006416b8786024c75f407593b219344eb400d8006003400985970b261f0a006c075001a0cc40b681730b621eac0bb810f057e027c0f181db07ee0b6c88b842d0a4e118c6d7830902d60afc2d8860904aa15d4333863f19c232cc400916d0cfa1a0435a81bd227632d20b9c00d02da16c403a833102e605dc08782bf03c6076c16d84631b5e1904184844d039e05ae0b586791d91073e2b58575182a3dc45cd84f882e716640b6c075001a004c19887c3219e181c3d589d9136e16b42a091f90c7e111c4e0416b827a16c410c827882d3338453c835482b70a2c37b413d8b62155c1048578824b2d5c56f40918c560caa006cacb001a04940bb8090801b003403a82250292049437b809103c616a430483f7194d04de16c82ec801b02440928075026e052437b893d03b6078c0ad80b3000204f41f784f907ee0034777815f04ba1604771415b82921bdc23283ef09f20fdc7888f0b1b7e0f644c8413d8b521824115863e826f0244304812500ea16a40f183f7026e02cc49e88d3040a267a09bc1e308ca0eb43e680b1020504962cc809180ea004c19880910f56275a048c0910026165c4eb4091802604dc4eb8075042e004c19886070c4a008449b81250c76174c0f081db06fe0c748fc80b311ba0242092c07503c201d418180130f4605243038124826f166c03a81e100ea0c0c00987a30292181c2d58125a3f2329a080c625193901d654b86b70026166408089d88027000c00982dd0fda01d206dcec70ad1027e1b682130c521a8a03ac01305ba255404f80130abe0cc403a810f03b6078c1b880ed08c619042e0859a80eb027c00982dd066201d40f088d280eb24f41148074813f004c16e86b680eb277c03a897c8027000c009801901b600b4014855f0662433c04f87ab02be078427987cf02921e743e283bb0f960e7c2a08862813f1fcc009c3310c4a004c31b84f30f56157c2cb8137059a027c8688125040e2c1a09bc3310026165c09b86250c6e13cc3038021027a16b415f81e103b6078c8fc85410c7e052416d8cb30cd236bc297816a827b165c263815b03c204f20adc9ff130e250c4b882c90d3504f61cf82390e5e1d4c41689511ade24e209bc3310c4a18dc27984c70f5626944a38983134626ac01084730a9625cc164861d0a3226c2009c0030025026e32789b08027004c31283310c6e165c263809b131225344d389cd13a60e7c2a5861705c226fa04dc3650e8e0cc431b8597098e193c4d889dd073e28a441640218c72026a009c021066204dc16690d1002600cc16686250dea165c0924137866218942cb8637098e1bd4169813702b6274a09bc3310dea193c4c4894d136a27344bb89bf0a960b2428c8336813f0b3404f816905f207e44cb409f859a2c1c868813d026e027c54c4169863204960928a790c362a62092c329064e04943cc415b92fe27744e489bd12ae073c4c9402180060084198815b0dea47e42af821702d219ec2bf83b503fe37942b487550e6205cc0b68f2482e7433c8fc8de50cf61bd450684c70c4a181c25984b11f5629b47c7817306f63e8c3238a3c82e70bfc1bf8f99063e1de47c5415ba19e0764506862509ea47e419885970abe085c30381690cf62c5c18e85d306fe23740ad817322560d3a0b9c091126a24ac1988597189602442bf89311272) (q (ReplayFast.packedGroup 6 0x46046544013809e3a7407a8451038e004c391816302be073477382ff005e048c7bd81a51f8a019c00f8def023605d44c28fcb005213ec2a08fcd037a00e41908fc101a20a5c2c7403986f6247a014c1c702c60dec182401f838e057c00d80d680273a740e38013009e057401480e701ea3f1403381c70c8a3b9c0208b211ef606940ae81110062006c017837b1f8206ec5878fbd052e0d6404a40139d3a022c7e1804f0072007c0d18ee70082127407a808108a2031c03f8def00c205d47e584b109663f1408d8fcd0026301c7e3808f071a01ac1bd8fc10086070c148805d0e1e32b464d406b83463a7477380410c5633d467b829703fa0dec7e08cfd0386025200fcee701220bfc0e3837b003e3f041fa819f05ae3dec0d28a951f7a0a5c6934039812212740e3804f01163f0c74e80c700b601fc01c806b011e3f1c04681a3028a0dec16683f4811b37bc07a8451195219cc8b98fc502362ee201ccdef0072016c24e845119ee0e3c1c8838d099e3f1c7e2811b1c024262035c05b06f6010a027c08b1f863a74063807f1bde00e404c81a3009e3f2c0b783e302ea3b9c39187e300d6127467a8cf707263f1c6038fc480d70264063808b1f8601fc6f7804f1f9605d477383e31d3a03d402d81a31d3a37bc01c80a30772101404b80f10ce5013e063808b1f8601fc228811b0132068c74e80c701163f0c03f8def00723efc0278f89019e484c289404f809e02640458fc3011a3f1c047838d00ba15d458d83b900d6348c43c408d8132068c74e80c701163f0c03f8def00721024217808c809f03bc796809903463a74063808b1f8601fc6f7803908a233d467b872302321f8c02d804f093a12d42588b07210e3f1408d874b180e3f1a077c0990346031c0458fc300fe37bc0b38ee709223a746f7803908a23f1408d843101460ed4202808c81473efc74e85750ae23e2413f89fc809f04640274099818e022c7e1807f1bde02647e5816f02ea3b9c08c805b0006051204cc0c708a63f34219808b1f8601fc6f78fbf1d3a114408d803901ea144c462866b0cda1b3c393845901260ada046c0f506b6025a045c0c701160f7c1fb8dee81173a74206839908a203bc04c808d06f6022a046c0e7081a03d404681a306b62712046c37b1f82039c6f78061081a03d422c872101ce03d40408cf519ee2c647e782950e1e06fc0dd8f2d1c723dea045cfc1011602340478a671ef63ef42128349106902660778def1f7e3a7407f840d0ce61c943b480990d0e095412c8f8901463f3a07fcdef01e346ac07840ef818e0fda073c43508663f3c3658fcc81af031c83740d19f7a0a4406840958102092c6b682551f9e025414a918081a30d24041851b0692020c0c8836b045a147a063c14f01ce061c30085f701aa33d467b81051bde031c7e1876b1e5a05bc0b3854125123b9a063c0ef1ef6035406b80d9116e3a740868fc9081a02040828def00c203444cc8fbf01ce061c30085f7018e33d467b876b1e5a05bc0dc8347078a3f3a077c1051bde039c0c380ef0a8214b2077cfcb032a05ba073c0ef1f8604347e48fc501fe12cc7e583a301cd03fe0778fc3021a3f247e281870bee180c06c80d501ae130445b8e9d081a0632077c10d1f9203bc2188fc481df03bc7e584b31e5a01440c38def02ce3b9c08e805b092207740a340ef81de131c0c385f70c0613040c385f70c060c6c091879081df061c06c80d701a23f0407f8e9d020a26646f78fbf050e06247e580ef037606fc7bd8f2d032b05d45908ee705aa1f92077cdef0072020406380ef0f0106267e080d101b2035c4cc8fbf050e03fc74e81051bde00e404080c701de12cc79681bf0f01061e07381951f9604347e481871f860e8c7e24187830e034406c814f01ae26640828def032a3f2c0868fc901aa33d467b816f02ea3b9c3cc8119097212dc41d853d03123f120c3c14f021a3f242028186832b053c06c80d50a8214c20c6c0d9021a3f2407782070e4a45cc3ee849d0b7d06267df8f89007a484c04c418788123f1c2068d0f1f85053e0a78fc501aa035c06c8fcd116e3a740c68fc7030e035406b80d9116e3a740858fbf0312035406b80d9021a3f2445b8e9d020a37bc21980c701de0d6c3b4418d821a3f240858fbf01aa035c06c88b71d3a04146f78433018e0e1c204818d11b619cc33791730df22ee428683f0831b035c0c4c25504ba09647c48c331f79053e7e680ff1d3a04140c4814f1f8d06260828def007204347e48433018e33240c3c10d1f920364202840d0cee3f0a01ecdef007a3e220a7cdef007204347e48433018e102466440e781fe3a72063c10d1f92046c7e283d1017f01447e140a38a6a3ef203dc00d0486065201bc1b5047600da022c8c7025e251a021c9d50f1100262e780078c7201f420285b104aa00246b280070412098c2ba8269155635b421591e908a21aec353916d0d2e32cc34086610d7210fc022868b0dd9001e31c80091aca01f43ec88010bfa17e42f885fb080a16c412a80e7075222d4659867b0cfa0194003827f0cc21b1402184172506215435886b9037a0632003c6391aca19f4032808d080a001c051841f04ca01dc35686b10d0210bc07d82851ea61ae445986a70d6a0e1c15881bd0e2500262fc8b9f00fa16c4004827d191e148400381a0801316c42ba80c70aea) (ReplayFast.packedGroup 6 0x33ac01e80031292000c01e8115008633ac867894101d2046e0aa83c309ae3d945fb8f0a807b046c02186370bea33ac86780e9028e048c199803d19d6010c08d80e90c6e17d40a381230666166416f85f1219e07842498e410292085c0468ee2828f138c26b84931345048e77b869902e5046e2cc8123131633ac86781150c6e17c472089b705be0f0c08d8217011a135c7d841238c6e17c472090cf00a2048c2af82df0c6e17c43038217011a03a4499824e82470ccc16381150a960e640218d50823b211c416411b8666135c80d41159212332c31b85f50236078408a82df0be216642bf82a08237046c08a82df03c2052467590cf1466054a08dc1e307ed0456001890912a101163278bb6808733ac08e8043022a268a021c11d0c6e17dc09682f70086068c0228115825a0452021c1230086047431b812d0bea231c22f830a8087047402186370bee04b417b85f519d6433c0f08495134e144408d8333128d046e60084d30235048e08e8637025a17d424a89b0823b04cc08e86370bee04b417b8956823b047409981e10c6e17dc09682f7026222fa08ec6370bee04b417b81331621046e5589028808718dc2fb812d05ee433c0218940822b18dc2fa8494808704b431b85f5092a18dc2f8857f0b32433c0998ad3157a242456a8ceb159e2b0c17a89a703c223c431b85f7025a0bdc8678042822301542cd41058c9a0912007c0bb001d01fe1f4810500fe10aa085c475079504062d6821681ff33e44a940fd801a0cfc34140f58df61d92079c4e709c6269a078c045026204cc45f408f8246023a012c10d004903be09781a681d3264c52b81e101d103261668327065207bc0648bd0800b001459940e99986000c4a180e901de260c59c84f1130a0b4c5978d3312b600844b840ef81d2264c66184f314ad03a63a389891986433c4ad80031286231434986d3234a1b643a980550b2e262c4c6854b01d227fc2b140e99986264c07486070b5a199c11d834b18ce25c2074c0ef198603a419f895a81d309040018943040203bc1988f7d0db21d4c074898a81df264c07980f101dd03ce6618993130603cc0808a5681e7330c4c186f5130a000c12088c51286256c63f8333025e05543b781611d9d03c64628003128604d46618201001a189417586370db6131c39890c7130d03be0018cc312b603bc1af810f123903be0018943118a04d410082c705d21b4c36f8cc305a60c344c287ab14ad03a666185970fad039e39f847109be2aba06bc33f0de9034613589a6819f47140ef404784061534164823d23c636ac1df86d90da6011c2f4875d234a217c12f85a30b4a27dc07981a508160a5421d81bb2305032616786390c1a05a418f832308ce1d6a063c3e907ee014417240bf9dea18d478840b9a3f21a9a051cb83169d02660978914812f2e6c01f4095801a090a047c31102c1016602c8d4c80ab16a4304808f0b32025431f8177000e015204ac08f238a07840f180031d92203427f8af0811f1664047837d0006013c107808f021601fc0f9408f811e16a41bc8095101a17e403b8579029a10746d78c10812b18242d4846508c6062a047c06b03c60fdc0f9403d807a25ba037c6090799015623285ab0aea164c0cb805500dd02364a089270406259a045c77b13b101ae001804e80bb1bdc59e404f801a2dd44aa833312d9010e098812f149d0106006895a806f02ac01b8770807b193c4b2403ba38a066a01cc1c91b9900be2268a6e80530d4c55540258a86287a00cc0030e09004e0098fc919ea33dc499401380323f14218801308a233d467b80250a6e00ec014802f1bde046c05c8039003200bc05c80c919ee33d400980291f8a095431f832d04e63efc420803c8077004c1f48fc5038e3cb40e58fcd09520064009845119ee37bc08d816f02ce3b9c13b912b0ff605242768984805f009429b80191f8a10c4009845119ea33dc0ed80291bde046c07c802f007344ac0598dd91dce101400d805702ce115c7e18f2d0e4a0e0c0c0402f99ee33d40098019005237bc07c8fc50862019c196863f1f1209b4139802e805303f482e917c804b004c1f480c7003207940e38f2d0392004c6f781671dce043c89540199f8a10c4033801308a233d467b81a3036606bc7738f7b022a00946f7811b01f2059c0ba8f2d1f96071c014804100723f0c1c191d71f9a00ec7e08043078e12740b1801902f2126427b404381061c048b9912722ee2a7c0c782811f9e140445b844b1f8d00ee0e3803b0366010c24e82a88087058c0e980190f5e126409989f9136101060de91d71f9900e66f780f919ea33dc31f8057018e09d42108f8919ae31ec136802f9f7e31647de4029802606cc77380251bde14dc01d845102363f1407c843103f500961f48012803f014c0d980032131004e0458fc3002600a4796801f038a3dec0e58fcd01d23a742288fc5023612a401281711f8d00a604580be804b102421b401f8026022c7e180c7003e05bc03f8dee803f33d40458fc3009e004c79680511bde059c773849100b633dc00f81e10c7e051c512857704e207e200fc04f00263cb467a80c701163f0c0288def02ce3b9c1bd8fc1037e018c74e80f519ee07940d181ad0c7e3dec08b801f1f9a10cc5878fbd052e099c012401f81ea02040638fc508622c3c7de82970fce05947e78fc7052a)))) (q (q (ReplayFast.packedGroup 6 0x4792019d22b04fd00c6121870c805f16b415f8124802b00bc00a84750d56000c23a860b00620284315821b002900c600a80a10c56003423a85f9238a1a0c018822700a6372424c4031801a005423a80a1238a1a0c0188dc90626367424c4031801a005423a808d0142012401891c50d0600cc2fc863b0c7218ac2c885cd1ada303c13d87bf093214e425080b91581012623a86ab0bf20034305804d00a648cc02484ed02fa2d52029c5f90c56003406c91610d06089c1898317172501362fc862b001a11d41d78499009203643f086831b92089a024c62b001a2a6c91981d71bba2b048e280b880530de43414015802a028400684750052126431d82bf04fe0fa429c8090805316b401482bf04f100a65f2802f011a2ecc2c284750c1617ac00a80291472012413282b906da18ac9004049811a00543df862b04fe029404e821920f20cba014c62b02b204dc014832e805f0284047859a803f18ac30580ad176500562d68015003a014c0268b16802b2c5c00f806f01ba0ebc17f849d0c7219ec34b86710092018c017803307020ae40d888010cba345408b8689002a07a40f5867d243219fa017c475020e042c841807703ae00bc36280de821718ac5604107801a1a0c31584c50bf218ac841807706262d6c2c840dd8c5611d424884c081731a0c8818076803f0afc00f827e8143049c2fc8d8f017241dc05040b9800e16c4563814d16f24714621824081430034048cdb90d05023e04684750c1613bc432808f075a02442fc86f5029a05f2048c08f0b622194277808d176615bc5f2822e811f202427784750e762194315808f0036390437a8091074e02ac5ea8afc812318ac0ea401b80360512047c4ef190102362fe84a480df0fa4083906e80370564018862b00360f3c5f1401b803641dc23e815905b200c4315800d0c12023406e80910d0601bc0f3408d82b218ac04687f517c502360ac862b17c60cf402a92948097478c4bb403980720dfa01dcc7518ee18fa011c34513e5001618382ab17950006002808f014202e4000803d000a12741a090cf011a08140118941025e00ec2ca89691b2e03a2011d0cf007a001424e8023000202e40468205068205540258ed9025e0df47a2810b1cf2376402b849a821732bc049825d128a3ca460f82168097055424e8925025e012a046c0b9007a00141a0808d02aa042c0bd89248217433c01e8341000a12745fb8023005a1d7c04681551e520df48958e7904ba3d12046c03d0682433c4a0812d00460cc40028001017212745fb802d14ca1d7c085808d05d61b643a9896719f225aa085c12d0b2a1c5407489e902162574493816b12d1042e24e81550236266c73c40b98046232c05c812d007a008c1a088bf219e23040028473095a146446a40b9807a008c1a088bf219e2304163800502aa187c000849d119611cc23c849b195e0e644588571119e1584468404b88f23b62000c03d0682008c0788149000a127486780b9000225040aa8a331db10006867803d0682001424e80230172042c0a480f119160cc400087e9165e230441887330dba0bac2e7808c8003433c01e8341000a127401180b9021603c40a48331194634cc39486df000223044618155058e0c3476c835f0095000600290cf007a0d0424e80230172042c65187330dba1a94078814906621f44175895d040206ac000809305c6249a085c8c71802257c0bd89468173023c0024023800a008c047c4d701d1012e641808f06ad008e2cc803d0682008c00290cf06f20df40ee81e10096028605c82e307d2028205cd1c501431acc720404b893a28cc0d1821700963ca47aa8f45050e1e0c73c81b319ae126c0ff8f5e809712740aa81d90c9e25ba011c0230afd00ee10b8ed91dc6055404640238c761acc0258051014241ba002c03d068200ec4a490cf12c20b1c198802313720014720880d126234244db403b822a02e42cc803d06820474867810b18ae03c41988597028e26ac4af89a90fa21b643a9803b07f624ba01dc5b30076048a0a3c03d06820474867810b18ae03c430380e909c616ac645863e8217188c085411d8b32051c01e83410662433c25380f10b2e257c4d481ff135604743e84147807a0d0423f81330292166407483b503fe10e205cc115007a0cc4867814700460b0c0a981330b3202e40f0824701d207fc0798b6c82a7433c16181e1134d051e0a380230b3200f407484e70a6e0cc486784a7076a07fc4ca845503ee172c0e78597207a08dc4d58fd50afa40ca0a3c1150046051c01e813308fe03a42738331219e2574163859903fe2db20a3c03d026611fc07484e70662101422a839b1a8e1cbc399870b0dba0f948f7841b01d20e6c20284e70a6e433c46f85cb039e165c05c903d046e25e42be8fd4822b00f41a08607004625140a3894d02a6166425380e9022a251c1da893311bd054e27380e8828f078401e83410c46433c0858623007a0d048678153028e03c20a9c15323f219a463e88b0828f11d40a3879082a700f4074834118b6251c07884e31e0a0e7c2cc894e829f0194598414788fa1252091c669116104062b981008217042c0a440b98c72390429d4005807a433c1bc8004804716ac2bf80c720c20454011898501720f5c1e986b10d2e105c20f8af0804700f486785f1004636e208ad1f90d65010e63f830e807b) (q (ReplayFast.packedGroup 6 0x357c6b183d9185102f60a8805f017a182430380e900ea181c30580c1135e030c4ef40c18c1619344d8848313c102f63038ced137502e60088a6101f6307205bc4c70a8e02be303860b0999026613f808880ff13e461c4011857e0ffc304860d042e0044303807e80231754008407f8112304a008c07f01d20044303860b1ae60f6c27c8d8880ff03a400886070c160f641f184f91aed0046008804d8c1a00f2008c0990bde00442f3837b2401004604c85ef015e0264304860d062e004468d8cd48023026418b807b0b121824303860d04020afc0268d53009601fc00840af86fa0dec62e40998c0e18341a186090c1a0afc10b860719aa022601d8d52810334fc1ec8d3880ff0034304860d062e0c7c2598cd51a9234d46a28649011501ee30486070b3501be04c894c80b328c404088531d4d003e08180590b5e025c04483ad001d012e03d819c8093012c4a6402b9b3e00ac1778be4808b193c4e6400985823882003c5b10c12209c02280490012001c020818a800f16c415f800705b6175a024c5b1057e001c2eb876700fa182406c804915be35b400e80af0065001e3b3807d057e01542d8807f027a001c0e7806f01b2094c56f406f80aa1e3a003c609000e24ca022c0030b3201bc0938007008901be037864100fe16c405e407f80fa15d432a82e280df1664119806f0b260a8c03e8055021e07241ba835121220332037c07d001200ba024c0070c7d011615f85b109fe05dc03b806f2249010e5e38bc5008a000c54280490002131c2798b95130a04cc45d80428093276c3268bc6808701545df403b8c9a022a00fcb4d0491006600f80ad001a193405b8a970172209c00a85ad0086043c0f081db06e2078c07685270006377400c87070075010e2d68015104e0154006833b0092038c021824d00fe11a423181410082078454d863f0a8a0a7203fc00d01c6190415f85ad03c2127c092404986760afc2d6801504aa0154232804903c2052438381e303b60de403f86690c7e30246428c7918e2018407c828705661b24060800b04f21f9c64640c198fe0664632820d139102e654b8055016e003432680b909da000c0ce808b042e07842d580c70cf60524383812a8173193405b8a97018201540648011000602e2064c055001a0cec0ce808b042e339c6728a008183015400680c106760674045821708ca16ac0f0807f0cf618fc58b84e91ee90306263801100aa0aec001821d0471004640d8f710022078c02488b306fd02e6006819c816f0414006864d0c62184c4de401f85aa2a847668c7306da18e432680b9020a18ac0608055016e0cbc11c81410242182c23a865f13e2140c00f40c18c5e13ac54840b9801a18c43078a9705aa2a847668c7306da02dc05c832e816f02dc67040b99d9a078471c40b7853e1bcc2c485ad057e19043fb81c50e8502b6326897e80c7018c0a7404780c6011a005c0630015029e03187948147018c66240a180c645da04ec06323f5024603190fc811f193c4e4408d800600f2043c4f3000102162778000810700fc0538139012d020651882ad04b63e5a01bc12d006d01e653a88ed012627ca031c0630c9a1fc2037cec9168a164c559406380de1fac000800309e6020c0408063100e00f40f087a5025e024441b802113d6208a031c001000613c4263806300f207843cd40798002131c278800300c600f4099809100f21ccc36e8d6903c21e84010879e80f300042638133189a13c43fe887680c7018c35086d70e5a01e409a84870bc600f417340799062202a031c0830102018a037c08d00de000c0478085013a02dc043808300f241546278885000213bc43940798002181c041808701021cfc3a087450e6e1c7435286eb01de34dc05087df00f202b427787a5106e212c251885708aa104a03cc08708e614340518079103e008441940a18172000442580a109de261205cc0010c0e021c04080a1015a13bc3d288370946215c22a8411073a165443740ad90d2204c41c40a18002021c24e80a309ea0284409881881432c5c8fc80fc813b0004041880709de202c40184730a1a483439f873700f2165c3ef40858106021c0428c230e821d7404e8953185e205c40a85a710c10276043808301ce308a047c0010c0e203c01e808f10ee13bc43580b702660244633883c8123314c69b408f807a203c0418085011e21ac4278091107a34dc6d586e50dce080436b871d0eba47bc096809d07122244617888a813b021c040885b08aa104405b83991aad0246407803d011e21ac31c80b7162d023e6518d330e6620f436e80211ad22092046c8a3110e023c43e84730106021c0018509129a1d143758d37011a25da047c001098e000c277808f129902364528001098e00840018829129a023443e84ef011f269c0998c4c811b00042638083018101be32788b880c704c40d4405397ae070419d8c7306da052c31580c8809f3bb479f81671c0d013630584fd099a350a020c3710a0d00f6020833306ca0104199806b007a165c4a8403d86620104199806b129a1eac4a4803d09e6251c23780e9098e187c0aa83c3095e1cd4395883103c222fa020c00d009e01042cb89688083013c026806306621eac029800d008204244b0895f10621cbc3ac8bfd12d5018e19884f30079014e006804d03c22302026c00d12ca193c08440498b56) (ReplayFast.packedGroup 6 0x16004800480bb002402e40a58012032a04fc0090f51025e0048a88812b002448240838012296a034c0090fd901960048a4c80c70024592405380122812024c009156d01060048aac807f002447b403b8012248a018c009145900ae00489f28043002447940198cf6023a00bc00913bd003e31c82d500c50026004859305ba00840048031001e000c0418201002e00643bf86d500561d9c004400f8082000c00b802100321dfc36a800905ba003c01f82010055003e01d8031001e0022020c009000e0084018800900a60b546398ecd06da027c5a68e39065e17cc04b858100d100ee00380088063000c004801705ba01f4018402b8ca2012200bc0550013095c04a82430012038c00b80190efe1d3c100804d0ad1005e00b803b17b6005c01d802b006f00cc252402b8012000c015864d161900ae008811f00321dfc370801700760054004802b14ee29ac17888e48057002408f82bb0516006200bc24301d20024071820100321dfc0048b81073e1d3c67c8b651701002600b8009048600643bf86e10dc61b543be82ff080a00ec00880ad006e00ac03284730a9a153c3268921030a42c461b91ed0a12145c0e1828d06d20fcc66e86ee8057002412180190efe1b5405686e3007600dc01580151192002412180190efe1b545c7402b848600643bf872b01d2004409f8a448013000c12180190efe1d843a78785007616cc4a980ff040200ac15f866700122eac11d85b51856175c1f3846100da010403b402b8076157c015403b8c9a00ec5258003048600ec00680190efe0e5c4a9403b848600643bf874f0abe33e41008bd700750196309823e806300c4074402581d200942994033806618ec15f827f07d200cc31d82bf04f2486413f80a50326095434080ab0cfa019414283790b1a01dc32e86fb1a3a468444c842d012100ce8e28033057e02ae341800d002218e40f0837f0d0a03ac05280ab0b1a075c07a4033800e0de403b80e90066435c29c8c4280670df403b863b0c7200cc13d8e7b181e2822057c2df007901a60f88068814f080c17540a38ad6018a01bd1e323de080401b400b8016079a050c00b108902660058b12811f002c50040818016417203fc00b178501ee005865280e3002c3da406d801624ca033c00b0c7d018e005860480972ab41648b24806b002c63340218276000c0fa8020806318bc3288a5501a2245a010c0e909d6000c010864d006216ac02540318016090c57786150062000c3dd803518ce2c740f0878712350086121862f00421c32018c62f006100860f08035048603a43268bfb057e16b4008802105762e1c52c820107d6018c58b80770d5a43b48b04021801616b4008891b0042280458e8185018e32ca031caef12362e9c5c3833509c20af201ac00304863c52008c03503c2004202fc3ab07662752026c39d01d1005e00589ee8023005c00889c68043002c2224017802e018c00084c7009a0084006859901d2270446589a500e225d200bc06300be013419f8001001a035c465852b139204bc00b80e91df2124434c90151c3e0f5480e406380be000c047894c80bf013400084f109e6008400680031366252c4d28d3312e9015e1cf80e8809b00444e380031296000401a84f109e603a42638003009a2b644878b91058e00f42cc8b59073e2eb2026c04d165e258a026c001006a13cc4d240359392193c4df401793ca26fa008c64d1391002e8fc8035002203a400583db07c20f8c02684651ae5002e00b800b0a8600d60578010802f00440748c3507ae30b2008c0171872002c3058607185a03a40088c2907a2017c61a401180f6182430580170c1a00d44e180110c12181c31e860d0132304a01ac57b0c12182c1da8011183a002c31e860d083e015c1de85d7186a0eec618844d0b86162405c842f049a305c60980a7036e22da00bc0e900161824303860b002e0ed4033804d07be0f5401a8d730a7e01b2026c0e90c12182c1da80670016181c02f80c0802f005c0268d7680bf14fc27e404d8c16181c27e85410015005e074800b07b2005c2a0860b01d20f6407080178016179c2f68d8908ca14ac62a84c0801718242f386070c1617b4005804d01d2017c03184bb00ce0ed42328a97002d019e14983e107b6357a02fc0e9009a002c30486070c16019c6c984fd00be35ea033c0e9009a002c304860b07c235ac1da846501e5018e089800a80bf0f5423283b51ad501362f385ed00c6017c61c84bf0099017e303860b09f2017c031c00b0c0e182c0318c390a8a13f2031c011183a181c305863d0c1a13a4604811917da327c602827f182609740e880e8809b181c30583ee8017002c031804d1841018e005807f017a30346168067186a30f421980b9093a181c3068063185216fc8b98343062a0c5c0508c2480c702dc0058c39017a303461a8c3d086602e430486070c1613f41da81430a6e1014881845b02fe30943908c170386018a005c07f002218242f386070c1617b40308a6100be013406180e907b20f7c06083b50286101425d80811af6349427e9103086614dc6a7800b08b5028600881c3014602841438cf0818712746b980e91b1a10f40268d3f002234ac53086090c0e182c1ea8d63028605fc8818d031aaa0a140e180f70af6166a005c721050e002a03fc0b70c0e182c03f80e90c0e182c27c8bea8183))) (q (ReplayFast.packedGroup 6 0x3e0028599000600cc045803d00120ed40f091f9004a2284007850f0021003e1da81ff2029002e00280010c6a00140018009002a0524005800109ea007c01e8017001e3bc200ccef3016e3bd2007c00f000600245734017800a000c00480150292002c00084f5003e00f400783b50b2a25444a4805b1de50056002800b0012088c0004013802a15fa007c0050006000400b857e801b36d40548ef280170014001800109e22c52004c005000218d4002800f001a021c004800b07d2195400988710806108420e80d51d120234296911700360042009c00b001e003400c845d0b3d002e0058005001e000c2cc85ad057e00bc038801c8017000c01e800f00164374341806c8017002c002800f00020144001803d0012165c0b68599042e1a0c248848d001a021c319807f146604a400981570042225c0148d3b004e013c450808b016a14546d1828504ba0242005c0050b2e002400780010c4a000c01e80510d061244246800d010e166464b800b0046180454c80670b5631b2011c005001204a410b8625007a1a0c03d8cb700460042007c0050002003c1ff8635001a021c01c400f800a000431a8003007a003c002808700560044004852b000218d4001803d0d060034848878f021a16643f481e5042e071c011402b800a00340438001192e4244001802d0c6a00f400786830f1e04344f887e90baa02c4125821500b223ea011c0291a76022c28788a0801b0014000863500322c5c2e88005000247e4001803d0c6a0034007401980060052006c0050002000c00688b1002f18d400ac03d23f21a0a006c0050c7600042488003010e002431a85710ba239042bf8a530ba601dc01e91f9020209445528015039a01640ab8935006e24b2003c597000b0044003801908e6034c00280650c32000c015800d00a6015403a801f0006005c2a680891762015a006c05500ea000c0158023003e27c45f480170112023402340058046034c00f800300aa01d40f0800513e2005c2a68089011a00c405c807901ca3e1a002c0d303c2000c02a8075003211cc00f8017011200140208083171614640c2846d2161001602a80750a9a008c0048031001a001402488808063015402580748033034c0118009000e00c401180090006025c02a8075003e02bc00c402381a607840018055000e022410b803501660174055802300f100d600f85ab029231ac033402380aa01d400f80228053378c79181671dbd009e0548d851de5005629c81af002214ac00d400f802a003a00dc093044a02a480e8f810a02405a00ac0151c2a02a48064015816e029470b4009810a001c00a8213010a00241198085000e0054001803d003601d4004808923f2378c0528aa913ea2224878401b8006009c00d85ab002a021401e8075006a002400384650051009e001803d010a00241198085002a009c0018d411f42020404440278006006e00d8085002a01d40358009004e02840f080299cda295400b80491a11009e042806b002a01d40148ebd004e04bc52a4029802a0b42013ce6d14aa00fc013401b810a00a200ac08500aa034a004c0090b32002400a801b075a0eac028817710e201a401d840115e100ee004862b08ea017c051401b801211d400a8003003600ec1078581083100ee03e80088037002400d84750d55006e1d9820e801f404470d80ad203100260018085001e07840048015025a39b403a800d14aa00660258016801f0054007807500120a0c00d83af14aa39b41018063009a009c34c8018801f0024050822114aa005423a800f0a920024096800d1cda01d410180a70db21d4c2b3804d13e2009a004c00d08ea1efc404849900ea0e6404f800900c6003c2a48a550406159c3ab86dd014e01bc327803a80c702ec52a8075001a080c327836700c5002604f880908ea12641cc80750f7e003405080bb14aa193c1018009077e005a05dc075001a25345018976813f20243df80151cd9025609980ba812702f480f40578da60f22023c04d11cd00fe0268e848047015c06d401f8006078400f80f08043174c033401f83c2021c08880550006021c0038217011201d4023803f009a008c01085690eaa1d5c38f86c7010e015403a804d000e011c0598017003e024c78c82610b3a3a6a023c0030b56021c0038055018e022410b867b00cd00fe7c3812f0129008604385c30b82078c0ed806901d9007e00180871716021c00391c9013e015403a801700d604b43df8203008e00fc4f88095009a0efc16282c7004218a4114836d003d00ee020812f007502f681285011f0502ee05388470421003e315800e81733e1c02a804d00e902de1e880e8815b0f5407440a987b203a2052c3df01d101ce03980e880b70f0c074401d803a08aa00dc05b003501de2cc88d880930b2416380488097080c42480a6806f1154074402f8b5a0dda003c2bf000600f40038081005e4494054837916a900be01b8007010207842d6802900060afc03b8daf10ea056c0a483e90cd1001e01b81e10052001c2d680a5076a00bc03381830d2d00de01485ad09fa133406786b300cd00a601b804b001a000c15f85ad094a02b401483088097012c25240ad80ee29646d780bb1535012e001803d05360afc892802987d200a2019c5ad0066019a004c009009501be004806e80f3002403c40238012008a055c0090189) (q (ReplayFast.packedGroup 3 0x268c002800700120004278809b134d000e0028001000600f400780090292131c0058011017d002e00780030012052401e800d00a2470c00c8ef0800f001400380010016010c4ee84f10089002e00280030b32004c01e800f001203c40a482171dbe022c1b7800500261664001803d001e00240a480f118ee002c3d5808f126226dc0ff809480270014001803d001e00240a480f118ee3902008c00500021514086800f000600248fc8149007a03c40f284530b9617546da8efb1dda3be403981b700c20a2415a84410d9e0272007c0050006004c00285990006002401e800f23f21a0c0088099042d00461da81ff1f3d) (ReplayFast.packedGroup 0 0x5000218d400280090002001c24e8003003e13d2003c009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37522 : (runProg 6 (evenMask 217) (s37522,get4 s37522 0) p37522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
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
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h84 h94 h96 h99 h100 h109 h110 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37522 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4256,Z7707,(R u1 Z4 1)⟩,⟨Z864,(R Z5227 u109 109),Z864,Z864⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5868 u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2962 121),(R Z6822 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4603,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5382 u109 109),Z1129,Z1129⟩,⟨Z2138,(R Z6144 u99 99),Z2138,Z2138⟩,⟨Z3386,Z6920,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z363 71),(R Z5000 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1346,(R Z5530 u100 100),Z1346,Z1346⟩,⟨Z2310,Z6428,Z2310,Z2310⟩,⟨Z3644,Z7146,Z3644,Z3644⟩⟩,⟨⟨Z603,(R (R (R Z5127 u20 20) u84 84) u100 100),Z603,Z603⟩,⟨Z1659,Z5738,Z1659,Z1659⟩,⟨(R Z2635 u52 52),Z6656,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3860,(R Z7355 u99 99),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4326,Z7756,(R u65 Z24 65)⟩,⟨Z917,Z5275,Z917,Z917⟩,⟨Z1969,Z5990,Z1969,Z1969⟩,⟨(R u121 Z3046 121),Z6847,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z288,Z4666,Z288,Z288⟩,⟨(R u71 Z1169 71),(R Z5404 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2196,Z6200,Z2196,Z2196⟩,⟨Z3454,Z6972,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5053 u117 117) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1386,(R Z5580 u127 127),Z1386,Z1386⟩,⟨Z2423,Z6496,Z2423,Z2423⟩,⟨Z3689,Z7204,Z3689,Z3689⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5147 u20 20) u84 84) u127 127),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1729,Z5772,Z1729,Z1729⟩,⟨(R (R Z2740 u54 54) u61 61),Z6720,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4067,Z7526,Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4402,(R Z7823 u99 99),(R u1 Z40 1)⟩,⟨Z1044,Z5298,Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z6028,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u64 Z3216 64),Z6875,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4906 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1224 120),(R (R Z5453 u100 100) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2239 u99 99),Z6264,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3525,Z7022,Z3525,Z3525⟩⟩,⟨⟨Z485,(R (R Z5073 u20 20) u84 84),Z485,Z485⟩,⟨(R u96 Z1433 96),(R (R Z5676 u100 100) u117 117),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u80 Z2487 80),Z6552,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3738,(R Z7241 u99 99),Z3738,Z3738⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1771,(R Z5803 u117 117),Z1771,Z1771⟩,⟨(R u120 Z2857 120),Z6745,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R (R Z4136 u20 20) u84 84),Z7588,(R (R Z4136 u20 20) u84 84),(R (R Z4136 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4539 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5353 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u120 Z2059 120),Z6100,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3328,Z6897,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z327 71),Z4935,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1290,(R Z5481 u109 109),Z1290,Z1290⟩,⟨Z2256,Z6380,Z2256,Z2256⟩,⟨Z3589,Z7087,Z3589,Z3589⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z5093 u20 20) u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1565,(R (R Z5707 u100 100) u127 127),Z1565,Z1565⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6604 u99 99),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3803,(R Z7272 u99 99),Z3803,Z3803⟩⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨Z1833,Z5838,Z1833,Z1833⟩,⟨(R u57 Z2946 57),Z6795,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R (R Z4173 u20 20) u84 84) u117 117),Z7635,(R (R (R Z4173 u20 20) u84 84) u117 117),(R (R (R Z4173 u20 20) u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4276,Z7729,(R u1 Z12 1)⟩,⟨Z897,(R Z5247 u100 100),Z897,Z897⟩,⟨Z1928,Z5958,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6831,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4624 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),Z5388,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6154,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3424,Z6947,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z367 71),Z5015,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1358,(R Z5538 u117 117),Z1358,Z1358⟩,⟨(R (R Z2320 u46 46) u61 61),Z6440,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3651,(R Z7153 u99 99),Z3651,Z3651⟩⟩,⟨⟨Z615,(R (R (R Z5131 u20 20) u84 84) u100 100),Z615,Z615⟩,⟨(R u1 Z1674 1),(R Z5746 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2646 116),Z6674,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3866,Z7491,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4343,Z7763,(R u65 Z28 65)⟩,⟨Z943,Z5279,Z943,Z943⟩,⟨(R Z1975 u110 110),Z5998,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z3059 121),Z6857,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z292,Z4686,Z292,Z292⟩,⟨(R u71 Z1175 71),(R Z5413 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,(R Z6208 u99 99),Z2207,Z2207⟩,⟨Z3489,Z6984,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5059 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1390,(R Z5654 u100 100),Z1390,Z1390⟩,⟨Z2434,Z6512,Z2434,Z2434⟩,⟨Z3707,Z7211,Z3707,Z3707⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5151 u20 20) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1744,(R (R Z5785 u117 117) u127 127),Z1744,Z1744⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6725,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z4113,Z7541,Z4113,Z4113⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4420 u127 127),(R Z7831 u99 99),(R u1 Z45 1)⟩,⟨Z1051,(R Z5308 u117 117),Z1051,Z1051⟩,⟨(R u71 Z2018 71),Z6040,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3231,Z6884,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4912 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1242 57),Z5459,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,Z6280,Z2243,Z2243⟩,⟨Z3545,Z7037,Z3545,Z3545⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z5079 u20 20) u84 84),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1461,(R (R Z5685 u100 100) u109 109),Z1461,Z1461⟩,⟨Z2507,Z6566,Z2507,Z2507⟩,⟨Z3756,Z7249,Z3756,Z3756⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R (R Z5171 u20 20) u84 84) u109 109) u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1788,(R (R Z5813 u117 117) u127 127),Z1788,Z1788⟩,⟨(R u120 Z2908 120),Z6753,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R (R Z4150 u20 20) u84 84),Z7592,(R (R Z4150 u20 20) u84 84),(R (R Z4150 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4555,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R (R Z5362 u100 100) u127 127),Z1108,Z1108⟩,⟨(R u120 Z2076 120),Z6114,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3353,Z6903,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z331 71),(R Z4944 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5490 u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u12 Z2261 12),Z6390,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3595,Z7103,Z3595,Z3595⟩⟩,⟨⟨(R u12 Z549 12),(R (R Z5097 u20 20) u84 84),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R Z1578 u32 32),(R Z5716 u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6616,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3823,Z7278,Z3823,Z3823⟩⟩,⟨⟨(R u1 Z814 1),Z5199,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1876,(R Z5843 u117 117),Z1876,Z1876⟩,⟨(R u121 Z2950 121),Z6801,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4182 u20 20) u84 84),Z7647,(R (R Z4182 u20 20) u84 84),(R (R Z4182 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4284 u109 109),Z7743,(R u1 Z16 1)⟩,⟨Z909,(R (R Z5257 u100 100) u127 127),Z909,Z909⟩,⟨(R Z1946 u46 46),Z5968,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z3019 57),Z6835,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z247,(R (R Z4635 u109 109) u117 117),Z247,Z247⟩,⟨(R u7 Z1146 7),(R (R Z5393 u109 109) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,Z6168,Z2177,Z2177⟩,⟨Z3430,(R Z6952 u99 99),Z3430,Z3430⟩⟩,⟨⟨Z387,(R (R Z5032 u109 109) u117 117),Z387,Z387⟩,⟨Z1370,(R Z5558 u127 127),Z1370,Z1370⟩,⟨Z2407,Z6460,Z2407,Z2407⟩,⟨Z3663,Z7163,Z3663,Z3663⟩⟩,⟨⟨Z623,(R (R (R Z5136 u20 20) u84 84) u100 100),Z623,Z623⟩,⟨(R u65 Z1695 65),(R Z5753 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2665 u99 99),Z6688,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3884,Z7506,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4368 u127 127),(R Z7798 u99 99),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R Z5285 u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1984 7),Z6006,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3095 u52 52) u58 58),Z6862,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z296,(R Z4707 u127 127),Z296,Z296⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5423 u109 109),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2219,Z6224,Z2219,Z2219⟩,⟨Z3501,Z6995,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5064 u20 20) u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1394,(R Z5661 u100 100),Z1394,Z1394⟩,⟨(R (R Z2451 u109 109) u127 127),Z6524,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3713,(R Z7220 u99 99),Z3713,Z3713⟩⟩,⟨⟨Z683,(R (R (R Z5156 u20 20) u84 84) u127 127),Z683,Z683⟩,⟨Z1757,(R Z5794 u109 109),Z1757,Z1757⟩,⟨(R u126 Z2816 126),Z6734,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z4123 u20 20) u84 84),(R Z7548 u99 99),(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4486 u100 100),Z7847,(R u65 Z65 65)⟩,⟨(R Z1074 u117 117),Z5320,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2030,Z6060,Z2030,Z2030⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6889,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1270 121),Z5466,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2247,Z6356,Z2247,Z2247⟩,⟨Z3551,Z7044,Z3551,Z3551⟩⟩,⟨⟨Z493,(R (R Z5083 u20 20) u84 84),Z493,Z493⟩,⟨Z1484,(R Z5691 u100 100),Z1484,Z1484⟩,⟨(R u57 Z2518 57),(R Z6576 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3778,Z7254,Z3778,Z3778⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5176 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,(R Z5821 u109 109),Z1819,Z1819⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6759,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨(R (R (R Z4160 u20 20) u84 84) u109 109),(R Z7605 u99 99),(R (R (R Z4160 u20 20) u84 84) u109 109),(R (R (R Z4160 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4584,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1115,Z5368,Z1115,Z1115⟩,⟨(R u57 Z2089 57),Z6126,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,Z6909,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z335 7),Z4956,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1322,(R Z5499 u117 117),Z1322,Z1322⟩,⟨Z2274,Z6406,Z2274,Z2274⟩,⟨Z3609,Z7129,Z3609,Z3609⟩⟩,⟨⟨(R u12 Z556 12),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u96 Z1584 96),(R Z5725 u109 109),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u116 Z2598 116),(R Z6632 u99 99),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3833,Z7287,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z843 65),Z5203,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,(R (R Z5849 u117 117) u127 127),Z1893,Z1893⟩,⟨(R u121 Z2954 121),Z6810,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R (R Z4187 u20 20) u84 84) u127 127),Z7662,(R (R (R Z4187 u20 20) u84 84) u127 127),(R (R (R Z4187 u20 20) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4315,(R Z7749 u99 99),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),Z5263,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1954,Z5980,Z1954,Z1954⟩,⟨(R u57 Z3030 57),Z6842,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z270,(R (R Z4646 u109 109) u127 127),Z270,Z270⟩,⟨(R u71 Z1161 71),(R Z5399 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2187 u110 110),Z6188,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3446,Z6956,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z415 65),Z5045,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1376,(R (R Z5565 u109 109) u127 127),Z1376,Z1376⟩,⟨Z2413,Z6476,Z2413,Z2413⟩,⟨Z3670,Z7179,Z3670,Z3670⟩⟩,⟨⟨Z646,(R (R Z5142 u20 20) u84 84),Z646,Z646⟩,⟨Z1712,(R Z5761 u109 109),Z1712,Z1712⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6713,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z4058,Z7514,Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4387,Z7808,(R u1 Z36 1)⟩,⟨Z969,Z5292,Z969,Z969⟩,⟨(R u7 Z1992 7),Z6014,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6866 u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4731 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1212 120),(R Z5430 u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2234,Z6248,Z2234,Z2234⟩,⟨Z3517,Z7011,Z3517,Z3517⟩⟩,⟨⟨Z473,(R (R Z5068 u20 20) u84 84),Z473,Z473⟩,⟨(R u12 Z1410 12),(R Z5670 u100 100),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2459,(R Z6542 u99 99),Z2459,Z2459⟩,⟨Z3722,Z7230,Z3722,Z3722⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5161 u20 20) u84 84) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1761 u100 100),(R Z5798 u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2837,Z6740,Z2837,Z2837⟩,⟨(R (R Z4128 u20 20) u84 84),Z7558,(R (R Z4128 u20 20) u84 84),(R (R Z4128 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4518,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R Z5326 u127 127),Z1079,Z1079⟩,⟨(R Z2053 u56 56),Z6080,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3321,Z6893,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z322 71),Z4926,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R Z5473 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2252 12),Z6368,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3568,Z7049,Z3568,Z3568⟩⟩,⟨⟨Z535,(R (R Z5088 u20 20) u84 84),Z535,Z535⟩,⟨(R Z1497 u94 94),(R (R Z5697 u100 100) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 Z2547 121),Z6588,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3786,(R Z7265 u99 99),Z3786,Z3786⟩⟩,⟨⟨(R u96 (R u80 Z787 80) 96),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨Z1825,(R (R Z5828 u109 109) u117 117),Z1825,Z1825⟩,⟨(R u57 Z2939 57),Z6771,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4167 u20 20) u84 84),(R Z7614 u99 99),(R (R Z4167 u20 20) u84 84),(R (R Z4167 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4592 u109 109),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1124 u94 94),Z5375,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2119 121),Z6134,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3380,Z6913,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z341 7),(R Z4978 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1338,(R Z5521 u100 100),Z1338,Z1338⟩,⟨(R (R Z2292 u76 76) u100 100),Z6416,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3620,Z7134,Z3620,Z3620⟩⟩,⟨⟨(R u12 Z566 12),(R (R Z5110 u20 20) u84 84),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5733,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2611,(R Z6640 u99 99),Z2611,Z2611⟩,⟨Z3840,Z7320,Z3840,Z3840⟩⟩,⟨⟨(R u65 Z851 65),Z5215,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1898,(R Z5858 u117 117),Z1898,Z1898⟩,⟨(R u121 Z2958 121),Z6814,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4211,Z7689,Z4211,Z4211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4267 u100 100),(R Z7713 u99 99),(R u1 Z5 1)⟩,⟨Z882,(R Z5231 u117 117),Z882,Z882⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5871 u117 117) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2963 121),Z6824,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4618 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),Z5383,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,Z6148,Z2145,Z2145⟩,⟨Z3388,Z6921,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5001 u100 100) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1347,(R (R Z5531 u100 100) u127 127),Z1347,Z1347⟩,⟨(R (R Z2316 u46 46) u61 61),Z6430,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3645,Z7147,Z3645,Z3645⟩⟩,⟨⟨Z606,(R (R (R Z5128 u20 20) u84 84) u100 100),Z606,Z606⟩,⟨(R u1 Z1663 1),(R Z5739 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2640 116),Z6660,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3861,Z7357,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4331,Z7759,(R u65 Z25 65)⟩,⟨(R Z938 u20 20),(R Z5276 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1971 u110 110),Z5992,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z3047 121),(R Z6849 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z289,Z4667,Z289,Z289⟩,⟨(R u71 Z1171 71),(R Z5407 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2198,Z6202,Z2198,Z2198⟩,⟨Z3456,Z6976,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z427 65),(R Z5056 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1387,(R (R Z5583 u117 117) u127 127),Z1387,Z1387⟩,⟨Z2425,Z6500,Z2425,Z2425⟩,⟨Z3690,Z7205,Z3690,Z3690⟩⟩,⟨⟨Z652,(R (R Z5148 u20 20) u84 84),Z652,Z652⟩,⟨Z1734,(R Z5773 u127 127),Z1734,Z1734⟩,⟨(R (R Z2741 u54 54) u61 61),Z6721,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4082,Z7531,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4408 u117 117),(R Z7824 u99 99),(R u1 Z41 1)⟩,⟨Z1046,Z5301,Z1046,Z1046⟩,⟨(R u71 Z2007 71),Z6030,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u64 Z3219 64),Z6877,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4907 u20 20) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5454,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R Z2240 u99 99),(R Z6268 u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3527,Z7026,Z3527,Z3527⟩⟩,⟨⟨Z486,(R (R (R Z5076 u20 20) u84 84) u100 100),Z486,Z486⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5678 u100 100),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u80 Z2489 80),Z6554,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3739,Z7242,Z3739,Z3739⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1773,(R Z5806 u127 127),Z1773,Z1773⟩,⟨(R u120 Z2858 120),Z6747,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R (R (R Z4142 u20 20) u84 84) u100 100),Z7589,(R (R (R Z4142 u20 20) u84 84) u100 100),(R (R (R Z4142 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4546,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R Z5356 u100 100),Z1103,Z1103⟩,⟨(R u120 Z2064 120),Z6104,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3333,Z6898,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z328 71),(R Z4936 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1302,(R Z5483 u109 109),Z1302,Z1302⟩,⟨(R u12 Z2257 12),Z6382,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3591,Z7091,Z3591,Z3591⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z5094 u20 20) u84 84) u109 109),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1566,Z5710,Z1566,Z1566⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6610,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3805,(R Z7273 u99 99),Z3805,Z3805⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1836,(R Z5839 u117 117),Z1836,Z1836⟩,⟨(R u57 Z2947 57),Z6796,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R (R Z4174 u20 20) u84 84) u117 117),Z7639,(R (R (R Z4174 u20 20) u84 84) u117 117),(R (R (R Z4174 u20 20) u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4279,Z7731,(R u1 Z13 1)⟩,⟨Z899,(R Z5248 u100 100),Z899,Z899⟩,⟨Z1931,Z5960,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6832 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4627 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5389 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6156,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3425,Z6949,Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5019,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1361,Z5540,Z1361,Z1361⟩,⟨Z2401,Z6448,Z2401,Z2401⟩,⟨Z3656,(R Z7154 u99 99),Z3656,Z3656⟩⟩,⟨⟨Z618,(R (R (R Z5132 u20 20) u84 84) u100 100),Z618,Z618⟩,⟨(R u1 Z1675 1),(R Z5748 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2648 116),Z6676,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3868,Z7493,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4344,Z7767,(R u65 Z29 65)⟩,⟨Z956,(R Z5281 u117 117),Z956,Z956⟩,⟨(R Z1976 u110 110),Z6000,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z3060 121),Z6858,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z293,Z4688,Z293,Z293⟩,⟨Z1177,(R (R Z5414 u117 117) u127 127),Z1177,Z1177⟩,⟨Z2210,Z6212,Z2210,Z2210⟩,⟨Z3491,Z6987,Z3491,Z3491⟩⟩,⟨⟨Z436,(R (R (R Z5061 u20 20) u84 84) u100 100),Z436,Z436⟩,⟨Z1391,(R (R Z5655 u100 100) u109 109),Z1391,Z1391⟩,⟨(R (R Z2448 u109 109) u127 127),Z6514,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3708,Z7212,Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z5152 u20 20) u84 84),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1746,(R Z5788 u127 127),Z1746,Z1746⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6726,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z4116,Z7543,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4475 u100 100),Z7834,(R u65 Z62 65)⟩,⟨Z1070,(R (R Z5309 u117 117) u127 127),Z1070,Z1070⟩,⟨(R u71 Z2019 71),Z6048,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3237 u61 61),Z6885,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4913 u20 20) u84 84) u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),(R Z5460 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2244,Z6284,Z2244,Z2244⟩,⟨Z3546,Z7039,Z3546,Z3546⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z5080 u20 20) u84 84) u109 109),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5686 u100 100) u109 109) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6568,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3763,(R Z7250 u99 99),Z3763,Z3763⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5172 u20 20) u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1789,(R Z5816 u127 127),Z1789,Z1789⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6754,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨(R (R Z4152 u20 20) u84 84),Z7593,(R (R Z4152 u20 20) u84 84),(R (R Z4152 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4559 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1109,Z5364,Z1109,Z1109⟩,⟨(R Z2078 u100 100),Z6116,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3357,Z6905,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z332 71),Z4946,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5492,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u12 Z2262 12),Z6392,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3596,Z7107,Z3596,Z3596⟩⟩,⟨⟨(R u12 Z550 12),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1579,Z5718,Z1579,Z1579⟩,⟨(R u116 Z2589 116),Z6618,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3824,Z7280,Z3824,Z3824⟩⟩,⟨⟨(R u1 Z817 1),(R Z5200 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,Z5845,Z1879,Z1879⟩,⟨(R u121 Z2951 121),Z6802,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4183 u20 20) u84 84),Z7649,(R (R Z4183 u20 20) u84 84),(R (R Z4183 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4288,Z7744,(R u1 Z17 1)⟩,⟨Z910,(R Z5260 u109 109),Z910,Z910⟩,⟨(R (R Z1948 u46 46) u54 54),Z5974,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),Z6838,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z267,(R (R Z4636 u109 109) u117 117),Z267,Z267⟩,⟨(R u7 Z1148 7),(R (R Z5396 u109 109) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2183 u110 110),Z6172,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3433,Z6953,Z3433,Z3433⟩⟩,⟨⟨(R u1 Z389 1),(R Z5034 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R Z5559 u109 109),Z1372,Z1372⟩,⟨Z2408,Z6464,Z2408,Z2408⟩,⟨Z3665,Z7164,Z3665,Z3665⟩⟩,⟨⟨Z625,(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),Z625,Z625⟩,⟨(R u65 Z1703 65),Z5754,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6690,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3915,Z7507,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4375 u100 100),(R Z7799 u99 99),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R Z5287 u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1986 7),Z6008,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z3105 116),(R Z6863 u99 99),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z297,(R Z4714 u117 117),Z297,Z297⟩,⟨(R (R Z1206 u32 32) u56 56),Z5426,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2222,Z6232,Z2222,Z2222⟩,⟨Z3503,Z6996,Z3503,Z3503⟩⟩,⟨⟨(R u12 Z456 12),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u12 Z1397 12),(R (R Z5662 u100 100) u127 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R Z2452 u127 127),Z6532,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3715,Z7222,Z3715,Z3715⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R Z5157 u20 20) u84 84) u109 109),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1758,(R (R Z5795 u109 109) u127 127),Z1758,Z1758⟩,⟨(R u126 Z2818 126),Z6735,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z4124 u20 20) u84 84),(R Z7549 u99 99),(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4510 u100 100) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u117 117),Z5321,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2031,Z6064,Z2031,Z2031⟩,⟨Z3317,Z6890,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4919 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1271 121),Z5467,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2249 12),Z6360,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3563,Z7045,Z3563,Z3563⟩⟩,⟨⟨(R u12 Z500 12),(R (R (R Z5084 u20 20) u84 84) u117 117),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1487,(R (R Z5692 u100 100) u127 127),Z1487,Z1487⟩,⟨(R u121 Z2535 121),Z6580,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3780,(R Z7258 u99 99),Z3780,Z3780⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1820,(R (R Z5822 u109 109) u127 127),Z1820,Z1820⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6760,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨(R (R Z4162 u20 20) u84 84),Z7607,(R (R Z4162 u20 20) u84 84),(R (R Z4162 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4587 u127 127),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1118,(R Z5369 u117 117),Z1118,Z1118⟩,⟨(R u57 Z2095 57),Z6128,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,(R Z6910 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z337 7),Z4964,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1328,(R Z5502 u127 127),Z1328,Z1328⟩,⟨Z2280,Z6408,Z2280,Z2280⟩,⟨Z3610,(R Z7130 u99 99),Z3610,Z3610⟩⟩,⟨⟨(R u12 Z560 12),(R (R Z5105 u20 20) u84 84),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u96 Z1585 96),(R Z5730 u109 109),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u116 Z2599 116),(R Z6634 u99 99),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3835,Z7308,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z845 65),Z5206,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,(R Z5852 u127 127),Z1894,Z1894⟩,⟨(R u121 Z2955 121),(R Z6811 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R (R Z4188 u20 20) u84 84) u127 127),Z7666,(R (R (R Z4188 u20 20) u84 84) u127 127),(R (R (R Z4188 u20 20) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4316,(R Z7750 u99 99),(R u65 Z21 65)⟩,⟨(R Z914 u84 84),Z5266,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1956,Z5984,Z1956,Z1956⟩,⟨(R u57 Z3031 57),Z6843,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z271,(R (R Z4648 u109 109) u127 127),Z271,Z271⟩,⟨(R u71 Z1163 71),Z5401,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2188 u110 110),Z6192,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3447,Z6958,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z418 65),(R Z5046 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1379,(R Z5571 u127 127),Z1379,Z1379⟩,⟨Z2415,Z6480,Z2415,Z2415⟩,⟨Z3674,(R Z7181 u99 99),Z3674,Z3674⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5143 u20 20) u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1723,(R (R Z5767 u109 109) u127 127),Z1723,Z1723⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6717,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z4059,Z7517,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4390 u109 109),Z7809,(R u1 Z37 1)⟩,⟨Z1023,(R Z5294 u117 117),Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z6016,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3197 126),(R Z6868 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4732 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5443 u100 100),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R Z2236 u99 99),Z6252,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3519,Z7015,Z3519,Z3519⟩⟩,⟨⟨Z476,(R (R (R Z5069 u20 20) u84 84) u117 117),Z476,Z476⟩,⟨(R u96 Z1421 96),(R (R Z5671 u100 100) u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u64 Z2460 64),(R Z6544 u99 99),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3733,(R Z7231 u99 99),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5163 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1762 u100 100),Z5800,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2839,(R Z6741 u99 99),Z2839,Z2839⟩,⟨(R (R Z4130 u20 20) u84 84),Z7565,(R (R Z4130 u20 20) u84 84),(R (R Z4130 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4523 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,Z5338,Z1082,Z1082⟩,⟨(R Z2054 u56 56),Z6084,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3322,(R Z6894 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z324 71),Z4927,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),Z5474,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,Z6370,Z2253,Z2253⟩,⟨Z3569,Z7055,Z3569,Z3569⟩⟩,⟨⟨Z538,(R (R (R Z5090 u20 20) u84 84) u100 100),Z538,Z538⟩,⟨(R Z1498 u94 94),(R (R Z5701 u100 100) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 Z2548 121),Z6592,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3787,Z7266,Z3787,Z3787⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R (R Z5185 u20 20) u84 84),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1827,(R (R Z5831 u109 109) u127 127),Z1827,Z1827⟩,⟨(R u57 Z2940 57),(R Z6772 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4168 u20 20) u84 84),(R Z7615 u99 99),(R (R Z4168 u20 20) u84 84),(R (R Z4168 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4594,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1126 u94 94),Z5376,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2123 121),Z6136,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3382,Z6914,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z344 7),(R Z4991 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1339 u94 94),(R (R Z5524 u100 100) u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6420,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3632,Z7136,Z3632,Z3632⟩⟩,⟨⟨(R (R u12 Z569 12) u16 16),(R (R (R Z5111 u20 20) u84 84) u117 117),(R (R u12 Z569 12) u16 16),(R (R u12 Z569 12) u16 16)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5734 u117 117),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2613,(R Z6642 u99 99),Z2613,Z2613⟩,⟨Z3854,Z7322,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z853 65),(R Z5221 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1919 u109 109),(R (R Z5859 u117 117) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2959 121),Z6817,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4246,Z7692,Z4246,Z4246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4274,(R Z7714 u99 99),(R u1 Z6 1)⟩,⟨(R Z885 u20 20),Z5233,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1924,Z5954,Z1924,Z1924⟩,⟨(R u121 Z2964 121),Z6828,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4619 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z5385,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6150,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3390,Z6922,Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5010,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1349,(R Z5534 u109 109),Z1349,Z1349⟩,⟨(R (R Z2318 u46 46) u61 61),Z6432,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3647,Z7148,Z3647,Z3647⟩⟩,⟨⟨Z609,(R (R (R Z5129 u20 20) u84 84) u100 100),Z609,Z609⟩,⟨(R u1 Z1666 1),Z5741,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2643 116),Z6664,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3862,Z7367,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4339 u109 109),Z7760,(R u65 Z26 65)⟩,⟨(R Z940 u20 20),(R Z5277 u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1972 u110 110),Z5994,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z3048 121),Z6852,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z290,(R Z4671 u127 127),Z290,Z290⟩,⟨(R u71 Z1172 71),(R Z5408 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2200,Z6204,Z2200,Z2200⟩,⟨Z3458,Z6978,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5057 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,(R Z5586 u127 127),Z1388,Z1388⟩,⟨Z2427,(R Z6506 u99 99),Z2427,Z2427⟩,⟨Z3691,Z7207,Z3691,Z3691⟩⟩,⟨⟨Z657,(R (R (R Z5149 u20 20) u84 84) u109 109),Z657,Z657⟩,⟨Z1735,Z5777,Z1735,Z1735⟩,⟨(R (R Z2744 u54 54) u61 61),Z6723,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4083,(R Z7539 u99 99),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4414,(R Z7826 u99 99),(R u1 Z42 1)⟩,⟨Z1047,(R Z5302 u127 127),Z1047,Z1047⟩,⟨(R u71 Z2012 71),Z6032,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u64 Z3220 64),Z6878,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z311 7),(R (R (R Z4909 u20 20) u84 84) u100 100),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1235,(R Z5456 u109 109),Z1235,Z1235⟩,⟨(R Z2241 u99 99),Z6272,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3531,Z7027,Z3531,Z3531⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5077 u20 20) u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1447,(R (R Z5679 u100 100) u127 127),Z1447,Z1447⟩,⟨(R u80 Z2498 80),Z6558,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3741,Z7244,Z3741,Z3741⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1779,(R Z5807 u117 117),Z1779,Z1779⟩,⟨(R (R Z2877 u117 117) u127 127),Z6750,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R (R Z4144 u20 20) u84 84) u100 100),(R Z7590 u99 99),(R (R (R Z4144 u20 20) u84 84) u100 100),(R (R (R Z4144 u20 20) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4548,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R Z5357 u100 100),Z1105,Z1105⟩,⟨(R u120 Z2070 120),Z6106,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3351,Z6900,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z329 71),Z4941,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5487 u109 109) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u12 Z2258 12),Z6386,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3593,Z7092,Z3593,Z3593⟩⟩,⟨⟨Z545,(R (R Z5095 u20 20) u84 84),Z545,Z545⟩,⟨(R Z1574 u32 32),(R Z5713 u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6612,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3806,(R Z7274 u99 99),Z3806,Z3806⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5196 u100 100),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R Z1839 u52 52),Z5841,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6798,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R (R Z4175 u20 20) u84 84) u117 117),Z7644,(R (R (R Z4175 u20 20) u84 84) u117 117),(R (R (R Z4175 u20 20) u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4280,(R Z7741 u99 99),(R u1 Z14 1)⟩,⟨Z907,(R Z5252 u100 100),Z907,Z907⟩,⟨Z1937,Z5962,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6833,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4630 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5390 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2164,Z6158,Z2164,Z2164⟩,⟨Z3427,Z6950,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5020 u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1364,(R Z5541 u127 127),Z1364,Z1364⟩,⟨Z2402,Z6452,Z2402,Z2402⟩,⟨Z3658,(R Z7155 u99 99),Z3658,Z3658⟩⟩,⟨⟨Z620,(R (R (R Z5133 u20 20) u84 84) u100 100),Z620,Z620⟩,⟨(R u65 Z1692 65),(R (R Z5749 u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,Z6678,Z2652,Z2652⟩,⟨Z3875,Z7502,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4350,Z7772,(R u65 Z30 65)⟩,⟨Z958,Z5283,Z958,Z958⟩,⟨Z1977,(R Z6002 u99 99),Z1977,Z1977⟩,⟨(R Z3069 u127 127),Z6859,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z294,Z4702,Z294,Z294⟩,⟨Z1182,(R Z5417 u127 127),Z1182,Z1182⟩,⟨Z2212,Z6216,Z2212,Z2212⟩,⟨Z3498,Z6988,Z3498,Z3498⟩⟩,⟨⟨Z440,(R (R Z5062 u20 20) u84 84),Z440,Z440⟩,⟨Z1392,(R Z5656 u100 100),Z1392,Z1392⟩,⟨(R Z2449 u109 109),Z6516,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3710,Z7217,Z3710,Z3710⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1755,(R Z5790 u109 109),Z1755,Z1755⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6727,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨(R Z4120 u127 127),Z7545,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4478 u100 100),Z7836,(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),(R Z5312 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2023 71),Z6052,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6887,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4914 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1265 121),(R Z5463 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2245,Z6292,Z2245,Z2245⟩,⟨Z3547,Z7041,Z3547,Z3547⟩⟩,⟨⟨Z491,(R (R Z5081 u20 20) u84 84),Z491,Z491⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5687 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z6572,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3775,Z7252,Z3775,Z3775⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5173 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1790,(R Z5817 u109 109),Z1790,Z1790⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6756,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨(R (R Z4154 u20 20) u84 84),Z7594,(R (R Z4154 u20 20) u84 84),(R (R Z4154 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4564,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1112,Z5366,Z1112,Z1112⟩,⟨Z2083,Z6120,Z2083,Z2083⟩,⟨Z3359,Z6906,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z333 71),Z4950,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1316,(R Z5493 u127 127),Z1316,Z1316⟩,⟨Z2269,Z6400,Z2269,Z2269⟩,⟨Z3606,Z7118,Z3606,Z3606⟩⟩,⟨⟨(R u12 Z554 12),(R (R Z5100 u20 20) u84 84),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u96 Z1580 96),Z5719,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u116 Z2590 116),Z6620,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3825,Z7283,Z3825,Z3825⟩⟩,⟨⟨(R u1 Z823 1),Z5201,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,(R Z5846 u127 127),Z1885,Z1885⟩,⟨(R u121 Z2952 121),Z6806,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4184 u20 20) u84 84),(R Z7660 u99 99),(R (R Z4184 u20 20) u84 84),(R (R Z4184 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4291,Z7745,(R u1 Z18 1)⟩,⟨(R Z911 u84 84),Z5261,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5976,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3022 57),Z6840,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z268,(R Z4644 u109 109),Z268,Z268⟩,⟨(R u7 Z1149 7),Z5397,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2185 u110 110),Z6180,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3439,Z6954,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z392 1),Z5040,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R Z5561 u109 109),Z1373,Z1373⟩,⟨Z2411,(R Z6468 u99 99),Z2411,Z2411⟩,⟨Z3666,Z7167,Z3666,Z3666⟩⟩,⟨⟨Z628,(R (R Z5138 u20 20) u84 84),Z628,Z628⟩,⟨(R u65 Z1704 65),Z5756,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2694 116),Z6700,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3939,Z7508,Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4380,(R Z7800 u99 99),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R (R Z5288 u109 109) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1987 7),Z6010,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z3117 116),(R Z6864 u99 99),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z298,(R Z4716 u117 117),Z298,Z298⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R Z5427 u117 117),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨Z2225,Z6240,Z2225,Z2225⟩,⟨Z3505,Z6998,Z3505,Z3505⟩⟩,⟨⟨Z459,(R (R Z5066 u20 20) u84 84),Z459,Z459⟩,⟨Z1398,(R Z5663 u100 100),Z1398,Z1398⟩,⟨(R (R Z2453 u109 109) u127 127),Z6534,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3718,Z7223,Z3718,Z3718⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5158 u20 20) u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1759 u100 100),Z5796,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2825,Z6738,Z2825,Z2825⟩,⟨(R (R Z4126 u20 20) u84 84),Z7554,(R (R Z4126 u20 20) u84 84),(R (R Z4126 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4511 u100 100) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5322,Z1076,Z1076⟩,⟨Z2041,Z6068,Z2041,Z2041⟩,⟨Z3318,Z6891,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1274 121),Z5468,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2250,Z6362,Z2250,Z2250⟩,⟨Z3564,(R Z7046 u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5086 u20 20) u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1495 u94 94),(R (R Z5694 u100 100) u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 Z2541 121),Z6582,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3782,Z7261,Z3782,Z3782⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1822,(R (R Z5824 u109 109) u117 117),Z1822,Z1822⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6761,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨(R (R Z4164 u20 20) u84 84),Z7608,(R (R Z4164 u20 20) u84 84),(R (R Z4164 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4590 u109 109),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1121,Z5371,Z1121,Z1121⟩,⟨(R u121 Z2112 121),Z6130,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3376,Z6911,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z338 7),(R Z4965 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1336 u94 94),(R (R Z5505 u117 117) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6410,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3611,Z7132,Z3611,Z3611⟩⟩,⟨⟨(R u12 Z561 12),(R (R (R Z5107 u20 20) u84 84) u109 109),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1605 u127 127),(R (R Z5731 u109 109) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u116 Z2602 116),(R Z6636 u99 99),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3837,Z7309,Z3837,Z3837⟩⟩,⟨⟨(R u65 Z847 65),(R Z5207 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,(R Z5853 u117 117),Z1895,Z1895⟩,⟨(R u121 Z2956 121),Z6812,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4197,(R Z7668 u99 99),Z4197,Z4197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4322 u100 100),(R Z7751 u99 99),(R u65 Z22 65)⟩,⟨Z915,(R Z5267 u127 127),Z915,Z915⟩,⟨Z1957,Z5986,Z1957,Z1957⟩,⟨(R u57 Z3032 57),Z6844,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z285,Z4652,Z285,Z285⟩,⟨(R u71 Z1165 71),(R Z5402 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2189,Z6194,Z2189,Z2189⟩,⟨Z3451,Z6961,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z421 65),(R Z5047 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,(R Z5576 u127 127),Z1381,Z1381⟩,⟨Z2417,Z6484,Z2417,Z2417⟩,⟨Z3675,Z7185,Z3675,Z3675⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R Z5144 u20 20) u84 84) u117 117),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1724,Z5768,Z1724,Z1724⟩,⟨Z2735,Z6718,Z2735,Z2735⟩,⟨Z4060,Z7518,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4391 u109 109),Z7814,(R u1 Z38 1)⟩,⟨Z1032,Z5296,Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z6018,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3204 126),Z6869,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4904 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u96 Z1222 96),(R Z5444 u100 100),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2237 u99 99),Z6256,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3521,(R Z7017 u99 99),Z3521,Z3521⟩⟩,⟨⟨Z483,(R (R Z5071 u20 20) u84 84),Z483,Z483⟩,⟨Z1424,(R (R Z5672 u100 100) u109 109),Z1424,Z1424⟩,⟨(R u64 Z2462 64),Z6548,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3735,Z7233,Z3735,Z3735⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1763,(R Z5801 u127 127),Z1763,Z1763⟩,⟨(R Z2848 u56 56),Z6743,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R (R Z4131 u20 20) u84 84),Z7568,(R (R Z4131 u20 20) u84 84),(R (R Z4131 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4528,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R Z5339 u127 127),Z1088,Z1088⟩,⟨(R Z2055 u56 56),Z6088,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3325,Z6895,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z325 71),(R Z4929 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),Z5479,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,Z6372,Z2254,Z2254⟩,⟨Z3570,Z7084,Z3570,Z3570⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z5091 u20 20) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1499,(R (R Z5703 u100 100) u117 117),Z1499,Z1499⟩,⟨(R Z2556 u117 117),Z6600,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3789,Z7267,Z3789,Z3789⟩⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨Z1829,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1829,Z1829⟩,⟨(R u57 Z2941 57),Z6774,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4170 u20 20) u84 84),Z7623,(R (R Z4170 u20 20) u84 84),(R (R Z4170 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4595,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R Z1127 u94 94),Z5380,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2125 121),Z6138,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3384,Z6918,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z361 71),(R Z4992 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1340 u94 94),(R Z5527 u100 100),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6422 u99 99),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3633,Z7141,Z3633,Z3633⟩⟩,⟨⟨Z599,(R (R Z5113 u20 20) u84 84),Z599,Z599⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5736,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2632,(R Z6644 u99 99),Z2632,Z2632⟩,⟨Z3858,Z7334,Z3858,Z3858⟩⟩,⟨⟨(R u65 Z854 65),(R Z5223 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1920 u117 117),(R Z5862 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2960 121),Z6818,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4248,Z7701,Z4248,Z4248⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4275,Z7723,(R u1 Z7 1)⟩,⟨Z895,(R Z5234 u127 127),Z895,Z895⟩,⟨Z1925,Z5956,Z1925,Z1925⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6829,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4623 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5386 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6152,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3422,Z6946,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z366 71),(R Z5011 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1355,Z5537,Z1355,Z1355⟩,⟨(R (R Z2319 u46 46) u61 61),Z6436,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3649,Z7149,Z3649,Z3649⟩⟩,⟨⟨Z612,(R (R (R (R Z5130 u20 20) u84 84) u100 100) u109 109),Z612,Z612⟩,⟨(R u1 Z1672 1),(R Z5742 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2644 116),Z6672,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3864,Z7372,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4340 u109 109),Z7762,(R u65 Z27 65)⟩,⟨(R Z942 u20 20),Z5278,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1974 u110 110),Z5996,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z3058 121),(R Z6856 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z291,(R Z4672 u127 127),Z291,Z291⟩,⟨(R u71 Z1174 71),(R Z5411 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2206,(R Z6206 u99 99),Z2206,Z2206⟩,⟨Z3488,Z6982,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5058 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1389,(R Z5653 u100 100),Z1389,Z1389⟩,⟨Z2432,(R Z6508 u99 99),Z2432,Z2432⟩,⟨Z3696,(R Z7208 u99 99),Z3696,Z3696⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z5150 u20 20) u84 84),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1743,(R Z5778 u127 127),Z1743,Z1743⟩,⟨(R Z2745 u61 61),(R Z6724 u99 99),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z4084,Z7540,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4416,(R Z7827 u99 99),(R u1 Z44 1)⟩,⟨Z1049,(R Z5306 u127 127),Z1049,Z1049⟩,⟨(R u71 Z2013 71),Z6036,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u64 Z3221 64),Z6880,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4911 u20 20) u84 84),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u57 Z1239 57),Z5457,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z6276,Z2242,Z2242⟩,⟨Z3534,Z7030,Z3534,Z3534⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5078 u20 20) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1458,(R (R Z5680 u100 100) u109 109),Z1458,Z1458⟩,⟨(R (R Z2501 u110 110) u128 128),Z6560,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3754,Z7247,Z3754,Z3754⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1787,(R Z5810 u127 127),Z1787,Z1787⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6751,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨(R (R Z4146 u20 20) u84 84),Z7591,(R (R Z4146 u20 20) u84 84),(R (R Z4146 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4552 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1106,(R (R Z5359 u100 100) u117 117),Z1106,Z1106⟩,⟨(R u120 Z2072 120),Z6108,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3352,Z6901,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z330 71),Z4943,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5488,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u12 Z2260 12),Z6388,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3594,Z7097,Z3594,Z3594⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5096 u20 20) u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1577 u32 32),Z5715,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6614,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3808,(R Z7275 u99 99),Z3808,Z3808⟩⟩,⟨⟨Z811,Z5198,Z811,Z811⟩,⟨Z1871,(R Z5842 u127 127),Z1871,Z1871⟩,⟨(R u121 Z2949 121),(R Z6799 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R (R Z4176 u20 20) u84 84) u117 117),Z7646,(R (R (R Z4176 u20 20) u84 84) u117 117),(R (R (R Z4176 u20 20) u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4283 u109 109),Z7742,(R u1 Z15 1)⟩,⟨Z908,(R Z5256 u100 100),Z908,Z908⟩,⟨(R (R Z1945 u46 46) u54 54),Z5964,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3018,Z6834,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4631 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5392 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2166,Z6160,Z2166,Z2166⟩,⟨Z3428,Z6951,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z370 71),(R Z5021 u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1369,(R Z5551 u109 109),Z1369,Z1369⟩,⟨Z2404,Z6456,Z2404,Z2404⟩,⟨Z3661,Z7158,Z3661,Z3661⟩⟩,⟨⟨Z621,(R (R (R (R Z5134 u20 20) u84 84) u100 100) u117 117),Z621,Z621⟩,⟨(R u65 Z1694 65),(R Z5752 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,Z6680,Z2657,Z2657⟩,⟨Z3881,Z7504,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4364,(R Z7797 u99 99),(R u65 Z31 65)⟩,⟨Z961,(R Z5284 u127 127),Z961,Z961⟩,⟨(R u7 Z1981 7),(R Z6004 u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,Z6860,Z3071,Z3071⟩⟩,⟨⟨Z295,(R Z4706 u127 127),Z295,Z295⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5419 u100 100),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2213,Z6220,Z2213,Z2213⟩,⟨Z3500,Z6993,Z3500,Z3500⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z5063 u20 20) u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1393,(R (R Z5659 u100 100) u117 117),Z1393,Z1393⟩,⟨(R (R Z2450 u109 109) u127 127),Z6520,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3712,Z7219,Z3712,Z3712⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5155 u20 20) u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1756,(R (R Z5792 u109 109) u117 117),Z1756,Z1756⟩,⟨(R u126 Z2815 126),Z6731,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z4121 u20 20) u84 84),(R Z7547 u99 99),(R (R Z4121 u20 20) u84 84),(R (R Z4121 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4483 u100 100) u109 109),Z7841,(R u65 Z64 65)⟩,⟨(R Z1073 u117 117),Z5317,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2024 u99 99),Z6056,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6888,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4915 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1268 121),Z5464,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u12 Z2246 12),Z6352,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3550,Z7043,Z3550,Z3550⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z5082 u20 20) u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5689 u100 100) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2515 57),(R Z6574 u99 99),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3776,Z7253,Z3776,Z3776⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1791,(R (R Z5819 u109 109) u117 117),Z1791,Z1791⟩,⟨(R u120 Z2914 120),(R Z6757 u99 99),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨(R (R Z4156 u20 20) u84 84),Z7596,(R (R Z4156 u20 20) u84 84),(R (R Z4156 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z141,Z4567,Z141,Z141⟩,⟨Z1114,Z5367,Z1114,Z1114⟩,⟨(R u57 Z2086 57),Z6124,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3372,Z6907,Z3372,Z3372⟩⟩,⟨⟨Z334,(R Z4951 u127 127),Z334,Z334⟩,⟨Z1317,(R Z5498 u127 127),Z1317,Z1317⟩,⟨Z2271,Z6404,Z2271,Z2271⟩,⟨Z3608,Z7124,Z3608,Z3608⟩⟩,⟨⟨(R u12 Z555 12),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u96 Z1582 96),(R Z5724 u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2596,Z6628,Z2596,Z2596⟩,⟨Z3830,Z7284,Z3830,Z3830⟩⟩,⟨⟨(R u65 Z840 65),Z5202,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,(R Z5848 u117 117),Z1888,Z1888⟩,⟨(R u121 Z2953 121),Z6808,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R (R Z4186 u20 20) u84 84) u127 127),Z7661,(R (R (R Z4186 u20 20) u84 84) u127 127),(R (R (R Z4186 u20 20) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4311 u127 127),(R Z7748 u99 99),(R u65 Z19 65)⟩,⟨(R Z912 u84 84),Z5262,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1951,Z5978,Z1951,Z1951⟩,⟨(R u57 Z3029 57),(R Z6841 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z269,(R (R Z4645 u109 109) u127 127),Z269,Z269⟩,⟨(R u71 Z1158 71),Z5398,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2186,Z6184,Z2186,Z2186⟩,⟨Z3443,Z6955,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z398 1),(R Z5041 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R (R Z5562 u109 109) u117 117),Z1375,Z1375⟩,⟨Z2412,Z6472,Z2412,Z2412⟩,⟨Z3668,Z7176,Z3668,Z3668⟩⟩,⟨⟨Z631,(R (R Z5141 u20 20) u84 84),Z631,Z631⟩,⟨(R Z1706 u99 99),Z5759,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6708,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨(R (R Z4052 u20 20) u84 84),Z7512,(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z35,Z4383,(R Z7802 u99 99),Z35⟩,⟨(R Z968 u84 84),(R (R Z5291 u109 109) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1990 7),Z6012,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3120 u128 128),(R Z6865 u99 99),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4730 u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),Z5429,(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨Z2228,Z6244,Z2228,Z2228⟩,⟨Z3506,(R Z7009 u99 99),Z3506,Z3506⟩⟩,⟨⟨Z472,(R (R Z5067 u20 20) u84 84),Z472,Z472⟩,⟨(R u12 Z1404 12),(R Z5665 u100 100),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2454,Z6536,Z2454,Z2454⟩,⟨Z3719,Z7227,Z3719,Z3719⟩⟩,⟨⟨Z705,(R (R Z5159 u20 20) u84 84),Z705,Z705⟩,⟨(R Z1760 u100 100),Z5797,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2836,Z6739,Z2836,Z2836⟩,⟨(R (R Z4127 u20 20) u84 84),Z7557,(R (R Z4127 u20 20) u84 84),(R (R Z4127 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4515,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R Z5323 u117 117),Z1077,Z1077⟩,⟨Z2052,(R Z6076 u99 99),Z2052,Z2052⟩,⟨Z3319,Z6892,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z321 71),Z4921,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R Z5472 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2251 12),Z6364,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3566,Z7048,Z3566,Z3566⟩⟩,⟨⟨Z519,(R (R (R Z5087 u20 20) u84 84) u127 127),Z519,Z519⟩,⟨(R Z1496 u94 94),(R Z5696 u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2542 121),Z6584,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3783,Z7262,Z3783,Z3783⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5181 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1823,(R (R Z5827 u109 109) u127 127),Z1823,Z1823⟩,⟨(R (R u120 Z2928 120) u128 128),Z6769,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨(R (R Z4166 u20 20) u84 84),(R Z7613 u99 99),(R (R Z4166 u20 20) u84 84),(R (R Z4166 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4591 u109 109),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1123 u94 94),(R Z5372 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2117 121),Z6132,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3378,Z6912,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z340 7),Z4977,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1337 u94 94),(R Z5508 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2291 u76 76),Z6412,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3613,Z7133,Z3613,Z3613⟩⟩,⟨⟨(R u12 Z562 12),(R (R Z5108 u20 20) u84 84),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u96 Z1637 96),Z5732,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2605,(R Z6638 u99 99),Z2605,Z2605⟩,⟨Z3839,Z7314,Z3839,Z3839⟩⟩,⟨⟨(R u65 Z849 65),(R Z5214 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,(R Z5856 u127 127),Z1897,Z1897⟩,⟨(R u121 Z2957 121),Z6813,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4200,Z7686,Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4323 u100 100),Z7754,(R u65 Z23 65)⟩,⟨(R Z916 u84 84),Z5270,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1963,Z5988,Z1963,Z1963⟩,⟨(R u57 Z3034 57),Z6845,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z287,(R Z4660 u117 117),Z287,Z287⟩,⟨(R u71 Z1167 71),Z5403,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,Z6196,Z2194,Z2194⟩,⟨Z3452,Z6968,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z422 65),(R Z5052 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,(R Z5577 u117 117),Z1384,Z1384⟩,⟨Z2418,Z6492,Z2418,Z2418⟩,⟨Z3677,Z7203,Z3677,Z3677⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5146 u20 20) u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1726,(R Z5770 u117 117),Z1726,Z1726⟩,⟨Z2738,Z6719,Z2738,Z2738⟩,⟨Z4063,Z7523,Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4392 u109 109),(R Z7818 u99 99),(R u1 Z39 1)⟩,⟨Z1038,(R Z5297 u127 127),Z1038,Z1038⟩,⟨(R u7 Z1996 7),Z6020,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6874,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4905 u20 20) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z5452 u100 100),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2238,Z6260,Z2238,Z2238⟩,⟨Z3524,(R Z7018 u99 99),Z3524,Z3524⟩⟩,⟨⟨Z484,(R (R (R Z5072 u20 20) u84 84) u127 127),Z484,Z484⟩,⟨(R u96 Z1427 96),(R Z5673 u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2485,Z6550,Z2485,Z2485⟩,⟨Z3737,Z7238,Z3737,Z3737⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1764 u100 100),Z5802,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2850 u56 56),Z6744,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R (R Z4132 u20 20) u84 84),Z7578,(R (R Z4132 u20 20) u84 84),(R (R Z4132 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z88,Z4531,Z88,Z88⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5352 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2056 u56 56),Z6092,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3326,Z6896,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z326 71),Z4931,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1288,(R Z5480 u127 127),Z1288,Z1288⟩,⟨(R u12 Z2255 12),(R Z6376 u99 99),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3572,Z7085,Z3572,Z3572⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z5092 u20 20) u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1553,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1553,Z1553⟩,⟨Z2560,(R Z6602 u99 99),Z2560,Z2560⟩,⟨Z3801,Z7268,Z3801,Z3801⟩⟩,⟨⟨(R u80 Z799 80),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1831,(R (R Z5837 u109 109) u127 127),Z1831,Z1831⟩,⟨(R u57 Z2945 57),Z6794,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4171 u20 20) u84 84),Z7633,(R (R Z4171 u20 20) u84 84),(R (R Z4171 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4602,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z1128 u94 94),(R Z5381 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2136,(R Z6142 u99 99),Z2136,Z2136⟩,⟨Z3385,Z6919,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4996 u100 100),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1341,(R (R Z5528 u100 100) u117 117),Z1341,Z1341⟩,⟨Z2308,(R Z6424 u99 99),Z2308,Z2308⟩,⟨Z3642,(R Z7145 u99 99),Z3642,Z3642⟩⟩,⟨⟨Z602,(R (R (R Z5114 u20 20) u84 84) u127 127),Z602,Z602⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5737 u127 127),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R Z2634 u52 52),(R Z6652 u99 99),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3859,Z7354,Z3859,Z3859⟩⟩,⟨⟨(R u65 Z856 65),Z5224,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5865 u117 117) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2961 121),Z6821,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4252 u127 127),(R Z7705 u99 99),(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37522 ok37522)
