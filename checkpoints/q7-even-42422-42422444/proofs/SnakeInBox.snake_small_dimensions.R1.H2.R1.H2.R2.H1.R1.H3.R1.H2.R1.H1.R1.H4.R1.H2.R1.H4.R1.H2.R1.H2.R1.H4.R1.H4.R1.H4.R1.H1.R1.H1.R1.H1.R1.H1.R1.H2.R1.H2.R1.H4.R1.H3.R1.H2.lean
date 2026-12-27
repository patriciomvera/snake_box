import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s35002 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391845) (lf 6494019610548032061466) (lf 90117)) (node (lf 10625756967207516225552) (lf 837755298235498524) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9445602264933595545776) (lf 100061330178102) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500755045) (lf 1103509465208782916) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1188989885118226438) (lf 12214951990) (lf 7969876236634862157862) (lf 1188989885118226438)) (node (lf 90067113590792198824411146) (lf 112162400469046) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333745161) (lf 8486511185782886891584) (lf 57730333745161) (lf 57730333745161)) (node (lf 1666396739890462770) (lf 8781397851398063046664) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879587985) (lf 100064618512438) (lf 7969903275824812474438) (lf 11879587985)) (node (lf 16040452263) (lf 126459138850916) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 1117021358502264916) (lf 6107619411) (lf 6107619411)) (node (lf 3187075) (lf 8781343810401557757964) (lf 3187075) (lf 3187075))) (node (node (lf 972878685320429704) (lf 125353654517846) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1414164371814629402) (lf 981884780365135924) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 2105569) (lf 1103486372377247766) (lf 2105569) (lf 2105569)) (node (lf 3309867) (lf 6494001592850987663380) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597573) (lf 3375473) (lf 7453250305681208459296) (lf 1597573)) (node (lf 1335331) (lf 8043699236229295472668) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 8634085132875273601078) (lf 15235342531) (lf 15235342531)) (node (lf 128108541542600) (lf 6272523563778688778248) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 80999653353768227677749252) (lf 15301927012) (lf 8560181056392919564330) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 126456320278586) (lf 1417261) (lf 1417261)) (node (lf 14564270217) (lf 981894675970048072) (lf 14564270217) (lf 14564270217)) (node (lf 8121147479) (lf 972878683709308936) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 1026922976333217803) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 819749695819005996) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 8486529217773582450784) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 828753600296828940) (lf 3260681) (lf 3260681))) (node (node (lf 8043492070650799079562) (lf 1053965467436007520) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107373) (lf 1008916274136809524) (lf 12685107373) (lf 12685107373)) (node (lf 15772442819) (lf 1103475378200330276) (lf 15772442819) (lf 15772442819)) (node (lf 3522869) (lf 8781559987581718446100) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 828755800930730020) (lf 4630585349)) (node (lf 55528894275619) (lf 8412724189696705167388) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907571875973) (lf 102260353433658) (lf 125907571875973) (lf 125907571875973)) (node (lf 129207851638955) (lf 6493929528659879837704) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7527046286980775231620) (lf 94563637493771) (lf 7453376415266868084784) (lf 7527046286980775231620)) (node (lf 130303739125901) (lf 125357748158536) (lf 130303739125901) (lf 130303739125901)) (node (lf 981896882577490058) (lf 1026932871938080844) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 141303956300009) (lf 7969903241739952013320) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10256777031044682629126) (lf 109960223162440) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 30239992635415) (lf 900814489246040108) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885001) (lf 1103489669972656136) (lf 16711885001) (lf 16711885001)) (node (lf 3227925) (lf 1044936278015803404) (lf 3227925) (lf 3227925))) (node (node (lf 88521223348365) (lf 126454307012636) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405495) (lf 123151745466420) (lf 106115691405495) (lf 106115691405495)) (node (lf 9003074085041039229092) (lf 1103492970520854566) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440961) (lf 828753600967917590) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221798021) (lf 85767544340491) (lf 828755801064947750) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 126455380754476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007083520195) (lf 8043699256020504772672) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076833839) (lf 7969714090555602108424) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433735) (lf 109960491499572) (lf 7969876249829001691198) (lf 1433735)) (node (lf 4228259887) (lf 15435874388) (lf 4228259887) (lf 4228259887)) (node (lf 15906480269) (lf 126450683002964) (lf 15906480269) (lf 15906480269)) (node (lf 17249001663) (lf 8559955859918876213260) (lf 17249001663) (lf 17249001663))) (node (node (lf 14563860617) (lf 5772050443) (lf 14563860617) (lf 14563860617)) (node (lf 135802505322647) (lf 981879282807259180) (lf 135802505322647) (lf 135802505322647)) (node (lf 794709) (lf 1103464382010146836) (lf 794709) (lf 794709)) (node (lf 3244321) (lf 6125012668180596998164) (lf 3244321) (lf 3244321))) (node (node (lf 10805829783) (lf 864776894657495068) (lf 10805829783) (lf 10805829783)) (node (lf 35738356162593) (lf 8264979114614571089974) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608413863) (lf 1103492971191943216) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457353) (lf 8560262110191096102934) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 155655) (lf 3359079) (lf 7231916395095520575514) (lf 155655)) (node (lf 123705863954589) (lf 864776895999770652) (lf 123705863954589) (lf 123705863954589)) (node (lf 9445602263833815416992) (lf 1035927976699134006) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 66527500755017) (lf 1103512763877933126) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1138699) (lf 13422878792) (lf 828759099868315690) (lf 1138699)) (node (lf 102816082665643) (lf 125356540198966) (lf 102816082665643) (lf 102816082665643)) (node (lf 119310502125765) (lf 9150639008433912496192) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007219) (lf 7305676339897124077576) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 981884780365135883) (lf 8560262138778398425162) (lf 1543675923)) (node (lf 4362477613) (lf 136354877866086) (lf 4362477613) (lf 4362477613)) (node (lf 14698569923) (lf 1053962166686400598) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 828750301761896460) (lf 3260675) (lf 3260675))) (node (node (lf 50031738740763) (lf 1008926172627337306) (lf 50031738740763) (lf 50031738740763)) (node (lf 105016045559979) (lf 102260219002932) (lf 105016045559979) (lf 105016045559979)) (node (lf 6913040483) (lf 1103469879971020826) (lf 6913040483) (lf 6913040483)) (node (lf 3440941) (lf 7010555462912068419604) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597575) (lf 3482023) (lf 1044936279357980704) (lf 1597575)) (node (lf 11208532131) (lf 85767679016988) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 7527136375461634375738) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 7305541231908302716936) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136196747268) (lf 15436177510) (lf 891813893100847152) (lf 81000834017453136196747268)) (node (lf 26941055082509) (lf 12885606464) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1117002666804428872) (lf 1663051) (lf 1663051)) (node (lf 7986667575) (lf 7305766411889671651336) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801122323) (lf 900825483422728203) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959873587) (lf 8412535047308448284716) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348809) (lf 9150639026026098540640) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 7305676342096147333132) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 1117019160754192486) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684992669) (lf 981896874993221684) (lf 12684992669) (lf 12684992669)) (node (lf 1603338648727339076) (lf 1103489671851704356) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3522871) (lf 6272586621870053474326) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483200005) (lf 85771235328007) (lf 8560054952304818077732) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 8634103132980131954716) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412634141899923931268) (lf 1053944574500307002) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1062978719843958954) (lf 7969669054559328321544) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 647185) (lf 981879285827190828) (lf 7969903263730184568880) (lf 647185)) (node (lf 130304007577741) (lf 13690896460) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053962173196812426) (lf 1008918473160179788) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9445854497302812229816) (lf 5682263784414951669772) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12282159251) (lf 109960491614280) (lf 12282159251) (lf 12282159251)) (node (lf 11437512780695877238806) (lf 918828887621337132) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107586587) (lf 1103509461182251016) (lf 6107586587) (lf 6107586587)) (node (lf 3227927) (lf 7305793435686459179020) (lf 3227927) (lf 3227927))) (node (node (lf 846764701413228692) (lf 6715389547731715719196) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953575607) (lf 1026940568519524404) (lf 12953575607) (lf 12953575607)) (node (lf 1892455) (lf 1103478677137915946) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 7305703369191469744150) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 1008892087766876188) (lf 7969786164642314584102) (lf 188423)) (node (lf 127005338427555) (lf 12885426228) (lf 127005338427555) (lf 127005338427555)) (node (lf 126457260597382) (lf 105558888316992) (lf 126457260597382) (lf 126457260597382)) (node (lf 16040943791) (lf 7231862342004387381256) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140957193) (lf 5637570571) (lf 8781541996272953114686) (lf 1140957193)) (node (lf 7449468971) (lf 15033172054) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 1026940568519524436) (lf 7449731143) (lf 7449731143)) (node (lf 2023663) (lf 7969669056758351577100) (lf 2023663) (lf 2023663))) (node (node (lf 14563942549) (lf 123154362794068) (lf 14563942549) (lf 14563942549)) (node (lf 9076653869361651925142) (lf 8265123224305089069100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 696349) (lf 1103475377126588436) (lf 696349) (lf 696349)) (node (lf 3227941) (lf 7231817312605183361044) (lf 3227941) (lf 3227941))) (node (node (lf 12819095707) (lf 981870486713958428) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421881) (lf 8043645207327418089526) (lf 106115691421881) (lf 106115691421881)) (node (lf 135805726941383) (lf 134703329247300) (lf 135805726941383) (lf 135805726941383)) (node (lf 3293515) (lf 6272613645666841002010) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 286739) (lf 3342697) (lf 7969849208440028119066) (lf 286739)) (node (lf 15100813469) (lf 7527172387765978988572) (lf 15100813469) (lf 15100813469)) (node (lf 5570601027) (lf 1008906378532274230) (lf 5570601027) (lf 5570601027)) (node (lf 8121032777) (lf 1103512765085892696) (lf 8121032777) (lf 8121032777))) (node (node (lf 614411) (lf 1106004) (lf 8560081977201117233194) (lf 614411)) (node (lf 102816082649251) (lf 105565599039546) (lf 102816082649251) (lf 102816082649251)) (node (lf 15638012103) (lf 8265060189303468556360) (lf 15638012103) (lf 15638012103)) (node (lf 1859795) (lf 7010555456314998652936) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 864793387331960843) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 94563637559340) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933397) (lf 1053965465221333078) (lf 5704933397) (lf 5704933397)) (node (lf 3326211) (lf 7453205258689818394636) (lf 3326211) (lf 3326211))) (node (node (lf 102815008792731) (lf 1053962166686400523) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 1116994970222805044) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181459491) (lf 1103478676466827296) (lf 7181459491) (lf 7181459491)) (node (lf 3211569) (lf 1044936278552674324) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3473779) (lf 8781532972581023940640) (lf 1335443)) (node (lf 11476983971) (lf 1035913683047972892) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 7527172404258653405242) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545429098538) (lf 5903624711100845686792) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 95118293049477) (lf 94567328546860) (lf 1071957878195994672) (lf 95118293049477)) (node (lf 1351106279510409228) (lf 126456722931776) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99739700883462732043010058) (lf 9150593976835685220424) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023655) (lf 7453367386077380771848) (lf 2023655) (lf 2023655))) (node (node (lf 10182981046450943836164) (lf 105562176667712) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550824099) (lf 8633913990591875072044) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 1103464381204840456) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162383) (lf 8781415867995595816972) (lf 3162383) (lf 3162383))) (node (node (lf 1946378261) (lf 100066027552796) (lf 1946378261) (lf 1946378261)) (node (lf 35738356244527) (lf 5772050484) (lf 35738356244527) (lf 35738356244527)) (node (lf 128108474425541) (lf 1103509463061299236) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473723) (lf 7969714098252183502870) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000343173) (lf 10470121500) (lf 7305703376888051138596) (lf 10000343173)) (node (lf 94569074278532) (lf 105564659515436) (lf 94569074278532) (lf 94569074278532)) (node (lf 1630279) (lf 9150593969139103825978) (lf 1630279) (lf 1630279)) (node (lf 15906726061) (lf 7010456377123196321800) (lf 15906726061) (lf 15906726061))) (node (node (lf 81605370723245044590002182) (lf 1026915282369413164) (lf 1044942878038360132) (lf 81605370723245044590002182)) (node (lf 8707709976289488486564) (lf 125358016593996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167947789) (lf 8634058123372137234508) (lf 5167947789) (lf 5167947789)) (node (lf 2105581) (lf 6272559594774731063308) (lf 2105581) (lf 2105581))) (node (node (lf 10805764245) (lf 112155823800331) (lf 10805764245) (lf 10805764245)) (node (lf 105015777091735) (lf 8633995055385167888428) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569883) (lf 1103472078054785036) (lf 14698569883) (lf 14698569883)) (node (lf 3162395) (lf 7969903243938975268876) (lf 3162395) (lf 3162395))) (node (node (lf 1302559) (lf 8043555121041219354652) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 1026943867054456884) (lf 105015911309471) (lf 105015911309471)) (node (lf 61029808136231) (lf 1103490771766001706) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 1044936278686892054) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 1116978478823964700) (lf 882806693175001126) (lf 1237127)) (node (lf 1035923583015338118) (lf 704564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259987013) (lf 1053947873035190336) (lf 57729259987013) (lf 57729259987013)) (node (lf 24696963176) (lf 6272640657369000624136) (lf 24696963176) (lf 24696963176))) (node (node (lf 3288473609) (lf 123154631229492) (lf 7453376426261984362564) (lf 3288473609)) (node (lf 11879702699) (lf 125358956118106) (lf 11879702699) (lf 11879702699)) (node (lf 15101141137) (lf 1026943867054456916) (lf 15101141137) (lf 15101141137)) (node (lf 140753999085758) (lf 6493947545257412608012) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 12416458889) (lf 126450682986507) (lf 12416458889) (lf 12416458889)) (node (lf 12953526455) (lf 9150566939844758159404) (lf 12953526455) (lf 12953526455)) (node (lf 15101288607) (lf 1103500665894404116) (lf 15101288607) (lf 15101288607)) (node (lf 3227943) (lf 6125039689778361270292) (lf 3227943) (lf 3227943))) (node (node (lf 1564831) (lf 7379517370382741323804) (lf 1564831) (lf 1564831)) (node (lf 106115691323553) (lf 900819986669961270) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870068535266394310) (lf 134705745166440) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408215) (lf 7305631313796454940698) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1106053) (lf 3457387) (lf 6272631663363885400096) (lf 1106053)) (node (lf 15100813457) (lf 8265042150715703230492) (lf 15100813457) (lf 15100813457)) (node (lf 14161584323) (lf 8634058111277509328950) (lf 14161584323) (lf 14161584323)) (node (lf 136904835915977) (lf 5682227753418909384712) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1663115) (lf 704523) (lf 7305793452179133595690) (lf 1663115)) (node (lf 8633859947400709554314) (lf 12482953274) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638012101) (lf 1026930672914825288) (lf 15638012101) (lf 15638012101)) (node (lf 2040053) (lf 7969786148149640167432) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 102260219002891) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544912) (lf 1026915279751774252) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5704818709) (lf 8634085152666482901082) (lf 5704818709) (lf 5704818709)) (node (lf 3383707) (lf 7305649320498383061004) (lf 3383707) (lf 3383707))) (node (node (lf 120409073885339) (lf 1026943867054456843) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844155546) (lf 918844280247222324) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15369789603) (lf 1103492970118201376) (lf 15369789603) (lf 15369789603)) (node (lf 3375413) (lf 8781532965983954173972) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3424633) (lf 6272640672762163413028) (lf 1089541)) (node (lf 15235113123) (lf 1008892084881113116) (lf 15235113123) (lf 15235113123)) (node (lf 97926681115943860034904068) (lf 918836584202731578) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 130307900137643) (lf 5682272789415183171592) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 6346382602072256233604) (lf 864785690750451723) (lf 7305793455477668479024) (lf 6346382602072256233604)) (node (lf 130304007577771) (lf 13422461000) (lf 130304007577771) (lf 130304007577771)) (node (lf 120410282221763) (lf 9150639012831959007304) (lf 120410282221763) (lf 120410282221763)) (node (lf 1693419988264484952) (lf 7453376393276635529224) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 85771907383428) (lf 1026926277485690944) (lf 85771907383428) (lf 85771907383428)) (node (lf 169328347856916) (lf 8265006130714777223212) (lf 169328347856916) (lf 169328347856916)) (node (lf 12691900403601495457864) (lf 1103473177297993736) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3293455) (lf 7969786150348663422988) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397517) (lf 10469670940) (lf 88521223397517) (lf 88521223397517)) (node (lf 96111964126363120197550110) (lf 126450682986548) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 130307766132933) (lf 134702523793446) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309887) (lf 6493992586751244533782) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074117765) (lf 837755296490422283) (lf 7305793448880598712356) (lf 11074117765)) (node (lf 1026915284114751620) (lf 11543429164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 900825484362317888) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1067481769849749676) (lf 6051252706886319079432) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1433745) (lf 102258474123275) (lf 1071965575314260038) (lf 1433745)) (node (lf 8707709976289488437388) (lf 704596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 9150593979034708475980) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941693) (lf 7231790286609372577804) (lf 1941693) (lf 1941693))) (node (node (lf 10805764233) (lf 981896878281670732) (lf 10805764233) (lf 10805764233)) (node (lf 105015642841255) (lf 1026915279752036396) (lf 105015642841255) (lf 105015642841255)) (node (lf 794715) (lf 1103492968776024076) (lf 794715) (lf 794715)) (node (lf 3293467) (lf 6493929535256949604372) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 8633850931400998748188) (lf 2080595991) (lf 2080595991)) (node (lf 12819292335) (lf 1035953265466703924) (lf 12819292335) (lf 12819292335)) (node (lf 128108608643239) (lf 134702523875376) (lf 128108608643239) (lf 128108608643239)) (node (lf 3293511) (lf 7969876227838769135638) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188959098322862084) (lf 425995) (lf 1044936279760633894) (lf 1188959098322862084)) (node (lf 1400875) (lf 15435874356) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 8265123235300205346880) (lf 57729259986953) (lf 57729259986953)) (node (lf 974947) (lf 7231871349203642138632) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 136348770959412) (lf 7969903274725300846660) (lf 11879456909)) (node (lf 11745452199) (lf 125359358771296) (lf 11745452199) (lf 11745452199)) (node (lf 15034056848) (lf 1035953265466703956) (lf 15034056848) (lf 15034056848)) (node (lf 17249018081) (lf 7305604284502109274124) (lf 17249018081) (lf 17249018081))) (node (node (lf 828750302433935496) (lf 136348770959444) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 136352328261814) (lf 9150593961442522431532) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 1103472078725873686) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 7231844334202947633172) (lf 3162411) (lf 3162411))) (node (node (lf 53330676293649) (lf 8043600157037493141532) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115288670369) (lf 918834385179476022) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266164902) (lf 1103500668712976446) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391835) (lf 7231862351899992031258) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 7010528444612839030810) (lf 155653)) (node (lf 10625756967207516209168) (lf 8043618171436002656284) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 9445602264933595545760) (lf 981884780365381686) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731273498697) (lf 1103512763743715396) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13490004101) (lf 12482723851) (lf 7969885243834116915238) (lf 13490004101)) (node (lf 90068884478223274941366282) (lf 12214501430) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12101532535098123534404) (lf 8634085138372831739968) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 2023669) (lf 6494019600652427411464) (lf 2023669) (lf 2023669))) (node (node (lf 1319057) (lf 100061195714571) (lf 8560199086184591867974) (lf 1319057)) (node (lf 16040583343) (lf 128658162139236) (lf 16040583343) (lf 16040583343)) (node (lf 5839151171) (lf 1008926169741606998) (lf 5839151171) (lf 5839151171)) (node (lf 3195139) (lf 6051252709085342334988) (lf 3195139) (lf 3195139))) (node (node (lf 972878685320413320) (lf 126453166162006) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1414162721943142426) (lf 1008906378532012084) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843361) (lf 1103489670912180246) (lf 1843361) (lf 1843361)) (node (lf 3326251) (lf 828753600833699860) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1138823) (lf 3408241) (lf 828759099197227040) (lf 1138823)) (node (lf 2617548835) (lf 8265060165114212745244) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 9150593966940080570422) (lf 14161633475) (lf 14161633475)) (node (lf 1117020816129425608) (lf 6493884492663606050824) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81000833945388945089052676) (lf 15301640203) (lf 7969903260431649685546) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 128655343566906) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638012041) (lf 1008916274136924232) (lf 15638012041) (lf 15638012041)) (node (lf 8121147447) (lf 1044936277747367944) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 1026922978950807610) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 819749695953223724) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 8634103170363527299168) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293449) (lf 7969741114352389636108) (lf 3293449) (lf 3293449))) (node (node (lf 8043618172539944263818) (lf 1117015862219309152) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107357) (lf 1026930672914726964) (lf 12685107357) (lf 12685107357)) (node (lf 15772442787) (lf 1103478676735262756) (lf 15772442787) (lf 15772442787)) (node (lf 3359031) (lf 8781623037976501747732) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 7010528450110397169700) (lf 1409392645)) (node (lf 29140078338053) (lf 8486511165991677591580) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907840311429) (lf 981886979388637242) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071986469458690250) (lf 7010438362724686807048) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 139275) (lf 94567328809004) (lf 7969885249331675054128) (lf 139275)) (node (lf 103915728511141) (lf 126457259802696) (lf 103915728511141) (lf 103915728511141)) (node (lf 1053954476615417994) (lf 1035940071327039564) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136904835801273) (lf 8560262102494514708488) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10256777044238822162438) (lf 109956800512011) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638307581975) (lf 8043681230626878980140) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354476007624) (lf 1103490769484300296) (lf 136354476007624) (lf 136354476007624)) (node (lf 3277077) (lf 1071957875780075532) (lf 3277077) (lf 3277077))) (node (node (lf 103914654638229) (lf 128653330300956) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691405487) (lf 125351037157428) (lf 106115691405487) (lf 106115691405487)) (node (lf 9003056068993060733092) (lf 1103500667102363686) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473729) (lf 7969741119849947774998) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7231862348606289805445) (lf 85771235786780) (lf 828759099599880230) (lf 7231862348606289805445)) (node (lf 10847144912192639614982) (lf 128654404042796) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 109964519030918) (lf 8265060184905422045248) (lf 109964519030918) (lf 109964519030918)) (node (lf 13503516619794991923246) (lf 6125057697579801018376) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433759) (lf 112155286732811) (lf 8781532989073698357310) (lf 1433759)) (node (lf 7449485359) (lf 15704342612) (lf 7449485359) (lf 7449485359)) (node (lf 1062962225558880396) (lf 128649974693972) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2105583) (lf 8781316788803793485836) (lf 2105583) (lf 2105583))) (node (node (lf 14564139159) (lf 9328836692) (lf 14564139159) (lf 14564139159)) (node (lf 135801968320663) (lf 1008900880974135340) (lf 135801968320663) (lf 135801968320663)) (node (lf 794701) (lf 1103466581033435156) (lf 794701) (lf 794701)) (node (lf 3277089) (lf 6272586620770541846548) (lf 3277089) (lf 3277089))) (node (node (lf 12819112095) (lf 900805692213329948) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028272) (lf 8412553067204515938358) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143526599) (lf 1103500667773452336) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162443) (lf 8781623039076013375510) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 155659) (lf 3408231) (lf 7305703371390492999706) (lf 155659)) (node (lf 12953329823) (lf 8043645193033766928412) (lf 12953329823) (lf 12953329823)) (node (lf 1597507) (lf 1053942375477051446) (lf 1597507) (lf 1597507)) (node (lf 8121032805) (lf 1103500669518282826) (lf 8121032805) (lf 8121032805))) (node (node (lf 106507) (lf 13422911560) (lf 7231916403891613597738) (lf 106507)) (node (lf 129204361732267) (lf 126456051843126) (lf 129204361732267) (lf 129204361732267)) (node (lf 128106595147973) (lf 918844280784126024) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023651) (lf 7453250292487068925960) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 1008906381418037302) (lf 8781695132953935151192) (lf 1812111379)) (node (lf 3288702993) (lf 136355146301546) (lf 3288702993) (lf 3288702993)) (node (lf 14698569875) (lf 1117012562409111638) (lf 14698569875) (lf 14698569875)) (node (lf 3285391) (lf 7010483400919983849484) (lf 3285391) (lf 3285391))) (node (node (lf 85231410240267290920763402) (lf 1026940568519524363) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105016045559963) (lf 981886979388424244) (lf 105016045559963) (lf 105016045559963)) (node (lf 7181475939) (lf 1103509462390210586) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 7231916391796985692180) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3539313) (lf 7969849211738563002400) (lf 1204363)) (node (lf 11476967587) (lf 981870486714220572) (lf 11476967587) (lf 11476967587)) (node (lf 46734412161093) (lf 864793388674187322) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030076801067) (lf 7453115184498247565320) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 95118293082253) (lf 15704612970) (lf 909828291610361904) (lf 95118293082253)) (node (lf 1351106279510458404) (lf 119859653066816) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 50033081294923) (lf 8634058121173113978952) (lf 50033081294923) (lf 50033081294923)) (node (lf 2040055) (lf 7453340364479616499720) (lf 2040055) (lf 2040055))) (node (node (lf 46732801187861) (lf 918839882200645643) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550856883) (lf 837764094328520748) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769431) (lf 9150621013826612281444) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244301) (lf 7453250294686092181516) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 1117021359777448042) (lf 18143888236557) (lf 18143888236557)) (node (lf 864795044787617948) (lf 1008918473160097844) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1603338648727339044) (lf 1103490771363348516) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359035) (lf 7010456384819777716246) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 94567060045835) (lf 828759099465662500) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 11543150636) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026930679425286276) (lf 1116994970223018042) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071985919098699946) (lf 5903651732698609958920) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 253963) (lf 981879282806915083) (lf 8560262124484747264048) (lf 253963)) (node (lf 103915460010125) (lf 13690912844) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 8265123241897275113548) (lf 1679437) (lf 1679437)) (node (lf 9187586568371679461560) (lf 5903624713299868942348) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12282224791) (lf 981894678989979720) (lf 12282224791) (lf 12282224791)) (node (lf 101717107957927) (lf 8043699245025388494892) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107521051) (lf 1103512759717183496) (lf 6107521051) (lf 6107521051)) (node (lf 3277079) (lf 7969876222341210996748) (lf 3277079) (lf 3277079))) (node (node (lf 846764701413228684) (lf 7379472334386467536924) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953575599) (lf 1035947767908483124) (lf 12953575599) (lf 12953575599)) (node (lf 61029942616135) (lf 134702523826218) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195205) (lf 7969786155846221561878) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 1026906483658555403) (lf 8560081975002093977638) (lf 319495)) (node (lf 127005875298467) (lf 13422362676) (lf 127005875298467) (lf 127005875298467)) (node (lf 126457193447558) (lf 981890277923520576) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040911023) (lf 7305649318299359805448) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731789) (lf 9328820276) (lf 7969903271426765963326) (lf 2214731789)) (node (lf 4228243495) (lf 15301640278) (lf 4228243495) (lf 4228243495)) (node (lf 15101173961) (lf 1035947767908483156) (lf 15101173961) (lf 15101173961)) (node (lf 16577847487) (lf 6051225687487578062860) (lf 16577847487) (lf 16577847487))) (node (node (lf 12416360585) (lf 123154631229524) (lf 12416360585) (lf 12416360585)) (node (lf 9076626847213796245654) (lf 8412697176895033917484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 630813) (lf 1103478675661520916) (lf 630813) (lf 630813)) (node (lf 3260709) (lf 7305604288900155785236) (lf 3260709) (lf 3260709))) (node (node (lf 1302683) (lf 1008892084880834588) (lf 1302683) (lf 1302683)) (node (lf 106115691421857) (lf 8265006136212335362102) (lf 106115691421857) (lf 106115691421857)) (node (lf 135805726941351) (lf 134703463465030) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342667) (lf 828750302701420570) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548883) (lf 3359083) (lf 7305793443383040573466) (lf 548883)) (node (lf 106113677893777) (lf 900805693018800156) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 1026920777310191670) (lf 5033746499) (lf 5033746499)) (node (lf 13282196222757368004680) (lf 1103512766159634536) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1155211) (lf 688139) (lf 972878685991010346) (lf 1155211)) (node (lf 129205167055019) (lf 109963645616186) (lf 129205167055019) (lf 129205167055019)) (node (lf 13490512009) (lf 109956934828104) (lf 13490512009) (lf 13490512009)) (node (lf 1859763) (lf 7231916385199915925512) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 900822184887795723) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 94563771777068) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5973385285) (lf 1117015860944044118) (lf 5973385285) (lf 5973385285)) (node (lf 3449251) (lf 7969714092754625363980) (lf 3449251) (lf 3449251))) (node (node (lf 120407194837147) (lf 1117012563415990362) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816351084699) (lf 105558753935412) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504023779) (lf 134702523744288) (lf 15504023779) (lf 15504023779)) (node (lf 3244337) (lf 7969849205141493235732) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3252619) (lf 7969885240535582031904) (lf 1597587)) (node (lf 12013854883) (lf 1053928081825890332) (lf 12013854883) (lf 12013854883)) (node (lf 97926090784102505085681668) (lf 900822185693216826) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1630363545428901930) (lf 6493920521460625080328) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112710479093893) (lf 819749693805658123) (lf 7231979457584931782704) (lf 112710479093893)) (node (lf 97318390292645) (lf 128655746220096) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291179273090748661770) (lf 8486529204579442917448) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023607) (lf 7969876220142187741192) (lf 2023607) (lf 2023607))) (node (node (lf 10182981059645083369476) (lf 105558888153099) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550824083) (lf 7527136367765052981292) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865737) (lf 1103466580228128776) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211535) (lf 828759097855049740) (lf 3211535) (lf 3211535))) (node (node (lf 18143888187405) (lf 105563585773596) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244511) (lf 119852807913524) (lf 35738356244511) (lf 35738356244511)) (node (lf 128108474425509) (lf 1103512761596231716) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211583) (lf 8560009908611962896406) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11074084997) (lf 774704900767711243) (lf 7969786163542802956324) (lf 11074084997)) (node (lf 125355869642914) (lf 109962706092076) (lf 125355869642914) (lf 125355869642914)) (node (lf 56630151028807) (lf 8486529196882861523002) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676941) (lf 7231817306008113594376) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187979) (lf 1053936877918584843) (lf 1071964475802632260) (lf 1187979)) (node (lf 8707655931444491223180) (lf 126457528238156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980293) (lf 9150566957436944203852) (lf 13758980293) (lf 13758980293)) (node (lf 2105533) (lf 6493920523659648335884) (lf 2105533) (lf 2105533))) (node (node (lf 10134659209) (lf 112159514853452) (lf 10134659209) (lf 10134659209)) (node (lf 101717107859607) (lf 94563772039212) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698504347) (lf 1103478675124649996) (lf 14698504347) (lf 14698504347)) (node (lf 3195163) (lf 8560262104693537964044) (lf 3195163) (lf 3195163))) (node (node (lf 2214846491) (lf 8264916049926136627228) (lf 2214846491) (lf 2214846491)) (node (lf 12819325111) (lf 1035951066443415604) (lf 12819325111) (lf 12819325111)) (node (lf 108203214782563847118798918) (lf 1103500667370799146) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211591) (lf 8560145016600784257046) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1368199) (lf 11543830572) (lf 891813892429758502) (lf 1368199)) (node (lf 1035927981061849222) (lf 14630469684) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 1116998268757901376) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317522337840) (lf 6494001586253917896712) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 3288604689) (lf 125351036878859) (lf 7969885260326791331908) (lf 3288604689)) (node (lf 11879702695) (lf 126458467762266) (lf 11879702695) (lf 11879702695)) (node (lf 15034056904) (lf 1035951066443415636) (lf 15034056904) (lf 15034056904)) (node (lf 2105593) (lf 828747003226963980) (lf 2105593) (lf 2105593))) (node (node (lf 14563942537) (lf 128649974677515) (lf 14563942537) (lf 14563942537)) (node (lf 136902151184567) (lf 8412724198492798189612) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843359) (lf 1103509461987557396) (lf 1843359) (lf 1843359)) (node (lf 3260711) (lf 6272613642368306118676) (lf 3260711) (lf 3260711))) (node (node (lf 1318945) (lf 7527091322972686172188) (lf 1318945) (lf 1318945)) (node (lf 141300197744801) (lf 900819986804178998) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870068535266394278) (lf 134706147819630) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424599) (lf 7969714100451206758426) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3244399) (lf 6493992592248802672672) (lf 1138821)) (node (lf 15101075617) (lf 9150485866255372320796) (lf 15101075617) (lf 15101075617)) (node (lf 15235326147) (lf 9150566945342316298294) (lf 15235326147) (lf 15235326147)) (node (lf 136904835899593) (lf 5903588682303826657288) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155085) (lf 14630871130) (lf 7453367404769078444074) (lf 1155085)) (node (lf 8633913991695816810634) (lf 119859250413626) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13490495625) (lf 1035937872303784008) (lf 13490495625) (lf 13490495625)) (node (lf 2007269) (lf 8560081958509419560968) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 102263910203450) (lf 12013723795) (lf 12013723795)) (node (lf 105564995960976) (lf 1035922479140732972) (lf 105564995960976) (lf 105564995960976)) (node (lf 48934106488855) (lf 9150593986731289870426) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 7969732107153134878732) (lf 3178761) (lf 3178761))) (node (node (lf 102815008776339) (lf 1026943869671735392) (lf 102815008776339) (lf 102815008776339)) (node (lf 846779546229620890) (lf 109956800512052) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15772475619) (lf 1103500666699710496) (lf 15772475619) (lf 15772475619)) (node (lf 3391797) (lf 7969885233938512265236) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3449251) (lf 6494001601647080685604) (lf 872488965)) (node (lf 8338730055520019054755) (lf 1116978477548617756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907571876035) (lf 8043699252721969889338) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407411962059) (lf 5903633718300100444168) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7526974222789667537028) (lf 900814492534374444) (lf 7453367408067613327408) (lf 7526974222789667537028)) (node (lf 103915460059301) (lf 13422477384) (lf 103915460059301) (lf 103915460059301)) (node (lf 129206375243971) (lf 112155958083660) (lf 129206375243971) (lf 129206375243971)) (node (lf 206716307161192) (lf 7969885227341442498568) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1237015) (lf 1116998270033264704) (lf 1237015) (lf 1237015)) (node (lf 1387137825643986964) (lf 8633941012189639344172) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136904298930377) (lf 1103478674856214536) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326223) (lf 8560081960708442816524) (lf 3326223) (lf 3326223))) (node (node (lf 86322065875085) (lf 119857237147676) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893935505438) (lf 128649974677556) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 128108474179749) (lf 1103486373450989606) (lf 128108474179749) (lf 128108474179749)) (node (lf 3350935) (lf 7231862349700968775702) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 864776894657298443) (lf 7969876235535350530084) (lf 13221601413)) (node (lf 125355869642884) (lf 119858310889516) (lf 125355869642884) (lf 125355869642884)) (node (lf 98531217821732469624815622) (lf 8265042170506912530496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 6493974564656153624584) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 102263909990452) (lf 1044946176573243466) (lf 1302667)) (node (lf 1433647) (lf 14630469716) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 119852807929940) (lf 130305886871693) (lf 130305886871693)) (node (lf 140753864851644) (lf 7305577262904345001996) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 12416458903) (lf 1026932871938015243) (lf 12416458903) (lf 12416458903)) (node (lf 105015642841239) (lf 1035922479140995116) (lf 105015642841239) (lf 105015642841239)) (node (lf 745557) (lf 1103500665357533196) (lf 745557) (lf 745557)) (node (lf 3326235) (lf 7010438369321756573716) (lf 3326235) (lf 3326235))) (node (node (lf 4228112411) (lf 9150359765465805717532) (lf 4228112411) (lf 4228112411)) (node (lf 12819292319) (lf 1117021358502264884) (lf 12819292319) (lf 12819292319)) (node (lf 131407277777095) (lf 1103486374122078256) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342663) (lf 8781532967083465801750) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740205138888510980100) (lf 1138740) (lf 1071957877524906022) (lf 9740205138888510980100)) (node (lf 58827831877675) (lf 16643981364) (lf 58827831877675) (lf 58827831877675)) (node (lf 57730333745221) (lf 8412697187890150195264) (lf 57730333745221) (lf 57730333745221)) (node (lf 974899) (lf 7305658325498614562824) (lf 974899) (lf 974899))) (node (node (lf 1187981) (lf 837769590141796363) (lf 8560199085085080240196) (lf 1187981)) (node (lf 12819226795) (lf 126458870415456) (lf 12819226795) (lf 12819226795)) (node (lf 15034024080) (lf 1053967664244621396) (lf 15034024080) (lf 15034024080)) (node (lf 17249018049) (lf 7453178237092054122508) (lf 17249018049) (lf 17249018049))) (node (node (lf 972865490509791368) (lf 119852807929867) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1531963) (lf 8634103141776224976940) (lf 1531963) (lf 1531963)) (node (lf 6510288929) (lf 1103473178237517846) (lf 6510288929) (lf 6510288929)) (node (lf 3195179) (lf 7305631310497920057364) (lf 3195179) (lf 3195179))) (node (node (lf 10625612834976808796176) (lf 8264961085922410414108) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 141300197695665) (lf 8043699250522946633782) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870067985174806694) (lf 1103509464806129726) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178845) (lf 6272640667264605274138) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 286725) (lf 3457381) (lf 7453250302382673575962) (lf 286725)) (node (lf 10805829789) (lf 8264979100320919928860) (lf 10805829789) (lf 10805829789)) (node (lf 9445602264933595480224) (lf 1008906378532257846) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121032807) (lf 1103500669249847366) (lf 8121032807) (lf 8121032807))) (node (node (lf 13490069641) (lf 12483387450) (lf 8560181054193896308774) (lf 13490069641)) (node (lf 90068884532267570048622602) (lf 119858981978166) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12101532535098123534344) (lf 9150593972437638709312) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 2007267) (lf 7010528434717234380808) (lf 2007267) (lf 2007267))) (node (node (lf 1450129) (lf 100064886947894) (lf 8560262136579375169606) (lf 1450129)) (node (lf 8781505959783715651750) (lf 136354743648356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839151123) (lf 1026940568519524438) (lf 5839151123) (lf 5839151123)) (node (lf 3227907) (lf 6125039685380314759180) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 128649974693899) (lf 1269787) (lf 1269787)) (node (lf 11584834533905444192282) (lf 1026920777309929524) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 17248821465) (lf 1103500666028621846) (lf 17248821465) (lf 17248821465)) (node (lf 3375405) (lf 7453250299084138692628) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204359) (lf 3441009) (lf 7305703374689027883040) (lf 1204359)) (node (lf 2885984291) (lf 8633995046589074866204) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 8486529194683838267446) (lf 15235375299) (lf 15235375299)) (node (lf 136355080093896) (lf 7010393326728413020168) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81000834017446539126980612) (lf 15301959780) (lf 8560262121186212380714) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 109964048269376) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906121) (lf 1026930672914841672) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798679) (lf 1071957875511640072) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 1053944574500093963) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 8043600165833586163756) (lf 3557187619) (lf 3557187619)) (node (lf 48934106603593) (lf 9150612004428334268512) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326217) (lf 828755799320117260) (lf 3326217) (lf 3326217))) (node (node (lf 8043618172539877081226) (lf 1035953267949748324) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559213) (lf 112155823800372) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 134702523777060) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 8781695095570539806740) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 7305676355290286866468) (lf 2483134469)) (node (lf 55528894341157) (lf 9150593952646429409308) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878649893058) (lf 1008908577555513402) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1071986469458690218) (lf 7231799291609604079624) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 253969) (lf 94567060389932) (lf 8560181059691454447664) (lf 253969)) (node (lf 97318390243469) (lf 128656283091016) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053962173263995018) (lf 1053954470104957004) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 9445854497302812360920) (lf 8781623031379431981064) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10256777044239291965446) (lf 109960491597896) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11437512784544503578662) (lf 8265042159511796252716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 1103492968507588616) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 7305766414088694906892) (lf 3162391) (lf 3162391))) (node (node (lf 103914386137229) (lf 136349911810076) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691405471) (lf 126450683002932) (lf 106115691405471) (lf 106115691405471)) (node (lf 9003074083391570215076) (lf 1103509463195516966) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522881) (lf 7969759134248457289750) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 981870486713761803) (lf 7231916401692590342182) (lf 1105927)) (node (lf 10847144912193109417990) (lf 136350985551916) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1035937878814244998) (lf 8633995066380284166208) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943847) (lf 6272631650169745866760) (lf 16040943847) (lf 16040943847))) (node (node (lf 783713206245867654) (lf 112159514787892) (lf 7969885257028256448574) (lf 783713206245867654)) (node (lf 3154468903) (lf 16643981396) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 136347495612500) (lf 5302214727) (lf 5302214727)) (node (lf 17248936127) (lf 5682272791614206427148) (lf 17248936127) (lf 17248936127))) (node (node (lf 10805747849) (lf 119852807913483) (lf 10805747849) (lf 10805747849)) (node (lf 7010591510958326464662) (lf 1026915279752052780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794653) (lf 1103472078591655956) (lf 794653) (lf 794653)) (node (lf 3178789) (lf 828747003763834900) (lf 3178789) (lf 3178789))) (node (node (lf 1319071) (lf 85767544537116) (lf 1319071) (lf 1319071)) (node (lf 175926223028256) (lf 864791189650931766) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407143526567) (lf 1103509463866605616) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195211) (lf 6051252716781923729434) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286731) (lf 3457383) (lf 7969786158045244817434) (lf 286731)) (node (lf 10805813393) (lf 8265006121918684200988) (lf 10805813393) (lf 10805813393)) (node (lf 4765294659) (lf 1116992771199762486) (lf 4765294659) (lf 4765294659)) (node (lf 7047258185) (lf 1103509465611436106) (lf 7047258185) (lf 7047258185))) (node (node (lf 221195) (lf 13691314252) (lf 7305703380186586021930) (lf 221195)) (node (lf 129204227498147) (lf 128655075131446) (lf 129204227498147) (lf 129204227498147)) (node (lf 110514274869385) (lf 918844280918343752) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023635) (lf 7969759126551875895304) (lf 2023635) (lf 2023635))) (node (node (lf 5570207763) (lf 1026920777309929483) (lf 5570207763) (lf 5570207763)) (node (lf 11215908654132681342992) (lf 900814488306352172) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119860928987282) (lf 1026943867054456918) (lf 119860928987282) (lf 119860928987282)) (node (lf 3293443) (lf 7231844329804901122060) (lf 3293443) (lf 3293443))) (node (node (lf 85232590831888008332066826) (lf 1026940571136852058) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916399583387) (lf 1008908577555300404) (lf 103916399583387) (lf 103916399583387)) (node (lf 7181492323) (lf 1103472079396962336) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 7305703368091958116372) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335435) (lf 3359091) (lf 7305793446681575456800) (lf 1335435)) (node (lf 12013838499) (lf 1008892084881096732) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 8043645209526441345082) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076604459) (lf 7969624018563054534664) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112710479126669) (lf 16644137080) (lf 972878686393663536) (lf 112710479126669)) (node (lf 1351106279510458380) (lf 123158187999296) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 58829174317131) (lf 9150566955237920948296) (lf 58829174317131) (lf 58829174317131)) (node (lf 16712130791) (lf 7969849198544423469064) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801122309) (lf 105562176651328) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282388643) (lf 8043618180232095678508) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882121) (lf 1103458883646619656) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260685) (lf 7969759128750899150860) (lf 3260685) (lf 3260685))) (node (node (lf 2214830107) (lf 94568469331996) (lf 2214830107) (lf 2214830107)) (node (lf 1564735) (lf 1035940071326974004) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 1103492970386636836) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391803) (lf 7969687076654419230742) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 136348770959367) (lf 7010555471708161441828) (lf 4630814725)) (node (lf 125905692565667) (lf 100067101294636) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878448541828) (lf 8412697184591615311930) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726117) (lf 6125012661583527231496) (lf 15906726117) (lf 15906726117))) (node (node (lf 647199) (lf 1008900883859898412) (lf 1044939579503476798) (lf 647199)) (node (lf 130303739076749) (lf 119860458373196) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996997) (lf 8412697194487219961932) (lf 5167996997) (lf 5167996997)) (node (lf 9445854496202495295672) (lf 6051198665889813790732) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 100615985488019) (lf 981894675969933323) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957911) (lf 8265060173910305767468) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558295504352788506) (lf 1103463281961631756) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293463) (lf 7969885229540465754124) (lf 3293463) (lf 3293463))) (node (node (lf 846763051944411276) (lf 7527046286976412385308) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575583) (lf 1053962166686400564) (lf 12953575583) (lf 12953575583)) (node (lf 61029942616103) (lf 1103486373719425066) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227973) (lf 8560081966206000955414) (lf 3227973) (lf 3227973)))) (node (node (node (lf 581639) (lf 1053928081825431563) (lf 8781442903887011250214) (lf 581639)) (node (lf 127005875364007) (lf 13690830900) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 1008911876090396736) (lf 1646665) (lf 1646665)) (node (lf 131407344877742) (lf 7453223270889304653832) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3288473613) (lf 9328836660) (lf 8560262132181328658494) (lf 3288473613)) (node (lf 7449468967) (lf 16643981398) (lf 7449468967) (lf 7449468967)) (node (lf 13758963857) (lf 1053962166686400596) (lf 13758963857) (lf 13758963857)) (node (lf 2023615) (lf 6125012663782550487052) (lf 2023615) (lf 2023615))) (node (node (lf 14563844233) (lf 125351037141003) (lf 14563844233) (lf 14563844233)) (node (lf 9076653869361651826838) (lf 8486484153190006341676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839366270349736509468) (lf 1103489670777962516) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3162407) (lf 7969687075554907602964) (lf 3162407) (lf 3162407))) (node (node (lf 12819095703) (lf 1035913683047710748) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389105) (lf 8412580088802280210486) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143297191) (lf 134703731900490) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277139) (lf 7010483408616565243930) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 548899) (lf 3391851) (lf 7969876230037792391194) (lf 548899)) (node (lf 123705863938193) (lf 900805693153017884) (lf 123705863938193) (lf 123705863938193)) (node (lf 13356277955) (lf 8265123229802647207990) (lf 13356277955) (lf 13356277955)) (node (lf 136904835916005) (lf 5460866824533992112136) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1269899) (lf 1138772) (lf 1044936280029069354) (lf 1269899)) (node (lf 129205167022243) (lf 112162668904506) (lf 129205167022243) (lf 129205167022243)) (node (lf 128106595147913) (lf 981894675970031688) (lf 128106595147913) (lf 128106595147913)) (node (lf 1728691) (lf 7305703361494888349704) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 918836583665713163) (lf 12013707411) (lf 12013707411)) (node (lf 105564995961004) (lf 981879282806980652) (lf 105564995961004) (lf 105564995961004)) (node (lf 5973385237) (lf 1117021358502264918) (lf 5973385237) (lf 5973385237)) (node (lf 3482023) (lf 6272631652368769122316) (lf 3482023) (lf 3482023))) (node (node (lf 102814874558611) (lf 1117012562409111563) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844221098) (lf 981890277923356724) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15772459235) (lf 1103489671583268896) (lf 15772459235) (lf 15772459235)) (node (lf 3260721) (lf 8781505944386189901844) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597603) (lf 3375481) (lf 8560181050895361425440) (lf 1597603)) (node (lf 15235080355) (lf 1116978477548601372) (lf 15235080355) (lf 15235080355)) (node (lf 97926681079912863791333380) (lf 8265042167208377647162) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630361895557480490) (lf 7231790284410349322248) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112711552835717) (lf 819749699509993516) (lf 7305766433879904206896) (lf 112711552835717)) (node (lf 103915728511147) (lf 136352327729216) (lf 103915728511147) (lf 103915728511147)) (node (lf 99740291233317385855918090) (lf 9150611991234194735176) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16577781943) (lf 8560172030501967134728) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312403) (lf 981890277923356683) (lf 10537312403) (lf 10537312403)) (node (lf 837769598262853778) (lf 864785692092792876) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769417) (lf 1103469878763061256) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 7305703363693911605260) (lf 3244303) (lf 3244303))) (node (node (lf 2214830101) (lf 109961632350236) (lf 2214830101) (lf 2214830101)) (node (lf 35738356211759) (lf 123151745450036) (lf 35738356211759) (lf 35738356211759)) (node (lf 130307497681093) (lf 1103475378334548006) (lf 130307497681093) (lf 130307497681093)) (node (lf 3244351) (lf 8781370837496880168982) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221568645) (lf 774704907143184412) (lf 8560081973902582349860) (lf 13221568645)) (node (lf 1026915284114751620) (lf 112161729380396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687899719) (lf 7527172407557188288576) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676909) (lf 7305604282303086018568) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187975) (lf 1116987274916986924) (lf 972886383511928902) (lf 1187975)) (node (lf 8707709976289488486540) (lf 128656551526476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15906480331) (lf 8412724216084984234060) (lf 15906480331) (lf 15906480331)) (node (lf 2007277) (lf 828743704692031500) (lf 2007277) (lf 2007277))) (node (node (lf 12416376981) (lf 112159514869836) (lf 12416376981) (lf 12416376981)) (node (lf 135802102669479) (lf 981879282807242796) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 1103486371706159116) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244315) (lf 5682272796012252938260) (lf 3244315) (lf 3244315))) (node (node (lf 2214846487) (lf 8412490002516081475612) (lf 2214846487) (lf 2214846487)) (node (lf 12819325103) (lf 1053965465221333044) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777123) (lf 1103509463463952426) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227975) (lf 8781505945485701529622) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1630343) (lf 11543863340) (lf 909828290939273254) (lf 1630343)) (node (lf 1035927981531652230) (lf 15033172020) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333745223) (lf 1008911876090413120) (lf 57730333745223) (lf 57730333745223)) (node (lf 24696963120) (lf 828753600028393480) (lf 24696963120) (lf 24696963120))) (node (node (lf 9731940489) (lf 125353654517812) (lf 8560181070686570725444) (lf 9731940489)) (node (lf 12819243183) (lf 128657491050586) (lf 12819243183) (lf 12819243183)) (node (lf 123158994157712) (lf 1053965465221333076) (lf 123158994157712) (lf 123158994157712)) (node (lf 2105569) (lf 7010456379322219577356) (lf 2105569) (lf 2105569))) (node (node (lf 14564139169) (lf 136348502523988) (lf 14564139169) (lf 14564139169)) (node (lf 16711622839) (lf 8486511174787770613804) (lf 16711622839) (lf 16711622839)) (node (lf 1794207) (lf 1103512760522489876) (lf 1794207) (lf 1794207)) (node (lf 3309863) (lf 828750302298767380) (lf 3309863) (lf 3309863))) (node (node (lf 35736342749213) (lf 819740899725983772) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557171377) (lf 8265042165009354391606) (lf 106115557171377) (lf 106115557171377)) (node (lf 8781695141208057757862) (lf 1103489673596534846) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277145) (lf 6272631660065350516762) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 828753601639006240) (lf 1204357)) (node (lf 123708011454609) (lf 918820091528314908) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624729795) (lf 8412724203990356328502) (lf 13624729795) (lf 13624729795)) (node (lf 1117020816129425608) (lf 6051162634893771505672) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 42333143932933) (lf 15033491552) (lf 7969876238833885413418) (lf 42333143932933)) (node (lf 8633913990596238000266) (lf 123157785346106) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595131529) (lf 1053952271081701448) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023543) (lf 8781442887394336833544) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 102260353220619) (lf 14161207443) (lf 14161207443)) (node (lf 105564995944592) (lf 1116987273641361452) (lf 105564995944592) (lf 105564995944592)) (node (lf 12618104419557713788998) (lf 9150612001129799385178) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3211529) (lf 8560027917512914272268) (lf 3211529) (lf 3211529))) (node (node (lf 120409073868947) (lf 1035951066443415563) (lf 120409073868947) (lf 120409073868947)) (node (lf 855786745484361882) (lf 109956934729780) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504007363) (lf 1103509462792863776) (lf 15504007363) (lf 15504007363)) (node (lf 3424565) (lf 8560181044298291658772) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 828753601907441700) (lf 1409359877)) (node (lf 1351717) (lf 8265123215508996046876) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 8412634134196832010298) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407411962027) (lf 6051207670890045292552) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7527046280383705464964) (lf 918828887084204043) (lf 7969876242132420296752) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 119860189937736) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314784459) (lf 981896874993287244) (lf 129207314784459) (lf 129207314784459)) (node (lf 206716307161176) (lf 8560181037701221892104) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 47832447049751) (lf 918844280247222283) (lf 47832447049751) (lf 47832447049751)) (node (lf 169328347742228) (lf 7527172396562072010796) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101272265) (lf 134702523547656) (lf 15101272265) (lf 15101272265)) (node (lf 3178773) (lf 882806691430170636) (lf 3178773) (lf 3178773))) (node (node (lf 103914386186389) (lf 123155772080156) (lf 103914386186389) (lf 103914386186389)) (node (lf 11732417495893667069982) (lf 136347495596084) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 130307497435301) (lf 1103489671985922086) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375425) (lf 7969732112650693017622) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074183301) (lf 918820090991050763) (lf 7969885242734605287460) (lf 11074183301)) (node (lf 1368103) (lf 123156845821996) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 9150485886046581620800) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449960551) (lf 7231844327605877866504) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433739) (lf 105557411659787) (lf 1044953873154637912) (lf 1433739)) (node (lf 3288719403) (lf 15033172052) (lf 3288719403) (lf 3288719403)) (node (lf 15906480325) (lf 123151745466452) (lf 15906480325) (lf 15906480325)) (node (lf 17249001711) (lf 7453151215494289850380) (lf 17249001711) (lf 17249001711))) (node (node (lf 14563942551) (lf 1053954470104891403) (lf 14563942551) (lf 14563942551)) (node (lf 100617327796375) (lf 1053936877918912556) (lf 100617327796375) (lf 100617327796375)) (node (lf 745549) (lf 1103509461450686476) (lf 745549) (lf 745549)) (node (lf 3178785) (lf 8781325800401094754324) (lf 3178785) (lf 3178785))) (node (node (lf 4228112407) (lf 819740897712701468) (lf 4228112407) (lf 4228112407)) (node (lf 7084410014100092207262) (lf 837769591886659638) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 131407277777063) (lf 1103489672657010736) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375433) (lf 7969885235038023893014) (lf 3375433) (lf 3375433)))) (node (node (node (lf 9740205138888510980100) (lf 12214919222) (lf 7969849215037097885734) (lf 9740205138888510980100)) (node (lf 58827831894059) (lf 105565330604086) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933166948361) (lf 8634058116775067467840) (lf 48933166948361) (lf 48933166948361)) (node (lf 811091) (lf 7453232278088559411208) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 864791188308672523) (lf 8560262135479863541828) (lf 11879456905)) (node (lf 16040452267) (lf 128657893703776) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 1117018059967332436) (lf 5839167571) (lf 5839167571)) (node (lf 17248821441) (lf 7969687071156861091852) (lf 17248821441) (lf 17248821441))) (node (node (lf 972878685320429716) (lf 123154631229526) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 34638576050203) (lf 9150638997438796218412) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843417) (lf 1103475377260806166) (lf 1843417) (lf 1843417)) (node (lf 3244331) (lf 7969714097152671875092) (lf 3244331) (lf 3244331))) (node (node (lf 10625756950164884652048) (lf 8412535038512355262492) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 141300197695649) (lf 8265060179407863906358) (lf 141300197695649) (lf 141300197695649)) (node (lf 1908841) (lf 1103490773510832196) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 828753601236353050) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3539301) (lf 7969759136447480545306) (lf 548869)) (node (lf 106113677910173) (lf 7527136358968959959068) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933327044768) (lf 1026920777310175286) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7047274569) (lf 1103509465343000646) (lf 7047274569) (lf 7047274569))) (node (node (lf 900799099506311300) (lf 12886007872) (lf 8560262118987189125158) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 123157516910646) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490512069) (lf 8634103152771341254720) (lf 13490512069) (lf 13490512069)) (node (lf 2007251) (lf 7231889363602151653384) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 100061329932299) (lf 8781623065464292442182) (lf 1204243)) (node (lf 1450033) (lf 128658296356966) (lf 1450033) (lf 1450033)) (node (lf 102157552558725185994768402) (lf 1035947767908483158) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3252619) (lf 6272613637970259607564) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 136348770959446) (lf 50031738724379) (lf 50031738724379)) (node (lf 105016045559987) (lf 918836583665713204) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101272225) (lf 1103509462121775126) (lf 15101272225) (lf 15101272225)) (node (lf 3391789) (lf 828759098391920660) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335431) (lf 3457393) (lf 7969786161343779700768) (lf 1335431)) (node (lf 2886000675) (lf 9150503880653881835548) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 9150639002936354357302) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136355080077512) (lf 7231754255613330292744) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 81000834017453136398098442) (lf 15436144742) (lf 882806693846089776) (lf 81000834017453136398098442)) (node (lf 24741897609229) (lf 12885590080) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262138234951729288) (lf 1053952271081717832) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986798647) (lf 7231979435594699227144) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004465171) (lf 1116994971498381370) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187603) (lf 8264961094718503436332) (lf 3557187603) (lf 3557187603)) (node (lf 66526426882133) (lf 8634112177562782056544) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 7010528436916257636364) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 1053967664244621323) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 112155958018100) (lf 12953559197) (lf 12953559197)) (node (lf 57731139018789) (lf 1103486373316771876) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424567) (lf 5903651740395191353366) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 7969759141945038684196) (lf 4630618117)) (node (lf 55528894275589) (lf 8486529180390187106332) (lf 55528894275589) (lf 55528894275589)) (node (lf 918844288368394372) (lf 1026922976333430842) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1071986469458493610) (lf 7305586267904576503816) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 385041) (lf 94567328825388) (lf 8781541988576371720240) (lf 385041)) (node (lf 130304007577765) (lf 136352864600136) (lf 130304007577765) (lf 130304007577765)) (node (lf 8634058123378647646346) (lf 1117004865827668044) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9445854497302812360888) (lf 5534689831825006821388) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 84023517546408279781031942) (lf 109960223178824) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 9150485875051465343020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107586635) (lf 1103500665089097736) (lf 6107586635) (lf 6107586635)) (node (lf 3211543) (lf 7453340366678639755276) (lf 3211543) (lf 3211543))) (node (node (lf 720662262378037388) (lf 774704901304713244) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575611) (lf 1008926169741606964) (lf 12953575611) (lf 12953575611)) (node (lf 9003074085041038983332) (lf 1103512761730449446) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3547567) (lf 7231916392896497319958) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 981870490002604060) (lf 7305703377987562766374) (lf 73735)) (node (lf 88859811120685952352403462) (lf 12214255668) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035937878814244998) (lf 9150503900445091135552) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407411994799) (lf 6493992579054663139336) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187857) (lf 9060384820) (lf 8560181067388035842110) (lf 1187857)) (node (lf 4228243499) (lf 14630469718) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 1008926169741606996) (lf 7449731147) (lf 7449731147)) (node (lf 2105535) (lf 6272568601973985820684) (lf 2105535) (lf 2105535))) (node (node (lf 12416458901) (lf 119856096297044) (lf 12416458901) (lf 12416458901)) (node (lf 9076653869361651925158) (lf 1116987273641639980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 696397) (lf 1103473178103300116) (lf 696397) (lf 696397)) (node (lf 3195173) (lf 7010456383720266088468) (lf 3195173) (lf 3195173))) (node (node (lf 10671579287) (lf 85767678754844) (lf 10671579287) (lf 10671579287)) (node (lf 175926222913568) (lf 864791189785149494) (lf 175926222913568) (lf 175926222913568)) (node (lf 127008828350631) (lf 1103512762401538096) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244363) (lf 6125039693076896153626) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548875) (lf 3309929) (lf 1044936278955327514) (lf 548875)) (node (lf 12953329821) (lf 8412580074508629049372) (lf 12953329821) (lf 12953329821)) (node (lf 5033730115) (lf 981884780365398070) (lf 5033730115) (lf 5033730115)) (node (lf 66527500738633) (lf 1103509466550960216) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 352267) (lf 13691347020) (lf 7969786166841337839658) (lf 352267)) (node (lf 129205167038635) (lf 136351656640566) (lf 129205167038635) (lf 129205167038635)) (node (lf 14564270279) (lf 8043699260418551283784) (lf 14564270279) (lf 14564270279)) (node (lf 2023603) (lf 828759097586614280) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 1116992772475125814) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 918828887084269612) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933445) (lf 1035951066443415638) (lf 5704933445) (lf 5704933445)) (node (lf 3318163) (lf 7305631306099873546252) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897410068490) (lf 1035947767908483083) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276715) (lf 1035930175722176564) (lf 105015911276715) (lf 105015911276715)) (node (lf 7181459523) (lf 1103473178908606496) (lf 7181459523) (lf 7181459523)) (node (lf 3178801) (lf 8560081965106489327636) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3391859) (lf 7969876233336327274528) (lf 1597579)) (node (lf 15235063971) (lf 1026906483659014172) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 8265006138411358617658) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630363545429098570) (lf 5682263782215928414216) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112711552868493) (lf 94561490010123) (lf 1044936280431722544) (lf 112711552868493)) (node (lf 1351104630041640972) (lf 125357211287616) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 58829979623499) (lf 8634085142770878251080) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712130743) (lf 7305793433487435923464) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182836931262867980292) (lf 105558753935371) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282388627) (lf 8264979109117012951084) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 1103463281693196296) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293453) (lf 8560054939110678544396) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 10469408796) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 1117004865827602484) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603338648727093284) (lf 1103500666968145956) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3440955) (lf 7010483406417541988374) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9463472261) (lf 10469212171) (lf 7231916400593078714404) (lf 9463472261)) (node (lf 125905692565637) (lf 102266124582956) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026932878649892996) (lf 8412724206189379584058) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906726093) (lf 6493947543058389352456) (lf 15906726093) (lf 15906726093))) (node (node (lf 647215) (lf 1026915279751708683) (lf 972885284000301124) (lf 647215)) (node (lf 6936768500368374268044) (lf 123158993305676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 8486484170782192386124) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105589) (lf 6124985642184786214924) (lf 2105589) (lf 2105589))) (node (node (lf 819742003734659206) (lf 1053952273028038728) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091751) (lf 8412634126500250615852) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569931) (lf 1103466580496564236) (lf 14698569931) (lf 14698569931)) (node (lf 3326231) (lf 8560181039900245147660) (lf 3326231) (lf 3326231))) (node (node (lf 846764701413179532) (lf 774704903452196892) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 105015911309487) (lf 1117012562409111604) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731273252903) (lf 1103489672254357546) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342661) (lf 8781442895090918227990) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122439) (lf 1053928084040663068) (lf 855785095410728998) (lf 1122439)) (node (lf 819750800901554310) (lf 688180) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964805) (lf 1026926274868314176) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449944113) (lf 7969732104954111623176) (lf 7449944113) (lf 7449944113))) (node (node (lf 2214731785) (lf 119852807651339) (lf 8781623061066245931070) (lf 2214731785)) (node (lf 7449600047) (lf 123159932829786) (lf 7449600047) (lf 7449600047)) (node (lf 15101173905) (lf 1117012562409111636) (lf 15101173905) (lf 15101173905)) (node (lf 1958079) (lf 6272586616372495335436) (lf 1958079) (lf 1958079))) (node (node (lf 14564139157) (lf 125353654517844) (lf 14564139157) (lf 14564139157)) (node (lf 9076653868811560468630) (lf 8634058105779951190060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843419) (lf 1103492969312894996) (lf 1843419) (lf 1843419)) (node (lf 3211559) (lf 6051252713483388846100) (lf 3211559) (lf 3211559))) (node (node (lf 1302679) (lf 1116978477548339228) (lf 1302679) (lf 1302679)) (node (lf 106115691389089) (lf 9150449851752004452406) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805189808295) (lf 134704671424600) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359063) (lf 7231844337501482516506) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441003) (lf 7969885237237047148570) (lf 77978150488493595035746308)) (node (lf 123708011454621) (lf 8043681221830785957916) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624713411) (lf 8412697182392592056374) (lf 13624713411) (lf 13624713411)) (node (lf 128108608659657) (lf 5534653800828964536328) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1400971) (lf 1106006) (lf 7969849217236121141290) (lf 1400971)) (node (lf 6862972516324592599178) (lf 12482936890) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270277) (lf 1008916274136907848) (lf 14564270277) (lf 14564270277)) (node (lf 1108019663920054450) (lf 7453277314084833198088) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161191059) (lf 918836587893719098) (lf 14161191059) (lf 14161191059)) (node (lf 97318457409680) (lf 1008900880973856812) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972254741) (lf 8412724223781565628506) (lf 48933972254741) (lf 48933972254741)) (node (lf 3547567) (lf 7010501415318493364236) (lf 3547567) (lf 3547567))) (node (node (lf 120407060603027) (lf 1117012563684425818) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844221082) (lf 1008911876090232884) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15369789635) (lf 1103490771094913056) (lf 15369789635) (lf 15369789635)) (node (lf 3309873) (lf 7305793440084505690132) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 8560262115688654241824) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 981870486714236956) (lf 12013887651) (lf 12013887651)) (node (lf 97926681115941660810297348) (lf 9150485882748046737466) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407546245323) (lf 7305577260705321746440) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 112711552966797) (lf 837764092583575563) (lf 8560145030894435418160) (lf 112711552966797)) (node (lf 97318390292621) (lf 112163608428616) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291233317385788735498) (lf 9150620998433449492552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2039929) (lf 8781532959386884407304) (lf 2039929) (lf 2039929))) (node (node (lf 10537312389) (lf 1026926274868150283) (lf 10537312389) (lf 10537312389)) (node (lf 169328347856932) (lf 8043645201829859950636) (lf 169328347856932) (lf 169328347856932)) (node (lf 12691792317210438565960) (lf 1103472077786349576) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260687) (lf 7453277316283856453644) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397525) (lf 112160655638556) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356211743) (lf 125351037141044) (lf 35738356211743) (lf 35738356211743)) (node (lf 125909316706469) (lf 1103478676869480486) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277119) (lf 6272631657866327261206) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10000375941) (lf 819740903416971292) (lf 1044936279626416164) (lf 10000375941)) (node (lf 125355399856260) (lf 11543412780) (lf 125355399856260) (lf 125355399856260)) (node (lf 98530627489893313900199942) (lf 900825484228100160) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906480301) (lf 7969687068957837836296) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302673) (lf 100059182432267) (lf 1044943977549987910) (lf 1302673)) (node (lf 8707709974640019669132) (lf 136353133035596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980237) (lf 8634085144969901506636) (lf 13758980237) (lf 13758980237)) (node (lf 2007229) (lf 7010429357724455305228) (lf 2007229) (lf 2007229))) (node (node (lf 14563860629) (lf 981896874993221643) (lf 14563860629) (lf 14563860629)) (node (lf 135802102669463) (lf 1008900880974118956) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410617757850) (lf 1103490769752735756) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277083) (lf 5903633724897170210836) (lf 3277083) (lf 3277083))) (node (node (lf 4228128799) (lf 8486276978811053899804) (lf 4228128799) (lf 4228128799)) (node (lf 12819325087) (lf 1117015860944044084) (lf 12819325087) (lf 12819325087)) (node (lf 128108608643271) (lf 1103512761998884906) (lf 128108608643271) (lf 128108608643271)) (node (lf 3260743) (lf 7305793441184017317910) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 1105972) (lf 972878685722574886) (lf 1122313)) (node (lf 8486322024707295297670) (lf 15301640244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 1026926274868330560) (lf 48933166964745) (lf 48933166964745)) (node (lf 24696913968) (lf 7010510420318724866056) (lf 24696913968) (lf 24696913968))) (node (node (lf 10805715085) (lf 126453166161972) (lf 8781541999571487998020) (lf 10805715085)) (node (lf 16040468655) (lf 136354072559706) (lf 16040468655) (lf 16040468655)) (node (lf 13691846800) (lf 1117015860944044116) (lf 13691846800) (lf 13691846800)) (node (lf 2105537) (lf 7231817308207136849932) (lf 2105537) (lf 2105537))) (node (node (lf 14564139145) (lf 136347495596043) (lf 14564139145) (lf 14564139145)) (node (lf 16711688377) (lf 8634085127377715462188) (lf 16711688377) (lf 16711688377)) (node (lf 15034171550) (lf 1103469879702585366) (lf 15034171550) (lf 15034171550)) (node (lf 3326247) (lf 7010483405318030360596) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293661) (lf 819740899860201500) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557171361) (lf 9150485880549023481910) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076843046387410583718) (lf 1103490773108179006) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342681) (lf 6493992588950267789338) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 7969741125347505913888) (lf 1335429)) (node (lf 8265006124671624773776) (lf 918820091662532636) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14161600707) (lf 8486511180285328752694) (lf 14161600707) (lf 14161600707)) (node (lf 136355080093924) (lf 6124949611188743929864) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 42334217805837) (lf 15033171979) (lf 7969885246033140170794) (lf 42334217805837)) (node (lf 8633913991695749628042) (lf 125356808634426) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15638143177) (lf 1117002666804412488) (lf 15638143177) (lf 15638143177)) (node (lf 8121147495) (lf 891813890416492552) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 981886979388424203) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 6863008545114027376684) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788950) (lf 9150639022727563657306) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3227913) (lf 6272640659568023879692) (lf 3227913) (lf 3227913))) (node (node (lf 6862900449933387776138) (lf 1053965465221333003) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559227) (lf 981894675969933364) (lf 12953559227) (lf 12953559227)) (node (lf 15504007331) (lf 1103473179177041956) (lf 15504007331) (lf 15504007331)) (node (lf 3473717) (lf 8781541973183208931348) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 7969741127546529169444) (lf 2483101701)) (node (lf 29140078338083) (lf 8412697168098940895260) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840344261) (lf 8633995063081749282874) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407411765419) (lf 6124994647185017716744) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7527046286980976582794) (lf 94567060373548) (lf 8781532981377116962864) (lf 7527046286980976582794)) (node (lf 130303739125925) (lf 123158724870216) (lf 130303739125925) (lf 130303739125925)) (node (lf 129207314768067) (lf 1008918473160163404) (lf 129207314768067) (lf 129207314768067)) (node (lf 206716307046488) (lf 8781541966586139164680) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10256632915856606773254) (lf 109956800512007) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1499191) (lf 900814489111822380) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 1103486371437723656) (lf 16711950553) (lf 16711950553)) (node (lf 3195157) (lf 972878683977744396) (lf 3195157) (lf 3195157))) (node (node (lf 103914386186381) (lf 125354795368476) (lf 103914386186381) (lf 103914386186381)) (node (lf 11732412989545260630046) (lf 119852807929908) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9003074085041039229124) (lf 1103490771497566246) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408193) (lf 6494001593950499291158) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 918820095219302428) (lf 8560262117887677497380) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 125355869110316) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217821735768159698950) (lf 918839882737614912) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960527) (lf 7305631303900850290696) (lf 7449960527) (lf 7449960527))) (node (node (lf 1302663) (lf 109960223064116) (lf 7305793463174249873470) (lf 1302663)) (node (lf 3288719399) (lf 15301640276) (lf 3288719399) (lf 3288719399)) (node (lf 13758931085) (lf 125351037157460) (lf 13758931085) (lf 13758931085)) (node (lf 2105591) (lf 7969660049559096819724) (lf 2105591) (lf 2105591))) (node (node (lf 12416376969) (lf 1053954472319729740) (lf 12416376969) (lf 12416376969)) (node (lf 105015642742935) (lf 1116987273641623596) (lf 105015642742935) (lf 105015642742935)) (node (lf 745501) (lf 1103512759985618956) (lf 745501) (lf 745501)) (node (lf 3211553) (lf 6051225691885624573972) (lf 3211553) (lf 3211553))) (node (node (lf 10805829787) (lf 837755296490618908) (lf 10805829787) (lf 10805829787)) (node (lf 1581121) (lf 8043618185729653817398) (lf 1581121) (lf 1581121)) (node (lf 135805324288199) (lf 1103490772168654896) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408201) (lf 8560181045397803286550) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1188989884648439812) (lf 12214255627) (lf 7305793449980110340134) (lf 1188989884648439812)) (node (lf 58827831861283) (lf 109963377180726) (lf 58827831861283) (lf 58827831861283)) (node (lf 57729259970569) (lf 8412724209487914467392) (lf 57729259970569) (lf 57729259970569)) (node (lf 811059) (lf 7969741112153366380552) (lf 811059) (lf 811059))) (node (node (lf 1187977) (lf 900819990092513334) (lf 8781623064364780814404) (lf 1187977)) (node (lf 12819226791) (lf 136354475212896) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 1117019159478976596) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 8559982881516640485388) (lf 3162371) (lf 3162371))) (node (node (lf 972878684649324680) (lf 125351037157387) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1414164371814629418) (lf 100061195714612) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101272225) (lf 1103478675795738646) (lf 15101272225) (lf 15101272225)) (node (lf 3260715) (lf 6493992585651732906004) (lf 3260715) (lf 3260715))) (node (node (lf 87046201075363972919820304) (lf 7527109337371195686940) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7121298999747529801888) (lf 8412634131997808754742) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7047274597) (lf 1103500669115629636) (lf 7047274597) (lf 7047274597)) (node (lf 3375461) (lf 7969741122048971030554) (lf 3375461) (lf 3375461)))))))
set_option maxRecDepth 524288 in
private def p35002 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a0e0f080e4a50300d4226527f8452095a907d20f050d44ae04b912aa4fb01bc02980868e6f15e410040d18e6e034293dc495010d493608280e48edb1db4052474985ee0c6a3a1c81d0e851cd603380d100ce1cd44198749249a04fa93cc3e103f549de0479202a4eb1f4438d482b90561f1c3e283e6a4e701cc24885e108d149c626584f6a4df104c92751dda3ba0342936c2e5236d49ae0828730a4d3132c27c52678fa61f9642187e48e63025c17880e4898b0264262407d80ce034439888410e3601f400291b8a3bf03448ef81408fab03443988735108220cc38d87d500f6001c22b526580e60bcc072526183b6023493052638686471a930c10f24bf0d0c901525d8076029292dd2050ef9496607884e52495495e0688735240a01f292ac58709f51cee39d80d0a4a70a8418b525181ae038c18b524f8c5a12da926c33f04dd492e23c870780ce1c1a924c73101a146e68dc8260905f21144178680a48f123c27d524580ce00fc03c5243a40a1e4a920c0ef05be471a91fc067008211fc03d51c780ce47b43fe877504be004400291c6a3db019c391874d23d947768ee82648f6f20743db523da3c21d528e7c01701a2473c38147818ffa1e023e6c8330f9948ee11582d48fb71eec3ed523987da0c6a3acc7fd0eb11db63b680d0a46f016415e923584560942399c73301a148ce90e83e6a463481c0fd522f84521d5a908c05d242148b603380e9014201ec915d2050e5548a6087813e85030df4140482780e6209a911c0e32445489e04782808f3721143cd47ad908a1eb2912c06701de07540fd813f23c21d82911c0d70635488619191aa88c701d420a84628e5f1e043fe872ea43f0bcc18d521d90721f0290dc2f304dd209e17988268ff321143fc519b892213da3d5d19b0f5520e641d88388e731ce4068516f86460ce23bcc77922de0c3238cc3e30e321eaa90cc2170809485e1918336a42b180489351b381ee46ca909c73f10861c72908c22904a148061919200a41f03448e7877aa41b21043bc520b844e1744133520990661dc2903c761240b20cc38f51bd80d646f2901c06901a2477c0a35201866e46541c051ff908e1eaa8fec33723f746a435d51bd807a01e23cdc79b066d1ca642187288fff1a048de87fea3df023c035822723de0a0c8fcc76f23ef210c3bd51dda3ba1dc28ecc06b23dd291e0e981ab01a2028c3b6c73110821c9a387c9d713da091452347018eda1dd4380870f0e361f648ec51f58e6a0342383c0d10e621cd438087070e361f548ecd1d900f947ce41987d4a3e31dd43fe87d8a3df089c13051ed80f2000c09f51eb80a645428f4c0a123cf0c34394879190861e428f2c09901c9478e8ef80d08e171c2c06851e190661d228efc74923bb20cc39a470b8e161cda8edc4930be11e5e3878796a3b3001c22c51b3812607048d9474590821d128ebc069007e03bc8eac079236b03448da871a8eaf0bfc039834f04dd1d2e40e87568e171c2c3a5813ea387470c3b651d383b204fa8e8c8410ed91d4e42187528fa321043e851cf90861cca8e6c75d03f9472e06891b50eb9068e04a81a2a3931d2c40e8772a38f04fc03c91c58e8a470e420871aa3831d7c8dfc8430e7d46f6423882c84b7025c12d44c9813213228ddc70f0ee920564228814a3731dd4068870f0e71096e17d829a84a7094c00f825a834b02540d251b7844e097a0d2c11903491e3e18680d10f1e46d64208730a367015c05c51b180e60bfc413c22904dd1c5638a8826a35f008401a8250a277015489d47a9812a069238bc7170f5146568ca87aaa35b08cc11a8696a30f0e9c8c3518fa31e1eaa8d5c339235320dc8d3c8450f351c4e41c87130f820f8a8d2c30707c5468e35284550a39468635786990df60dcc364519fa2be00da38cc7190f79467602c8254a3371c643de83e4a3330f941a391978f7a1e8e42387a2a32b211c3cc51938d561bc28c8c05d04a9463e42388348fdf211c3f7518d872e0e6419882988f3b20ec3ce518b815a08540e5518984720bf414c5187842602b40e551858d0a44b28c1c2fb052d460617c8298a2ff10cc00b87c910821bfa8bec6f30d8d45ee00e8033088d45e67a582a9217908b6116822b073545de1cb839b012e08ac17d8298a2eb08ac15d8296a2e7107426051718132107426446cd8df21b328b7c8410f1d45b61d0839aa2d7035c2bb516980ea1a5c2f3846aa2cf1bdc8b2c3a50db5458e3eb9161903a1d2a232c4650bbf175c2ef8696a2bf08b41178696a2bb01d4231515b80ea1b14356846aa2b3045c286515783ca15da8aac6ad0d95454e0198138a2a301bc2518086a29f1a64366514d8d321aac364514b8b0613ea8a4c06f01fa021a8a3c06f093a021a8a2c10107f20c6a8a1c6ab0d621872260c099098145062c086daa27f1bf436d51378132105c89b513d80ea121c20a8464a27701bc07f849b010d44e6037849308c944de26984c0a26b124c2315133892613ea898c3a90db544be343912d874e1b6a895c2fd053544a61188296a24f1aec2d59125906e20064228800a247195c36d51218bda444288fc1170242072288ec4f101c9446e09081a0a2331a8c35e51178d7a19ec19b5115861219da889c329075e0dfa888c23105f209da62dd1110a5614b462d511198b214d463a510f86120aaa886c4550905) (ReplayFast.packedGroup 6 0x4c9299bc1e5266b040c0725333836602821dcc2e107c20ee2998c69b04ad4cbe02080f108fe01ea996c59b0c854cae17083e10e721dc41dc532981da133c02380a4a64f0104239932588b24c8e93a807aa6434c7c861847d21714c7e239847721794c7602780baa6370bdc3365319812a15bc072802503414c5e0f38119033d4c5632b84e2a627154488d531185ea0c5a987c0a1258207f2986c0fd228f01548a3530b87c2075c918530983ba0d0c09f52bb8c9a4aea252c053094a021a3d9c49f0f654c1e0828316a51f00fc03d45a38b464a3a982c5450aed178e2f185e90d2d1086210841f0d2d483e04782e706fa483a981d1c304c14c0617a92ff87da4bca97ec41b088d4bee25084faa4df0b2493752f98af213ea97bc223248a4bd68e1825ea5e7041418d52f18916119a977c1ab03f54bb634d8252a5d70fd436d52e980f64b9e91580a2a5cb193c3245197a32e0f8a971c5950b7d4b861d481cc86270bdc18952df85ee0c5a96ec5790aed4a0e0389282a5b70ba48fa52d98a8a063a96bc583043d4b560f883dca5a70df41738751241a4b440088286a5a30df40ed818a878b0f1407252cf85ea07c492652cd83e24af2905c2250506482c12452cb8b361922964c40d08ad4b1e32882d6a58b04440a752c383fa028c960c7290ebd4afe1b0835b0d2d4af618180e4a577165432452b98e821caa95bd20703f94ad63a8818c8e5f0a9c39752b38b661a5a958c56303f94abe191837ea55b485c8ca837ea5570cfc1ee52a981fe4542953c03b00f14a9627e927aa5470cdc8d387bf07c54a860a091c904cd4a7e0a091610e110b2e16682cb0db54806900812ea39b1f8c8e6529d8b4e092294dc57d09f54a6628b8130a47b050491e818ca52f04c494ac7430e114a2e11391d1241a097c143833f06f60f7293dc7110f310c2e1858812a4df138405e42d38ca20b42167c2d30db20b3a930c64f0db54976050922da45a1caa92dc0fb09be02f292cc7810505493e32882d48e5f011411280a10e5e0a0a39fc08f0546089439f5249a4b601ea20dc41b08321a5a920c079238a4a428a6c6f3229948b69028078a4171da43be51dd81da011415491dca3e3125493e51ef85421e423d9c6c30c490db68fb87b286cb0d94347836ca3d347c422c473580e61cd239fc2dd0e7d454e0109152a3bb022c8f4476d81161db28dcc06b2371475e03591dc948f03ac523446580ea11928adc09124b11c060368700908f07548eb440780d6101a140c08f05012116048924e90870244937484185d6498241dc06d241520ce045922c90631a648ad482d83aa4a2a414c07524f5207e03a924c903b0754920481981164972409c2e523dd204602e825080f3019c03c407f80ce01fa03dc06700f502060338080831702340c5425f80d6097a052c08b014902a604580a88507023c141418d811a06320c7c08d031d116e036845a88b301b422c40a181160282259c0910965115e036845688bf01b422f445d80da1172131c06b04c5099e035826684c301ac130426580d609920a3c069028d05060348140828701a40a1414580d2051209fc069027d12c604884b0896b024425a40a38116028a053c08b014d0a1e0478286896f024425b4285811e0a123f9c83b0fe51e9e41d87a6900720ec4014787908a1e1a382c8330e091da641987688e8320cc3a047e39082492237fc8410dfd1f1e42087e28f8b1f1c3e247a18f8e1e823c6c7c70f19203e4148818901b20a440647e190521f82402c82910091c4642387109013211c40947fd908e20223ddc7bb10211fde3dd87f68f9f1eec3e747fb8ffa207a3fac7fd101d141e40e85068fdb20743fa4763903a1d8a381c8430e051f2e42187ca8ecf210c3b3468190621a02388c82d0d0115b63fd856c8a0f1fb428340178e22005a386c70d002d1c2638480168e0b1c1400b47038e06005a37fc6ff002d48c60778067246149b6035926ca523043c8e9c06923a5486e0e99290a3d701cc90d5189812e46228c0c0972301460e04b9182a2fb1a648be46cd8d321b328aac69922a945d604b9174a26b01d489a513381fe44ca8a5c1032295030604980c0817b024c05e45c18d361702890c073224109be039826e8987026426144c78132131a13bc07304ed09ce039827284e301cc138427580e609d214fc097053d0a5e04b82968533025c14c429b812e0a6a894c09722510a7604b829c8d8b1a64362414f80e2053a05dc093017502e604980b8817f024c05f45bf8d3616fa2e3c69b0b8d170e34d85c28b8b1a6c2e2408780de021a363c6990d8d1b2e34c86ca8d931a64364511b812a446a0d0c0950341067e04a819e88cf01d4233446980ea11a28dec41d22b945260299148a22303fc8f5477980e6444239fc77905051c7e07981d3021606a401e91bd0e3a1c7c42188330e7e1d84098856103f94a4e32986daa46348c403c5291811a042c0d4818aa51f168401b52298f3e1e2e414878aa3db0ff436d865304a91e4617080f307c20c323bdc7910ef546de37e83a522451ee60ed806b068648a23dac58322ad11ae03a846a8eeb47b43b8c7fd0f711d663ac8774880f0bac0ed837d236e0efc3b888330f690ffe20386d307fd1fae3dd87ea8ea321043a8528d811603b4154804501414a2e084813ea5130414943c37106354a1604a81eb2499)) (q (ReplayFast.packedGroup 6 0x22a237dc6fb0d8d1fbe981807a8a3f1fbc28f48f9934615844bc48c78c2e16fa461c3ad0de122d647c812b10e122c61548f24910b034c27d48698a7e1b22431c21b0811215642a940710c615a44b5855f0ade259a433c099012e4aec049802f00362212431c86910ce218a442c64f1161219e2ad88578ade219a42ac565280e158443143fd9eea3d940d58ed487ef50141bb940b07ee22141fe88b510ae2152458c4e309d6112a42ac3290d46230c42a88b10a4e231a458c8b10256233619c888f8f4220fc35e485790f623342b088c287fb0e9477283fb07fa362442b802d111d0ff677280dd005a09bc1fc83ed1dce0ff4447d4032676223a1fec85127fa0ff2778c0930036025c016825705ad3b9e77283fb074a362634d86550db50ff66c48f0b06fa0ff2772c3a51ac7024c04b82d5059e19549f94d4f8b56257e402879e92170c8419c488f874a2206049809503990fde1fb888490f70e9c0498095207121be7b781ab1d99217e30588a487fb024c04a8ee51e150fdea0294070542026400d8097005a217c1fc83ef07fa21bc13d8ef11fee095499883f690df0374016826f012e02547d48ffb20060d0c44043fda80e086c1fe43f7a57621bc1fb80990036025c016825523da4aec2b5895e87fb0fdc1fe83ef07f20374016826f05420264049801b012e0944428890b111e0df46a792bb10f63c52485c5651215223e150801b005a094404980971f6e21ec34d86db0ca6223c04f8f1f1dce0d0c793485fa80e358c78b885f10a24ff46c4485f854203740698d4f062e217a6a7c27b1155217e7b1940d10be193c37b8d4e90bf217c0c389589ec7026404b80950aae1a4432586f70dde101278bc2a1003600b478b90431de209447fb4f1781ba0a840698093012e02547778f551fea0aa418b90009ac7024c04b809507ea358c78b94091de3024c04a82a705463bc278bc3e910a24ff478b8d889ac70fa41fa88510542006c01682511fee358c9fe8f1786fa3c2a78acf17054a413243dc87b048a2292783c58b0b55362604b8f631b1206ac0d78f729b133d8c04980971da206a47834d638126025c78a81ab2031353e04c80950db61a1c9fe855710a2226c0498095030e353c6b181b31b1150362ae889aa0870a847b35039842e072a7dbd0431f6e0d0c81c490584f618c242bc8570ad22412a05d40710e215a44bc54099dde0aa48004ff78126025c04a8eeb1fea0a947fb5407874e024c04a820f0395500e1d38093012e025416783f903953d5600d802d04a13b96a0183431eaa3e9c0d98ee4a80b036c015814ea807024c04a8fe71ec206cc7765401874a024c00d8097005a459c7f4d33105ad3d8e0498097012a3bbc7f481b31ec54ffe06e80d306354ce62729338a7e7006c01682568e2f0d1c38b86ba9e17024c04a8ef59e163bd27bbc6a327fd3c2e9f98f77035e3c2a77acef51fd94ffe1a386bd0e2f1c5c41f53fd8056006c09c53fb807601ec9158818a7f3083c20153f7812602549fac2110395236e09588da9ecf037406983169deb3d9c0d98ef4a7e706a40d58ed6a7e306bc78953ef85f208c413853eda47e4fae8e2813ea7d30bcc9ef53e780b602f29f2cadf159210b455c4237846e08e434b53e38da61b3c198869704720e6a9f0c08f05ba1ce29efc22904e14f769ba83a901754f6e272841308be499c25b53d9820a13e2978c41525e14f5e27384130ba2117a9eac10f23bd4f4e07680f31c354f4607c82b701794f3e0f48391033d4f3608093cb83c603929e4c101278f079407253c585e20c5a9e1c2f105664f061158296a77f078c17a83f107b9445e1f287bf0f82469c41c9116a77b182c2d793bba24a1aea2d6c58b0b594ee69d380e5012a0e6a9a6d34d0c614ede33993b58e2a20f29d9c03b054a20ca991d32308ad4ec6325864f09814ebe16e82df1e3d4eb631684b2a7571d2c39680a283170764087818aa75348ac050529980964a629d3c09705f603929d2d17122e6193c322521388fa145c909807aa74704240878ec8a427484c09853a1823e1ea28efc06923bd4e7e03085bb04ad4e760308036a73708941539226a73316749cbc6b50d2d1dee16e830d0ef6489a9cac2dd044a0a8c141539389d2172c22c539183ce04640a751e383aa478c0a2538f83d20e4417d83dca3070e448c1538d85920c7607c80bc862b0c7406c8314a7171e743e0538987820cac1ca5387816e073a9c2ca7b0c1629da9c1d2cf08111b3629f86cca70316242d5537f8df61b6a9bec113033d4dee07d84f8a6f30ddc3645377883a119a227c803102d11162228021089d4dd607d80bca6e702dc0cc81cca6e31a442e085bf00c21064223536f90121e129b6c28f22d94dae2ca8642a6d3085c20153678b3200da9acc8370d79267634d9292931f16642cb803692e34d644ce89710ade263a319c091011e18ca9b2c3a10db5487690e83e4a6c7085410480e4a6c30c24156535f8a0215324b8c55b12e14d761d683e4a6b70a3c32253598ac225c29abc16f03914d561478394a6a70c8c1c1535184560a629a7c091011e4d2a9a6c839102d4d2e2c58634a69301ac3ec91f3237647d40068260a68f024427387e2a68b00741285343882a12248ae4681901a1a029a0c1fb2582028299fc05b01754cf61be83bea677017412b52d782064b5a99cc41308f2) (ReplayFast.packedGroup 6 0x351c6a1846f1a81160642584cb0b06160423680e101aa01d4038806f00ca009c44b8ebb1c9239847378eb303aa01342388ec3114e1b6ca3786570c9e13847608317053238b42728e991c3603ac498876c914f01bc07080df0db2516471e8e9906ee221c18483e110e63ab41d0837507b9225e425858308da038403a806f112e397c757847b1d7a2314a2c9141114e3a5471ec3f525e5229e03a806f01c2037c1bb8375110e0c241f08873114e3aa2462c06f00ea038406a80270cae193c2708317053238a474a893110e5225e038806f08de391428d88969097009400c8027288e2044998884b22812106a29946908da1374a3a91411082009400c80271022212e1d4813890835174a3494532896132c26984df09ba11b4a3a88411096038406a8e3d063601d403788c49c7b51a4a2984dd08da51d48a08025003238f41d181389c7b137c8f1946908da51d426e94532282009400c856f02720ea4a3e4e178d561b12425c5830b02410c70b884b004e40644084e1780ea01bc8a083f5118b3a6c74a84751d312106236947509ba137c26984cb28a651a4a2585830b02517406f807500e601c403780270bf22314821884b22820fa41fa937d1d223a547398e991cb6390474b8e231c9e146c27280eb1081212e1ef830710960e9416c484ba3c601bc9e980e100ea01c40328027052e212c70b8e1b23ce39ac71e8e591cda07549d784e52395479e02291e701494ebe0ea82009c3701cc03782df05ba39c270bc06f27a601d4039807100ca38a470d8e2b1c2e4ebc0ea84e50f1d478e070806f004e0a8414b89311c3a0a8c71048c5804e51a42fc846d28ea137426f84d328a6512c2c180e100ea01c403792f3228251dc1d091e310e62314a3d82a91cd638f428d8e6ea7ab47ec48551e380ea01cc038806f00ca3a547398e991cb6390474b8e2303aa146c04884e501d6478c748838b0712393c74182e527a951dea34846d28ea1374a29944b2282038497980270bf2137c0378025003215bc09c83a9052e51f4a3b806f118a24c4a3d547d917e156c464547b80ea01c40378e2d1c52146c70b4931854a0aa473248c592620c2446254798cca1bc2a3bce231cce0a9c74154758052006434d844aa8e70a943b6547183320cac1cb543f8d6650faa37c0d509aa13da447c88f22dd51b601480190896194c22352b7a56e4912a35c837234e242aa34c46d287201c4037857d0b0605eaa33c0d509ed51963888834a8c705eca25c57d2895518635885faa8bf1f5c8f9916123ea002c0a0545d8af2514aa2dc5930b81516631386250b261712229c45304c1291e0468a4686831f943b7424b84460b7c01f80ef103a01e41a0871b0e3a0ce48e88767049609842c485a8a8af0bac93145f98b764cea2fac5f90d1617d2a29c46d2871513ea27848108ee435aa27d0d508f2437205cc1c501714ae60d992b89fe3513c7f881af1e1d513e0d981a91df1513625e8642a3c70d0c17591e2a89711b443b8542a443104c2584e318f3620da717d2210d7d386670c8e311c2a06ac7174e199c32386c0d78e4a9c3306cc0d48e18a89309142d752b981464ae40985325802a0014992517d8d5645f2a22c3a3288950f6020807b264f10d4951c7cb0e39468e27e91a28df71abc1b986fa8d931abc1ba86f30d9147b619092a2914f0e841ee48a1881a4c9a43bd44b10ed21f693d833690ef51241ba86ab287a1bcc36285fd289a1a64a1c846d0c361864a2980d500e201bc44e887d10ee229c450832109f251548f68e49289e0d0c3778eaca8ab4e04a28c95f066d47b6265887d1142038406f807500e200fc8f6807f10e61c7432b87cb28a23f741a190e526ca0f72a28c5890ba219c441188010b521034a2854538032009c12b80d501c20c6c236807500e601bc73f9083207e41a424c84f9007e03c484084cb00f62274206871d0f9651462b08432a89f01d40378ec50ba23aeaa26c3772891512e44b889d0a462242a24d43d2299511e00c80270ca6195c12c538787524e1aa22c1990391510e07080d5063551061e3839f080950fe039807107a60cac1b7543d8a8250e2a1dc5930bed50e606a84fa9fd31b5c7f443b983ae0ee2a1bc2df23711c063808260a33307640ed9198a86b1a4434a823aa8670caca18c3a1072d50be206846f08ad50b6111942b85da0982a14c459019e0982a13c59b0c9550962f093dea8471364a10c4170981507e35986f0a83b0b8c07691f4a83715443d45419a35a09baa0bc3a30db550560ec810f028d504e2128696a823154c8b9540f85ca099aa06c05f0899502e08e814ea81307740a3540781ea021a185c5d1012218b4113830b2371500e02e85c4a7fb487435f537d837a4df29c4c0e526c603ec981c3a92597072c0e781130f5148661cf9388a3db22841228876a35301cc138802d01c9459641b88010b51410e1cf86daa0731a7c35c50198dfa4592801c46b094d40062178ffb8b1616a27fbc42d0c1e16a219dc60b1fee20142d586790cfe1aec8d4833a9fef1e7c41e833b0cf61aea7fac6d90da248627dbc1e3274d3ea636c81cb0392015c05e4f75897a138a463c593118d3dce2ca828b0c893d9632e858d0c5d3d8e1d48657016e0b52793c43b088200da78bc099012e4b2a78ace7520e211cc8394f0ba0c241d4316907a9dcf200c4124ee58c0a))) (q (q (ReplayFast.packedGroup 6 0x181456152bd958232de3088b04956f10c42178ab6996b17fc306860b196d32ce65a86051965448e01d9122a5730484a0d525d80de03d495e522da39205128f3c04f0946501a8f1c22305d6097a8ecc0f5263909561158254a3971a5c20d91ab8b3e00da8c0c39f073545d62ed8466a2cb08c48c0512381d2497287cc64f0b4212ec32149ad935a26fc12289aea1e700f4078807886c717d42f88363029d435686a8c6d0a4e321286ac5230a5631ca862c28f05a1421610783a70dee100a83ec2f304e141a634f858922ca1aea81fd4650d75409e2e8942a9cb706cc72d501f8e3601e270dc0431c35402e11194369fff1c4c35f4fe1a37609827ecc57d26093f5e2a981a09f870e248ba4fbda5ba07f27d8c1d501e6477a7d6c2510b893d2e19f938e9e4703ac9a04f138a1a1a5a774c1b303523bf2760c4d309ed3af6038817e9d6b134c2234e9788da452a72dc2a90141006672d80189cdb0c241f34e5b8b06514a72cc47f1bf9393e0ee9456803301c400c806f024a518a71ec1b31c79392604782270e0538f607580a29c3706cc961493180e205ea462c04301d64ae22c2c5850db5229e35f93b50ce120761a1881c90e70aa405245f98b0e50e22c0c5930b7d120e41e86be88a7510c1fdc3fb25d50fd613d911287d30e8c0d0438d8d421af21c5d1ab0d750c2e07882df0fc6477c38d800300f10ad623a847b1d5d092e12590f3090243d2125c47d08fe441205cc47308f211dc87e4019a8a6512c2c0824b003211b4239847707ea1bd4038806f017251b436d85830302038471e40b987ea038406a90cf25e6393c27b4019a8a6512c2c0824b056a11dc23980e101be01cc0388583003240bc8678fd921024c7c07781d5103a0b7c931833f21c20fa41ee86ef07160e2487f9015213a13a42e8808d00cb089c8dc4019a8a6512c2c0824b08ee0ad42c1847901c2037c03a807300e20064a279037210e3f8486580ef03aa207416f9263067e43b41f483dd0ade1bbc1c491372216429488484e906150066a349453289616041258477056a160c0398071004e00647d88fcb1f8617e416f8fbd00ca02e477482a910e50196038847700e63f0c11180ef01be01941d0937d1f5a02340e992450e36474422987e2803351a4a29944b0b02092c23b858328ba11b406f807300520064013848320d2409c2fc80ef03aa414c01f8223248a1c6c38e8721241a1d9c3b181fd04020f7c1c682a1074209249be85a5201a11240d584df1e710e360d3807320d202e41d58f3906f606ac806838d211e221e172939a890751a4a29944b0b02092c23b858328ba01cc01380f10906407c2fc81d5207e00fc03c87210ec607f410083df07c241f444383a1071602e47ff81ab1e45221e07080df00e64df41ee8fff067e4902241c581049611dca2594691262132c269888709be0a84453848301223d42443d46910e62314443493188da519a453c2df08ee009c26584d309063c4c7a885f909ca211c78d448381e200ec49842b588da11cc23b83f50dea0ad21fad4751bfd0ad623b847308da038406a807300e2019401386db28da3f64840931f0b0651bc07882df205e13dc87c81d50996195c32784e109ca0a647a58e492139092ea3494532896160437a846d00ea01cc0388583114e43547ee90832066381407781d50496441423f90f328da1b6c15a90c305be498c87286ef0cde441a15ac075004e0fd4241905d007e01d4039908301c2035403c871b0e3a47443b3831904460a8415a8249213e180c408c2e523b1120e161881084971604a258075114e514c2c1903301de517412590f3008201e403880751fba160c81981d501de01cc84180e101be035403280290e361c843b181fd0402069c1ef92f321860b7c1f090e50dde15bc98c9107202e4d1c0d591011e9a135c260424b8bfa512c0388075114e3f74a2994690b02160c81981d501de01cc841945d01c2009c21485f9090641743ef92451002469c390876304020f7c979824b2185229ea29944b0b0601c403781810b02120423e94532896160c37a846d00ea01c445390351fbe43d470380ef03aa386ca3686db00e201d47ef8073210a3964a2b90e69cb30fa470b83789c3701c403a8fdf00e6421419f881d218a038406a9286914f160423e945328d2512c2c186f528ba11b407080d500ea13dc453902d1bfa386c99092f31c9f0fd489183169c3701d40388fd703aa03bc6fe807320fe035427b881d067e0d0c86f8e1b07be0fa410086db0ec2138490292a71e91386e03a807320fe0b7c6fe80d509ee132c07080df00ca009c1ee86ef21ee386c36d946f0cae193c27090f105323d2427390991c9300eca394e1b80ea0e841c480b910e642641528f48914f035423684f70996514ca3485810b061bd401394750bf2137426f86db114e231470d83a910e6221e1848886925b0c244964e1ba8d2009400c8138926348b440c48c5804a00641d38138914f1b6c06f807500e601c4453904307d20fd49be90b520ce3f248128f3520160d0c077803b2481229e03a9443204a3cd482880ef0076491438e87291032028c15082a7034e06ac84683ab071a402a2c0d453289601c40378583030211b406a858109ed212e75e846f1d6921062378e948b03514ca34944b1082212c2c040b981aa006405c489787ba3aa2425c07500de) (ReplayFast.packedGroup 6 0x127ca78548f8ca650e4a474cb199621494689548f9f5a0a46a9f865307465554a47809301661a3c3708291072955ae1d1818102f2127c0dd85bf0d265492a47c6532aaa55ac04980b32a8e557a294cce50a52327a148d48f01c20a44aaf556b87461a4434a850d0b8a06548bb4fad806a00842cb8facaad3163432e8630aacf038414c556583c60722535c61114d52e863088ba0aac70e5c1cc80972ab5558604a80970731557e1d1955b006e55760ca9524aab70cc41998036aab30bac97b554f87320e5c04b868f2a9d555e1848b7caaab1324271555385e20a62aa8c68f2a99553e37b83c7231a0e64aa6c2fd0de1523635086a318214f8e0cc83a32a7e12e436f86e727c652348c6554b8da21bc28c4c39523121a5a8e0c131238207f2aa4c4170985551e34d83310b321a5aaa2c213080954361e0950caa8745742fb554181c607c48c654a98ca652a2a9fc69b0ca6505aa9ecce70aba32faa96c6af06560e8ca9654eba9d60392a9dc32b07a60e5a9dec32b07a60e5219dc245277a146419d5539861218449d755378cb619caa96c39522ca54b2a9ac5610ab233b2a99cd1919e9472e35891caaa6309148f6479ba24e20dc33f879aa77b091430593bd289254be33d9450aa5b0dd4a27552b848a2972a94cb7129ce306aa93d165072954961cd839705f60a62a91d52313d6157c5e355238ab215944f4552186422332a8fc24514b554761d68398aa371a4c1ca5519a24a1ae2a8bc125121553cea7985ac99d70cac1e78394998733ac2ae8cc2aa2b1a6419586af0d2d544e3ce94e4a91f523c14c55118d1e17daa87cc030ab23012a86c371289d542e5aa855916ad54262808b52aa0f541c2ac855f1459541e673856514551c4e38986baa7774eec7fd5505860e53a2a81c50119c9540627e8d0a94a309145284a3d8ad228f2a7fc55b0ace33325d4c55b0ace2ea2a47c599291d34662ad85611a3128f62ad8561147953f613785f6a9f70c844179358a9f3156c2b08bc69997156c2b38561199553de34186850be1182622a86090a5a53da952c321254927ee2b089faa9ef1af441e880d0ba54d760f9935ca42b09142c4869f24291a9e19086a70e214d9e2e385c108864d9a8d2c3ad234953d6a728c0aa96b52d467854f392be0cf21b5c6b506d5328e2938533194553c634985be8aab155434b54ef848a38c67189118a9db1af441b8801234e16b428c833ca9d702b4a5754e983e60f9a800c60f2001539e12294e586420cdaa09c4232825343629385311a19538e34386daa9c30e7c19583c1072d288e51194e1143a158c51654e18aca15ac65f4a238ace15842b48a22a9bf016405d54dd98be15ac50454db8a5628a2a6cc52b1975535e2938bc0a9ab03ec05d54d3875a0f8aa68c32b2731533e20e84c29473149c51c54cda2da0e540f481a09c630c84718444f8c1a113a5f1d16f06720c845f14803902e200c7fd494f8032253aa65d4590b8d5326178829ea98f00cc26454ab81c652aaa62c0ff010d530e3d6818526a5530601887a8a97f156463654bd824a0ce2a5dc4ed01c952e634c86f90db552de18383e6a46748cc35e54b58a56337aa59c809104152c610280e4a95f040c0e5503f8b1a1a7c81f54ad847208ac2e054ab853e00d42644ca78a4e14cc6534caf8a6214cc65750398c0a40e2a54c43f118d529e0f381190341529608184faa94738c435f54a18c1619caa4fc8370d75160630a8580a93b14ac29a8c92889f162c2279000a7174e2c1f3549b8042095aa4cc6830db5525e9928180a92b009c070829ea9270c4416c537f8d324dfa8cad353232a485a227c44f0c69524622a85d2a91f08ac2e2510d8a4a4432a46c0e1006d522e21f85c4a9131e8419c546ba8d64462a43d21d22315216221824f0b89237e00c88dea9070bc418d494180322502a40c60d200151fe11882f9053d51f624885fb0c3d32a629785310a4632a2a3dc1df043d51562ff9454a61f03ac987547783de053a907c1db241d41a630090689cb703cc72d4e1b81d6386a7f4c6d51fd15076045941ca85703bc0fe533d85ce4cf292ec69328554316049925c9c9319448624873808a21ca125c06b1c9102e605c824aa8eb041427b53cd85ea4f32999c04326654dce1d1937285030b9c140484389ca210a41dc2e9107520ce01d8832a83708cca0d547383d63f5a71ec0431c7951be17b91449ee719447b953dd81f64f7296bc1e525ad49be07d926e905b01a4416482981fa20a240cc0e91031511e37b9446a6d719349b552b983d64ae27e1c2fb1f85385e3798e16a80f013ca03531383d64c4a8c4c63d2311464e3799192a2530be4894422d845a4672a36c5d10e0151a6046808f26a5519e17e80e4a8c70914157545da8ba233c32688d2a8bb195432889a6a8a708a4137544f86560d9aa25c3c70de1511e1e4941ea8870bcc13a53238062007412b47d58faa00040079322a8570e5c1ce83a12311506e1a58272a81f08a413953f18b2a19342e053d3819e11729d8d3b10c894ebe33b93b50d7d4e6e0788700a6fb471403d5341881a116a992d2c503054c7e1518790a63b0bf431f866c8e034c943805319844e503a7f9c05d027128862ad8a2098a7182c3028c52944315a42b38a209dd33ba49f88ff2996f183465b4d2b8c1a181c3088d2aa60b1ad42c985f0a5d7)) (q (ReplayFast.packedGroup 6 0x54ac68c855b16fa1a846814b6396c62ddc6888c21048a149c7184b63a91a162c5be824516c62c9c29384fd29f52df6a7685130a2a53ca496c8e7066224041d1892d2a760664a7c492d8662239c4808bc109fa21dc29386a117aa162c58b8b83223220dc2b392a5105e24b45d5487786620e8c6948b791a262f5c1228877184654ec0cc8d1a920333d467b8b57176a240466e4b4d984e2df4aab8321048a47b4a998336925b0c7ca7548e78ac20cc486a957d11ce1564aaf95352a16336c480c2450b16182c350912691cf0cc486a957d07460664a9d8b4d29d61a542ab80990972563cacd8ca311ce24041d688bf125a54c25a6cb4d239553ae0cc94eaaafb0e8c5af8bbd048a554c1849544aaa70664a785545aa7630348f694e52a670eb43cf83990f1609e415550d598e631a45c98b3518e24354350951d848a182ca5ec6b9231b44947834ebdaa8a03926a7c24510ed349e6a78e1690ef0c842c584fd24f50cc61988ebd052233c443b83311d7a0a4468bc55b1a2d268634c951c86633af4ace953306620e8caa943319d7a56746418b7707460c241988bd5048a2684a5e8c21064247b4a2a83ad1a4e464c335918d032215da198c3310d320a44a8ec3a30de655f2198cebd2b3a320c75e959d16ee0e8c184819917aa0914a5e94eb18420cc4a8e91ecaa4f0caca93944eab4b201c40087c51046568e1f1956d0ce521f6122832110f955761d180312ab9568612283210a0249ee354927b29c9567675e858b10ee52f4ace95a116d3156c5b455a19d7a162c43b94bd2b3a4a96a7c855b048a340c60a94e50d524a92acecce7176a3374602959d0a02567e354832124f502ce05981ceab3b2d5ca738c04ab3706641d184b92b1e556a43bc69905220e8c37986db10ee1962a89c2452a255666122957eab2f162441755958b1618c23c6c78d1e0d51261229449055e1e363c68806ab27158452b55918ac22edaac7c13701660732ac6c5610ab233a2ac5c55914b521de3798699282e0e8c0cc94eb0d2a0cc42ab83990132136c2ba83d5039621dc10680e492bf53944af8f06ab0b0c84abbc2452ae35144783482b905619daaa8c309222a55c41f14ee79dce19daa9bd53723250cc6198838f2aed3af6aa895850332158475e55858de61a64ac29416ab1315845dd5585ab0a562406d8576ab130e8cac480e30aed56268c683d70aed561e0aa815b03915616a75869509aa155aa75c3a3236654941cd8397004e0bec1eb94eaab0701d40725551aaa215841488563198155462b08563198a158c2b0858b2396332c0cc94bd07462fe45a48321048a55446a7c3370bfa353aa7ac24529e95606a738b48aaff0c84a2a557d8cb21b6aabcd525073600c4abc557b884211aaabcc0350a1a08daabbd19305fa0a62abac5412ae7186c70b55718e2a1f0a882c455220955be35886f0aadb196c1d69192aad70c24553556786122aaa5e3cbc72abf15842ac8bb2978f2ed42ad8bc6aaa706646645551a2fa4d5c70b554faa7a551e02d81ccaa733c9c2df552d861219caa74c031006a1432a1fc4410b850a46148943f1c2e45f4379953f0746332c0cc935782ea4d5aa1fc6f30c3650faa5ec3d32a5950fea9f84f29f5b00d4a1f496986122ab2148cfad052225a48e5c5610ac62e927d6c29112d22ed42b38baa992f3eb464b4969aa8e0e8c0cc896919930f1caa7496992d233241488fad8ac2158c6634cc992d20a4464bccf70ace33624b4d54703320a441d1953b12d215845a6cb4d0a56158c65d4b4d83320e8c2b18b4918be2fe418483210d4623324b4c2910746551c0cc953b12d2159ca468b4d18c633245fe83090a4e0c8446649698746551c0cc953b0522325c8e5896912d62d5c6368c0506120c8436f8fad0da252f41cc83972aa24632a5ec19907460eb41ea83e301ca1efc10691a7297a07227d6c3a30d361b6caa986e7026e558c21d8fac919b1af4466883f024a1f14a7481c8992f14a464b85612a71325ea4686bd107a1c5464b8567169a3244aaf8c62992f325c5ab8c6d2abf184488a5553aa7a073402c805b0b8954e6a3285630a6a2d24a9c8c5eaa8f0a4466555418456554aa47c5930b85332e665948eaa7b07240e680f7017952b600f8035088d527690c91650d665432a47d53d0ac6156465e53978d36164c9cb54659916158c64b543986121c4a4a5c01912954d369a686baa0731a7c2c694652071500e611852f17ed4f8e19086a30689472e34985992a49346e2b08d1a9d7b2b6c2ac8adc99470e8c1cb839919460cc4a474ca9980a14cc5fa4c798ac2156c63c46e1a80e05e2148d53f0ca60e8c14881990dce0e5c1cc86950d260ccc04b855727c602cc221940303991b7e06d9540852354fc329869b052210f421f84430dbe456444294392ab6557c3708031295a472c31246df852210fca1c86df07462204a9f86f70522110c21e955f287e1acc1bc46e18746556caaf83950dc250fa36fc291087e150c36f806f1d791b7e1d1843d08862204a9f955f0dbe50fa651c0950046558a294cca3195252742944d1b8ab6346aa1fc0310a1a551a658d55b0729328ea1f8ca3196153c62ac8ceea91f559caaf543f99ba33dc2968c96a36702540169524852354fc32986f7291e3eb4148943f0ca601c403780271f5a55541bc83a32ad646cc0dc817f2a4a) (q (ReplayFast.packedGroup 6 0x3941eb85ac91ff1a6c1e2c65122cd0f0e1e183c48b5b06441cc44db8b5a0a4427782910dfa085c1d183c709b6101434792df0de1237e17b86f08b5b16b41d1832b23660a4437a93bd07a6507c86a82fd132516b62d6833b052213ac41088cd0ade1b7c2ad88df0c1e14b45d895851801237e6498b9a919b22ec2998527168122ee5a9852d167d20866538c9d0a5a338a3decc570a5a31a236fc6df0a66149c65046df99b614b464a45ad86760a442d686df16be2d9c2928b468dbf16b4148833b0a4213ac45d82911c2e0e8c36f45ad87461ef441085ad17b632245a68199231516b614884eb1042309c2ad85ac90430e8c5de8c73048a0c24aa2819911991ef6148833b0a420e8c70b84eb0f7a253c36fd3f70dbe328c31083d50cd6464a3dec33b0a420a4470b85fd09d61ef446f8c19063e15bcabb882091bf237c00c88ff1a9e251a3dec58b067614841488e170bfa13ac4a08c19063e15bcabb87bd1765306635586990746309c60c8ce72af13066613955d074646cc148868d19ba55e25a1c58b1fed22ee00c88ba919309e4464494b8332155a464c4a90c6922fe213955a8c5f162c31744db917e0a4219dc29106760e8c464868f042e136c37e83c7080a1bc4183865b129620f438a94a091930a4419d88bf90f61bf410b83a321aa0f1c1ca840505e20a64013924c8677136c19d832b1686309c4648bbb0ab622fa5ddc55b17752efe2ad856717f52d0e5a1833b06560c7c26d8c271832156c5df4c199832156c2c58b250c161a8c5b1850f277530663059576977f162c5c0860b0d4644649dd88370a1e20ba5a1c4db06760cac5a1858b052215bc5df8b5516222c846888b62977f182c18493ae96c3156c2b38cd096872e4c59a94ef17c9232660c8bcc917f2d74a778c0a8677309c26d8b43117e23242ad8bcd06762dba464c60b21aa162c2ad856716c22c544648b4b0d7e20dc4008ffb0a1e2d8c6928b2496c3162c30583091956156c30582910dea2efc35086b9107a20fc38a87c50ce6196c32e8b61179522fe30588bf17762d7412294a30cfe2df245fc58b18fa2d54588855d169222fc86a8d1116c634945904c7d8b16182c1848c7d195709145be4c7d85221bd45d886a10d7220f441f87150f8a19cc32d865d17722d8635894d30de12d0e26d860b184e2d842ad8b9518fa2d0c59b4b618c162e4c6388b351687091443e49a18d6a17ca4a5c60b0d7d136e4a584db06560a442b789a1119a462c4d088cd0b16156c68584fd1a3123366728b5f1a0230346778501119926865e7855b1779136e4d084db05220cac347856f1a2613ac5a18b610ab631f45b78cab048a0c24217860d2b4a16ba5b0c55b17992d0e6388c9d16ba2eec60583090c1a0914a7a91ed0f3e0eb438a953689b70a443478d1309b520862ad918c89b7136c148832b063e15bc275855b0b16349c5b08b2510422d0a693d18d0b16091429f8d26a31b162c5df8b81173e208627e86a90ffe520226dc29106561a3c18f84db1042295a8bcc65d292120862c586f9231a14fc36285fd22f21ef65d88b9316fe0c2428086a90e221ef441095a29927162c64995a117e146362c58c0317660914693895f0a76183464a5179848a349a26dc291074652e434a81990aae136c9fa4b71a2f2416a2d6cb71179e306c6568245064210bc2d646df8746064436f518b8ab6347a8c4c6ad2311334e1e783d119a5462637c853b224f18643624d138df214fc9bc4cd3874646cc14881992a4a462c663c02701c9252e613894b134225d64ba855b0aba331a4baccef0ace334a4a5c94b12e9264e14c8027194525d64c9855b1a0643544ba8bbc9327309c6778d0b09fa347c2c5899321aa349468c8bce9297309c148955d074646cc34c86ab2af2337467384eb1296156c4a04ce787460a4437a86990d56339c1ea8d12919b162c46650d587460f5c0c8839692eb33945af89751a0234942c588cd1819349614886f5074646cc9de83d3283e0bf46514d199836567ca944d1383220e8c8d98ca305212d1e2758b469a2313fca844d0389fe540a673d1890de133760c886f507461a342868029194633261ea954d0729328e27780e4984f15bc1484c218ac233ea60ccc1929de2dba60ad52f0b552eae2ce91aa96fb120c2d54b738ac22b6a28fc51f106916b6a2885ac919b0914190927a90ef0f4c359952686631a843518c0e85230a441d1887716fa33c41988cc90332345a198c87705222df46788d17066221dc5be829119e22f4463f8b7307460664a9d8d0d291a233460e4b7d852221dc1d18b7d19920664ac64b7d866221dc1488561074631bc5ac958d033254ec66f8c070d4214ac5db88cd86420c24466433190ee0cc41488b779a4a158467e478d8f1a443a473c60b2871120e402848290fb463435f487790fa0e8c43b8cc90332239c5bb855b1a052dde43b949d11ce0e8c664819910fa2ddc29384fd16fa2eac5e0c55b18292eae5b1858b1a312df64738a7496ef0cc468d487d874621dc664819911ce52741988cf519ee2d5c66e8ce7180a162ca46850110fa2ed2473c56111cd2d8e35194fa925b09e432d86309203139c25848e790ee0e8c664819911ce557c49689012a6924b62ac8cda92031a84295951d0ab22d52473c3a319920cc4aa9487791ce0cc41d1890110ee24b45b1953b0332) (ReplayFast.packedGroup 6 0x54622aac55507353fae328828f07320e54349811f28e61922779d5e11fd63bcaaf3d3950cba2042af2c6530b8d578e04b82fd266957860d98ef2abbf06cc0d48eecabbb0bac1324c578d1a315aa36c4e928d9576e1fc8748a64f010420784cf264e5766074807aabab0bf414f4fefa2260ebc38c4fa58b9e17447d24f0d9fde06bc0d48f0c9fdf3bdc0d98fee9ed73dac76d4f619ec23b3a46dc8db12353df68ae8f7b8042021a7bccedf1eda06ac7be4f699ed206ac7bc4f6b9ef606ac7b54f7189d257527b0cf6103563dc2aebced91d9e3b6c27482232bab103423791e89de73c240d48ef2aba707bc2618033029d3fae0d78feaaba32c0458285ff1611573e5828a7b048a2992960d3b50ced2c0630586051601080e07581b31c7a4b0410141ff83fe1e563b18794ab9b00ec05055cb821e0502ae4c4771e35571e1d381caab8b08dc14b550783aa541aae1c2310bba09c2ad0c5bb2b41490e921830c9f57075c7d555c18826139422c55bf81ae13da1c0c329070156f60f5819eab77023c0468eee8b6f16dcad0477b844a0a8c3bd473f9da63b3439f8ed0983300d40198c18ab73088c13055b780a6095c12895b58caa16faad9c3a90ca252e2ad8c0ff094613eaad7c5930c2a1702ad6c23105f209baad5c41d08d556a62498086ab4f4d2422c800f801e00548dc55378c9a54da1a4c06900d60d22ad1c4bd0aad305618082748f371e6c33c8c148f371e6c35d55a180c20962340c6810ba5567e3d09216ab3b17b425355038b16201440795030b554dee26b937aab371be429d86c4a7370b7c9cd44b183be025499a40a788261394036809103b21cec39987eb23ee1ca42589227030e029aac7c6570629495e0339256aafb025c04982cf10e9500e01e810b035203bc0c6940300f555e6a0d846b2af600d41aa827282671d1c8df8132aabf03fc03781f101c9557604b82f901c9555e272841308ad4ba62438462853711f426792e884730a6c14b82390c85554e08c9472a42700f490943eb87e60fac36d554d881a11bc28b8432aa8b03ec26b80bb00421302a9bc5950c895476a8e87beaa6b03c403d55338d42223a9bec0ef105a00f49be55318b364d6aa97c4e9044647a2a94c63f098554763d6951caa4f04ac485551d86460e02a84c6290cd9541e07781fb240e01ea44ec56111394ed69da86ba9d3f39d42e88e9e868b0ca41d78344aa07565411e827905a14d561d09354aa034d6c147951aa6b719449ad54fb8bda317272dc0431cb54cf60ed933ca9f302dc98a4a3d947a541aa42c657290943160f890c49c930e84724487381da21ca7bac64f1ee953d62489474a66703ac99953798caa4de2434c6af0df20dd44345169884245a2385c0690e1546660e99198a657075c995528b85ca4a2aa2fc06928bd53ce28b8436a3d317448f49026a9df1dcc39094ed80f20014130538ba71645baa75c311061e0392a69c05f25f95306358866b0de152c632d8670a943017c22353598d424d629e4c1e306064cd290ec6f105fa33241cc811f03413fd690e86ba99eb0bdc9e44caf879a0f2c0724c9d8dea0f2c37882f71fe914d66578c9d0a6a33d2a4ec2d905ae0c3c14f54938156524aa48c645225217eaa46d1b3062d5206049809909c53ace04a80990aad339e05c8eb319ce3b0aa32c68d0d1e048a92dc0f50179318692d8c610ace31aa4acc55b0ace2562a28c5c70b82165c22354398d261a2c1b454038ea61c729fac5eb0d2d4f661d38217039d3246a3285610ace3242613c6b50bed2fde5fb8c26a6f3166412685c0a68b065c09a81cca56f0cbc3d449058b1a241262cc27b05551ef63de85270a663162952d0571e820a9c84a527b97522ecc2ae8ba4a4b7156c2ae8c5e94db159c536520f85460f8a829c095012e0e6a820c6d3039d22c684488b120813ce6a608296995702646554f2d83e20e5a78dcf1b211e3ce415390529e373c6c15182a91e593c6e78d82a5208d2a5654a8567152d2ce659a8561167147b6178829aa3670bc417b8644a35709ec1bf4ca78b2a1704653918d80c216fa8c5c22b05393fde0f487a89a9f00c49a24cab882e00da61accab186a14cc6224cab8a6232aa693c1090281349617d829e9a3318b41414ca9884613025fbcca90a6a2fda45fc6950d2622fa689c0ef03a64ada688c36702c60dba681c2ff04e1339e2388eba99cb340ca808cee97ef2fc45fa853117ed338e346954299bb1ad463e869699a300f403d4809901218c2655c53518652d165a28531167d329e2ca8649246a170263ec32d18f9328602d925a992707bc0c04c89829205ea63ec32f006d222600c888898bb0c04138430b80d60c2a62dc37921b908160e781cd040a1ea262bc69506cd309ea018c0c8a5f316c62e8c730a5e321260cc33508351f5603687d497b7064c2ab4115822a045c34b4b4d8a821b125a3c1210d2d083610694b096833b0c4198f5295030dd41b34993844e483a4a7c0ab0395251e1d791ec91ff29b42b38a6e8b5b2a0c2b38a8080530ea42ca8651051e191401481990dde0e62014c02911fe1654328828f0c92026432283a9016e52147b184bb05ae0bdc126831b01aa040401b8195039500a632883a90d3645043288595051e19242608029075216b405593d905a9250637586968b5b1654328828f0c8a192404c83a90cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x259a428c96f10a2226a43ad1cb11e12146428895310e925ae4b585270a6225f24b5c9630a5625aa428c9810422008c30888511dc9260642f802292b3184401149538046452c4a9948109d610fc4ac85610c16266a4a9c6d9110215bc06d80d310aa087a4a2c52711d92146428856b0ad22514a54895292df024c04a81c710a215a444a49598046182c4b749559dca008a49cd119231e444a47bcee91ef123d648b953312a92386011860b0c22181447a88e1295223da491c0230c1624e247cc0230c16248a468c95912ce15744a948a98046182c4684023804622a447c454185ce1c2a011c02f004615048ae4949812600ac00d80950272059c0e545418bfa150470b48a9804600bc454915d231211aa49dc39f20a5249e3288f16921f195c89848a98ade265c2ad8978914b026404b942690131a3c34985f08f0b316413d88090f09221e13d8fee8047008c44388ac90df21bc7af48979e063f940d78f6e813b17f404e4887910e229444b8851012602542fe86ab1c2e1bcc5a68175111611e41b64897912e22962fe816f1c2d225e04980950bfa071c0ba8e16910f17f48be488590ea21c6329887090eb034c27c4871910a10fca40484d8656414a3adc097012a0cac8b6427f835e3c12011c0230bfa22b404ec37522f9008e42a93ff004609fc04e436d9fe23daa13fc0d30036021caba88ac813b008c04e881b04fe024c04b8655114909fe00d802d04a221d413ec093012e029e44380a71c3a0a8c71140a7854a0a9c733409d804658e404c80930112025c04a85fd10aa0db44a4884d121e26ac49d88710eb650144938897075e39447428e251d563a44721827d04f609fc07684e50826076408780a701a2473c257874b013a06323add63901ba025c04a83990eb61b6445448719276243c06e8097005a02544d482771302249c1ce83990d2a0e8c75988710abe265a4c0c897075e173c73b49498046037401685fd0d5625242c994fc9293464cb1c80dd0cd9225e04b80951d12225c72a48a9a8a6516a011c36d004522961d082d49037037406d881a86db0db4456481b90aa0f723adc5f5012e02541ce925d2a210db62fe836c8c073b342d38ed886db385c0bb917c8047180c45280231152172c2e7833f01ba024c00d8097005a025413882571cc639c47268e1f1d02089415386ef1cee4cf41b682808c07229401180dd005a09dc04c80970c061d6c7388e7d2c923a0427284130b960ba433189a5103647cc30684588c07180c3adc5cf1151180e454802b01b6037401682770c06053c71f460381ba00b413b80991cfa104c27280931c3e025472680971ce201b406d8089021e07643778e7705ce0df4301851b1cfe15f42bb8545031e1d6c3a587eb01a212dc0768629263639ca301c0951c9a076408780991cfa180c23691812aad180e4a4860313015926738862d1d0157ce0d581fca3031f5c8b081409d07025c04a83a1073139961cf8398914b22b42fe8e170de61ac406985fd169a14fc27d48879c4239941548e828df71ac42cd95f2804717f445286fb012a395404b8e891a86037406986b1110e1b8c3778ea900460df436c892720864d9449d831911aa0c2474a489786fa3aa2011c0951caa025c7448023005e006c754956306fa249a443c0971d12026475c8ebf0be218b42cd89aa8df717f48be809301ba034c00d8097005a17f444386fb04ae39ac44b831b059d225e0498e29012e3a241538874910f1ab42e480dd012e00b404a85fd04de17dc349888723020fda443c0dd005a09bc73d801b2c92025c744888723f22042443c0971d12089c04a8e55012638a406e80db054e221c140837b112d229645485ff1149592612b8e6aa6cf194c9b35647806a00cc19a56458ca616faa44cffb2776201c33d9488a92b0b5c16c94950e612816b228a050ac22802b22c5650ad23112b21c0330a1256f6ade8556ac8331b42b28a08aa3354647fd50018c1e4002b1fc5650ac228ba75ec3a91d7958f6b1d855f0ab62802b1dca030ad2310a199c033051e0ccc95d916d033a1302b1cc09701324aeab1bc28f07423924b1ac2d701f202eab19c3930d2d58c6193812706712066915881897b3182c3028bd8ac5f172430f562d8aa6455ab15d2650be558a6084814284c7088c13151fb8d4647eca72552baa562be2b13c51515b1589633f8336ac4710141bc56218d361a64313561f8d36014c12b822b04a61b5c36a940722920b5275ed4eb1d79587626b961b81f613da3ffc7ff0b513f863ec822305be3f82b0cc22305be0982b0bc7291c79585693a807e89b313642265613894e584607d84df267d583e24384911c0158360ee8d269feb1a8c7fa560b8d361a6467fccfd0bfe33fab04c69b2c0f18143058cf8916b049436b8699110222d44bc554d80965532b02c6871d6615dab01c6b506dd580619195ff84f60e0aafec6510b361912afdccf5288d4d362c6865d0c0a4d32a81c3072a0557e618495a48f1b09ec3c655f785fe5062211c4230a9e1322461c3e30cb6230aafac2450f3557ce33285f0abe31994a2355ef8caa1702796c1eb1e5957b635886650be545e630391789c7707640e98e3aa3bb0f8417091dcabd71b640e54027806a00b4013801f074632c2af4c2292675490e9219244a38304240ea91c0a4b7013c92d55e180b24dd2800d0010a66) (ReplayFast.packedGroup 6 0x3b4438d91ad1db60b9c90693391dba108c0f58629134a3b22925ce1501de492c766803f24825a02925c2351dc63854077924b1db611e4040871b03d63fc63a28ff0ad1b08d47718e151dae07440718ed305c25a2c19f8774ad17385476b83e105c203bca298ecd007e490c15082a31da208c4890877905323b6c2e4863f26723b7211ace1501de08d4b40c1eb1d914fb6ad6808f1da11dd607783e10eea0ef2925c0e30bda4f7a11ad68d03a2385404682351db6172c274924a846b0234b46865b1c2a35349f68035046a08a41188ecd08d617bc42391ad09ce5a0476e53ed821e5a340718e152d1e139c76e968b083a07440718e1528a60cfc9f68ed9090e4572b47c10f011a07440718734ad1b038c70a80c705d20bbc1718ed11dae3b4c11881ed03d23b1c76496872d173b3401f92412d130cfc1375687904e0f449e1568580ea008c07282f52cd15a0e1af9678998f0bfc0f88cc6ad03153c9d88422998f00b4663567f9dd23852b3ec2dd2cf70414769567983da053ab3bd2872b5959d61708ed32ce704149325671ab5a3b42943c0fd05e64a1c76a566f86ba1a5c20d811d0a1959b620784b2acd70c04336555f85fe4544aaf513989263dec89c56698cde3b4ab33c34324da1ddc3ed851b26814f86236847f08ce105476c4e858b920be476882f31da60c04771806905b603649f095750ff647cc331866f0c5a3b8476e85e11db6117422f846d081a3a1427b566587c20802b31c37d031d4a860ee806906864a848fa92032412004413352a180160034950541585b60bcc17a8ecf1dae089c1a1826723925052b30c2cf0546294ab2fc1d503ae3b1c1af8ed68ecf1d9c07f8e148ecf089411e85ed1db6177477085c901ce00fc23c807b26721c6c38e8edd241a04143b38ed305464e5412486291dca180ab2ec22505ca0982b2dd1c300f5596676e95ab1db5595e23680e701fe39c2b2aced5245e3b32b29c013002a05048e48260aca31f5c3ec9161237605040088260ac9f12542f08466a2a3006c069802322a23b82b26c06f01fa0392b25c4770afa3b7ab24c37b2b87069c0cf55a983ae0b843f15575811e0b9c8fa54fd82c23aaca7e951182b63b52755c1631da905860b08eaaa84f470c132526b85be0b94769926b1da13aae6a68159284e3b5c1ad83612a223b6c2748eab06063b8aa88c421226953f60c183511dae509e765814b00e23b7ca1380d301b2041407f8ed303060f841b88375156a2aa4295852d155a44745525427829601c419f80c91dbe353470f8e1503060d4c1ab834d1d9e509c76d957b084217248ae848709223b64770923f0e364744aee54278192033c23b84e509d23b74771809901ca0bf4768822704be50168e18080a7ff107489a53fb9daa0d4c767539d88364e729d9c1dd1daa0d4c76352818dde3b8a93fce1f1d8d498e16d82dd05be0b8c7688ecf2b863b8a92ec2a31da1475e0a78ec6a30308a47669181003e56a28c7ced11d9a3b4c16782a314bd460611a82311da208f407e8ed3059e0a8c8c08495091a3b842e1860314bd460601a915ca2db0fe476a513182e23b52849c3531da9414e1a78ed4a03f46f476d4ff1a5223b227f2c413081e3b6c76c848d0631019604780649c4b01846a681d103ae07540e98ed71d8e3b242be8071012a04642bb93910dda15441ad915f1c493de60478f6fa74e3b427b5c26523ae4744000901e9ebf4444782c66f1dc13c0e2e884e923e6482422c8015204d3bce76f8ee982ee3b52772c4d32a913aae2728edd0132557a742c4d31db1254e2e687ef12a53a060ed85531d911fbe000800d0fdd39f68de8edc9cef03140ee8ec702b239c60408e149cc7498c7634e518746073a71fce3f1da9393676a8e4382be058c70a84771dbd38fe0ad8ecb03a64e447644e25883600da70fc15f1da93876011866f1da60bd440f4ca58ba21034274845e83ff1e441f081d703fd2d36245917494a30ea405581ce87fb3bcc1fe49cb81de07ea472c3a111c926ae69d89a987c234fa4d2c37d050d266e6d78d791b5625bc6b24997881a4e4a4c4c69b24fd2606a7d85ed006a11aa3b5c1d50a3605122a0c08f0a811d0e3a1876a92c707044b1497d9c26381c2e88dc492df146cb13496781d24fea4b1c0570271136602d869b09b1256602f813889b3105c26c49558d36007c940495385da01f24a2c699128a2b742938afe928b1a64291852b15c9248e56f8b051237149c5754917922e17342e78e08922f371c2e58dbe91f3149c65248f589ae533a478c69906f237c2475d1df28be004c22b48e5a2da07a41ca48e197062c9c1228c1c915315842b289b89137169c64c485f94d229445574851967e15a44e5439b81fa0c6602a80868387121c2df40238046070c42f4259875a4f8a0e1c259038615144aa94a911a109664ac888a8387008c06e80d3012600ac00d8097005a02544288125038604e4af5889b0396571c1d183a906320e6ca40856f12d621c427d82591152125c78d439b80460e6c2b7896a910b2514475439b90ea0e6c011953311ea159c4b148759236159c48b439b91d6159c47241c390a200ac00d813910a205940b3816903e604940118099012e02540d38211041e070c478855712d61a541cd8875110a024c04b8959124623e49c58f3f1d424ecc849487591c221d2478c9890ac2)) (q (ReplayFast.packedGroup 6 0x385296cc4e909ce5962849c6b11dc6046476481db075a1794767806b011a047408d8235020e00cc0188d4d0d2e166c2f78ed1044e0df484982870c5a3b7493580d10e96063c2a284c8a4d700cc012802b01be13a42618edb29764572849c08d046a041c3bf91f70e961ccc0c784e909ce151476d91711db917be14f94310531179684985e48bcf179c2f78696a2c703fc70a8479010108d68b18ee3046a199493582db006209c28b1d26b05b600c413782ef1dae414c93545e5806209ba11ad26b05b600c4137926b0bca3b8c17782348ecf051c8b195568bcb49ac16d8025005600c406f80e50bca0a7c76882e71dae09c43b396548bcb00ac16d802524d600cc00e80311a9a556c96c82710bca4fd296cc0330056009400e955b24d604843779287a86245941ce526b804a3b3c931c0df24d54956248915ca4a7187cae88ee08eeb3b2c0ea833f01a63b4c06f8ed5069e3b5cb3a8774a4833b5c0ee8ec703ae0a060ad8eca84971c6c3e8871d08da4c0424884991dae3b6c76c82eb081a46b476882270496041c14082f71dc613a42e88458850346b476893011dae1c843b1871b241a037c9799307228a0f7c1508ecb244e0a040eb837b1d92570c0fd51ad85e246b2561c5c9158520a606f82f72c9a006c01188291dc148b607e923891d7128c47551e385ee03928e4c0ef00f5001e3bb91d10fb61c6c22c800700fd3bce31686629a330ba468c4ac38ba24fbc76748eb9de603fc7bd8edb22623b2c03780df11d63b84011847501ca2b0c76980f322a21bbc18082fd1dae3b3c76881d707c2173c40887730ec64be410051519da63b847d2c66f1dc52b0e03780ff01be3b8401180e51db6499417b8ecf1f4a17d456148eb81fe3dec76d806f01be444476688eb1da64c348a88ed901ca4994206846f05ee3b3ca978ee291d744ec88880ff1ef63b6c03780df1db2103423788eb1dba02640728ed524c644c476580f3060e3b340af8ec703aa146c8e484e91dc60bf4b308ed0a393517c22b48eb9ef63b6c76c846f24c644c476580f30122139476a815f1d8e075428d88ea9ef7457407f8f7aa303037c16d82e32c9a3b4a4d2c343245a57723dcd1bb2631052e03d800708b1037e8c08e1522623b2c8e48edf0f721d3c8f18ec702963b6c24980de8297052c767876b03e226928f1d1811c3e38528e4d1812cfd1ee63ed80df0f723b848c08e1502963b3c23684a10926126c76f8edb1db2173c9a0851b24a5037e8c08e1501ae021c010801d24fa1ee4770913b0c063b6406f80db09f656fc9b38ac108f632dc29f8ede8f73494c0f58ec903e23b5c0a58ecf06861ee48e48ed702963b3c8c08e152222478c7665181a3024904929c1ef1d8d49060a58ecf24821ee4b4052418e9a46ec0a58ecf06860744071945723c649b40788ecd1da23b4c8d6c2b3260d46060f88ed692a70bb44a94cc7846e0a7a54cc59b0c7e17ca4d2c3431dad260614f84c906f64b622f5c48f08d108ce07980f11d9644c470a414d81e249120a5c14b029a385484993a2829b05340a581e11d9603bc0f38ec903da3b5c06b80e300f21c6c391920d0f2e08cc13795ad044208a47688ecd263e0a049298ed28467424c0a5414d8296038c06f80db1a9a00fc0208ecd1db208a4138826f0d6a0d740a6939c82973b1c0a58ee3134a08cc66385ea846b414c76b42339d8e07440718e150bd603bc11a8edf130205148b08721010201e42408477007e3b8476d94251d99052e0a58233134b3ba44d2423384663b1c0f9823502f508ce11482311da208cc06b8ecb03be078c764839d1dae3b541be95db1da23b3476982cf0546293a2f5c1e51d9508d670a80ef0bd63b8c0a5822904623b34768803f00f21c8c3cb86ef1dae08d498f91ac8bd7385407781d124aa331c54c8001000600fc3858ecd05c60ba42f58ed32d0e3b4254cccc701de074454c807900164faa54cc06703a203bc663924123aa3b2417781e91dad260670a80e31dbe146c76d81eb03ca53ec4c08ec91d963b8477180ef284a331c920803f1d9926969d191311a9a05f41a58355134a4604210814b2c9e3b8c77092872cd12696898817d1dbe3b1c76d851b1db64e8c1a5834f153208c40a589a51dc52a660f58ec91dae2a6476853a381c609bcad6823323023b4476d81ef1d8e3b540bb8edf0a3607c40f58ed71d922a661ce837d15314a263a787db08b9269619f91311d96038caaf8ed7134a03cc76a92891da5052e07182710bba052c9d154fb83de07c40f28ec7046a3b2a0a5cee101c609bc0a58ec703e207947658ee904694e8e07182710bba3b84a7d8edb04de0cfc2e481d11dbe11d40a58ec70a3605143a791610fb61c8422d9341000e3b6403f913b1c294b1e9a08ed8a35b3b848d68ed2a4ab13a42738edb1dba123c8de524b893e4952663c33f01ae038c1378cc7067e56b476882e9011e038c13782291d9a007c13a80d71daa492c043918102ee3b6c76f851b2276128c76c948f1dc2169c575524b9c2a08d44238ee109d2178476d51ad81ae038c2ee92df063619b49f783a5258d26960e882ef09d207ac76493a3011a1c2a2f5c2351dc2385407780e3045250949ef8edb0b92177477184e911424e7c76c4235ad1a08d47718e1501de3b5c0718d4d24960cfc4138ecd007e305413795ad00f217242f585ed0442) (q (ReplayFast.packedGroup 6 0x1f476d82350ba213a41b485e71da608cc140834322a23b5a2f3c36900fa3b6c13b8ecf0ba2052c76381d9020e037c17882f51da23b5ca0a837d0686146c41d8edf0ede1d4c7ec818e86d3424c03e8edb09d209dc767814b1d8e07640468069046a1ce48dd83691da6402c8138e150bc700148ea436982963b1c13b8ecf05023b541a192ff1dad0a0603e8ef31db509de018836904ee08cc83e8ed284ef0da413b80310502390a1fcc57d0aed09de03e8edb02963b1c012802b0062037c2748ee306024cd4926827701ca03fc3ba8e1486d300c41b482ff20a609ba1b4c14b030a519401885e31dc2179c1198ed323d60bcc47592f3065e0da470a83f901de3b2a2f3c5c91dae178c77085d90bba179c03e8edb1dc63bce2748e4382963b1c04681d91013041c11a870a8bcf01f476d8ee309d2052c76381d9011a01a411a810700660cfc2f38ed3046656b439987391da21d4c3fd837d031e15149d884c91de63b722f1c18500fa3b6c0a58ec7004a00ac06f85fd0bc60c0484980e50206458c08280ff1d961c6c769874525220cfcb4545e3a8ca20242f88691024501f67d28e151c8617242f1833f02963b1c11a8033226a3b3c1a18ed71daa01f406281d503b23b2c76483ef271e3b44113826123a21c6c92a407d82963b1c2f191351d9e0d0c76b8f6f1c86172411a802b01be454403e881f1da501f67d28e151ede390c2e48235006608cc8ae846d0fde01f28a8c2f505f63b4c768823300c944d672185e3067e00c42f685e123d645427b7cf6f1c2a3e9601991349edf3dbc064803324a93dbe019814b22ba01dc2f1848f09223b843838ed31ede040c0bd4f6f8e3647447218f6f1d9e17b47d24f6f9c8617242f1814b1d8e009406f834310223dbc76b470782963b1c012802b01be1c1a721c03308d51c1e96781051dae49941a18ece8bc700cc8ae85e322c21c842498e150e0e3b4c11989818922121c770923f1db11d662488ee08bc7052c763803301be35343ac8ed7130207540ec8ecb1d92047c090846b0bc6040c77184912d0a3b824c0c14b1d8e041c09f475982963b1c08381dd027d1c1e0a58ec7020e00cc38382f705e60bd41788ee31d9e3b5c768915d09223b842e6931923761d3498447078056037c40f45e785e600c4b4445e5a4060a0619f827284bf1d5490482270686097a0a5c0330bce4fd40a582811dc60bdc76981191d920c0c76b82fd1da20df411985e5020e3b540af8e151c86056c0408ecb0e361c841f087510ec608042ac818e8bcf052c1408ee306023b3c17e8ed1044e0bdc769823306063b5c08c8ec9023a046c11a8d4d0b92178c76d94250eb20982140c14b0bce3b4c17882f31da23b3c383876f0502172440842818e0e052c2f38ed305e63b3c03581191d921794046823525b21ccc70f8ed51c2a03bc140470782323b240a585e71da60bd476b82f11da20df41798ecf044e179411a8107006647dc3a98287031e18a4316854509923b722f3c11d023600cc6a689811d9e1c1c76d85e708d51c1e4c08ecf0466387c70a84e91daa046476485e5011a08d4018835304e617247218706a01708cc2e8900b1ebe3b324a9c07d24ae254c2e480411dc24bc476c5255810211b48ae4981806626042748edb24aa3c124c0c23313023854781c66f11d63b824c0c5e500d60464764808d046a47d401989811db63934781498188d645742e4846d00f917960a580d902323b2408e811b046a00cc012802b018a074c0ed8ecb1dae4b3489882ff1dc6385476785e51db61d2ea36846d2c9613ea2f2c0df1a9a5a149868ee0829700ac01280df01ca052c2ebc1031d95052e2eb8edb02963b74a2f8ee30bca00cc3a592d924d6166c92a95ec8e97046476481d329f6052c76e945f1dc600ac01280df01ca039c2f28ecf00d6023411a8107006600c406887390e961fec03286631da218a44c054fb8bae3b6c0a58edd0b9256aa2ebd45f1dc600ac01280df01ca039c2f28ecf02323b2411a85d109d2175a0a5d45f1dc600ac01280df01ca039c2f28ecf02323b2411a84e702963b6c2e885d782063b2c0e994fa8297517c77180df02963b5c08e811b0066353423586b10d2e175c70e8ee0a9f73934ad3545f82964fae3778ed6a61b12442324993a6023b520a5d30d0e96052c84981191d920eb42f28ecf023a046c0188d4d132617242f18edb284a4fac768542583b608d40838033044e0df40328811031e13943b785451dba47dc2648629050d4fae2f7863d2745264e986874b0296424c08c8ec903b60eb42f28ecf023a046c083803300624fac4c98edd284a17bc2648ed10a8a598a4c9c0330296424c08c8ec903b61794767811b023a4fac986874b075a041c01889930bde3b441be854b031d264e0358d4d0c521ba434b863d1325509603586290c7e264e4c98ed0a7eb11ac76d53eb9a9a11ac76d93eb09ca3b72986c033023604740a5872102323b240ed808d046a1794767806b21260344015802501be03943b983ad006235349868edb09ca3b749f585c910223b4431f85eea7d719b431dc63b27471ba434b530d9a9a178cb2b8466a127009401580df2125052e012802b01be052c849c0e701c9052e771909302954be692a8ee082974b64019846b1db63b542f28ecf0ba201ac08c8ec9011a08d40ed91f5240a47cc0af8e430296) (ReplayFast.packedGroup 6 0x222c444857901ca0c0c76b81d72cc9114e95481770946451c0108edf02be3b648ba8ec71db611bc28d8aba878b3b3c18085dd235100662fc8edf020608cc00c85e71da21c6c90684531d9e0c041e245f98206492a2f3d1311c2a02042f2c47d08ee3b641a08eda88a7037c8e8881124da17240ad8ec706863b5c18183ef0cda18a49454019a262385408180df012e0bf4af1928300ea00647638edb0bca3b7c28d808124ea114a2f2c49f0bf1114eaab8edd263a18fc2e48ee5258d0f1606f80730bba55749ef866d1da23b343149394868310545a6424b9dc2353408282f70682092c27b83699daa041497983fb0cae0c5a125c5dd1d9e23ac70a85c908da126476c80411daa51bc9808ecb1dae03bc8e482eb0e36092c8e895b91d990d0617b81051a9a4c6c97983c5062d031e01182331da6037c03b819d103e3b6c0778ecb1d8e031c28d8edf050305d476a40c79d8e008c1198ed301be01dc0ce881f1db611e406480c5018e49340398ecf0b9e594cb288458846b45b4765419d9c2a08cc76980c905ee0bcc1788ee31d9e3b442e68811033a3b6c23c8006833b38540778ecb2a223b1c1198ed305e63b3c17a8ed706860bdc77185cd05e23b4440891d10e361dcc8b080c5027e000c03f814b88da11fc2318ed8819f104c27387d108b2174476785c900da1f1c9068091001e037c0678ed1108618b42a2814b1da60bcc1388221050e0dec1be818f8f523b220a5c0df04661f8cad481dd03b63b2c7638ec9294e08442bb40cf8826139c3e88ac308b100c62488ee10046037c40f9668804b3b2c70a802500623b4c14080c9019e01cc7678ed501c203546a6834325ee3b3418b82c708a500960a380df04be00920a3c02f0132008c76e8ee109ca3b6c2ed807d8922119a018c07300623b3a012cecb1c2a3b4c01280df01ca00c476786ef0eea3b5c1f08e15004a0324067968b28a63b8476685dd24861de492e4031903a4faa012c30106063b3c40e8ed6801f3534019807d1db6063c764811f0242003c27484e51dc63b742a9863b0991003e0c78ec902963b1c11a8107004a00ac06f8031028e003c771819d01ca040c9428ecb1f623b4a007c07d1db60da476785d1028e424c018814b1d8e08d4012802b001e075499b8eca828f00c41b48ecf00fa3b6c0a58ec7046a0d040a385e51dc617449508ed705f63b4440887770fb64f5c6528edd226e3b620a3c03106d23b3c03e8edb02963b1c08380c504663b4c38382f705e2051c7718ed10e9a17443dc45e580620da4767814b1d8e08d4083830305fa3b5c76881dd068649da1a0c03106d23b3c0c78ec902963b1c11a81070aa63b7404883410bca3b8c1818ed703ba497a2f2c341031e3b242a98edd0a8a00c41b48ecf00fa3b6c0a58ec7046a174495093db1dae18b417d8ed0868300c40a58ec7020e03141198ed30e0e0bdc17881471dc63b443a387e50bcd00c61b48ecf00fa3b6c0a58ec701be146c76f80310466424c769857d0e0e0bdc17885771dc63b442e893190682179a018c07d1db6052c763851b1dbe063c7648025005600c40ea81dd1d963b5c99b857f01b2455c1e5819728f500c61b48ecf00fa3b6c41d8ed700620bd417d83031da63b44771808f044e1744a1b4031806206743ea8ee280630da476785e5067e20ec76b807d1db61cd41b48ecf031e3b240a58ec700d208d4018806523723b44111839123064e3c76693c305420f7c3c78ed28e6b174494045e58e6a2024771819d0bc920ee0a58ec706d23b3c11a810706861cd44048ee3033a1c2a404c14b1d8e08d4083870b0fab01f476d83691d9e174432d818f1d9200cc047809112e23b4476e855309921904a30473586d23b3c0c78ec900fa3b6c01985e5011e02447688edd05fa154c2648ee30c821744a3089708bcb052c4048ec686d301f476d814b1d8e01a411a80df06d20be417f82f306023b4476b8ed31dc6023c0ee82330e761fac2f387351d96179428d85770e6f15fc76f45e58bca052c763836905e63b4c11982ff1dae0774742473586d20be476883011dc6023c11a82f31da608cc0a58ec700d20bfc76b81dd0e761fac2f387e30eba037c39a45e586d20be476883011dc6023c11a82f31da608cc0a58ec700d20bfc76b81dd0e761fac2f387e30eba037c2f28ecb0e6b0f840ee87370aed179e0c78ec900fa3b6c2a2855310863b722f2c36905f23b44047823505e63b4c119814b1d8e01a417f8ed703ba1cec3f583011dc6063c764807d1db6179428d8edf0afe58b48ab8edd0a8a210a2f2c36905e63b4c119814b1d8e0bfc76b81dd05f23b440478235020e00c42f24369a126063c764807d1db6052c7638235020e0094015803101be4cdc76580e503aa03fc70a83690a363b7c2be85770aa63b74048873486d3063c764807d1db6052c7638235020e477c3ea809108e63b7476c8553226d0a064c98ed6833b063c76480330062023c0488ed11dba18fc14f819d0991003e9a4800f08bd063e0c78ed705024a020c7c369031e3b4a1b4c2811dc60094015827781be097e17b924c831f063c13b8ecf02963b1c012802b01be039407f81031c2a2074765418f84660a0477182771d9e052c76381d900fa3b6c11a810700660c0c17e8ed71da20d0c1be825f1c86063c27285451dba19a4264428184ee3b3c0a58ec703b2)))) (q (q (ReplayFast.packedGroup 6 0xc1c0a5940f2cc23b320a5c1611c2a3b64239804100fa0c0477184e905f23b4404782ff1dae0b6c038823302c238549d9925681c301f41808ee309d20be4038823302c238542e485d904d2038476e840711423b62070cee31da20c1c0b08e15095218b43258ac508e63b649cf8ecd059e0a8c531407d80e6037c8f28edd00fa038476d407d80e6037c072802f00463b842f0807c81c301cc03881611c2a037caae80e51da2008c00c8ee30c5a0384236824b1d9a4f7c45288aa81c3058470a84fb2c96222a038ced301be01c4770819d046a3b3c0a580750e623b44113849109f6006477194f501c20c54ac782a104ca1dbc8fb8d191cf9099618a965d26323b3419f82c31daa52e41bc423585e617848d4414b80e23b840ce80191dc6037c03a87311da20ba4a7a84cb01c2052c26a84dd1dba3b64273862d081e12cc3f487fb0cc5067607080711dc2353476d80191dc608d40ce84f704ca0da426584e902c238541788ed10296135426e8edd1db218b423984b324ce1162132c413081a3b742038ed8833b126476c840d02c2385424c8ed9008211b427484590fb61c940ce4235846a01c47708edb02c238541328edd080e3b642398edb00e23b841328edd080e3b64206801907723b8a203c4991d81099676d807100323b8c27480e102c23854209826501de3b2c1b184590fa647dc18d831505e20a8476882271a310ee627491e92a5e089c76691ad1da10d8e0b08e1508da11dc39b84fa84cb024403880191dc60bb476d84e902c23854033899306360c5476a82f10542490476887390c5a089c92c4263867e38fc7634235a43e3b3a0a5cd4d07f63b52070c0e11d9e17240388ee102961d2477185d11db608d49bb94f5227a4c5418a414b81c23b3c2e480711dc2052c96f83171dc60bd42e88edb046a464c312423580e21d620ced1c90469052e0708ecf00e20c3c2e48ee101be006477185d11db6207c248802f08cd03862e480711dc20bcc9f493ef28864bcc18b83a505ae19543109253093e4682038c023077201c401180df0b9a173c7718edb05ee560a063c263007e596a038ced5029601c4070923880e3058470a80731d9e01c40638ed705d60f120a5c265004617f40b08e1501be0d8c2038ecf0bea1cc40728ed1033a20448e8871b010205840a58e14880f008c06f926486c7008c1b183b98bca3b3a1b1c2651dc6008c0b08e1501be0bb439880e51da2067440891d10e360d8c76d84e904ed0d8e0b08e1527c20584738427788f21c02132c02304ed05860b086031da5058607f83b90b920d8c76d82651dc623ac770802322623b2c037800f01be08cc89d80e51db20b6c18082fd060611c47678ed11dae3ba4047822703ae3b7c8dc966702c23b1a1dcc0ff06c63b6c4758ee107723b3c2e782651dc6008c8988ecb00de037c3018ed32276039476c82fd060611c47688ed71dd20f8476f8ab12cce101c1ff460384ca3b8c4758ee1004601bc13b43b984ca3b8c4758ee1004601bc06f830101fe03921b1c0ff04ca3b8c4148ed311d63b8401191311d9601bc06f80e505b60c0417e83031d9e3b4476b822706c6172413092090f264c7c766849324f909964758ee104ca17242e58edb06c703fc89c4265877244ec7748edf06c60994aeb8ecc84cb0ee476d84e911d63b8489d8ed908e2103422c87d923760d8c76782ed04ca3d7c7698e1f1daa3b1c1a18ed705ea48b21b1c36312e20ee476d84e911d63b8489d8ed908e2103422c87db01fe01b48988ecb27de3b44174863b2cbe1cec1198ed305e64fa4138860326f20c5a31dd3ef1da2510ca078ed3059e3b341518a6086c70ee476d84e911d63b8489d8ed908e2103422c91f300da196c01191311d9601bc00780df0bea18ec0298229006e16742f883630d6a3b1c41395ad236207547698ed11dae08ccaba463b8cb623ac1dc85f51dc244eca4786032cee59a2301c8eb1dc244ec30180ff0046037c932918e877323ac770802301be0ee47678f031da603f493243b991d63b848988ecb01be0ee40eb8e1d1dad0ee64758ee12cd223ac7708023230201bc06f80fd0e62593476882f51dae0ee41a1927e880f057c76343b990221dcc3db876f0fca03f400780df080e0efc764837b0f5215142a98edd09ce3f94422419f8772067a0b0c161029d17e624a85e108d1179e2518f7a8bcb037cb3943b986f60ee2229c35303050f1676381dd1cc509d62ca85c4849700fc171823328da01ec767871b00e6483406f82e3272a51b4768955d1d9d00661e280ff1c2a092c7698ee11daa006413a8ecf05be08cc22985c90bb63b6c2f28edf093e1b0c31385e70e0211cc76c85bb1d9a088c13091d10e3649122f3c0250bcd179677085db1db617241e280ff1c2a092c7698ed5003209d476782df1d9608cc2f294ef27361d8c06685f907c24faa229c3c501fe38541258ed31dc23b5400c8ecb0466114c3d98edf01021c843b1863b27d5114e23685e50c4a1b0c76f427581b2177413a83530eea3b1a1e2cee101be0f1477084531dbe127c94d45e782c63b1a229cee11daa092c76984531c2a0b7c03580191d9608cc06f85210bca020439087630bce126476c80410e0e18ec76b893101ca1cd404a81d31d911cd606f80e51ef2051c8ea470784660c0c76b863b83ae0f842fcc57b0401179e11980df09f6) (ReplayFast.packedGroup 6 0xa0637e83a726d1038632b84f680e701cc0704277a4520cda137c65d0c0e19c2134c6550b89099632d953684c72b742ad8aee8497193414a8f2725c508d6087923c84672ff42b38c04831f1944147864882c312f497241479a3653c467b40df8cba16343c240cf86064f2a03ec1b323b901961d38404806300c484882a720a900c615482a52091009620793ac803332d4659400f81f20adc9e24003801e0cfc0188ecf00060194b3e9670801f00c4767807d1d8e058470a80df00060194073800f019e3b4c17182dd05c200947718ed11dae3b6c00c823108f202040a38ff10e35051e9e78a51230503561bc86c302f500c6032800301aa498a012c00305c23b5c16e8ed105c63b8c16f8ecf20a64482001c0650206000c0b08065031e3b740a38edb00fa3b1c06c91bd006200920c7c07d1d8e05842738024828f01f4763806502c213a40818025804a3b8a001c07d1d8e000c0c780df82060192001c14704663b3c06f807d1d8e019407381611c2a019c8ea8003007e1c2c766833f0469037e03e8ec700ca039c06c81611c2a003c06f8d4d011e0234065800100163b44764807904620e449e7871b230651fc3a28651027e29441f592aa8467051c03e8ec700ca039c0b08e1504660f7c125872104ca1d8c76581d513961594100424b80ca039c0b08e1500f2098c000824a84cb0fbc76a4233828e08cc125826380ca01f476381d50bad092e0678ed300fa3b1c03280e702c2385403387e323ea4754185871b24120014040826108da11542e484691db508ce03e8ec700ca039c0b08e15011e02340658ed11d923d2c8e3414780ca039c0b08e1500fa3b1c76b81dd028e515c7674147828e058470a8233007e3b3411ac22900ca0364137423380fa3b1c76b81dd02c23854033806501ce47540a3807d1d8e3b5c1198ecf068621fa119d3ed028f051c76b419f8afe58b20c4c13f238a49120a3c0652cf6051c0468ec900160cfc03e8ec703ba01940b08e15001e037c0818ecb07c204fc912874d034e1dc40cf4147867e01f476381dd00ca039c0b08e1500ce1f8c8fa875d23c201f476381dd00ca039c0b08e1500ce003c06f8103020a3b2c769929107c24cac764964913950386114939c80fb003c06f814f27f601f476d824b019e3b4c16f81611c2a01f476d800f01be053ca7e806501ce393438040cf820a019203eceab001e037c0a794fd067e019407381611c2a353408181051d96060c769835306a20d5c1a68ecf1dae55ec16f81d70b923daa03ac52b0a6231a2038c46d237901960a380e11db601d4038807d1d9e0b7c0b08e150466019c06f81890032008c07282fd1da2023c06791f500ca48142e4932f227a3b62067c18901c23b6c03a80df0032008c07283031dae0bf4768807d1d9e09940eb80cf08da3b2c93691c31ced062613480e11db609dc0c4418f83aa3b2a0c4c2631dba3b8c0708edb01be01d4134823504ca4e9c768862d00fa3b3c113814700e20b7c00788110ede47dc3f2828706f613dc26584b50a8a06240c7423584c63b74048823501c23b6c13482778b9211a211ac14700e201f476782df02c2385411980670469099676b81d704c909a677180e11db601c42488f0484c7038476d95ab00fa037c0708edb00ea479403883071dc6098c1828ed7028e3b3c16f81611c2a08cc00785c904d211b424887ef078a053c4a986b51d022a648b8426981c2407a131c0e11db6107406f968525f1051e0708edb00ea01c403e8ecf05be058470a823301be098c1e28ed7274e3b440a382691dc644f42738ed91dba01049bb807909221c6c77091d10b9a2042134c0df01c23b6c03a81471dc6139c76e807100fa3b3c16f823302c2385413183c51dae4e9c76885c9102246f48e8871b1301051e038807d1d9e0b7c11981611c2a098c1e28ed701c23b6c03a81472599098e00780df04d1038600780df04c603340708269a9fa053a131c00f01be09a419f91d704c6058470a807100fa3b3c16f824b04661c0423b8edf03aa0a04765426980fa3b3c12581611c2a01c416f826304661c042398ed908ee3b7c23692f71d9a3894132d14b1d95098e03e8ecf049601c416f81611c2a08cc00780df01c2053c19f8f6a849717442e780191dc50386038807d1d9e0b7c0b08e1504663b1c76a80e10b92092c771801908f209dc012826327d60d0caee877323a2458438d9409000654d2131c51b02ea3b7a125c1611c2a01c403e8ecf05be08cc3a540e180e201f476782df02c23854119806701c23b8c2e884e912e208d62f191b881c301c403e8ecf05be058470a82330032173c23c915b1dba4c7476894051021033e0ee826280fb01f403880e108da0be4768808f05fe3b5c1808ee305b608cc0b08e150cde3b8424884991db63b64274804100f6495c38d81db03ae033c7648ecb1dba06762c1962c8297023c033803f0546089403d871b0e4648343cb9395244e0c341d9865f0fc5038603e83011dc601c478280e124e63b6a070c07d05f23b4404782ff1dae0c0477182db00e208cc0b08e1500ce13a4070814b1dba3b9420b84d3226e18a4a9b84491d02018439c8ecd0f024e520a5c07d05f23b441808ee30c5a038417f8ed700e208cc18381611c2a052c766873f04960f841b18eca829708a49cf40e182c2385476c847301c201f417c8ed100e2)) (q (ReplayFast.packedGroup 6 0x340ca07833f00a6095c62e86b3283e1b4437a82510da60b540718fd9028a15142d2846d0e8e1d4c3f287cb077e43847c99097081a04240258843086a43ac265855323b240440d381d903190efe3a787db0e9a1dc43a387e522760d5411490f920fa4fbc1388d03281e0cfc029825718ba1acca0f86d10dea094436982d500de03740718fd9028a402c2a282db03ba0ef41df8767132e2a648478e851086154c8644a9986aa43e4a0786b300a608a412b8d03027644ec03b83e11d822a648904ec180a626240b8941b256640da3b3d0bd07c2433c0b8902e828b151427485a508da146c7608767081a4b243e987d70f964584848814503ba3e223b3d0b31f16422c0ee81092c521d9c3a690bb0ee2154c99e90089d83146c27480dd08da19bc0a180d9222213e49bd84cb1e0a43ea0a1c51b08da01bc96487d722c2050c08384a31d813d761d083948a8303cc27385409eb71d1c3e584349eb308a487c8c5d288e503a7abc08f011602447954355a27608a425183551fda08a4029806f281e09c40a4825701ba263cadb4355894644ec11490f9281e340c1aa816b22410d5625190f9281e08a462e8d0320fa44ec029825719c644840b8837102ee3d747da8fb306aa3d647ad83e11ead3ece7d98fd307c23f321aad13b094643e4114907d281e014c12b8d0322420dc40bb95b70d2231740b88f5d28360d542d289890cde11b47e58fc70a2e012c8b48fc91fd610343e987cb086d3ed6558865d15653d767f18fdb1f6a3f547e78f5d07c2145c5535121a87256da87cc4a31fe1424e26581a723b13f667ec8576a123145c0258436a0a7012c20694f2a0931bd4a60501f8d2e402e285900aa01b08441f4500b8a1200da7f8d13b04523fb602982570b2656da7f5cfcf1f92265c7e34fe583aa04fa7ecc6f50de12ba6293853115d13eae0ec8faa9f6313a494481449f5f29941848ab48a8307742a04117822e4e5c12b4fab8a361d9a7d3c013086d3e967f989590b8924b636c86d107a64ef449686f09ef71a7c9a64e4b80b2095a71dc22705ca0a0a71cce3b1c96075471c4f799ef207640ea81dd1fd93de67bc81d303b63eba7bccfab1f4d3dbe2be84f29ed701ec67b803d00053d7e1d0828f249d0f161e2839c9e97185c9824f45812e519a79dc3c71e730e7c1ca4f358ad6159c5094f2f826a071a794c52d0a662d4a78ec4e911412a3e5438a8f1e3314c45414f0f811e022c7944f059a9a499caab4f038dee0f1c0324ef3851e54da774c0b70cae5552771d3211d313b8636994c119453b7e1d489c49dbb0f64a604edb8e7617ea767c1851d9d3b669f8843f0c493b5e0f581a28f570ebc3d583809dab1a8c1c54ed38cca4cb2768c61728b53b3ea8e83e49d9b10fc13a4ecb86f205f2764c093059d3b0676085be9d8f08f4a2d4ec1931e093c2e34eaba6f254e20e1c49103853a16806837d211d1e56079830d0f2a0802740d17b12b139f607492a687030ebc1c049a583ba269273bc60b0f3527ae2b089ea938315a44e04a0dac8215a42b08a0c865f1a4c19795389ce3171424585c09cc70bac17390609c9b0b749054e43823659e25e6c1d3179920762cd881c93971fa44e54e3f83a6500a712c1d5028912e625c96429c3f0e847f54e1d81e2020270ac3a7292530563488c1489b7169426d433b8b4a0cea6a6c4e5244113ee08284fa9a5717b4b354313820a0c4a2dbc59b2bd908be11785b69a375824b0540db81b6581267bc03b2bb1338e32692e2996b022cadd41a583ce0692659d47d0c4d32961ea921c98d30e94a4e4c158a12338a5fec0f126710b0e2a982c297ab01748cf4bcd81d657ca5ddc1d92b952e8e15295cc969b0e4406b80d91fee3ce40898a50958707a49d34ac18aa6132255bc2fd0c7e4d424cbc471132d2a668888ea0942f0c1c33b49cb8522195ca0b4993842610224c0c30128a523ae475958917a91c2e1d3870a92a709ac11d493190d2053a140c6fd074e4e0c140451f8a3e1ae2475c56f17762f32458d3b70d7522ae32b936491170ebc1c081a9290d21161ec941e907744ec0bd4829848a5152413c653097210f4271481f8aea039240ec665265a192c32891289013017c22547fbac8e10823f7d06106fa41ba3f4c64f282d09d632682748fb30ca441747d5a76a19c23dcc2451002469c3dbd6250b551ece0b086912b451e3e295838c8f0b0614b00477b893e13ca3bcc1d503f91dd60ea92308ee7177460a4759887e5792300c6010d3e47f2200c6f7080610043a5ccf50de1009627380248e6b1cd42158ad08e7f026c15288b08e7710848ae473985fe4b5239bcba3173210c45cd442ba7ca1cd42158ac08e6b2adc9f247079e323cd477c8f451e1e1c1c79440f781ee02fa385c37127f11c1e07983e106fa1dea380c5a700fe4a8c21b46638216484a32fc1cb00ae072231dc3a1051e0ccc01494cc8c0716fc97185972aa917d602b94d48bcb1924a1182d6803334ac00c45e38c9e51322ecc683236d0a7601a8297053a0bf487c45d7808e03ac0d593ab031912d61c892b8880f263c2e143ef8ca20a3c1d082d687d7164c30b943e87d30ea40e443c587d20e521dcc6a10d3e341a1b4c6a115cd0d8e2b48a1686af135c262434d81324f1a018c0311e763c741518f2e86171b4436c8400858707ac2bb429583d61ea2143c32b256d) (q (ReplayFast.packedGroup 6 0x15a452049bf8ad226fa5fac3a12a012fc65fa856117e128465088f35191523e647c8c98a2db02dc0e55169835a3fd264ac6fd042e0192431c6fd10c5284e2b48a148503085c43d828086c70d8c64a8a12942b28545094c958ad2157c64a46678cce03927edcfdb2659458e19581ef03d64a1c1b7515b8d660dc420051518cda1bc28a3c6b117561a5a89cc6d30de144d60d78832925b064485e474b8d6624b21f8c6f707e21d2a898c3c9103632ba890c5730f5144763d495c6a20715cc1e590baa1f75394485823d21f3049487450ef84f61974ab494b32a59112660c8448a1d70f648244fb5897a3ed2874d3872a0a3a62873c3071d3121f673b887d11d5438e1d480b704093ec61d48fb09fe3591c39d4edb8d221a5476d4f3b83d2559250dc68f1e75285650d8527142922262b98ff081f303e405f44239112108a7a2c8891e89407e444901ea01722248054bd591122f523a5c8890e953b864448ee09d572224755432f91120cba869c88927912b0e4448ac285032224140481f9112207a200c8890801092e444824a880f2224203434d91120d325d5c8891755433e44491e4a19322249ce425f9112097a860c88923c5033e44480ce9d7b222475e4cdd911233724c7c889131d42fe44495fa9963222465850bd911253aa657c889195d12c644484b099eb222467a420d9112083245fc889117d32ae4448caa878722241e14ca39112328a63ec88918f942ee4449388a16b2224a5d50b39112556a850c8892ac5425e44493669e4f22247934fb791123eda398c8890e61424e44493a6a11b22249dc508b91124f3283ec88926c540c64449336a0572224966501191124b3a804c88925093fc6444924c81cb22240724fed9112447201bc889006d202e40a880a9fd707dc73648ab91561fa426d4c8f8ab6159c6474fe3ab3e201a7edd1bd0bf528462b48a10943315a42b08a189fab195c8b34fb387c63dde13c83071ec530de61b8ab90ac22afa2b6c32907020ebc7bb919907ca043c0d6818d0ea215b261bc56f1f6530d661a8c369fa70a7caea82fb0de13f2e2cd94909f6b193c76943638ab60d8a7d9cab9157b156c55e4fb18cae02dc16b49938e2a540c339486f911210041e6886f29d6264a325c59b0cca192a508c56714211b961d086e49f470a3ca8d818e9f433e841c895a29f43193c25e86ef0c8d3e7e411952c8b4722242d14f99973a149c5cd4f958cca54c27c9c3d50cd21bc27c6c27904c93e2e1e490849f13194436d4f6d869e56b20c4c0f103113d6e1c881a282030404a4149a184d626827acc58d22f11dd601f87749e0b0c84092838a9df7182cafa4eeb830a0e0276ac65d2a5922761d19470911b18144464891875e483c889488d8d3e3b52444c8891122223444e4ed58cba22c2760c3211da93a661d480b70cae0b62742c3a90caa52e2446c4eb0ace223265bc0c500f532a637a956e90833a4c4208e98991b19743384ac18cca51822c4c5890bfe16a24a7c213129d2a6602f95468dcb1944147936d07321a2434986db0dca4d6a44bd3172a1a4e42437ccaf0801210e34f86a315151d9e321864905fa57122fcd56d07c516ce21f96448b330484a9e454f8b3208a42e04541aa5629d2252c86f112e06cc0d48eea88bb37c4228c4510c164af2228ccb7158d10e62b38c8c88470d7480f966e80df014c03794c4877f146c7d843bd8226154c0a243558116024477d42878d2e09c62a78ca880df128c0374145850e0f143d44141a5120502037c06f02d60d5409d913b04523fc4a078d032241050e274845c80df0d5409d913b045243e4a0782711a06036403784a502ee4482037c3bf06aa08a4029913b21f241f4a078d0318ba09c406e941f0dea01bc0a281dd27de1b4412886d305aa095c2d282db067e11b421183bd1f323e7c9bd814309ca3e821dec1dd021204fc3a3874d0f9646fc3b883bd087242fc1f090d302e240c221cc51700964a648498438884709c406c8c5d220e43fc7d184f9081a042402584cb1eb604fa0a2d0ef1f2a438c28b90ef092643a428d8ad880df43e41148d0320fa0514211806f092642d2037d13b21f2503c1148d0306aa04ec2fc8423028a08a487c940f1a06317402982710d66095c07180dd131201bca0d8fd9077e407c33785b321cd108e0a2822921f24fbca078d0318ba014c138835502761acc12b953701c603744c4806f08a21d9c0b8941b08460efc19f8fd9203e19bc2d9898f2142440c81a81070a811d9e11490f9281e340c1aa813b227617e6251912088a30d540a2822921f241f4a078d03027644ec22891210bf242a2228c14521f2503c1148c5d0d664fbc029827104ae54dc06e907d06aa04ec4c4806f02e2506c211845109264092228c145045243e483e93ef281e340c62e941f04e2036489d86f50ece4784228442388461a5c2cb898f1582048a3b3c22921f2503c19f907d06aa20b41df8f8c88a31f9c24984f9211a42e486084cb00490efe87c940f00a608a413880d91a060d5409d913b131247c4abc9120828b08a487c907d27de503c6818c5d283e1b44029827101b20d5435982510da60b5489d86f51eb2095c07180dd067e01bc2288fd9201605141df92910ece077409f81070212263c01b8f6d0aa6109a3b3cf93202220b481581b9043d0efe89d8355045243e483e93ef04e2) (ReplayFast.packedGroup 6 0x18444f180830ab614bc2b786de8a5f1adc5fb85350a5e2d141488309110e30d2509c6d9042232840e74a1194d626cc50c861113c617f42b38aa50d4638c4a9086bd047a049441b883f291e516c3d687c50db2194caa78c8f167a31540cc88911861278e35b80830bfa284c508856913c528462b48a1113e2194c7638e30943326cc37b8a5314320e9c299869b0db6194c648856f236d28662998a1894a72da430889b30d362af45488a930ca6294a55ec6111366020c2fe8b990ade2af25cccb99047a38c45f84b99a8b6194c6484b698c22286650c856f06c52a960418a7e952315845d04a538ace2e62510cc030aba2fe24fdca6f1c622a0a4dec5690ac226f24dac56913f526ce35b84508eb314b42998cde8b8709ec49c45bd89ba11122dac55b182d05a60b4816f080513ce2b3855d16a9108e1d48d88880f562c5b4950a831310f4b22411789824aea041d1990106101c08b91c70d361acc211856f09e613ac37a8d89075208ea08bc4070846045c1e983db07b2020c35991990d36008c2fe859301ca16d432a9379031252a4197901f06bd06262fe85930caa16fc011869b03120d6465192fc8b6b1acc2fe91af04a208a42789542880f487c8cc840714d652a41a54407a332164c2fe85b526f2195421186b30d36008c20394a9065e4842203d1990bfa16d432a85930b7e4de45748423022e0f241d68083047a1acc34d802324060624203843d06b201cc88b8cdd203e04540f9812107d228f22dad21f0106108c1288229004646646a7898f235e1acc2fe954308a752a45674423822e0f6c1ec80230846471c7f6921e8847020c08b91990bfa01842c996450b7e2b3c36c805d00b20f6401191a9028a48b208bc0830d66466434d80230bfa045c8e3842308a61bd42b786f109e619549bc832f23e231740a4836e89e7353c8d782510a1a457a229c117243d108e8e385fd0042018402990030afa487a1afd0bb0475087685e821d074a101210cc37106cd045e01181172352008c041821900c2466434d8593022e10ec63e94a90d6617f41af937924210d7e0118083043201848cc869b022e10ec63e85fd0d66353c03992e928750d2e8e58a748433466408b94a90b26020c359869b004617f467185bf0da21b6432a94c123524d448d793bd144608340bc825119ba31f413592b906ce0dbc0aa81c882f3016402e81ce828b08340e74117a332164c04186b30d36008c2fe81450b7a01840c4826b04da01bc2118251022e15cc2b780e504323b848bd92fd06560d2c85d91d6822f13cc0118083028a01842fe91990d66062413582510b261a6c21e8cdd18fa00dc08b8121136a02dc9704145a332164c04186b3004617f42df86d10caa53048d7954300de05142b980e5043215f48fe4145a41e4662041d1990bfa05148e3875901062b3c01183d922f1020e0a291c70bfa46649f886b30d36008c0418441087631f40bc86d10b6a45443788ac50d2e0bf4180811d286a3c9a0bcc023233205148e38083088210ec63e85fd27e217044c78149158a1bd490f40838bfa4fc435985c30b8e1a4c3688ac522a21bc404183011a2105168cc869b0b26008c0a283eb0bfa523c21d8cdd18fa516c32986d92bde4fc40bc850d22b20484aa7823b94422a920bcc6b3004617f480f85512a7608ea0a2d1990bfa523ca2d86530d661a6c011814507b20f6c27980e5043206241ac817900aa4bf20c4c59328761054aa14179869e0d7c1ac94d302f105168cc85fd291e44ec01191990bfa516c36c85932bde4fc4329948f295a1b44a6082991e6a1acc9de8a5309e615bc18a917b0312039410c814513664ba407d943b03963a0422949b38bfa516c3298f6e83130cfc35b81d10ae607bc0f58ae90a863f148038e8d208e423c0878188830f26cc5488187155527ae4f589e50aca2ed2562c6b322a21bc4180836e95271bf48964a538c22294c562827b152548c62b38ad2936b18444da522d8c222842565c5270ace2b2a4dbc9b7154b2b242b589b8936f15a42b389b6880f18445524083804617f40418149080d48a601a92289d5719547554a798c0a29e2570c60515c134462e186930d16165c6889002a45300cc01091af0caa47c2912c0d9267d48861799306a43f181457dcafb0ac22b8290ec0d909f1471e30892ea95d32ba48e35211a03e332a907c5fd2c8a480a1aec34b06ba05fa901c611192147f6908845388a605ea8f8c0230bfa3c9c4c785be959f2b3c2b0856315912b3e5678adc98eb1234037943a80eb01d463a852718d928e608a817e945b28e451649b5936a15a455c50d3a1a605ea8f5ccdf0ab634128f4c06f094d46868d0889ca3cb159c6784193840e0e9c0c9865f8cbe02f4ae342398472191a028c17d03020144a6251e38ab6159c56651e1874e073a567c5610ace2b3a8eed51f14e508ee2cf826b134244ac11d51d792b205e28e3cad90a562b728e2c3d901c90f3e1e783d101c9470e1688e4b05a946e655d8527157146de2998c8e93d715a44f551ad83e203928ccc60b233146a68759178a3434d74a224f8b86e23e2a770cee1228115c62b88feca33f15a42ad8a3ea3332be48c7c56f15e2156c56f51818ab631328bcc5731fd92be664c8af8a2eb0f4c44e517184d6309a8adc66b01c93cd61e4915a9933158456f4c8b8ac615846604a41ac7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eb42c59519269e1414ac28241161e2d8c2b596310abe06d42a485030ada4ff438283b50efa1f9c913959512024d2a19dc3b706762edc242855b0ade2f2219dc3b7090a3b6c18e86e114fe0cec27586a30d7620dc3d68b870c5e170c2b38b1094ff1a8c35d8837102a322c520c9bd143315bc5d449bd974a157439bc56f17651b86351831d0d7620dc40a88010dc20cec61b90011622170c5c446e1aa32322c5a187368a1f0ea4370900c876f12143518edb063a1aec41b91a7121604940d38505042220fc3e2883d0e2a1e1c28790fb137a156c2888b63076e15bc5b585c318990ede1d19445039e0edc5b549bd8d461aec41e8715222a2d62287c2110d463b6c18e86bb106e1eb4552850f288a40347758a7e8fc30e8c0e486e1839e4e44370450f8d463b6c18e86bb106e1eb4552944514fe170c5208567169d121628789eb0a1e3b6c18e89bd23f61a8c35d8837234e242c02488350f460c841a4883f0f8a20f43f088150f5a162ca8c934f0a0a56141208b0f16c615ac2b296310abe06d42a485030ada4ff491986ff0e0a0ed438d87c90efa1f9c8798433244e12146a6934a8a1f143c50c8a9fab222f4250ccedb0a1e1a8c18e86bb107e1f1441b91a7143243ec1488a9e8a1f069c76d831d0a0a1a8c18e86bb106e205441a834b1916136c3c083290b86143c5884781971215845c645058d4652f4a8c804d0d7620dc40a934f0b1620d43d187ad234e0c84485824116c62c3c1a487810a06141494b4f05a22a271a1dbc09b2a5a0c2431582ac827b0edc09e8346953f2a7c2e18a5e9dc30ebc1c081a91fe9282e2ad8a0a8fff162c3ff4edb99aa2a9c2b78ec78ab62aaa370c3790dc1390e1d188869a231a6c686c3a90caa4502679c2110a7a3b2c9c881c9038e13ac0f793dd003a053a678c65328b257923e7d2b50e791c26a8b88ea8a0f3c14475410d89e62d2200bc6a30d7620dc8d3890b23f6012441a87a306420d2440a858b269e4eec120810d0ad220bcb18856b0abe104438480170a0e1f3c2968432821b012435d8837102a162c9a793bb048220bc0868411252a4a625e0c05d04a92a8ea728a6311222a8a544ca89149a57d45334b8f950e158454148ff8cb62f021facb1b07ea1bd45c7953f11fd29d653a856114dd33565568561154d33069c381019d3204047d84cb18c4a43724d7c9af0ad229ba653c49f0c4d329616b94c905b12e1e5c48567170d285e50b8e9897e315844704b0fa23220d435183210a1d1e06a7385488c5f2fc45874549809a4d3c2c586a30642242c1208b6306921044086870d0e121e0428385470a9218bc9a5838105d2489a648ccc50aba33b2647cb7f180e2cfeafa8b208c13163476a865d167e18245a94c8ba97a162ca8c88c9847a10a44644b0d9daa2c3263fcf7b1eee223262ec1b51cd90a6e6018b12833703a414d402b8056066a1e8c3d122c531561e39130929f0e944a74ba381d22e8a61ec189212d26862cf89a083d307a47ad4c3587423e8a2cbc41922b106262cb818886ab02341aa435b86b6390a618c06723a91c0601f870082970b740a540e381c6329214dc0470535309601f930a8c07194c301424b812e092a215c4cb08551cfe183873e983f03ccad441ff81e607fa60ec6512c6d3046078924285db0bb4a364c0b8c9a329a602d5611961300e3528f589687162c7fd8f0716864004214823d11922e925f8c3f5170d2f061d68ca891933ec446494f8975b1bd44614a2d945a14c4a6d4ba18d1a3b6a388d07d0391143e2c593bb0a1e1c425ccca290abe336a4fac9f50ad2156c4fc49f59806157c4fa4b698d76230e41f87c5107a1c5418488c32a592b86603856118392b2ea878561178129b6ac68cf093fb301c2b489fc87af0f5c1ea908c8b33085c9ec81132b8d14be34b81150b31114e27e87d9106d0c760418605063a2a2c041831d0a5e114ca5485ac93f7302c5bf8b212c022f72229c31d0c16020c544431d863a182c57c831d0c16463a0c9c0d703250c76297831d08a627ea509cbd30ac22ee24fdc31d243d27063588b6891ff2eb42b38bb8863b14bc18e94a911fe2b2c564855d0ade2b6a47fc083138214bc2fe831d2952164c4fd823d291e516caf78a13024a51ac47f49fb9c6229b44fd431d8c0a14bc57084eb24610b16162831c968b55ac52b49c1968a2b8430289c0968b14bc5a294a9136d2da633585f2968b182c4dfc9bf15bd2ae678c8ab91809290e5c1853116fd28ce51985610ad2290a519ccf30aca28c2512cb451466159c5124b458ad215ac6624b3d8a62535a583c4f1195e15cc8248fec957b1a8c34f8c249573149c608419b874200cc00e8cb121420a240cd80e484ff3d84aef827f1fcd2a96a7f8a919982157467445b58b6a301a53fcc470ace30f2535cc7f0ac231ba529cd0d296929066038cfb16b20fd46374a199916479466a4a11a99e3b942534a07983e14c460442338466158c2b08bf893c753742b48567140d26d64da8c050aca27d24ded63f148233c2454c9bd11522b72447cbb70a4e2f0a297c52f238d1e165838a8b14c22a842e18ab0895f223c35e8125106e07243d68784813f12bc13d809f1e5526ce2b5855f17f514be4d985930a5e17f453586112bde08f40418a7f237238c2297c52f0c222ae2443c69b0ca6450229ac56f224114be50889b31432) (ReplayFast.packedGroup 6 0x2c9a1bfc5490466005c18e86bf106e469c4da859105220dfc1d985610b1d0ece5bf921717b90dfe00b82330a9226d418e859105222b2c2a281a70d7e20dc3d691a706fe1584543437f96422f945bf8bdd13f6090c191916f04f60dfc08583b28b232b2c4da83a9016e21c44138591049e09349a280368b2326d435f883d0e2a285a2c7cb83242e2f822b6d21717bd152600b831d0a9215b45708a43191e2fc43cd456d8a92005c18e8ae1191e162c5f88b7c876704c41d987ce8a9308cc00b831d0d6e2a3c35f8837102a20044da8ae10b162df44648ffa8a0f2fac2988be4846708cc00bc5910b1e141c00b86a3063a23ac35d8321071620f438a85490e1215b435386088adb0c742d2856d0d461aec41e87151c8644545984709802e2aca2a4c01711d60c8418e86a3071604942c8858f0b4a15242b68a2504221b84a228c3f0ace3122370cb6119211a9e18e91148c1327640958b5c8b23164400b850711d61a8c18e86bb106e469c41f87c50f5a2a8c559456d8d461aec41b91a729ca20fc3e287ad112215b22c8c0170a0e23ac351831d0d7620dc8d382910b22005c4e14591aa4e2b8a2c7c6a30b1e0c7435d8837234e141c00b88eb0c1216443538a492a4e33ea353c31d0d461aec41b91a72bea2764a938b5c8b231644190831d0d460e2c0928211288a2c0c18e95f509b62d442ae8b6e8c13005c283858f11d6164418e86a30d7620fc3e282910c1229245bd8feb1a45182618e95f513b215a45ae45918d460c7435d8837234e1eb441f87c51545163e00b8c87002e141c59d831d2bea23aa2b6c6a30d7620fc3e288370f5a47ec190838b00920ebc8898e4d07c5141e00b88eb0642141c351831d0716270c0958ae28a1f501c16c4507802e1a8c18e85070d7620dc41f91a70f8a143c87d88ea8a1f005c2b6850f0a0e1a8c18e86bb106e469c384900d0f5a06141c08c3f03322d84662456d8a1e005c28386a3063a1aec41b91a70e124034351831d0d7620dc3d681850702005c2ae856718920664676450f8a1e005c2b6856119ad15b62b3850f802e2b8a283c0170d460c742878c83042215b428393868adb005c2a4cc650ace31c2287c0170ac231c2282c23d23f5140e2b48a0a87eb1aec41b881510020fd2242c125047a33021fac58b2776232478342498492317c2b18c6c853700ec79142498ac2159c631412994da563468b40178252005c124829b07690cee7cc85330a5a2ec214dc4850a4e14cc2758b9c8493005c09484850a4e159c5d340178252005c3518edb063a1aec41f87c5106e1eb48d3890b04920a6c57484eb0a2a221c19d81b1036a0e041fa8e6d07423ca442843f5986614b4620433b8d6e28a42968a1485370924094831d0dc21a8c35d8837234e28b42b5952729b232fa124c6a31db60c7435d8837234e242c09281290d6e2ba4679850f0a2a1a9c45d4129853626bc14d80170676141476d831d025213ac12485690ab61a9c2b789d084930c7435186bb04921bd435888c314ad092635186bb106e469c485883f0f8a20f438a8609146231745ad41298d461aec41b91a7121647ec02488350f460c841a485a5054209242b481290a222d8c2c78591109e140a124c5a504920e8444342498d461aec41b91a712161eb4124888b152d0a6e19d8505002e1a8c76d831d0d76152427587430ada0a6c2ad86f50d62230c2b78b1485371a8c18e86bb107a1c5440688370f5a0fd476a829b16191d661d488868e871a6c35186bb107a20345d88b9b18062ee437a86b1121e1cde4618b108a93141419d86a31db60c7435d883f0f8a20dc8d390fb0a92156c353856f14b51c3e35b86248a931adc28286a31db60c7435d8837234e242c0928cf30422069c00b85a50fc2152219dc33b0a0a1b862b7823a84930924500433b8a0a1a8c76d831d0d7620f438a833b0ada286488a8b108adb005c68885048677141410880170b4a3b6c18e856d0d4e0cec2b3855b0ade2d2a353c6a30c5f1aec41e871522290cee35186bb106e469c4858125034e0cec5a4944509e515b635b86a30d7620dc8d3890b024a143e67982110a1d15261248a968a0b22a456780171db61a8c18e85490ada0a44282456d834e1aec41e87150d6e0a8405b8c7f142652a42a1837921ba3cfc50b911122463a822a4c1a7002e2b3c2d286a31db60c7435d883f0f8a20dc8d386b721f60a442a4856d0a860de418a90ad0612170eac98a5c8adb52a43c245498d461aec41b91a7121620f438a88350b1a3b543538511067514163c085c31622158458b433b965609268fd86a30d7620dc8d3890b00920c8441a87a30f5a170c1d7838112720d1c087822504921d0c0984017863a0cec00b888f0d464eec2898485976214b45cd83b509d626f21dacb3d176214ac5da40178d461aec41b91a70d6e005c4858a53024a0ed467989be876b1d6447c433b9db6121419d83b5076f0edc2b4855b0ade27a21dbc9e50abe1cda1dac31d0af20ed435186bb106e469c48591fb064220fc3e283b70a0a15a428889d5207e1bd446186b10e1d14165178c5d16b10ede351831d0af20ed435d8837234e242c8fd8049106a1e8c190834905420edc2b481290a2221ac5b1858f0b22140e37f876504910ede517855f0ade33a21dac6a30d7620dc8d3890b23f6012441a87a306420d2441f87c5102a)) (q (ReplayFast.packedGroup 6 0xcfc59186b706e23cd436c945b299617747408365027609fc27e851e84ff129477a8e192ab209fa387c01f01ee12bc20cd31b288d0ffe35a94ad088e106420a94d128fe57542fd40f781ee3e2c25740f7895e1c3c2c9801f0d3603dc32a83a505a20b64134805b295a111c593841929a103de257801f0e1e164c1e086b514821bdc1e49447142a0ffc18580f728b617142ee917b2a920d9462b95bd02ba3c6c3c24863865a254a1e0c6b506560f0490c94e122ca225cb01470f94821adc3878543164632c22ccc2170b324472387c4af1692218c38785c690c712bc55983a710c52ace2578ab316931b64431c37110c52ace11d801f22f61a6c35b913f073e1894a28937100422aca594c21b06e20ffa00fc01f074e193434d86f70db5007e00f8a2295831bf41e494470ae60874543401f8c9a1a6c80c9639095e2b041cf94470ae615bc00f86691fd92b06326869b227d10061e486b3080129061b884ae8b5b16545948ac0895f16b456784af164615bc351927b27aa145453244af936e1a6c68689b71692005c2b78a41169e085c1d386a30d36286c54a84af09e713cc52a4b4f969215bc3704b498d6e19349f88275139a2d0e24c8624967b0e8c8a04b3b8caa1a6c8b34a1b95262cec43d82171e0645e464e82f114352cee10b94751e052736769856f28411f863f0856913992c3e30b948e8bcb0e8414785e4823f12f42f18161051a00dc8058557023e4e8a40cc8191cf91e5617083e10f29232660e805b07dd0b96172920a852f07ac072401f8c9a09d42ca94ad22f62c3c334801f052e2322598c2a91e992ca62ed917326d52c9e6349225053d2c8e2fe93f106392c5e2b58a00961f50849b54a378ca628ba3acc0ab295d147e28f83fd0eb228da28fc6a10a3d2c360498f1b2af920762ee959c850f166c143881c951f129c5474b0384e2192a580c6652a6d0f6e1ed91c4860b0f6418249b3986e189c4d94ab3898656f2551d26d23f238ea547cc3708ce02e24e6c9cf0ace2732546c5fd0b6e2c02544c29301c91cbe21e8cf08dd3461c07242b5a14a069c34686ed0dd2155c876910b056a06dc0dd82ef206e3d4c075872e950f19a40724a7f865257fa536ca970ab62a6a162c0590589003e34586ed192a003c9c6802127612996564855d15b508de11b8fd294531bdc1e594c08e2f1a8c194871689fb13f4514850114551b8e50c801689ff568c34886e30bc513f627f84fd146d292676c8274948b1404acb49af8c9a09cc4d7854e9487158c56646a78d4e157c51dc56915b5148e5748aff15da148c5724a35948a28d42918a3a946317f4671831c94331994afe8ca9051628624fdc9fb0b6d13b62768808945f106c2e24a258c92190c33493c09443045c20b92ba943f3c347b48002943315cc1ee4a15a256096c3784a0b87ba454200fc021003e19a414b8a0989821922503c6450c8e1684260441b88363c4a4feccc30ab6159c66749d193a215a42af8b5493f7166c33286b12252191439c954a8f670e043d9911293a3273c2ad89d093f3158462749f7985e158461549f38c9e45023d9c279030a1eca4f2c5251469261e4f289d5130d27c62ad8569146d279686f8ea708ee43824eccc93292d275623e846f1d5114260cc8509097e155a213c695084d0a762d0829d1391268eb1a82d08c1333bc2af8a348a07140c30449879d5a11cc872497992d625e44d18523130d272625d92e4937f118420d91e90bed214616782d90ca2331a349c42d085e2d2215ad10910a2429205ccce701720ad43494133821204cc69349bd8066112a4d9d15d19cd26bead687732a6d240673d846f1cf123e647c85cd0b9e436247cd0730b9641ea464c27519564aea45dd1bd0bb64daa421c2fd052d114e2298a630b1a2982229ca6514b2293c5268a571086114c35c488f8ad2295a445c0e901de3c22153d03d1e420a9c830484f909e39fa435c8211a2a34042928cb890a318b4885484fa10211cc841479381e20b7c1868793240a4824a76484b99461962159c2b32a81203607782008d2702e442544278d26109a21cc5270a6610e23f0c9cf0ad62d223e7cc6f0a4e31da3c2c7850ad615744e84785939a157c5a547658eca15ac2ae8a028ecb30ec2af89fe8eb3157450f4743965a156c59547098e1227a42ad89e48e1315a42af8bb28d4f26ec2ad89b88c1328242af8c6a8b23467c674855f145d163e2b990eb19450ece9cc82339756337200bc017151a005c119837f950615a44d84233876608cc00b831d06fe1d642c784cb110e0e8c275859117ce2c8c5f983090a664eba2c8c55b0af21a8429386bb106e20fc3c387c50b2215bc5928b8117be0c24736953304f61c4c15681d71c3516462b78be88b1f2f946008b210d420c2444688b10e2623fc6044549936627cc2ae89f887670ecc00b8b8504660c7460986a10d7620dc41e91a70e2a301c2da89fd0ace08445ff8549165244545f64549816e4e1c1d481cb024a06645f14507abea27221facbbf14410ece00b831d15120dfc1198017063a0ecc1fa86a1180215a44fb43f5802e0c74119837f07664eec5418569085e13ac4f843b384220fd405b938707521a840e58135180214d42ad8199181d0dfe11980171506159c2ad856f17f508ce2a48233002e1adc1bf89b517ee141ca548a0718fe22341848b210ac2) (ReplayFast.packedGroup 6 0xdfc35181270d763b0441b87ad04de091c770963c84df1a8c35d88370f5a3b04095856f141a3b842b28c44843b0dfc0938017136e087451e80b5024e57d400b862906fe26dc10e82470af258f412cc6a30d7620d43d188370f5a0ebc1a291130e2e3fd43898e3b01e61dfc3b18778848f049c281421d8d461aec41b87ad0ade28343d98a04816b0dfc35181270d7626dc00b80b5043a1c2441e8715106e2004327856f097a3b4c12084290b1215945e94241897a193c7ba948101f619c432d85751512191a10ec0b506fe1a8c09386bb107a1c544db801713c21c243488f04816b049c1bf8017136e02d435186bb106e1eb410e855f17162e541d791690701087635186bb106e1eb42b78565171a1ecc5cb40b586fe1a8c0938017136e27844ef86bb075e20dc47387ad138e1ecca9186e3104102be1d0828f07de02d40578419012642cc1eb8c04824f182c4548127073e26dc37e83c70ade55843c285d901c615cc10e41278faa049c120824704b215943de8adc84b31ef44dc4247824e26d2120c9eb024f26dc28386570faa132c2ec83b709fa207c3de83212ae2090412386a30dfa0e942c58ec10d764eec0938837107a20d440a882f0e2a1e8c9a78411069245fc38691bb132609bc32d942d04b21bc240fc569150513f61db87d50b1626c435186bb0f7a20dc50087d90ade13f23dec6a327aa14649dd45078faa1e143de85072bea15942b48b568a0f141c190957713a615844e747d58faa207c57185691385207e42689b7147a195c25e881f1da610a48348a32909b15bc353481f8dee0e9432b84bd24c23dd4a008685015e1924145881e9043277c4ee89e913da279c1948a448fab1ef4afa85a50f36223c4d647bd93d61e161db95f50e9315bc4e84691897a063c61a86911f41127624e87088e1708f43cd408181e2020416f92f48e03230c5b54347a3820d1a2ebc32b0bad196637a86588d271bd48bc80d90cb315cc54391c5283d175e9aa91a51c91147e7ca8a18895f230c58a449dabea2742223c59f10c510662d089c887ef0e944374145910205121dec49d18e90cbe43d8888865b07ac1de4311865a0cba0f4cb4d03d10b2623f87008327074c2eb414b81e2052a07cc69320d1003e37b800f07921c2c4db400f936e003c07c83c703260fdc9df82c906220f3420c83c7079a0e9c6578095012657aca4a4419924e42f2164c01f088e26dc00780f9078e064c1fb83ed079a1adc30f8df1199616641648a9287ef26dc1d3800f1ac603e41e38193195e0c461d382131c2a02acaf581cf02263fda0c9c0f9079a003c0c988552179064e4db80f9078e0f2c00783a71ac6064c3588caf1c2a253c05586d5257221420c9c0f90d6e007c30f89b7074e003c6b183cb032632bc1e383a70dee084c0558a5108120b3c692816f02d604dc01a846b089a2a3a0c9c6511c2a500440f40f9936e003c37b828706220c3c0c983f701f2332a1fbc6f7083215d475e83f7210910660cc85751e8a399207cc6f7050e0c3c43d80f904bd064e37b89b7050e003c18784190326332a20cc6f70de21a342ba8eb31d79064e43d841881f345e4adf400f936e003c07c851f0dee0a1c7b3925104bd03e600789b70dde064c37b82871ece097a007c4af1996007c4db84af001e196407c86e1874e1bdc14386f124a21a0c8a08576801f26dc257800f0a3f332c07cc3c7079a166407d937501f200747fb400f874e1bdc14386f124a21a0c2bb8a1b0b32003c8a044af8ade2b3a223c6f70d6e020c18e95d1151a1ac4332859b2b5a1bc458186450daa57da10ec21d01c910661d286f70ae642f410d840487ff1994654435d851e24b47324287841e01920cac303080903deb239412803f06542c980f704d2007c32a8ed1095e1a6c35b8419050e0ffc1d489b6850f1954768859304d252b48bd869b139a3b4c20b8cab2942015433286b50a863f6c35a835d050d0ffea5686b5194a016c1ff844713460b4420a80ab06361d2413685fa887330e42b489fe883306542c980f704d21954768917b095e106419586b50b261a6c5174419a2ea26da07bc9b7095e065435a85930832147c21c8b0f07d63b4436886d90dc2285443180f727ee25aa21cc51f032a007c2578b230d6e14a435a86f50ade1ef446686df11861aec35084390e1f157465d46e186560a44426865f999245e228fc195003e12bc5918acf0d7e1ad437a856f18c2230c27944a587464ef220cc1950c9a3b449f884af0d6a164c45d86651f960a7e195829f272d06565678195095e2c8c2b786f50832196ca0f83d911a245e220cc9fd0d3e1f520cac9b70dea108c1e0801f164615bc0ca86bf107a1c543708c8d13f9065641087bd119a0c2444689fc82470e8c1958195026a052488f8122878b159c5a243c184ea4fc435b8b4286cb1a8434f898285af1acc19583d3283e2b148a8814905fa0f1214fc2710c8503de21d869b18fa14bc793401f895e3e2c51184af079203dc00f856f11a22c1a00fc01f095e106459484ae81ef03dc35b8529095e0f24a3a8b2881ef12bc7c580f681f3085c1d3865e81ef03dc00f84af0e1e164c07c8655074a0c441878269267e0b5c04b94ad053e511c860832b1e5903e607c8a2284ff04547d240f98e1e03dc514831701ce12bc2b98f672c9a42fc00f856f0782068ca2383c901f2))) (q (q (ReplayFast.packedGroup 6 0x1c36108887112ce02dc1d48167039a040447081971dd210fca52417f92d6264c1088871016e0ea43868135039a065c08c8ee902fe10fc2a1499392ce0844438896b020202dc1d485bb11c24d14774496b816e209c4b549839d4a20cc7a1496b8422455a4b3c69b1fa9254e11e87c521f1191e323812522de1e648d391ff0f7e3ecc9574647816e0ea49c381cd03e63b3a196d41f0da21b4c8208647065a072a340c69b0d01199e78b8666929f177418093de88bb189c22e46c38aa61302003cfdf0d863f72002c4e90ba2001c8138015000a585422c494b811e4b6a4a4c4dd1639250612995cf1b6124b60bc82508e5f0e7c195893b1e6919de191832914cd19d635b872f003d099633a867704ca0c72464c3a70d361bdc94946c78d5a1b1a2f2c6550b2a00a414782750bca058446449278d364d9247bc7bf0f861e1c38a910f2a5a08f42fe93f090571ee47cf457b8af620aa473d3bd07a644e238bc717155d23962b990eb01c92386127824d006d22ee5168a34912f174427494368ee70ef446347398ee61ce2447c0ad002d0d761e3835d1c3d176613784bd29f21762444cc230ac23032440c653291510661d0869b0d221654779828f290a106460290b326da239488d894090df0e9c37ec6fd1339218e7f8915c905f0c7435d42cd80b24f74af082cd22810f7606c80d707b920862ed8468903f464c2b98a86858f0b1c18a40b98e7602e240dca5906122aa2405ce8d213e11cc84e47398e72464a3fdc46f1d251f56817903308e639823dec01d13791edea0984c08f0b0bd47ae477f85ea464a3bac6f30d5615cc50546c78c2a1b1a38bc30914bd1c4e01980b7104e438a1b6ca1f11ee11bc1b6470da6f200dc1278c3c8dc71a64379890e8dc312f460546818c9a2a4a318c58d0d011766329859504ea12f451245a3901618c22c5c5950bc5162621e844318f91426ae8861f20a9141e18a84510c4e415227fc4291ee913f657f856115c913b60958ae489bb2d7c09589da84c7098c2ac8b7289b716942a085610b86091453744c7a826131a25dc4bb29f112765eb85611779121663985611909114e275897487e31acc1f8440986560f4c9aa437f98f20dfa203c5270a662aea201c09701260b521fdc689121d0fde00d802f089652021f8c3d3289d0cbe04b8ec880eb01d4275832f07df30dc296853315b10fb630795f4865f02b419780750d6e169427586270c16316a197c57d00e90a361468fb084b3142414e40758c1601d2059d22b19ed01d605a80b3015a09641f680750d75096605a80b3016e1adc0568379002e169419790dd04b23dd424b8542865f02dc15084cb0c4e127c23684a31e7e259c7504259816a02cc0568acb178e38c4242946a81672ba405680170c9e02cc25e8ed3015a1adc35f88370f5a16941298379002e02d430f90570a8215841378259065e2c421f6c6a315710dfea5f8c6a80eb20fc3e28837234e01d41da90fb15710d260ba816f270d0cbe41e8715222a2e4a137c64f074609bca71834884b357d40568b39002e18a405a81a70b4a0cbc2b088e104b22cba197c0ad002e2cac3d98b3e84df066427f40b3880e57d45e340ad8c1602d413783a7065e1bdc05686571faa5004a4c8689053602cc10782b58cae50041d386f729323f54344829b230a02dc9c395c702260ad41fd8404856b3fdc37785e285371bdc1d383c721aa332475e40b3874e1bdc32b9499280208741f880b2843b3d8c10e8e9881670e9c37b86572932500435b85a5270e2ba414d83f707da1272056c0b5041e02d4137832f0166169412983ef074e1bdc15a86db0806069c574939106fe073c0568c5486ff10240b7837e88070e9c37b8409034e07249ab958715d20dfe204816b07be0dfa15ac6b7016a0e9c37b83ef081202cc1e3881b079a0f2c197826f0b4a1b543278403039e05ac0b78ae9056a1ac426e90b5186e189c4d987fb0171100e270826e87df02cc0b4c105262102ce37b832f016a09bc1d38405016602b40b4831714522ba415ac2b5016a0a4435b8452856b57d453a41698dee193c8c2948c816702d41d3826f0d6e1bdc20185a5065e02cc1298405060e073cae38169129204d41f7829123da49443d48ae90d7e20f438a86730cb61bc42a986b10c3e0ad482f43fba9321bc40f5825e87df193c2d191b320110ede1238bd486bb0d747af429ba70e02dc15083df034e0a6c31384a308da127c1db83ef0cae0fec24ecf631d321046115933a87df3a844198f3e876f351c4198d5a85370a6c86e9029219a3d040b681d71e4600ec751429b82d605bc81b90ed1ea63b0c0eb829a86ff36146a38daf0eea366a059c13701650d2e05691e109da3dd21a4c4bd12950cbe05a826f048202d443d832f09b615bc2b98599015a31540728c9505ee1384370432f90f6193c2b7857309de315454386e084df003c11e826f065e1e6c1da432f8d7e20dc8d3800f047a0cbc40087b6865f0d2c137c0b50b4a049c120c241061e0cba123c0352935090610b887b192a15bc7819102843b08ac7e9412784a6003a05ac60b136e049c00b837f016a087412386a30d7657d48fd823d015e127441e8715106e2004327856f097a090476984290b1215945ba42478d461aecafa91fb106e20f411e88010e2a02bc24e864f097a090476984290b12275a10ec21d016a) (ReplayFast.packedGroup 6 0x4a41508acf1152098c1468147013a037c13b4147830a335206fc309075e1c643d9409d971e037c041809d09f9037e10980df0d362b3c45484fd0de6272c13b869b11522b3c37989cb030a04a41508871028e165466a8263061217642c581610b12196c13c912911ee0f8c1d6820c828f098c5678871028e06140948cd515f643bc10e41478c2a065a06fc129032229d406f814716ee0a6c1228fe32701037e34c88a9159e1bcc4e5821909060734094818514d60c24454921701be1e7c8d382690f161c543df910f056254b473683e304f2026c32d81f3075a0cb210cc69911522b3c37989cb030a04a41229381100e1e8490b95f913ed064610c8a13093a2a7c5678129054222a434c86f311562f1c0c884db0f023ed43c688ea84332be409487b910460614094911519a9084e1098ae90d7d084e0c28cd5107a1c5488a8128832306440c2c185159d073609482a109b632642a04185843222a4131812905420a340e688c904260c747c58855015a120c57082690d460ca413d949f14521eb41c18575030a1ba210cc8a904c604a4150828d039a232437b821304b21a3434a82b5015a0f24a2382190602454215ac129090609a413d8f7b056909660e6831d04c604a412c80ad09062b8455e826906521aec13d88370f5a20541c181850aae12a431a858d056b34842b08cf884b3073418e944704ee2bec32d82b484271bdc46482590c9e12f41099185225e190c3248bdb1e890ad6094869f0d7620dc40a8905025209a490a88ea839b073453a429b82520a844548c97051a0e4a0e6c8a9039a232456741cd839a2be2134cc211a45073645483a7039a4dfc27e421384260d2a0e6c4fd159e04a41228263054222a4146864f04ee0c8c10e827b039a0eb495641cd825209ec454826305420a341348307061607343cf880f2b2a196c8c94277953a158454b4269864604a4122827718b10876571856115f90736094824506e6485ca738bdd0ac22f82094c37f159e170c45481cd0252087432b82b51faa500410982070d0a2a1c2f14129839a2b3c2e1896704d2051c0568128843b2b3c2e18657039a22a47ea86f728021a243418575053642f410e448393f2311a1bfc1cd1f1622a20e6c1cd159d09260cc86e4839b09a427e81cd04d2170c2a788a9016e09241bf8483047a1e6c1da86bf224a13fa241c24919aa22a474c83070af50dfe454837f178e08163cd82050af5073613485c30a9e073403a88a9090a222425d8889090a051c2a7824911520ea4137819926e61274694916d024a257c0f9890b047a469c74c87bf296d07361348aff04d2170c30181cd185e0dfc636854f115202dc1248b970d82320c24185190a2638ba241d4891ff6145424146c19eea3ed421490691901180e454917504c5073654e82690b86153c45480b704920ea43018bc70f3608f40e6460384d2170c2a788a90492180c29186468c0722a405b83b50d7e20dc41e88010e2a13fc11e8a1689ff16bc27f887c8a9f22a4080824914d62ddc2a786030dba313c3608bd08dbb22a4080917502511b06454810114a6191e19186bf1c5e528c4a9883e8c07153c454810116ee29ac094801715c209bc627843d17a1153e454810116ee29ac09485610a9e005c570826f188e10f45db454f8ac222a40808b7714d604a4124854f1d320c1c2c086bf1ffe20fc1d687c5113a43a462381251c5e2eda2c0ca5316ed153e45481010ac209242a78bb68af715ec9d7454f847a22a40808b77025245d4623832314a6528a124c24909f907367d8854f04f2049487481cd29861efa2a7d16f0f3247fc19183a91f623a6413c830707064e2c0c281f322d912ee1c9849d087b0ebc323439398961584628424991520e4c12481010c1629aa1c9c08311520e4c665810100ea04a21c9cacf063a22a4137810101063ed46298bd900ea191c1d78ae084d309a42e1428d84de0a42134c8a90dc62b3a106c6af1501081611e90e683bf08f459141978ca61abc34c85812952164c22185890d2e407c2a78c1483232e4c2b08b9683131ab4362417f8a4a468a09ad0931e8a3f62080c69b121e04049c383a922da044c0cb809512ce02dc0d384cb0542169409a817f1f623d8c12788e1131e488c2058189087a209c979967304be1ea488894f9274a17ec6758017032213ec236861b06f22c244c18e9f111650f44198f3c8323259c0bf8f631f620ea4080916d012a488c1279387022659cc09a898f11c210f4a7c80b7104e097c9d285fb031213ac742862482ff04d40809387075245b40898197012a02dc34d817f11c210f441394f928260e4ca5593a082ff3a64178896725e504d60809387075245b408980950d361a34347868b290a04d461e82690d8210fc0bf4135826a04049c383a922da044c0cb8095016e238421e882729f20644a5587a8832304049c383a922da044c04a88e103121b0409a868b290a1a3c346869b0512064485a817fa28e189209ac68f02024e1c1d4916d022602544b380b71f623d8c4709223104e4bcc3c287a8820304040bf8135032f065c2ca94852c7223841468036832f10f425d417f820200a438983a9016e07340ef81012c721654a42869b24c200a408f82052742048434b86dd1ee60832080c6e312d6084405b83a90e1a05fc0b281cd10e2259c05b81012b6244ec47081970c05)) (q (ReplayFast.packedGroup 6 0x11c79081c5013a36e40c084e1228106060a89071008e3c840e0901d03763ff40e981c500ae069c04e80a51b7202f40c0926f228106061508579014a36e483180f303fa1d843b482cd228240f427b82c1009a128c8309079044a4a720a8c0471e42070480e81bb1ffa074c0e28057034e0274974815102cb44ec73a4151a0e615e46dc80ef03fa1d849028151207a4a3c0a6847720c641dc937858482a3137c6dc82cc808f05947fe8153203a054473a804720e202740c0857d20ed060604a80e9034e15e405292e920e611dc67b871d0e421ca43b181fd03ae41bc561901102db41845d1906282cb054c80e81511cea00ec074809d034e15e40528bcd0ec21d7c902872919ee028c236927082af15f404e41538b0602720a8c04720e202940b6849b02a605940c0413784224072023c04701d203ac0e68e74808f027409b907702a23f040b680470852069c2bc80a51cea161c80e87790ec21d7c902872919ee48fc0518f1520f2132c8cd4151826e055c83b413784323f0409b81b71ffa02742bc847d19ee1c843b18bcd02a2407209bc2191f8204440d380a503ce06f409b907308de087426584cf20ea433c2a987a9098a0a4c67592c4843b011c0c581b782a639d209bc1b7203a025410c8fc10222011c0d3809d0af202946dc821d0996028c396876303fa075c837939106b60d841e781372af6108495c8232843b06dc80e8095008e069c04e8579014a08d405187270e5a1f1c3b181fd019a075c8379411158640ac83a8f0b2cd9086602381a7013a15e410c851b20e608740db901d0ef21d7c39480a3099608d6267941120e9087602381a7013a15e410e84cb01461cb43b18779045f160c80e421d9ffa043c0ec8047034e134405187270ea206342a291730a9641d210cc09d0502011c0d3821d0fae1cb410c80a320e6132c267907522e61514a088ffd03b208d210ec1a7013a15e48b0876317761de47fe81b720390866206846f008e15e422d84572aae172406684e920ea160c83d901d261e0a841899063054a4c74830418b99ee03a49734069808241cc0118069014a03bc0ea9507247e228438d88f90ea21f8c37782db20de03941d881eb03163ff20c0c3190301084e154881883eb4ba483941cd82ca40720c2d3f3076d034e9028cf6814b03ec07f8f211cea39f4069907b01fe040c80e80fb1e42041483180e70e3a1ca40c28197039a3e0c73a819120ee00ec2be81f520e63c5423c805f20f21dec2658873014a40f415082a50b76095483041f5832241dc236934320e2208423f9078832311f4240847720e241e41a09072830b034c83d8103203a065c39087630e3a1ca438d875101fe39d4081901d01f63c84082906301ce03640c28f830366396c99981fb174640f415083e120c24f04115906f06f6460c90d8ffc830b1c7439480d320f603fc73a80fb1e4200ec081901d020a418c07380d7030a07d4050928d17460a840c841f5834e06ac7fe81131fad064681e8ab720c1061638e872901fe39d407d8f21020a418c83a818520e606442439071099e4ca4993887305420a942d2903d178241820c8d075030a064483941858e36034c83d80ff1cea019c07d8f210116040c80e810520c613940c24191a0ea064439087630e3a1ca407f8e750206407407d8f21020a418c0fa8579101a0c24994820da5d241c20fad07701a641ec2348821157617a43658abf0a562b1a0c8c0d320f6040c80e81970322123c61b41cd8e421d8c38e872903664ac471e419783ae051a0c8d0730e421d8c069907b01fe39d40338103203a03ec790810520c6039c0c884e520ea15f437782c320de3ff41f092ee83231c6c0458185983e051e377906e81a703fc73a80fb1e4200ec0738147030a3c5403d818520e613a4082906305c603fc73a806701f63c840458103203a039c38d80d30fc6074c7fe4185830a41dc0a39071020a418c17180ff1cea019c07d8f210076040c80e848f237a41d427384cf148e3ff40698e7c830b039c08280ff01f63c84081901d028e41c473a803b08fa47240c287210ec61c74394920500ce418c06c8db901a63ff40d581d303362e8c05180a103f6198ca0e907520c2132c15083e11f0613a413893c126a241bc02e9073071e190431c8255083a070c23285be81a71c74394871b028e41c4082906305c603fc73a806701f63c8401d808b0206407407380d3183e1f8c83781d51f8204640c884cf20ea154caa981a5034e2e8c1c890608323029405182a5034e4f3c83040d381ae036406984e909ce41cc83a94110aa6328c8b541858e3a1ca4831903d1cb621cc9468f83099e069c0d590751ffa044ca394147820a418c17180ff1cea019c07d8f210076022c081901d01ce36e4974907309d2051c83b847723921c6c38e8723183e1f8c394879720de074c0ea8ffd1f82061481e928d055207d41864185823203fc08180d701a64c941ad83612192457c2a894e8828f4ba483984e9020a418c171865b01fe03ec79080e7028e022c73a803b1861051e081901d01f63c84082906301ae03646dc81d703a607548378ffd1f8215f41fc82c3272215441b092bf02ae0f4c98b81cf14a21b64ae2822f04721cfc7858a6282531bcc35592d50de1037e6b986da813b04a445482a101be0a4413b818519aa04a406f809d06123fbc13d821c81bf) (q (ReplayFast.packedGroup 6 0x3e0c177800920e20044790804301d601c40b2809b80ce02fa038c00920e201a483b846d013639d423b80708137004479080471f0603ac0049071004a41bc17781d700d241dc02a907501224ba4839806d08ea1ccc83c8729222208e49994011801241c40528db9013611b4650961109be004204dc02520de0bbc0eb805520ea02440238f83013639d4033803d01de02fe8da91c88137002483880a51b723284b0884df093600461d480e1228213d2004c02520de0bbc0eb806920ee015483a8091008e3e0c28b809b1cea0044004806d20e6042c79080bf092624fa085c4cf1189004602a9075012201a483b802520de075c177809b1cea011c7c18011017e3c8407584cf2c2e1cca05fc46d280d004602a9075012201a483b802520de075c177809b1cea011c7c185170852004407580f31e42418c02791e724de41e402587c90fa2265c8398493229240f42e3889a8097015483a840f008e3e0c28b804b212210cc2d384cb058a40f2008c05520ea02440eb82ef013639d420780471f06145c02591f50e664d1c3a087cd23ee1d7421984cb099e3c8402791d924b6069c150805f2532418c00893d11a32418204dc06708fa03bc8da8138804b01a40f980470306011c7c1806920ee026c838851700aa41d4052802520f643148158f21012a133c46280a182163ff2012c0471f06026c838804b03e20294849906103e6015483a82e9004a404404a80931ffa071c1fe8f211092133c523402580aa41d4830862d20e2029483180a10946444481e93950f061fac93880248143418c3379078813705940349077013611dc0fa409b81de011c7c1803d03e20294849906123921c74394809b1e4206cc0508ba3054205a4831409b8e3a46fc38d920d240a03bc0238f83007a019c0f880a5212641841d6805520ea024c6509611205646b480882a1034e41ec78582db20c634644a58285272a00440e9920080e3118c8394069814a4a6c24b846d00aa41d4038907309ca01b404880471f06029483884a1093e39d483c80ef114248fc01188f90e36065c3f182db01ca07ac0f78ffd1f8206a40344071814a15f4923405580e2407402a8193043101c602a80a500e23c8426b81da80e301c402a8173013611b48de8f148137011c02a80711f06026c7fe81af02e639d4838804b0316132c10e409b833e0152038c23300ab015479084d7008e3e0c04d8ffd021601547909077014a05b48388071017e02f492d81a7004239d494c866309821cf40628545256901c60238f8302da41c4025809b1ffa042c04680551e4241dc05282a100e2008402780590982130c73a903d0a8a18a4033847d1c7e40741a682db0516418411282830efa4814382807b081a0954839407182da41c40238f8301363ff408580551e4241dc05280bb034e4a6439e875100e240740c084c50a8a063406281d9242604ca038c0471f0641dc04d8ffd02164a643a0807103de04420c0c6290752069c7fe8047014a36e41f48f89069a0a2c83092d30dce41ba0b6c09b00aa3c8404c8047014a4f9c02d84172a924cfc1f4844d069a07945438f7282af160c27c41339f82056473a409b80aa3c8405284d70132154c0f586c306ae00cc01085a10f5202f4543935a80ab41dc0238f830136010c02a901d01d606cc0998ffd0aa644dc838851702ae3f048e085790585055e2a981e72aa504ce02a901d008e3e0c0d99077022207bc0388741030101c63b081cc80ab41dc04c80471f06015473a80e900e241cc23b8cf7033a3ff40d7866302da055c838407180aa39d4038819d1ff901c620e80471f0606bc038823480ab4ffc8a5907708da0154251907120f204cc0ac8fc0826741cc20680471f06145c036804301160294084851b03ca0964a179341019a23e46938133253e3d143a3874f064a41843e587f7044a4244300853884b3145c02187d30fae1f2c3f684330ac614da12ad077008e3e0c26b88f5237a121c248849320e241e46718e750a2e03c483182c5207a169c56f4239854240f4154906301360a9c17880a5062d08d604c80471f06010c67b818b099645cc361854502da3ff2119c4d3043105b60238f83035e042c38d871d0ea21ca40b6818c843b011c7c18ffd035e39d407480a520e2198c83b81db8b0e13e20b6c0471f0606bc05281db20de3edc845816c83cf39440d241938996134c26b81e720e23c843968763032608747fe4193808e3e0c0858bcd0ab2064a10ec1eb0aa60fe210cc0a50afa13e20c0c0471f0606a4085907703024a6473a805520e1079e0238f830996135c71e8f20839b029486780471f061d5490d81cd20c61cc417a87ee839b011c7c1810b03a61d540c6854501e63ef20dbc2f70606418c02f906e80ab105c02a849b1d6906060238f8301de198c83892e9226e41cc2a284771c7d055e2a29136822307cc023852102f9017e0799278808f017c839811122ba011c8a94111813a13ac08841398082472202fc111013a13ac02f815720ee41c42378c368223011c4db405fa5d241cc0ab9077227639d423b8157227639d402396111e424ba4839805f20ee33dc38d8745027204440898fc11ffa146c5dd41518a7a0272023c15120e2011c79081c1203a06ec7fe81d3038a02740d38579014a36e40c08e75008203bc0fe8761240a01ec236847d20ee13dc27085848303) (ReplayFast.packedGroup 6 0x26c0aa85c9014602940548e411d3a3a542ee876b0a3639cc3a6874f044646ec3ed93d304cd02a62e491c9018e1c6c3a280a90bba431c3b58fce81533efc3b59066814b17242ed85e11d3a031c83640a388da026c0aa85c9014639040ea83bf09223a52051c15508da17248e4871b0e8a1264052849101450296274876b11423f1a051d1c90e3a1f2c38d874521723f247128fe50a4e3e9a04dc5c904a6412c747803f01de4724063871b00121f442ee85e1216242a404d8142814307cc2908253067e1a8c1bc86bb2096060c41e885f024a1c5476091151631025603884a30c4d01c6034871700aa013c18a90af06f201c404a409b8a4e2b7a038c33f215e094c82a852114be29dc12180711d3605ac0af8f8f1f9a04244168747237e2bac29381b5026101c60f9833f215e01dc077807100f205ec7e6871b024a07543a28e25027e1a84193838a812b015418a8717009e094c82a885f07ce1f0441c86bb0d421f0c38a911516c901c619f835306a241acaac90b680d31c5c02793af00ab013c228808306f20c5430587170c162be429e90ad12362b7a027c31504a63ebcae785070a1202747d7831520960de445691a880971bdca25404799ba5062018c0230126025c7b3803111a9010e06c82f72c550026004804f20e10026038846d008e3e0c0258e75007a002438e807e8013011c7c1806920ee145c0258e7500aa41d4207804300e200f4236849120f20b2481e8009203a02943e591bf0866132c2678f2129be069c0dc80a1253101a6038848f0085013e97480428097010c24980708087002480e804303c20154052804b009e41dc034821f0f6a45344bc8caf012a05241f88c572b790256004901d03c20154a0593910aad01a6004822e809f002480e815d0085012e004901d00860574004901d0086078402a804b28164e442ab80090f6a4072025c009203a012c8399077009e39d423b806918ae0254790809307b240c204ac009203a015483a9073082613940528cf70f6a1c6c7db85450dde1f1c78584b680d341cc83b804b1cea11dc0238f83007a069c05280691e4249a40c540698012407402a81b90aae1ed2027c009026d012e004901d02b2010e8398009203a3f0402580430a3605cc83b4043a0e6015483a8fc1009e01a43a387e51a9a15143a687710e521d4c004901d014a079404d8f4520c2010c05f86ef20de02547fe81a11dae0074019839f1809025617383df03b20df41dd4043834e010c0548ffc8087069c004901d008e3e0c04a81b919ea3c84831804301da028a054c009203a07940528f4520c2011c7c1810925a2051a04dd07300aa41d420984e51f82013c04d845f00d21d1c3f284b31a9a1d343b8955708da012c052907b1e16198493e903d0152152c7fe40bf80124b5c80e40a980da015483a8091008e3e0c084841300921c0c1108009203a079427287e5096618a46a68545017e41bc0ee80cd25ae011c7c18049237e1ca4004901d034e06e40978f21047e02a2066c3df07760dec10781a2817f0e44692406980aa41d48398fc1009e026caab846d0826139402580471f0604240368009203a024405296291776583419f8ffd20de49f481e804900d212cc3f38705044a3edc8304069814a02548158009203a01546dc862900d1026e0238f8300aa41d420984e5001240740528db90fa61f5c3f29161096658a45dd960d0c520cfc7fe906f012a40ac034cf0b096a4e3c1c883f30dda08da025cfc120e6015483a80471f0639d401e80690136012caab409b88da01c6004914b203901a60348e75009e3f048398009203a146c83b8e9720e6002480e805520ea1ed410c854509be353479080d30fcd01a60238f831cea00f4027805520ea41cc004901d1e2a1ed42a28d4d0fce481403f404f8012407405284cb02ad012e3eb87db22c21c9465b8d26804b00f4008d1c9240e50aa004c05520ea00242729073041a01a402a90750012139483984e720f6004483b80471f06009473a803d23921c843b1871d0f961c6c90680cd014a145c20784330996133c25684ab1e4238fc0498ffd03d63d14072825f20c206dc83181a7272a537c81e402580d2015483a800909ca41cc273907b002241dc0238f830926118c8388517004a07bc234915d104245540199079193e020c0a74025808e07cc0be4011a0ee11b4231907108f60092004c00920f601a483b8011032239d4025913b20e1012e004907b00d241dc008846d08de11ec8398025904241e2008c00920f6009483781d700d241dc02a90750122011c7c180a5009639d401e80ef2392026c38e872105c2398c394876320c63d1400881eb1e423ff415b81a90cc63284838404b801241ec012906f00d207cc02380a500e202fc0258e63009e3d1205fc06900da41cc83b80471f064ba424990710a2e24fa038c06903e6011c07580f31e42418c049825f009f07bc0be404b801241ec012906f03ae01a483b805520ea02440238f83014a47d439987e30f9a1ca43ae80111e42024c027804b034e06a405d8ffd099607ac07282f720c60f841008579010e44cc24d90732a9a41c2025c1d700aa41d404887330e521f8c3ae80111e4247d43e691cd00be15e483184fb23ce126c83c804b20e100460eb80471f0606cc999805f03f60a8483183df06250026012906f03ae015483a8091008e))))) (q (q (q (ReplayFast.packedGroup 6 0x8b64b8808d0116023c777835522524c747768f010ba2173477c84911dfd06fe27580bf817e05fe11b88e8817f14fc0df86f90d3205fc05f822d046a22ac4b6855b0ade262a11ac08b011e256c4a888bd127a10bc3069448845b023404584cb0ace157422288c112da250c4b28245085a06647fc822d1ded02fea5c86f9133a19340738971046a15bc05f42358116023c45e892b12ba4d849b79568817f023c2ae894d12f6264422a86a50cba181c05f417f8a7e06fca5c86f90af2069c0618001011a21a411c823528d20c8c3d787b10f3a1e9c3f9878b02fe240c49789610d520ebc3d58347121505fe047808b055a518c11f8971048605fc9b089328487022c0479361125108fe0738716846b02440458919122624742b38525122a13542708f50837f1be4045808f074608e411a89191226247429281bf0d5a039c36289210bfa10bca2442358df2022c04794690f5e1ec43f9878b28c608d44998937125224bc0bf80e712e108d6045808f046908e6460855b0ade232a0dfc3a312262474046808b12e211a422a8f4d037e405a11bc55b0ade23ba11ad4690f621e2c9b0421d80a20872119d5b30d323a144878233128625cc4b68951269e10b43068802846702440478567127a256c227895c845f15a4429421fa8c6544c3c4421d813a15bc4ca82198ab625da107c6b7002507de5138c6703ee3362103d23b05b101961038064841b08a472541fba2ba11ac30c883083eb1a943548a8a80a30ddc02841f3a2de242c58f41e7909e240423e847720fd07860f0910721fe11cc76241e183c243dc23b8eb683c311bc23e8ebe80a3027410d805083b740ac2024173813a15bc091c09d03c20c740ed81e706d21b7c0f986bb042220dc41e91a70e2a07d427586df0a422344552801f24f61a6c11e9217066e0cf418f8515188632341d1812313fa05e41d986b50c2e05cc28641f5863a13ac552801f07ea141493d41e783b607d42ae855b03c2027418e81fb154a007c0f3869b047a1a845d291fb0d762fe441b91a7102a485c19b8c390cfe0e8c3a5914083f70fbc0fcc4eb013907d62ae855b013a1adc0fa886a83b7027435b81db10d607cc2ad855d03eb13ac66241f39a12149c67641db863a076c289855b06d24eea0edc1db14c9079e3878cda83b7027418e81db03ce14b42758c3683cf2ec4afa8b5283b7223c359809d0ae6078437a83fb016e0ea4277813503b6160c98141e1832e07844f88b9883c3065c04e85270a5a07842b5855f06c613ac65e41e1945615741b184eb1439077eb038cfe83bb0bdc3bf41db87ae3d720ecc96914b907369908840836f1ab489341b587523e220d7c67b0347020c35d419f8d4606763ce883929ca077c35d41978ade02720c9c53b2ae506463438ba0826f58e409b409b84de026a02fc1d700bd02a649d80a8831f1dcc768418d8c1619c20c5c3a90eb106269148246827311f409c41838b3e45c20c0c6b311cd05f634d8a3682e716744df416d8db214ba0b4c09716190596a4090b482c316b42db413d8d5204f2028c6cd0a7e21a44ec84a32552014400e9476806f0cac01b863a82bb3e5491a8b0082b3040420c4157862a430a0a4c605028f1aec41b883d0f0e1c5402ad10f1f1a54b2025c6650d62012c02a41418876231a08fc4b9023d04fe9899632826f00dc2f241338b2a058411586e12b4248dc7ba41319a9204be70384731c01044607493a91ed5042e37b944081d70e8ca5c829081cf18540c440d38a760272066d5ad23620b42064c02d0036358c12840c7818e397c0798e94818f03c40779024818b46342e040bf8b1a168c2e940bd857648d2054c3c31e71029636d86890729028e08086530d36505c37a828c80ab1a6c3328a290d620152050cecd003d00de2ca818f049a093c19984bf006d026e329869b02020a3454980170656334c44e40958c9a273467140558b2619345808fcb225257149e08e711741013e0789395007e4922009c057012a013c02a80132bea026c96086791dce16aa04dc30914d1025602b801300aa013c3cd8a4a80af004c02b91dd00d215bc2a0405790be015c18480718ab6295a034c5790139015e02b8013009e015453895f514b1015e02780550d424b02009c04f00aa094c18a871700d201c430f86270b92004c02b8379067e025480d816702b605c47bf8fb91cce026c35086bb107e1f141f387ce8137042401e846d2c524584390807b018a03240a0849120a10256027805500d2004c38b885f07ce1efc3e088390d7619ec35080950a2a2b7a04ad1a70129015e38b8253062a412c811885f07ce1efc3e091a710721aec33d86a100ae049404ac3391785015e129904b1f0e015c2a0853115bd015e10889ad15be04ac5e1401380e2189c236861f0b9201a438b8055009e094c18a80950142026c1bc80571cce02948e4871b0e3a47443e580131f720d4c0aa835120763dfc82682eb04ce005484880a2802711b48e4871d0f961c6c3a28fe50ed6389400990510a4e122c21b904e814b0104051c499209d015e42f805714be090c53b405788da026c0f985c90a42015c0bd835306a2028c07791c9018e1c747c087cb09321244832905320cd028e7198e731d22088c17582670ede1f2c236849909223a4c8298e9480af028c07380eb01de07e4711854100ae13ac05e40a388da) (ReplayFast.packedGroup 6 0x51a446b40a3832e156c00691a7004a028c089840929ca2422052c0a5034502be057855b001a1eb401289b70ace0712057c00d004a02bc014400d8f0e002c045808f0196224c11e80010186007c006817e8187159c06140cba6c202248d38001115e539419b81af116502de46c94e511f502963d691a7011a023c33d8383066e2362048c9990f1e25fa044c7ad004a022404881b9016e254405289190d22032c0ac896c8197000405b809112a201d404181b9107e1f1447480010e16047a05bc091037220fc3e291a7004a0004045808f0ab6032c0df823d0396065c4c58113014615a419e828f074201d4432812519d602dc7b19387228a3c920e5c55b0f5a00944ab88e328d215a448a824910b906fe2ad87ad004a06fc4db81c592ae092448a946911c506fe2ad81971316047e01280010016028c2eb80748197156c0dc87ad004a022434d859501960404a42811e8197169401288e312ae51a4065411f82b2047c05141b9912600340dc40c39126030c3c3808b011e06e4a318878837322f40bfc8af0ab6232c3d6802528d215a445b826f10a50036045800d0015030e3c3800b0116023c9b088ce8123159c04e856f0aba2592012c091004a25742b38972804b0094000831d018502460128001063a0244061c0c3269d0246046809102fe267c2b781b9132220dc3fc935f130905fe000831d004a23acafa88d302fe1594436417f80020c7401282050015030e40b883902fd00960618971037220dc3d68001011e06fc7bd8024837f06fc34d80c312e206e441b87870002002c045808f26c23dec469945d074245044cf85650ac621b4080895c837f030c4b88001011e3dec4d3413786561294989839c8233164c34d86b30cd609b44e094610c2e1cea061c1b9106e030c000800b07be005c1e98028818706e441b87870016022c0479361026e046406188d2826f030c47541198f5a000400583df002e51a40618973124a156c2b494331322066443640c3902a18cc32d8ca9013902fe06180008017000405f800b01871a8c01ac6a1120d002e00080bf001602b401a808d011e1af435d88a310f22c8c34d80c3047a465444988830a620e7c89f889e81870004326882e817f00040418035001602fcaf886bb0d3e25c205fc08302fd0296a3488e881471eb408980a528d2028a052c7ad123251a408940a38ab6247a01ac8370f5a002c0008035015a028c05f8b3b0dee0a84a2e83a5134e23cca348921078e0a3c05240bf902a024404786352ad218cc33e867f12e2196c3fc87ad011a024404786f70d621bc41d683c70a9a0e140cb891e814700040568837102a1eb4046808f014655a431989710cb602fc48688cf14fe1bdc358944b124102fe40a86330cb6023cab48971012218d433f80c302321eb437b88c90d621bc41d683c7235602fa08cc8c1119208ba061c001003e08f440a86330cb6023cab489710f5a030c45786f70d6251a437883c7116d030e3c3808b011e0aba051c001015a20dc3c3808b011e028c4d388d3055e08f400f89730ab626443d68001004a15a404d886c8147000405688370f5a028c46788b30186007c45788c128d215a42ad88b710a6026c46540c3906e469c11e94e5115d028e00080ad106e1e1c045808f055e08f4451804b078100d6005872f106e00a608c87ad28d2246404e87ad28d2156c2b7891e804b23aca3489248017030c01a88370f5a00a40059175004a24d201ac0010052020c35d86a1126500a646e88fd0002022c0478029117206fc49b819f0f121ebc157800b047a007c49785690ab6216c0518934805323f400080170112072c49b8029033e1ebc0058419125604dc0e240298002023404780290202244401a801e8397000447e86a3002e02d430580750d7624ac41b87ad001609240e2c55d126906fe045808f043d06e6000831d02ff05cc35f411982fe0272089c8ef0ab623a2000c1970002044c2af856912c9044e432855b10c1032e48a813712b5030e42d8569125d02fe42c8569123100d611e91948003000404e80350ade265201ac2190003000404e40258ab624ba006c08f0f0e4d82005c91128d22372000c699034e0874061800b01960234048808f0af21be400083a9121e52e400682c1017e40140dd81b91f0a408401a961b214611b401281fd1d161d8424d87412532426a05fd5b30d321be44878010801b1a6437c95b3121e003465a8f570aa613147ab40118ade1312006c08b012200341aa83a929720afc15c8f37054200447a3808b012215e40d3821103fe3c42008c699096a0bec9c783910d5e2142006c3a92b661a6437c890f001a023404594cf0022072c77c8209042a02fca3f8eed0afe3d14aa48efd1e023dc477b40358df200d205fc21504120a248674011ab661a6437c890f002206642624011ab66154c00840358a7608ca008d4ab298e1ea2000c21d023202fc0df858309e214ec8c486f90af2069c7d481c503760004251816b229d000623680010aa61b0c212803504e2504408980c30116023c14a84c50c7218dca8a8e211e1e3cc413982ed1e3d000600080cb0122022c78880111c55071629d84f11f521b640e7925b26ea00740f5893102f504660df80bf0a7652e42c181c5037a07ac08c817b0946385a08cc1191261071629d83a3231208b40e2925b26ea00740bd81ef1261)) (q (ReplayFast.packedGroup 6 0x48e740b78002495a057c00123bd028e00086fe8143000406840598002211a018d1af0985002e2c985a50b920cfc23686170016008c0418031014256d42df8ce30da21b6436380a32316100402c80091f5e0b1c84493190eee1eec30940598b26185c05085bf0db2002c0118401006256d467186d10d8e020ca54846d0b4a09ac03791af1f5e0b1c12890a71d1e01647999327098642aa051c5930c2e02842df86d919c656d443b40a18c2e1ad4051843b0016008c2208c7d0d6a1a6c2c986170142060c80f80830185028600580230c2e1ad434d8593091200c41de843b088231f49cb80b71e4e2684039836706060dac0f680e5008f13c404e40318016008c30b85930d361ad45878ed107d657bc9f8843b0db231f466e80310912123405b8f2704d6111c1b3887704b500c60058023161e10ec34d859307d631f430b80a1010652a435a8183203e25d2005c6172952164c34d86b5015e042c0c18c27008e03240508b0f1da20facaf7843b0db245940188f2718fa3374090811502da142ca928f910182131c00592a509b9032602386170b26042c61390d7015e52a423685c900de3a8c064954921b657043ed8725023a024c67b8f40823b185c08590d708da172402394a9015e0324aa490db2b821f5c8b084410876164c0c1869b1e4e047c66e40c98b26309cada85bf24421b648be90af019210047d740478216185c02393f08217164c085864d0385042e30b94a9299e436c30b94a908da164c2d28493090e3a8ca4795b521a257849938f40816f047451c40af816e02bc32d810b114d047e19f8107023a04847e891d3201d011e30b8593184e01bc751826d030652a4236869b0d6a1934b1c8ce3018a050418880471e4e407c0908115098228248078f91181648dc15091351e81042e30b8593184e00d4037826d21ae060ca54846d0d361ad419f852102e6129c32696390876110418880471e4e407c083811d024213047e8900f1f56436a057c617015d02de30b9305015f123c24390dd19c605ca055d3211d29028636386d12b5d009e050802715e1028602886f3001a11b429f80e708d22b9c05080a515e611540ab852515b502860508ada804f009c56d40a1a3c61b8c3534027815602bc006860d004e0f7c052800d085e1834ad291dd0b5d009e5d98b5506121ee441587bf0bf100961e386f70846009a006c0a1016e0034012809c817f53942b64025817e1bd40128c370846032c275823d06d2042c08b85fd0c0a025457941178d7620dc8d392172c75042e18e86bb106e469c90b8a030ad630ea012c6f50caa249a006c0a1016e003405f8c37013a0094305870b06d2042c353411381b242ea085c3a90c161aec41e87150dea4fdc8bc92c1031a0c1c32d8845002e0a2c169402582160094666856719d100966268c7b19d234142b48527004a28fa085c98d0dea0e84552865722821a24341865e804b10f43238083182d003604e800d017e30dc1d280250ca22cec0858ef11581042e05684eb1549009654d831d06d20c8c35d8837234e0cdc11e84eb001d00361e38e83001a009412080ad0b220e9437e823a801b0e94006868f1e5a15da006c00d22ae042a006c3c71d06003437b86f10cb60c7418390bd07a20cc4458400d878e003470f40b7816e2bda050c0b7014232b4229809c818752a44ba40a18186028452d40d3a32e4f8a050c0d3016e30dc00980a10bfa0c745918a310312302c21f84c081430294050801f235e0da400f823d0d7622c441b865b0f0e0aac13c81170302005a050d4a9023e08f40508112823f52a41dc8aab028e044a069c0b7017e30dc00980d315ee007c05080a52952044e57a888d15e5034e57b8a5b153608f4ab392170f3e1c543c582ab04f20992061c0bf016e30dc0618af701a6047c08983690d761a9c41b88c9234e003c11e815da42e47ec5ef411395ee047c06983c7073e044c443800f047a009c8fd8548804f0e7c3408c95042e0acc013892c8227044c4648a4315dd047e18e860500962bca089ca3b1375034e3978af7153602741b481a3106e469c90b823d019713ac00f40c395ee2bc48ee8e76817f2e7c0fc927a816f29cc61b86f301a64534ab981b706ea2b6c5788a8515e60c844148a5b015f159c2b48acd0dc626ea055c05115550296ab38a5a8147566c04e409f874652e2048c0f70981023e15282a92089023632e8b0a811713b453d4089847a0f0201ac881003d00a651480e4804b0e7c79a400d878e0e9c1ae828f17ea02ac1cc81eb150d002e4758baf13de2f3c5c8809f16390006000800d106e002c0d186a11131002e0068837004a18a4000802910fe1a8c35d85fd0c1618144b8859b0016517401a8b23018a057201ac00b000221fc00688370d461aec30289710c1600a40128f95119d002e000800b10fe003441b86a30d7618144b8860b0f7e009418483e3075a00d41ff8090806b0004005887f0116023c9b08789033e21e2014c883001a20dc3d280250002002c01486a3068a1aec12e85fd0b6e18144b84029801a20dc0008029006a1aea014c8d7011e02348ca823d00022c8c305890c801b0034012802908120094051823d001a00a42f280af0112000435b80bf0d763e540ef40a38112000405280a3234e02dc47494e5120502de00684090049029605287ad234e002c04680b70702) (q (ReplayFast.packedGroup 6 0x1acc55380170dea15bc358869d0d161a0c08086bb106e20f43c391a70e2a03dc3f4808900ab015490b806881f31aec41a87a3106e469c3178b11119a2cac4858939068a012417240f7813a02d4012869d0d161ac4080805f154e15bc35d883d0e2a44544e8405580aa2c4202fc09d016a1bd42b786b30d621aac34e82a1084603e401280170c5203dc4d783c106f2002411e805f0d7620dc8d3823b110e13ac15d8625212a2a8ca728a6e80bf005c1e08a790c0a017a07cc09d0dea02d4211856f0d56182205ac6ab15ca02742b7811915221acc012869d02421af441b8119002e027437a856f0d621a0c05a811d036a30dc30780f90f7249ea07cc0f916b504863598025002e027437a8683024202d40da811d119a30dc1f6833a823b046404e86f50d66009400b80b50d0606d42b7869d08da047400686bb106e469c2ae927b2b020fd2090c119013a15bc552411d8d621aac0ef41198d6601d456f41018bfa181430885b3193503de345868f26aa1bac9ad40ada33a464400140659e5e4e845a3402580ca2cec01280ad136d009607b8065015a007c04e8197074e00940bc857326ea4b2a07bc09d015a085c4db40ad80ca23240cb86a6815317f42d991c6814317f451880c5246a2882032c09d01420904050887b024e019405483cb194502a6050812700ca02b41d381970dee1bc464a868f293203dc06c82f1015213842cc40658dee0f349288064815b1bdc10b83a7015a03de43d8ca2815b0bdc0ca40a18142051c41e8715288e196c04186708143065c0568590813715cc85e4095945215cc651408181ee1322039c12d28d5017e5458ab1006e2a8404e823d128e53948d387bf075e0f9407983210f321e8c354834523fe444c09e857900be07f43b092091021017ea72879923fe06b41c04037813a15bc683855b19c100c60eb82e100be1d8c050400b806200d4150800b00e6007a005c6b5006200d4150800b0d36164c195869707a6046409b80370cea065c7d6850d0532048404086d32a75020635a83d328f100d601a8081013a1d2435a80310d36164c19586970746026c7d68211223e24b40be4081806a0474018872f028e20fc3e28837234e007c11e8081067a04943f091a109e502065998567166901ce34d85930d6a0cac34b815707a604649a88136806f46bc6a7807326a100d601886550d3602741d09140806300c435a8147107e1f1441e8715010600d404e886f006e020404a856f15550256184952d11fe0f8a040c09d0ab62eb45534037806a00c4080811d028e20dc8d38081242e08f404e886f062a55f401b8034810302742b78a6c80e7164c34d81331e2500d608e8147106e469c00f823d242e2a52018c11d028e20dc8d38031003e08f490b84390ace2c5a018c11d006201cc44a86530b2608f42e2858908861a6c01a89b90abe1ad40a388370f5a469c8b781b126a609e4223901f15b501ce2b4855b013a215c01bc58f013900d60cb963c8063065c08e8147106e469c90b963c801700dc0188593006a002c30b94a9023a1ad4039832b272e0dc48d78d4f0a1a020404a91770332278a04ac69b1816092c2aa4081823a164c01a800b295200c403983710746278a039c147106e469c11e8371242e30ac2b38c28806f04740a38837234e164c01a823d242e52a401b875b10e900de32a8593028200d412681230062002ca54869b19ba402c1b88c60806304740a38837234e164c01a823d242e185ca54869b0d6a0cdc19e831f024a00c432a8123049a063c04e853d00e658e401b8eab203e1d941088c8880e70474018809d0a7a1ad432a818f0542051c41b91a70b2600d411e833d024a0cdc18f92170c2e11b4041817300e6024c3ad88db168101ce30b86b5272e164c01a824d024652a434d8eab203e0484806823a806300c404e94a90c2e0252018c11d02e60f7c2c980351a9e3d5430b94a90062051c41b91a7047a0cdc192831f067a11b434d86b501060cfc18a809d0a7a4424865816121fa0ef40398ec30102421a0b0c519099a2b220abc6650c9a164c14f411d813a051c41e871501060474a588ca8823b0f2437a856f023a1c242118a4a828f055c0b680830d7e05cc33288a50ae643ac07284ef02da020c35f817302ae0ffc2b781a3028e1a8434e91eb0cca1a6c9b5816106b21eda0b6c1570346020c35f81730d3e1a841b2865901b2338429991791575055e0d180830d7e1a7c35081571a1e14c46704157828e020c35f8a5301061afc0b986650d6e19342948f4b25d2231a0a3c5a501061afc0b981a30d3e1a8435b8147178a055c0d186a101061afc0b9869f178a57c447686b700260ed432c85730ade0da4089855f13cd055eaf88f950025051e04186bf03461a8433d8679028e589c19c41478f3e20142d4851315b1048e1279485003d01a6a7280bf0ab62f72025c69b047a051c412878901061adc150864d0b2a01540ab8069246a048c06286250096199455691411f8632a20abc083047a051c41294b12a6d048e11e82a104f208ac09194470e5e210a0a3c79d107206bc19b412385420aac88781d90ade13ac630411d81061acc04e86f50ade047435f88c31726047e2ad8b94823b02742b781230676221434941158d3609fa085d17b295a0cd2068d017202a11cc72b40018002225a064c001183d030e0008c308183) (ReplayFast.packedGroup 6 0x17e00f8c370d32588402f8e0708ee383c2be854280e701dc039812e8143120423e8e00811b37fc23f8e0e8113010401f8da880eb04c4039c0731cb2350a039c47108f23502038c01f2c41017e00f80478d361a64228401f803e00b600d8097005a024c7f48f66803f011c00f869b0d0a1a0c34c82f305ee32ca02dc6990a45015636b86cf0daa35246ce8d5d1be220cc0b781b301bd012e2fb95d0806b1a0c36780350635011e8bc809c806f06a46c5401f801600dc34c8105003e0c3c04e857108a5010e34c89c4803f1a6c34286830d32494418b801f0086574201bc04724461a0c36780e5006b0bd446f402582ca003a00fc69b0d32250200bc6992ba1003607682a90619002e04e884d00160ea49fb8017001a051c41e871501061bd48bc94b110890036426800b07524fdc00b800d02e615cc04186f5084615bc35b8037186e084400f8627004a243c8a08445006a3b7447290bb14a20cac0b7816b017100d637a800d0ae615bc16b811301c100961d493f704221bd42118c371c1e0d240b78177088a29446a48e0111ca11cc2348e06802f0094426800b07524fdc02586f5002e06d428f84230d6e00d430e88f0806b00d400b404b8dea005c012851f08461adc00c80358ca215bc8bc84eb0cd20a2c503401f88da007c2be90dc803f1bd42118626801b10242b9856f02261962005c84d0ade009401b800b006a0da402586bb106e469c00f805500b6003402f8b6b29ca01d4062405f804a15bc1b486bb0dea3bec4618c7a80b71bd42b780a080ab00942b7803500960da435d86f500bd007e37a856f17d2230c592400d8ade00342998017003e00941b486bb106e469c0ae85a5107e1f1441a87a30f5a18a4760812d00aa2cb407b8b3680ab15bc37a88c31555012e2b78611001900d6025800b002e15bc012805b0ab600d42ca80550bfa18144fd810113f901562d2800b004a2a9c00b86290dea15bc01b86bb00aa230c11e8b21019603e202dc00b0d421a8c2ad8c008097002c00b884d003e156c01ac00b002e1bd40128037154e00d4350804b180e2d645db830916d21adc2fe81df0b6e0ffc12e83ad01a5012e005856f00ea182c35d8073106d00d65a98bb11df6337a00fc69b0c9a2cf2005c03700161bd41e986f10cb6051c41e8715010615bc0128673003e01c4052401f811a213400583a3028e020c37a856f004a00dcafa88c3154e31842ad899d0151002e044801f011a051c41b91a7010615bc012804b22de0c8c02d8035001a2dbc5aa85330a2240e40058b6c806b009404181470112023400f804b00b60c8c2ad8b5d016a00d45ad40b5828e20dc40a8083207e151c7b2405b8dea15bc01b88c31d8e2a9a025c6f50ade00dc3a188c3154e156c616401f811a02240a38837234e15bc02d801f047a012c90b874280b758e402d40a9828e020c012870118f502360a380830dea15bc0128037011a156c050c4af1729023601b8737154d0226012820e80e749ec55287b90219017e01b8aa711862d5202dc4ef0cb100de04e856f006e49ec01b805f013a016c2b786ab0119016e04e803700be15bc359805b00ea156c5e4405b8d3a1aac3588025013a1bd402f8089006e15bc524805b08461c2202dc11f047a156c5e58149162900de044805f013a1bd42b786b30d621aac34e868300b6028403980a90fd202d401b823d149100de05f8605006e02f49ac40bf8d7220dc05ed1a70ab602fa054c0a1013a016c02f80a9016b13ac20340a98d6602742b7805b004a01cc054869d13ea06747188825047a2c8c4e891150a0502a604e807301120284433805b00be1bd42b786b10d3a1a2c2118159078202a411e855b022d01ce04e80a100b615bc359807523d6016c359809d014215bc03a85b500b6017c29386830d66027404480a10d3a15bc37a8075016a0e3441f87c5106a1e8c41b87ad0c5238c403980bd0fd2460407bc93911220b941a240bd80be016c04e80a10d6615bc03a919e816b00942b7855b18f5028602d805f013a15bc0508089013a1bd434180b5036a26da05ac0b500b6017c04e856f0d6602f4062caa50ace156c1228b4a816b016c04e856f0d6602d400f823d017b38c41fa40b580b6027402f856f014314cc050405b8d5602742b78975013a13ac04e805b110e0224326856f0d621aac3458a490c4a338c06280bd226e4aea02dc6ab013a15bc4ba811d0d561ac45848119186e115400c914300be027423480f7016a004c3de809d0d620224327846909961bd42bc868307be2a4c821821b12b20a7481a8f9d0896080c02d8f4e816b15bc87a842f016903de08c86ab00be1ac45848c372286006408e809d011211a407b868313e6115476f812b1f3a05bc86b411980be02742b78118823b1aac576411988da028207bc525220902263598017011102d62ad8d1c8143156c0064017804a005a044c09d0ade1aac02f8089011b156c5e74089813a15bc355805f0d6602242ad8c1a811302742b786ab00be02242ad8d0a81131aac3588b09011a0c8435586b1161202742b78ce500be1a742ad800d1a3e181c034c4550c61017e3558ae5013a02d42b786b30d06009400b864d00d2017c59e823a80bf02d4034801f047a1acc01280170c9a017c04e8aa70ade1a7434580a100ab1aec41b883d0f0e469c38a805480d3017c012809d016a)))) (q (q (ReplayFast.packedGroup 6 0x75c1f0930b04022a9c0d385790a62159c0fb4039811235040268d36806b1a6c34c913d006a126430e4035800a00646a48de51b6237ec70380f1007e007c8a590310b0611b490e807b0996137c38e8d5d0e5221ca00fcd49007e00646f282e10d361b5c36786d51b3a075c00f84e51c1a136420b84d31aba503403e80de803f352400c8de501e2030a002c0350009005648b897c800b01c401c83ad002a00142fe806108da007c00c869b0d0a1a0c36b86cf0d321b54ae885f70be6123c03a8379080a0a1c081820b0cce0c745728569008501d634c869b2ba21724341868901060dbc57280871a82145c6a34071802a049400280190d361b5c34c86d50452094c1069385238656b417c808315ca04ac0a2804280730054092800500c211b400f80190d361b5c34c86d500e208a4917898904a6083469f80390542470c6aa95ad0222020c0454071802a0014030801f0d361a6403880752ba2058c23685c9010d01d60ad8163004617f434d86850d061b5c34c8d411a6a34fc6a3835103da145c0ef85f327220c0cac38d331fda06a445d4071802a00140308071024a008c2fe846d003236dc6de8d391b76387438d87d100ea346c28b8dc3091e36fc4cb808d8dde371a03ac6850d0601d2038c015000a008c2fe806108da00640388ddb1a7e37d470e871b23a2023428c8d1a811b049434286830b9217dc2f98811091e37340bd82fd206101c600a8125000a008c2fe80610d0a1a0c03880758bee17cc24790d2802b001434d86992ba200142fe806108da007c00c86850d0601d42478461011a17cc00a815502ce025469d8d7f1b2236dc0778e4f0dde376a04ac01f00c211b40028075091e1184046801502ce055434286830bfa17cc2e480951a8e1bbc69a8d391a62006434186890dae1b3c34c836f1a7e10144d58343134a2a9c2938bee812b007c030846d000a01d42478461011a00540b381550d0a1a0c2fe85f30b92008c34d80f11c3a1c6c39191d10f2e4bb404a841101e2006436b86d505aa36d46be80fb1c9e40ac6e640958542008c00c86d70daa09e416e881105aa0c346c780fb07c240ac6dd40158d0a1a0c2fe85f30b92006434d8d2f1ae235ac6b68d67265e010416f871b0e3a474439487cb102209846b48221002a02540568ab71ade133c0cd85690865025600c8d6b05420af400188192652132ca948d6e811b006434d85ed2bd235d43378d6a80eb17f40a884a680e3005c00240378b9e2c2200bc69b002d00a62e495d0800b0184236801f00321b5c36786d5000a1244b078d491bca010401480df2a6a1c6c8e88037003237940aa8d870d3657a46e281671b3a03c47278dfb03aa0b7c03395ab1c1a1bbc9a38e12806f00646f2869b2bd2371416f85c904c2088499d40298d36094c03080050922123c00f869b0052091c80140298dae006436a84030922123c707960f0a2e04946a48de501e2010423685c900e2484c0d3803702f6040c96b81e5005100de00c8de500ea056c9c880371b3901c608480871b0d0016030846d003e1b5c36786d500e20234253816f01be00140b18d86800b001419f937d02ea3672002ce07012a0014a078dc4800b00646f280f119a21c6c3a28109000a4c2470986ef1bf50256342868329ee26042fb408d80c21a6c34c849f0c3e023409d869b04a64fcc00f80190dae1b5404a817b013608a48e182f92061026e09d817b02061a1434186890d3217ec067836f06f2082c8ad40958d36094c9f980190d0a1a0c34486d70d9e1a6436a95e92676059c2fd820701f640ac1b79622811b1a6434d801f0c3e172412982a127e6006434286830dae1b5404695e9267605540b385fb1af6081c6bf8d770f2603ec1f0902b1b01023634c869b003e187c2e482530542018423680190dae1b3c36a808d1ada35846b58041012a0de40ad83df080a1e4c0668d66812b00646b5833f06a600b46b3408d8d321a6c00f861f0b92018424f846d010e054c0bd4087807a1a6c991801902b6021c19f8353011a36f40168ddc811b00f400c833f06a602346e1802d1bc502361a9833f02b600f434d82530542006428b80751b2236dc09c871b0e3a474439493192666372491b8d52810f006436b86cf0d320de4b3c840480eb056c19f837106a60d440168aa71b760f846c7407180c211b400f80190d361a6469d8d431a823524206849f2646187c6a385c900e234c40aa8d2f0a2e07bc0a7815b06e20d4469a89a9154d01c634d932304a6006436b86d50a36589c22d8d2f0fae4cec7f99161040e2eec0dd8d3280c330dcb1080750d36091c8ae405f8d36105c269844c803f007c6f4803580c2006434d86d70daa094c1239331089a137c103401f80321a6c34286830d32091c6ec8d3d0082007c6f886270c3e124424f846d0b9237ac6f78035001217eca9a939b0e3613948e88ded1022372c29184eb2a5100d600c8dd901e2253c78e8df2805b0b7ca139534803f1a6434d8451013a13ac0058b0515ca10c456b4019803200b400f825f09f6488c04d9250803300d400f8c370d361a6402f86230032352407e839b010e380401084671c0e11bc70781771be1017e038805e80ef049cae7405f806a007c34d869929ee017c2288d4880bf03f47be4035803e041427b805f003e588434c8c3725d20284046854308d2041401680950069) (ReplayFast.packedGroup 6 0x1b5c36786990daa1bbc1809031080a007c37d801305b20b4407d8231052e17ba00fc0170019005600685fd0d361a1434186990095003600f846d002a127c6a48005003237946d880f1091e381c006857d0dde036c70982ed1b8a0bfc81891ad01f601541548d5c802b007c002869b0d3200547078daf0922022430f4015805a007c236800d000a005401a8045093200e4012804300ae016c38d807e80b7006436b86d505a21f448e8805b00da1a64b0c8db5009e0a8c31495930b0605cc5bc405b9b3e20446d0404388da018438d87d123a2016c2368019008601b66ef8db71bba1034036404388da58640218dbd081a1164274808c801300640048da52c323762012c005003e00340168015006a011424c8039004a08c43ab80571b2603bc6f58de9114213a43778df280c300648e495351b21015e0818fb6804b0bfc24c846d00321b5c36a82d100ae1c6c04a846d2392006434d86990daa54d46c881e32b9e0094009405780321b5c36a82d1093211b43e8805b00ae373c6e8840d08b213a43778dd680b711b46d58da9081a116427486ef1b65015e3e8806708da006411280571bbe377420693410146146c08396831afd015e236869b0d3203c416e82a300f61c8c3cb830d07be015a022c46d003237946d884a71c0e03c401f807b0e361c743e891d10e525704b0c8e0d1b8a3b94022807c806b0054016801f08da003400280190922121c6f28db1007203c403d871b0e3a474439496191b8a01146ea804f0c5234ac01a8e130c5a3832022c2ff1b6200646f286d70daa08c4022810301f6367416c8d5d23064a340d58d8a808b025c8d64035803212446f28a1111ea132c4398d5c802b00b400f846d001a001400c86d70d9e1b542e480150922121cb078de5007203c403d871d0e421f2c3b195ab08d63834010840b006a037c28b84330996133c6ae80fb01764dd479d909305a100d60198e0d0d0e454c0d3819b1aba258c0dd8d9d1b16155c0e9942b03e24b7200ac01f006a129c2e4800d00b613ac4aa8d030dde005201ac5c900c100b634c869b1a9258bc00f8d490922350c24c8d41000a34dc6a380191a76003434d86850d061a640168d3919660c0c7f0846d268257044a28d4509e207c4867402d803e001469b800d00321a6c36b86990daa00b42758d3d1eda0d3c168807706f100b602d8d46803f001434d8699003e189c6a48db11c1e021c045401f986e003400280190d361a6436a801f00ce189c6f28db101e200b40398e010e6a10ac2f583f7029a172400c8de50e361c748e887292c3221cc6e28d5d05fe17b407d961d1c26039470682e303a24d1a016c0191bca1a6c22284df0996084c6ae401f8d361a643138d48801b007c0068d49093e5882006c01f006a172400c86850d0600b4022846d091e127c2fb8e0729ee379418080f1251e1c6c39187d10f2e57047068099206200346ce4045805a007cb108df1003237946fd82e10d361b5c367869902ea10146ce805707c20a8460840438032377cb0c8dbe805b007c002869b0d32329c6d8401f806a172400280190d32010c022846d003e368c69b8db11b5636bc24c80391b52103404a871b0fa24744ae0934108b236b428d84e91af236cc2ee8d9f005a2044291833f1b4213ac31f95d2812b0064a9a8da2803f007c0228d490932350401a80431a86006469d808908da17243428683013617ec69c96190eee1f6cae093411a8a146c4a280991a6213c404a409b8d061b3c050401f808a11b402180350b92006434d86d70d9e1a6401f801f1bbe381c6fb80f100f61c6c39191d10f2e58646df85dd1c12052c6e8809705f240c42028d9723de015a00fc03f006a010c022846d0b9200643428683013612646f28dfb0bee53dc078801f060201ec081871b0fa20d34ae08e0c813700fc033803500860114044846d0b920064253809b1bea3774078807b0e361f448e896191b7a177470184e9028603244a285831b29026e206809b007e11b42e4801900fe1c6c3e891d108b201b42748db70bba379a03fc46d00fd026e206803f08da172434186cf01e201ec38d87d123a2570422d851b128a13c4036809b01431774378409b8d0a1a0c2fd8dc11af6026404ac1ef22b5022623685c90032383c6a38de31c0a126401f80f11bfe01ec206871b0fa2474422c84e91c2217746e1806d844650a2022c043000a1a6c34c8c37011201143138e0e808b30dc00c869b011634ec69f8d4305c201b42378d41088a134c26f84cb1a8a34b4272804501da0aa43b681d7229634d2045cc3700321a6c23e84771bfa377c22284df0996084c6ab40899a6e36ac23b8dae80870014021869b0d32124431340439a92383c043805b1b6200fc00c8de501e211b403d87210ec613ac2c1803f003237946fd86d70d9e10140218d9c810f30dc23180a080fb3754314804e80eb02cc4394071803203c40748d52806b1a1434186cf0daa00d404b809901ba19248a8403582a600640308de51a9200146d880f11bf600d401c869b0dae1b3c34c8d9d080a01c403a87230f2e1e44150801280eb01ec2368468801b00646f28dfb07c20b8434486d7263e1e440068dd50542357417c912901f60a5c1cb407183ae00646f282e101e2381c039807b016e1c8c27484e50f2e384c706931f263a3752030c69b0d32187a021c0f10d32)) (q (ReplayFast.packedGroup 6 0x41c0278053009211f423b902d1f2e416480981a91a2501260248e5f1c6e39547578517035226e2024c06b08de3a1c7588e5d1c6a39a4729822708261394079804903a60302029c0ab26421fea027c0d10faa202c0c38ee3044e074c07983e1130e0c0c0f080011f361c7c75d404b83ae1e52023c7df0fba469c3fe81f311d62c4c6018b1a808b464c0f8864d2a6e424c1ee83892971002604e856f0011000e00180808087000c032403f8006024201ec003089100e6001813e806f000c0da403580061cea018c00310c500b600181848053000c20d402780061d9a012c00317a9008e0018c18803f000c9b2401980060b2a00bc00322bd005600191408027000c36d400f80061a5a006c003237a457420f85df071e192a004c55b000b0274013800b15ed000e002800d02d6004c001800f0012001434d86d70d9e1a6436a84a3092653dcae88e071b0e25bc06f40138006001425180090006001434d86850d061a640af8df123b65742007c69b0d32003c009801508a2383a00ad62100270014251800f0012384400c8de30cde383a007c00501fe15f497d4009800a003436a86d700121a6c1298053266205ac00c820702be03d49f9817100de000c341868920560dbc0074009801a00140bb80090006002c00286990026005400b8495091a380428b8ae4802f002400a9627001622d40928003001a001400c869b0dae1a6436a815f010a266cae7894505b20b4427582fd00b6476200ac013000600142518e0e8027002c006800500321a6c36b86990daa17f400f80171b5e0054ae782d12b5a3db40b8837100262ad200bc01f0012000c005800d000a126c0af9627024a266c00b8dfd0a36360a00fc0030926001200bc69b0d32145c2d38cfc802b370c70786850d061a6470285f7006d002600180050946002c00680050d361b5c36786990daa05ac6b280df160a169c89d8d6c8007001400c86d70daa002428780028013587c0024003800a501c002800d02d605dc00a8c3700161b5c34c81cf002e000c0048d8d1aa236bc0d989e52c4d000e00c8d651ad60aa40014017986e1a645af89491ae214945b34015801a05c40024013803237e46f183e11b35003e0028085001a057c0bb80190dae1b3c34c8ecb10aa076a006c0050d361a143418699001a128c2498df10096001400684a31be2126c6f484a11bde01bc00b8da4801b1a6c34c845c80131a6c34c800b2b9d0016002800d002600540048d47004a003a004c013001a005400280190012378c6d18ddd002f169c007c69b0d32248a004c00d005a0054002803908da1a6c34c80f100f61c6c8e88017003e57442e4852309d600245828ae515ae10c46d496191b79002634c8083001e0de4004401f802e00b42368005002a00e4078800d00f61c8c3fa80130bfa129c011869b0d0a1a6436a801f0b9220743378db31c06169c3098581063a13ac322864322e60be42b84017805a11b40028015007203c4006807b0e36474400985fd094e36bc00b8e0b005200c43378e111a564c74314804f1ba500c640e866f1c2100a600280131b5e003434d86991b8657442e49618802f00140098daf001a00546ff85a7005a11b401c80f100f61c743e5840f099a10d200ac02d002600342438015002e00a401a80311c1500d626c84d3008626da018c02d002600a46a380191bc600146d7803f090e38140068bfd0b92007a014c00d005a121c00a80170046006401a80450052015407790311b2100a636b800500ae00342fe802d090e004cb0980fb008e011401a8015002e008c018803f005200f402dc2970e2213e201ec1a701f607046cb8c25235a37da018c0f1034e03ec0338487002e008c6d584e5005200f46b281c11b1a00c48d68da680af011c0228035000a0034016848700e2015402b8dab1aa200ec014405788da00fca9a871d0e5200a46ab928d034e26da014c69b0d3200a45fe4055800a003400c869b0d32377c6d1803f00524ce2023c045006a0014006802d090e005400b846d0046006434d8699099613ac26f90b500e207440238ddf1b4600fc99c85ff0b01011e03880471b563544272803b016e0b8c1708db30dde369a023c03f2a6a1c6c38e87c70e5221cc6ab8bfd09ca104c2e485cb096654246af4045806a00b423680050032011426584d309be36b46f080751ab1011601a8005001a00b42438015002e11b400980230bfa006402280fb2c2613640d38dad1bc200fca9a87210ec613e4072857920fa0744a158d98808b00d4002800d005a121c00a801708da26dc0388019034e010c6d68de11ab24a3c915928c80871a6c36b841700be50340214035801a00b42438015002e1a6c36b80351a8a105c26c84d300be50344db8043953212c40e740178bfa1a1434183010be2005a01ac035001a006469d802d0026121c01185fd008603ecb098ca109f203940d382a10af241f469a81ff03e234fa021c035005a121c6a180051a6e006469d846d001a1a6c34c8d2d136e069c946872b23e600a4ae04035805a121c6a1841309ca001469b80191a760054236800d0996137c69688730e561c9c8f987c7272657042598d4b0b9218a4b35402d808e0032009c00d0d361a640098450804b34dc2d38d408027123c00685fd0d361a143418699002617c4ae84013891e005400680230bfa001400c869b0d12) (q (ReplayFast.packedGroup 6 0x8c0198573126205ec24c8959013e16e42de40018b06004c00286c91c2e1aac2b980011262502c08d87bd0b62003a000c00d0dde15bc00291371c2e000465086c92276004c61b8051062a001c21480030bfa1aac37c857902f604942cb80171012528407385b10b72132c44384ef022a009c0de8011034e3de400a80a72b92029c06387070076023c9619024802f2024a5085b10b7254fc08a400d801a004e00284991c2d00362b99193075a001436484291c2e17f402880010ade1aac61b800d0b06004c6508621008a16c42dc80eb008614d40e38125002a554476d4015808e2964530910d14ad004e00080050d92464c2b9800d0b06385c02886ab0df218842d885b9022a004c41d83ab070e502c007400d800a1be407387bd101200142b989310b0620ea003c005082a00a2002c8690df2001c0db800100a2385c30d85fd0ade0014275800d0cb6464c1d680152aa2007a00ac85f14fa2abc534957f1561003670b85fd00a2001400f927b001a20ac53e9599156100362ae8ad0800f001c0018e1700a2000461b800d232615cc1898821039a0054310866b002e00042b780050036328c00f40158ade001400680510002385c8c98007062630dc41081cd1036140400188690cb617f437c80e704ea07d400d8a4b149a298c530832100d1003643480191c2e000435586f908d2457401a80310ae6039c006802f070e0f544258014803345349808c37000e014400081cd003615cc00c909309de0f1452a4019986e45349808003000e006400d80010ade15cc00e8ca309e5007e2ae8a54803b30dc00386ef03c2385c8a693010006006c0e688690bfa0144000856f000a1be41ea82ff03ce293c5268a590cee1404354801d0042297c00f8eaf1d0e1ffc2e888128043039c13a8a610cba298a00fcc37085e2d1200ec6a901e2007423e84730082202c82e851d00f21fc438d87d9241a18ac9ca401d804200940a6871b241a4744af3401b800e073400186ab003603ec008801d003e00841518025a0b211dc82d4021a13211dc405401f803a11f4239880b0546417200ec01f003a0a8c746846f1d11007e73482a31d0d006e0e6801b003e39a41548e26803f00741548e2d08de38a200ece6b08de39ba00dc01b08fa11cc598905c80372dc423b905905523d2200cc1cd002f025c04981692afa09f423b847d011e3d22003ce170bce45340b8914d1c2e15bc25192a902d603fc61b940702be006c00e8021002e00640e38051000215bc35586f90ae613dc072801f110e26b4003401f8db20eac7c99554800f00040288c370006385c2fe856f0d561be409a84f701ca221c31094c1075a274418a8f1b2aa2001c553842f141d00662b781eb0a6a39440d04017834e0db40f581a0800f0c5482790591f76146c40d40039c2e444400091af1a9e3d542b786ab0ae61ed4498817b22b20092000c6f900020064000853f229a385c00193230056464c0f8856f0f6a4fcc3558007245e4c04498801722f20f54981805105f60c147f980d4802f005c02e817a802f095c00b81910c41000e01591930a7e385c000856f0d561be432a85bb1b12007c15d9537005a13bca4084e307b6000a016c02b0df2195400f81930a7e464c8a6805109ee0dd41ee402b800214fc8a68e170ade1aac37c86ef0056039c0c986550b76362400f82bb005a4aecb1c881f09de0dd401f402da29a1aac33680d909ee138c1ba80028057000499182470ade1aac0159159005900ae000853f0ae64c8c4988583000e05ea014c6f903f5001e000853f2222385a000c001020a00040ee8051063500063558001059e001c008c56f0ae604d2003c0ff0a7e385c0008051059e15bc35586f909de040c2788869000e039c28f8011005200ac8c981e9031608ea015c5fd0cb61bbc2ea85db088a0b3c197856f006e00ac52840378ade00e4a1884272166018c015c125007900a6277832f01ae03642b7835e800f21a427884ef0a7e385c02880d900020b3c2b786ab0df2188432a801f0eea04a431e8275021645ec01440018a7e0cbc2b786ab0df2385c2b9800701b204d40008fb1084600dc31084a3005500de8c484f680571be41978573000e0364000856f0d5604d47d8802b006e004405883a90846385c8a680510c421ed424888690096012409281c9034a0352024ce170bfa0122025c8bf19910126002803d0aba2b4c32e8ad4807b19c441191a707ea242c93d402b80020ea4197856f0d5615cc00380d9026a385c8a68051227600f467583d500560e6449882110376035201ec6f9000202c4211832f0ade1aac2b9800701b204d47d88e1700921aac8c488e50079012624c862080030cbc2b786ab0ae6001c06c86f90092000461b886909d617d42b98e17229a01442b791d90176007449887b501a901261d080e2800f03ec0724001ac2221a419786ab08da00c470b80510e7215bc76b94070ae617f48a682a1000a15e40f387b52a8a03ec09a80e50092055402680d10faa202c0e982271dc60b6c079804b130e0c0c0f08001000e3aec880905d09ce0162026c2db00a6013c71c804d08de3ac472e8e531c8a1394079810f0a3602ba026ce3900a60b6c03580c71cbe3a2472a8eb91cd6391c757804b044e043c20789d5009a030418184e703c1013e23e847721e2152c809404985b615bc2bc817b029e) (ReplayFast.packedGroup 0 0xc000809c800700240058ae4800314fc2c18e17000a1b2489d80010d56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35002 : (runProg 6 (evenMask 217) (s35002,get4 s35002 0) p35002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h64 h76 h84 h90 h104 h106 h107 h111 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u103 := (R u111 (R u104 (R u71 Z2012 71) 104) 111)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35002 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3776,Z7332,(R u1 Z4 1)⟩,⟨(R Z783 u12 12),(R Z4969 u106 106),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1654,(R (R Z5464 u106 106) u107 107),Z1654,Z1654⟩,⟨Z2668,Z6622,Z2668,Z2668⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4132 u20 20) u84 84),Z7608,(R (R Z166 u12 12) u20 20)⟩,⟨Z1044,(R (R Z5091 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1838,Z5633,Z1838,Z1838⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6817,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4330 u106 106),Z7819,(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),(R (R Z5178 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),(R Z5784 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3318,Z6931,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z597 76),(R Z4600 u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5319 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u111 (R u104 Z2488 104) 111),Z6198,(R u111 (R u104 Z2488 104) 111),(R u111 (R u104 Z2488 104) 111)⟩,⟨Z3524,Z7096,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3826,Z7428,(R u65 Z23 65)⟩,⟨Z811,Z5004,Z811,Z811⟩,⟨(R u65 Z1701 65),Z5490,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6719,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z268,(R (R Z4166 u20 20) u84 84),Z7671,Z268⟩,⟨Z1076,(R (R Z5110 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u104 Z1862 104),(R Z5672 u107 107),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u57 Z3021 57),(R Z6844 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4399,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R Z5212 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z5838,Z2242,Z2242⟩,⟨Z3355,(R Z6961 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z647,Z4660,Z647,Z647⟩,⟨(R u126 Z1535 126),(R Z5356 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2550 121),Z6354,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3570,Z7162,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R Z7502 u28 28),(R u1 Z39 1)⟩,⟨Z873,Z5036,Z873,Z873⟩,⟨Z1754,(R (R Z5542 u106 106) u107 107),Z1754,Z1754⟩,⟨Z2764,Z6753,Z2764,Z2764⟩⟩,⟨⟨Z298,(R Z4215 u106 106),Z7712,Z298⟩,⟨Z1112,(R (R Z5132 u20 20) u84 84),Z1112,Z1112⟩,⟨(R Z1919 u103 103),(R Z5711 u106 106),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z3102,Z6870,Z3102,Z3102⟩⟩,⟨⟨(R Z515 u12 12),(R Z4474 u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1355,(R Z5249 u107 107),Z1355,Z1355⟩,⟨(R u76 Z2288 76),Z5998,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3415,(R Z6999 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z689,(R (R Z4916 u20 20) u84 84),Z689,Z689⟩,⟨Z1580,(R (R Z5383 u90 90) u107 107),Z1580,Z1580⟩,⟨Z2608,Z6426,Z2608,Z2608⟩,⟨Z3616,(R Z7217 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4083 u106 106),(R Z7568 u28 28),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),(R (R Z5068 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1794,Z5600,Z1794,Z1794⟩,⟨Z2838,Z6789,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z328 71),(R Z4268 u90 90),Z7772,(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1966 104),(R (R Z5756 u106 106) u107 107),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u127 Z3244 127),Z6899,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4555 u106 106) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1386,(R Z5277 u107 107),Z1386,Z1386⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6102,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3471,Z7055,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z736 71),(R Z4939 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1614,Z5424,Z1614,Z1614⟩,⟨Z2649,Z6510,Z2649,Z2649⟩,⟨Z3656,Z7288,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3784,Z7345,(R u1 Z9 1)⟩,⟨Z788,(R Z4981 u106 106),Z788,Z788⟩,⟨Z1658,(R Z5468 u106 106),Z1658,Z1658⟩,⟨Z2674,Z6650,Z2674,Z2674⟩⟩,⟨⟨Z194,(R (R Z4142 u20 20) u84 84),(R Z7633 u28 28),Z194⟩,⟨Z1051,(R (R Z5096 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1846,Z5648,Z1846,Z1846⟩,⟨(R u121 Z2953 121),Z6822,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4339,Z7838,(R u1 Z389 1)⟩,⟨(R u56 Z1197 56),(R (R Z5185 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2126 121),(R Z5792 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,(R Z6936 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z615,Z4624,Z615,Z615⟩,⟨Z1475,(R (R Z5330 u90 90) u106 106),Z1475,Z1475⟩,⟨(R u57 Z2509 57),Z6234,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3530,Z7119,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R Z7451 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R (R Z5012 u106 106) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5510,Z1712,Z1712⟩,⟨Z2719,Z6724,Z2719,Z2719⟩⟩,⟨⟨Z272,(R (R Z4172 u20 20) u84 84),(R Z7690 u28 28),Z272⟩,⟨Z1088,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1088,Z1088⟩,⟨Z1871,(R Z5678 u107 107),Z1871,Z1871⟩,⟨(R u57 Z3034 57),Z6849,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z450,Z4423,Z450,Z450⟩,⟨(R u57 Z1248 57),Z5216,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2247,Z5848,Z2247,Z2247⟩,⟨Z3373,Z6975,Z3373,Z3373⟩⟩,⟨⟨Z653,Z4704,Z653,Z653⟩,⟨(R u126 Z1546 126),(R Z5365 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6370,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3579,Z7176,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3898,Z7510,(R u1 Z43 1)⟩,⟨(R Z887 u20 20),Z5043,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1761,(R Z5547 u106 106),Z1761,Z1761⟩,⟨(R Z2770 u125 125),Z6760,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4222,Z7719,(R u7 Z306 7)⟩,⟨Z1118,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1118,Z1118⟩,⟨(R Z1923 u103 103),(R Z5718 u107 107),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3120,Z6885,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z522 76),(R Z4480 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1365 u28 28),(R Z5258 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2302 46),Z6022,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3425,Z7009,Z3425,Z3425⟩⟩,⟨⟨(R Z701 u110 110),Z4922,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u127 Z1586 127),(R Z5391 u90 90),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2613,Z6450,Z2613,Z2613⟩,⟨Z3632,Z7241,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4096,Z7584,(R u7 (R u1 Z99 1) 7)⟩,⟨Z956,(R (R (R Z5075 u20 20) u84 84) u90 90),Z956,Z956⟩,⟨(R (R Z1816 u103 103) u107 107),(R (R Z5608 u106 106) u107 107),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u127 Z2866 127),Z6798,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4275 u90 90) u106 106),Z7781,(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),(R Z5762 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u111 Z3254 111) 127),Z6913,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4562 u106 106),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1390,Z5285,Z1390,Z1390⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6122,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3491,Z7060,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z745 71),(R Z4944 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1633,Z5435,Z1633,Z1633⟩,⟨Z2656,(R Z6538 u28 28),Z2656,Z2656⟩,⟨Z3668,Z7295,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3800,Z7366,(R u1 Z15 1)⟩,⟨(R u76 Z797 76),Z4991,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1668 1),(R Z5474 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u56 Z2683 56),Z6698,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4150 u20 20) u84 84) u106 106),Z7641,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1060,(R (R Z5102 u20 20) u84 84),Z1060,Z1060⟩,⟨(R u104 Z1850 104),Z5656,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u121 Z2961 121),Z6830,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4371,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1222,(R (R Z5198 u90 90) u106 106),Z1222,Z1222⟩,⟨(R u46 Z2143 46),(R Z5798 u107 107),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3327,Z6940,Z3327,Z3327⟩⟩,⟨⟨Z628,Z4635,Z628,Z628⟩,⟨Z1487,(R Z5338 u90 90),Z1487,Z1487⟩,⟨(R u57 Z2525 57),Z6306,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3546,(R Z7135 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3839,Z7467,(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z5016 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,Z5521,Z1729,Z1729⟩,⟨(R (R Z2741 u54 54) u61 61),Z6733,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z290,(R Z4192 u90 90),(R Z7696 u28 28),Z290⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5122 u20 20) u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1893,Z5691,Z1893,Z1893⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6857,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4434 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1279 121),Z5231,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,Z5962,Z2254,Z2254⟩,⟨Z3382,Z6981,Z3382,Z3382⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4906 u20 20) u84 84),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1555,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1555,Z1555⟩,⟨Z2589,Z6394,Z2589,Z2589⟩,⟨Z3594,Z7198,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4052 u20 20) u84 84),Z7515,(R u65 Z63 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5060 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1765,Z5570,Z1765,Z1765⟩,⟨(R u126 Z2807 126),Z6770,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4232,(R Z7746 u28 28),(R u7 Z317 7)⟩,⟨Z1124,(R (R Z5142 u20 20) u84 84),Z1124,Z1124⟩,⟨(R u46 Z1942 46),Z5728,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u126 Z3201 126),Z6889,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4515 u106 106),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1373,Z5264,Z1373,Z1373⟩,⟨(R u111 Z2334 111),Z6046,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3441,Z7023,Z3441,Z3441⟩⟩,⟨⟨Z705,Z4929,Z705,Z705⟩,⟨Z1591,(R Z5397 u90 90),Z1591,Z1591⟩,⟨Z2632,Z6466,Z2632,Z2632⟩,⟨Z3642,(R Z7255 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4116,(R Z7589 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1821,(R Z5613 u106 106),Z1821,Z1821⟩,⟨(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),Z6806,(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4288 u90 90),Z7797,(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R (R Z5166 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2074 104),(R Z5768 u106 106),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z6921,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4571 u106 106),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u76 Z1426 76),Z5290,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u111 Z2431 111),Z6154,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3501,Z7069,Z3501,Z3501⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z4954,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1640,(R Z5444 u106 106),Z1640,Z1640⟩,⟨Z2660,(R Z6562 u28 28),Z2660,Z2660⟩,⟨Z3718,Z7300,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3806,Z7399,(R u65 Z19 65)⟩,⟨(R u76 Z802 76),Z4995,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1694 65),Z5484,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2700,Z6715,Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4155 u20 20) u84 84) u107 107),Z7660,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1072,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1072,Z1072⟩,⟨(R u104 Z1856 104),(R Z5666 u106 106),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6835,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4383 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1232 u120 120),(R Z5202 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u46 Z2154 46),Z5819,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3341,Z6952,Z3341,Z3341⟩⟩,⟨⟨Z635,Z4651,Z635,Z635⟩,⟨(R Z1497 u125 125),(R Z5352 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2542 121),Z6326,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3563,Z7151,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3860,Z7489,Z35⟩,⟨(R u65 Z856 65),(R Z5022 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1738,(R Z5532 u106 106),Z1738,Z1738⟩,⟨Z2755,Z6748,Z2755,Z2755⟩⟩,⟨⟨Z294,Z4203,Z7705,Z294⟩,⟨Z1106,(R (R (R Z5128 u20 20) u84 84) u106 106),Z1106,Z1106⟩,⟨Z1902,Z5703,Z1902,Z1902⟩,⟨(R (R Z3092 u58 58) u64 64),Z6863,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4448,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5240,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2266 u12 12),Z5978,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3388,Z6988,Z3388,Z3388⟩⟩,⟨⟨Z680,(R (R (R Z4911 u20 20) u84 84) u106 106),Z680,Z680⟩,⟨Z1574,(R (R Z5377 u90 90) u106 106),Z1574,Z1574⟩,⟨Z2598,(R Z6410 u28 28),Z2598,Z2598⟩,⟨Z3611,Z7204,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4067,Z7539,(R u65 Z67 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5064 u20 20) u84 84) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1788,(R Z5589 u107 107),Z1788,Z1788⟩,⟨(R Z2821 u120 120),Z6779,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4259 u90 90),(R Z7753 u28 28),(R u71 Z321 71)⟩,⟨Z1128,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1128,Z1128⟩,⟨Z1957,Z5736,Z1957,Z1957⟩,⟨(R u126 Z3208 126),Z6893,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z577 76),Z4524,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1378,(R Z5271 u106 106),Z1378,Z1378⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6078,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3447,Z7042,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),Z4933,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1597 127),(R Z5403 u90 90),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2643,(R Z6494 u28 28),Z2643,Z2643⟩,⟨Z3649,Z7268,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7595 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨Z1023,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1023,Z1023⟩,⟨Z1828,Z5625,Z1828,Z1828⟩,⟨(R u57 Z2939 57),Z6810,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4308 u90 90),Z7804,(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R (R Z5172 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R Z5774 u106 106),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u126 Z3302 126),Z6925,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4584 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5296,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2454,Z6178,Z2454,Z2454⟩,⟨Z3517,Z7074,Z3517,Z3517⟩⟩,⟨⟨Z778,Z4958,Z778,Z778⟩,⟨Z1649,(R Z5454 u106 106),Z1649,Z1649⟩,⟨Z2664,Z6586,Z2664,Z2664⟩,⟨Z3735,Z7312,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,Z7334,(R u1 Z5 1)⟩,⟨(R Z784 u12 12),Z4971,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1655,(R Z5465 u106 106),Z1655,Z1655⟩,⟨Z2669,Z6626,Z2669,Z2669⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4135 u20 20) u84 84),Z7614,(R u76 Z182 76)⟩,⟨Z1046,(R (R (R Z5092 u20 20) u84 84) u106 106),Z1046,Z1046⟩,⟨(R Z1839 u40 40),Z5634,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u121 Z2949 121),Z6818,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4331 u106 106),Z7821,(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1175 71),(R (R Z5179 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2097 57),(R Z5789 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3319,Z6932,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z598 76),(R Z4604 u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5320 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u111 (R u104 Z2489 104) 111),Z6202,(R u111 (R u104 Z2489 104) 111),(R u111 (R u104 Z2489 104) 111)⟩,⟨Z3525,(R Z7097 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3827,(R Z7434 u28 28),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),Z5005,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),Z5492,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2716 u84 84),Z6720,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z269,(R (R Z4167 u20 20) u84 84),Z7674,Z269⟩,⟨Z1077,(R (R Z5111 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u104 Z1863 104),(R Z5673 u107 107),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u57 Z3022 57),(R Z6846 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z436,Z4400,Z436,Z436⟩,⟨(R u57 Z1242 57),(R Z5213 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,Z5839,Z2243,Z2243⟩,⟨Z3357,Z6967,Z3357,Z3357⟩⟩,⟨⟨Z649,Z4668,Z649,Z649⟩,⟨(R u126 Z1536 126),(R Z5357 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2551 121),Z6358,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3572,Z7169,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,Z7503,(R u1 Z40 1)⟩,⟨Z881,Z5037,Z881,Z881⟩,⟨Z1757,(R Z5543 u106 106),Z1757,Z1757⟩,⟨(R Z2766 u125 125),Z6755,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4216 u106 106),Z7714,(R u7 Z302 7)⟩,⟨Z1113,(R (R Z5133 u20 20) u84 84),Z1113,Z1113⟩,⟨(R Z1920 u103 103),(R Z5712 u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z3117,Z6879,Z3117,Z3117⟩⟩,⟨⟨(R Z517 u12 12),(R Z4475 u106 106),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1358,Z5250,Z1358,Z1358⟩,⟨(R (R Z2289 u106 106) u107 107),Z6002,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3417,(R Z7000 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z690,(R (R Z4917 u20 20) u84 84),Z690,Z690⟩,⟨Z1581,(R (R Z5384 u90 90) u107 107),Z1581,Z1581⟩,⟨Z2610,Z6434,Z2610,Z2610⟩,⟨Z3617,Z7223,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z87,(R Z4084 u106 106),(R Z7578 u28 28),Z87⟩,⟨(R Z941 u20 20),(R (R Z5069 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1813 u103 103) u107 107),Z5601,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R Z2851 u63 63),Z6793,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4271 u90 90),Z7775,(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5153 u20 20) u84 84) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1975 u110 110),(R (R Z5757 u106 106) u107 107),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u127 (R u111 Z3245 111) 127),Z6900,(R u127 (R u111 Z3245 111) 127),(R u127 (R u111 Z3245 111) 127)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4556 u106 106) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1387,(R Z5278 u107 107),Z1387,Z1387⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6106,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3472,Z7056,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z739 71),(R Z4940 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5425,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2651,Z6518,Z2651,Z2651⟩,⟨Z3661,Z7289,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3786,Z7346,(R u1 Z12 1)⟩,⟨(R u76 Z790 76),Z4983,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1659,(R Z5469 u106 106),Z1659,Z1659⟩,⟨(R u56 Z2677 56),Z6658,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4144 u20 20) u84 84),Z7635,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1053,(R (R Z5097 u20 20) u84 84),Z1053,Z1053⟩,⟨Z1847,(R Z5653 u106 106),Z1847,Z1847⟩,⟨(R u121 Z2955 121),Z6823,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4344,Z7851,(R u1 Z392 1)⟩,⟨(R u56 Z1198 56),(R (R Z5188 u20 20) u84 84),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u121 Z2128 121),(R Z5794 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3324,Z6937,Z3324,Z3324⟩⟩,⟨⟨Z620,Z4627,Z620,Z620⟩,⟨Z1476,(R Z5332 u90 90),Z1476,Z1476⟩,⟨(R u57 Z2512 57),Z6286,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,Z7120,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3832,Z7457,(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R Z5013 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1723,(R Z5511 u106 106),Z1723,Z1723⟩,⟨Z2732,Z6725,Z2732,Z2732⟩⟩,⟨⟨Z287,(R (R Z4176 u20 20) u84 84),(R Z7691 u28 28),Z287⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5119 u20 20) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1873,Z5683,Z1873,Z1873⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6850,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z459,Z4427,Z459,Z459⟩,⟨(R u121 Z1274 121),(R Z5225 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2248,Z5855,Z2248,Z2248⟩,⟨Z3375,Z6976,Z3375,Z3375⟩⟩,⟨⟨Z654,Z4716,Z654,Z654⟩,⟨(R Z1547 u90 90),(R Z5366 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6374,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3589,Z7179,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3907,(R Z7512 u28 28),(R u1 Z44 1)⟩,⟨(R Z888 u20 20),(R (R (R Z5057 u20 20) u84 84) u90 90),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1762 u106 106),(R Z5549 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2771 u125 125),Z6764,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z308 7),Z4223,Z7728,(R u7 Z308 7)⟩,⟨Z1119,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1119,Z1119⟩,⟨Z1924,Z5725,Z1924,Z1924⟩,⟨Z3121,Z6886,Z3121,Z3121⟩⟩,⟨⟨(R u76 Z525 76),Z4482,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1369,Z5260,Z1369,Z1369⟩,⟨(R u46 Z2304 46),Z6026,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3427,Z7012,Z3427,Z3427⟩⟩,⟨⟨(R Z702 u110 110),Z4925,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u127 Z1588 127),(R Z5392 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2619,(R Z6454 u28 28),Z2619,Z2619⟩,⟨Z3633,Z7244,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4099,Z7586,(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,(R (R (R Z5076 u20 20) u84 84) u90 90),Z958,Z958⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5609 u106 106),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u127 Z2869 127),Z6799,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4276 u90 90) u106 106),Z7783,(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2067 104),(R Z5763 u106 106),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u127 Z3255 127),Z6918,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4564 u106 106),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1391,Z5286,Z1391,Z1391⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6126,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3493,Z7061,Z3493,Z3493⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4945 u90 90),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1635,Z5436,Z1635,Z1635⟩,⟨Z2657,(R Z6542 u28 28),Z2657,Z2657⟩,⟨Z3670,(R Z7297 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3801,Z7370,(R u1 Z16 1)⟩,⟨Z798,(R Z4992 u106 106),Z798,Z798⟩,⟨(R u1 Z1672 1),(R Z5475 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2690 u20 20),Z6710,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7648 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1064,(R (R Z5103 u20 20) u84 84),Z1064,Z1064⟩,⟨(R u104 Z1851 104),(R (R Z5663 u106 106) u107 107),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2962 121),Z6831,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4375,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u84 84),(R (R Z5199 u90 90) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u46 Z2147 46),(R Z5800 u107 107),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3333,Z6942,Z3333,Z3333⟩⟩,⟨⟨Z629,Z4642,Z629,Z629⟩,⟨Z1490,(R (R Z5342 u90 90) u106 106),Z1490,Z1490⟩,⟨(R u121 Z2535 121),(R Z6310 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3547,Z7141,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,Z7470,(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z5017 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1734,(R Z5522 u106 106),Z1734,Z1734⟩,⟨(R (R Z2743 u54 54) u61 61),Z6737,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z291,Z4195,Z7697,Z291⟩,⟨Z1103,(R (R Z5123 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1894,Z5693,Z1894,Z1894⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6859,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4435 u107 107),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1280 121),Z5236,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2256,Z5966,Z2256,Z2256⟩,⟨Z3384,(R Z6982 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z663,(R (R Z4908 u20 20) u84 84),Z663,Z663⟩,⟨Z1556,(R (R Z5374 u90 90) u106 106),Z1556,Z1556⟩,⟨Z2590,Z6398,Z2590,Z2590⟩,⟨Z3608,Z7200,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4055,Z7518,(R u65 Z64 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5061 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1771,Z5572,Z1771,Z1771⟩,⟨(R u126 Z2815 126),Z6771,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4239,(R Z7747 u28 28),(R u71 Z318 71)⟩,⟨Z1125,(R (R Z5143 u20 20) u84 84),Z1125,Z1125⟩,⟨(R u104 Z1951 104),Z5730,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z3203 126),Z6890,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4516 u106 106),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1375,(R (R Z5268 u106 106) u107 107),Z1375,Z1375⟩,⟨(R u111 Z2336 111),Z6058,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3443,Z7032,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z707 7),Z4930,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1592 127),(R Z5398 u90 90),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2634,Z6478,Z2634,Z2634⟩,⟨Z3644,Z7263,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4122 u20 20) u84 84),(R Z7590 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z967 u84 84),(R (R (R Z5080 u20 20) u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1822,(R Z5615 u106 106),Z1822,Z1822⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z6807,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4291 u90 90),Z7799,(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R (R Z5167 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u104 (R Z2077 u103 103) 104) u120 120),(R Z5769 u106 106),(R (R u104 (R Z2077 u103 103) 104) u120 120),(R (R u104 (R Z2077 u103 103) 104) u120 120)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6922 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4575 u106 106),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1427,Z5292,Z1427,Z1427⟩,⟨(R u127 (R u111 Z2437 111) 127),Z6162,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,⟨Z3503,Z7070,Z3503,Z3503⟩⟩,⟨⟨Z758,Z4955,Z758,Z758⟩,⟨Z1642,(R Z5445 u107 107),Z1642,Z1642⟩,⟨Z2661,(R Z6566 u28 28),Z2661,Z2661⟩,⟨Z3719,Z7303,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3821,Z7400,(R u65 Z20 65)⟩,⟨(R u76 Z803 76),Z5000,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1695 65),Z5486,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2706,Z6716,Z2706,Z2706⟩⟩,⟨⟨Z247,(R (R Z4160 u20 20) u84 84),Z7661,Z247⟩,⟨Z1073,(R (R Z5107 u20 20) u84 84),Z1073,Z1073⟩,⟨(R u104 Z1857 104),(R Z5667 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6837,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4384 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5203 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2198,Z5821,Z2198,Z2198⟩,⟨Z3351,Z6955,Z3351,Z3351⟩⟩,⟨⟨Z637,Z4652,Z637,Z637⟩,⟨(R Z1498 u125 125),(R (R Z5353 u90 90) u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2544 121),Z6334,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3564,Z7154,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,Z7490,(R u1 Z36 1)⟩,⟨Z859,(R Z5027 u107 107),Z859,Z859⟩,⟨Z1741,Z5534,Z1741,Z1741⟩,⟨Z2757,Z6749,Z2757,Z2757⟩⟩,⟨⟨Z295,Z4206,Z7706,Z295⟩,⟨Z1107,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1107,Z1107⟩,⟨Z1903,(R (R Z5708 u106 106) u107 107),Z1903,Z1903⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6865,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z493,Z4464,Z493,Z493⟩,⟨(R (R Z1312 u28 28) u58 58),Z5243,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2285,Z5986,Z2285,Z2285⟩,⟨Z3390,Z6990,Z3390,Z3390⟩⟩,⟨⟨Z683,(R (R Z4913 u20 20) u84 84),Z683,Z683⟩,⟨(R Z1577 u63 63),(R (R Z5378 u90 90) u106 106),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2602,Z6414,Z2602,Z2602⟩,⟨Z3613,Z7207,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4071,Z7542,(R u65 Z68 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5065 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1789,Z5591,Z1789,Z1789⟩,⟨Z2825,Z6782,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),(R Z4260 u90 90),(R Z7757 u28 28),(R u71 Z324 71)⟩,⟨Z1129,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1129,Z1129⟩,⟨Z1960,(R (R Z5753 u106 106) u107 107),Z1960,Z1960⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6894,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u76 Z578 76),Z4531,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1379,(R Z5272 u106 106),Z1379,Z1379⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6086,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3449,Z7044,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z719 7),Z4935,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1598 127),(R Z5413 u90 90),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2645,Z6498,Z2645,Z2645⟩,⟨Z3651,Z7271,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7596 u28 28),(R Z163 u12 12)⟩,⟨Z1032,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1032,Z1032⟩,⟨Z1832,Z5626,Z1832,Z1832⟩,⟨(R u57 Z2941 57),Z6811,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4315,Z7806,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1169 71),(R (R Z5173 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u104 (R Z2081 u103 103) 104) u120 120),(R Z5775 u106 106),(R (R u104 (R Z2081 u103 103) 104) u120 120),(R (R u104 (R Z2081 u103 103) 104) u120 120)⟩,⟨(R u126 Z3303 126),Z6926,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4591 u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1447,Z5299,Z1447,Z1447⟩,⟨(R u46 Z2467 46),Z6182,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3519,Z7075,Z3519,Z3519⟩⟩,⟨⟨(R Z779 u12 12),Z4959,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1650,Z5456,Z1650,Z1650⟩,⟨Z2665,Z6594,Z2665,Z2665⟩,⟨Z3742,Z7320,Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3780,Z7337,(R u1 Z6 1)⟩,⟨(R u76 Z785 76),Z4972,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1656,(R Z5466 u106 106),Z1656,Z1656⟩,⟨(R u56 Z2671 56),Z6638,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4136 u20 20) u84 84),Z7616,(R u76 Z185 76)⟩,⟨Z1047,(R (R Z5094 u20 20) u84 84),Z1047,Z1047⟩,⟨(R Z1843 u40 40),Z5636,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u121 Z2951 121),Z6820,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4332 u106 106),Z7828,(R u104 (R u71 Z370 71) 104)⟩,⟨Z1177,(R (R Z5181 u20 20) u84 84),Z1177,Z1177⟩,⟨(R u57 Z2099 57),(R Z5790 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3321,Z6933,Z3321,Z3321⟩⟩,⟨⟨Z599,(R Z4607 u107 107),Z599,Z599⟩,⟨(R Z1473 u61 61),(R Z5321 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u104 Z2497 104),Z6218,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3527,Z7112,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3828,Z7437,(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z5008,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),Z5494,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6722,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z270,(R (R Z4168 u20 20) u84 84),Z7683,Z270⟩,⟨Z1079,(R (R Z5115 u20 20) u84 84),Z1079,Z1079⟩,⟨Z1864,(R Z5674 u107 107),Z1864,Z1864⟩,⟨(R u57 Z3032 57),(R Z6847 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z440,Z4407,Z440,Z440⟩,⟨(R u57 Z1244 57),Z5214,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2244,Z5841,Z2244,Z2244⟩,⟨Z3359,(R Z6972 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z651,Z4676,Z651,Z651⟩,⟨(R u126 Z1541 126),(R (R Z5363 u90 90) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2560,(R Z6362 u28 28),Z2560,Z2560⟩,⟨Z3574,Z7172,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,Z7505,(R u1 Z41 1)⟩,⟨Z882,Z5040,Z882,Z882⟩,⟨(R Z1759 u106 106),(R Z5544 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2767 u125 125),Z6756,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4218 u107 107),Z7716,(R u7 Z304 7)⟩,⟨Z1114,(R (R Z5134 u20 20) u84 84),Z1114,Z1114⟩,⟨(R Z1921 u103 103),(R Z5713 u106 106),(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨Z3118,Z6880,Z3118,Z3118⟩⟩,⟨⟨(R Z518 u12 12),(R Z4476 u106 106),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1363 u28 28),Z5251,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z6006,Z2295,Z2295⟩,⟨Z3422,Z7002,Z3422,Z3422⟩⟩,⟨⟨Z695,(R (R Z4919 u20 20) u84 84),Z695,Z695⟩,⟨Z1582,(R (R Z5385 u90 90) u107 107),Z1582,Z1582⟩,⟨Z2611,Z6442,Z2611,Z2611⟩,⟨Z3619,Z7234,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z4091,Z7580,Z88⟩,⟨(R Z942 u20 20),(R (R Z5071 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1814 u103 103),Z5604,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u127 Z2862 127),Z6794,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4272 u90 90),Z7778,(R (R u71 Z333 71) u103 103)⟩,⟨(R u7 Z1141 7),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),(R (R Z5759 u106 106) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z3246 127),Z6901,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4559 u106 106),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1388,(R Z5279 u107 107),Z1388,Z1388⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6114,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3488,(R Z7058 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z4942 u90 90) u106 106),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5433 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2652,Z6526,Z2652,Z2652⟩,⟨Z3663,Z7293,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,Z7349,(R u1 Z13 1)⟩,⟨(R u76 Z795 76),Z4984,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u1 Z1663 1),(R Z5471 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2678 56),Z6666,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4146 u20 20) u84 84),Z7636,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,(R (R Z5098 u20 20) u84 84),Z1056,Z1056⟩,⟨Z1848,(R Z5654 u107 107),Z1848,Z1848⟩,⟨(R u121 Z2956 121),Z6825,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4347,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1203 u20 20),(R Z5196 u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5796 u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3325,Z6938,Z3325,Z3325⟩⟩,⟨⟨Z621,Z4628,Z621,Z621⟩,⟨Z1481,(R Z5333 u90 90),Z1481,Z1481⟩,⟨(R u57 Z2518 57),Z6294,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,Z7121,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,Z7461,(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R Z5014 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,Z5513,Z1724,Z1724⟩,⟨Z2735,Z6727,Z2735,Z2735⟩⟩,⟨⟨Z288,(R (R Z4184 u20 20) u84 84),(R Z7693 u28 28),Z288⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5120 u20 20) u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1874,Z5685,Z1874,Z1874⟩,⟨(R u121 Z3046 121),Z6852,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z460,(R Z4430 u106 106),Z460,Z460⟩,⟨(R u121 Z1276 121),Z5227,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2250,Z5954,Z2250,Z2250⟩,⟨Z3376,Z6978,Z3376,Z3376⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4904 u20 20) u84 84),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1553,(R Z5368 u90 90),Z1553,Z1553⟩,⟨(R (R Z2585 u54 54) u58 58),Z6378,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3591,Z7184,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3966,Z7513,(R u1 Z45 1)⟩,⟨Z897,(R (R Z5058 u20 20) u84 84),Z897,Z897⟩,⟨(R Z1763 u106 106),Z5560,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u126 Z2803 126),Z6766,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4228,(R Z7739 u28 28),(R u7 Z315 7)⟩,⟨Z1121,(R (R Z5140 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u46 Z1929 46),Z5726,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z3123,Z6887,Z3123,Z3123⟩⟩,⟨⟨Z531,Z4483,Z531,Z531⟩,⟨Z1370,Z5261,Z1370,Z1370⟩,⟨(R (R Z2321 u47 47) u61 61),Z6030,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3428,Z7018,Z3428,Z3428⟩⟩,⟨⟨(R Z703 u110 110),Z4926,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u127 Z1589 127),(R Z5393 u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2620,Z6458,Z2620,Z2620⟩,⟨Z3635,Z7246,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4107,Z7587,(R u7 (R u1 Z101 1) 7)⟩,⟨Z961,(R (R (R Z5077 u20 20) u84 84) u90 90),Z961,Z961⟩,⟨Z1818,(R Z5610 u106 106),Z1818,Z1818⟩,⟨(R (R Z2874 u103 103) u120 120),Z6800,(R (R Z2874 u103 103) u120 120),(R (R Z2874 u103 103) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4280 u90 90) u107 107),Z7792,(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2069 104),(R Z5764 u106 106),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u127 (R u111 Z3256 111) 127),Z6919,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4567 u106 106),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1392,Z5287,Z1392,Z1392⟩,⟨(R u46 Z2370 46),Z6138,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3498,Z7064,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z748 71),(R Z4947 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1637,Z5437,Z1637,Z1637⟩,⟨Z2658,(R Z6546 u28 28),Z2658,Z2658⟩,⟨Z3703,Z7298,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3803,Z7373,(R u1 Z17 1)⟩,⟨Z799,(R Z4993 u107 107),Z799,Z799⟩,⟨(R u65 Z1689 65),Z5481,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2694,Z6713,Z2694,Z2694⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4152 u20 20) u84 84) u106 106),(R Z7650 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1067,(R (R Z5104 u20 20) u84 84),Z1067,Z1067⟩,⟨Z1854,(R Z5664 u106 106),Z1854,Z1854⟩,⟨(R u121 Z2963 121),Z6832,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4379,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5200 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u46 Z2149 46),(R Z5812 u107 107),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3335,Z6947,Z3335,Z3335⟩⟩,⟨⟨Z631,Z4643,Z631,Z631⟩,⟨(R Z1495 u125 125),(R Z5344 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 Z2538 121),Z6318,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3548,Z7144,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,Z7472,(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R Z5019 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1735,Z5525,Z1735,Z1735⟩,⟨(R (R Z2744 u54 54) u61 61),Z6740,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z292,Z4196,Z7698,Z292⟩,⟨Z1104,(R (R Z5125 u20 20) u84 84),Z1104,Z1104⟩,⟨Z1895,Z5696,Z1895,Z1895⟩,⟨(R u121 Z3059 121),Z6861,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4439,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1282 u90 90),(R Z5237 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2259,Z5970,Z2259,Z2259⟩,⟨Z3385,Z6985,Z3385,Z3385⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4909 u20 20) u84 84),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1558,(R (R Z5375 u90 90) u106 106),Z1558,Z1558⟩,⟨Z2592,Z6402,Z2592,Z2592⟩,⟨Z3609,Z7201,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4056,Z7520,(R u65 Z65 65)⟩,⟨(R Z913 u84 84),(R (R Z5062 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1773,Z5587,Z1773,Z1773⟩,⟨(R u126 Z2816 126),Z6772,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4248,(R Z7750 u28 28),(R u71 Z319 71)⟩,⟨Z1126,(R (R Z5144 u20 20) u84 84),Z1126,Z1126⟩,⟨(R u104 Z1953 104),Z5732,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z3204 126),(R Z6891 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4520 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1376,(R Z5269 u106 106),Z1376,Z1376⟩,⟨Z2339,Z6066,Z2339,Z2339⟩,⟨Z3445,Z7037,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z710 7),Z4931,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1594 127),(R Z5399 u90 90),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2640,Z6486,Z2640,Z2640⟩,⟨Z3645,Z7264,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4124 u20 20) u84 84),(R Z7591 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z968 u84 84),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1826,(R Z5618 u107 107),Z1826,Z1826⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R Z6808 u28 28),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4292 u90 90),Z7801,(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),(R (R Z5168 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 (R Z2078 u103 103) 104),(R Z5770 u106 106),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6923,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4582 u106 106),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u76 Z1430 76),Z5293,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u127 (R u111 Z2443 111) 127),Z6166,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,⟨Z3505,(R Z7072 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z761,(R Z4956 u106 106),Z761,Z761⟩,⟨Z1643,Z5447,Z1643,Z1643⟩,⟨Z2662,Z6570,Z2662,Z2662⟩,⟨Z3729,Z7308,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R Z7413 u28 28),(R u65 Z21 65)⟩,⟨Z804,(R Z5002 u106 106),Z804,Z804⟩,⟨(R u65 Z1698 65),Z5488,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2713 u120 120),Z6717,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z265,(R (R Z4162 u20 20) u84 84),Z7663,Z265⟩,⟨Z1074,(R (R Z5108 u20 20) u84 84),Z1074,Z1074⟩,⟨Z1860,(R Z5668 u106 106),Z1860,Z1860⟩,⟨Z3018,Z6838,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),(R Z4387 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5206 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2210 u47 47),Z5826,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3352,Z6957,Z3352,Z3352⟩⟩,⟨⟨Z644,Z4655,Z644,Z644⟩,⟨(R Z1499 u125 125),(R (R Z5354 u90 90) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2547 121),Z6342,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3566,Z7156,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R Z7491 u28 28),(R u1 Z37 1)⟩,⟨Z864,Z5029,Z864,Z864⟩,⟨Z1744,Z5536,Z1744,Z1744⟩,⟨Z2758,Z6750,Z2758,Z2758⟩⟩,⟨⟨Z296,Z4211,Z7708,Z296⟩,⟨Z1108,(R (R Z5130 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1905,(R Z5709 u106 106),Z1905,Z1905⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6867,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z512,Z4471,Z512,Z512⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5247,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2286 76),(R Z5990 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3412,(R Z6993 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z684,(R (R Z4914 u20 20) u84 84),Z684,Z684⟩,⟨(R Z1578 u63 63),(R (R Z5380 u90 90) u106 106),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2605,Z6418,Z2605,Z2605⟩,⟨Z3614,Z7211,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4079,Z7548,(R u65 Z69 65)⟩,⟨Z917,(R (R Z5066 u20 20) u84 84),Z917,Z917⟩,⟨Z1790,Z5596,Z1790,Z1790⟩,⟨(R u56 Z2826 56),Z6785,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4263 u90 90),(R Z7764 u28 28),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1962 104),(R (R Z5754 u106 106) u107 107),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u127 Z3242 127),Z6895,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u76 Z579 76),Z4539,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1381,(R Z5273 u106 106),Z1381,Z1381⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6094,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3469,Z7052,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z722 7),(R Z4937 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1600,(R Z5421 u106 106),Z1600,Z1600⟩,⟨Z2646,Z6502,Z2646,Z2646⟩,⟨Z3652,Z7274,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4130 u20 20) u84 84),Z7601,(R Z164 u20 20)⟩,⟨Z1038,(R (R Z5089 u20 20) u84 84),Z1038,Z1038⟩,⟨Z1833,Z5628,Z1833,Z1833⟩,⟨(R u57 Z2945 57),Z6812,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4319,Z7813,(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),(R (R Z5174 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),(R Z5777 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3306 126),Z6928,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4596 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1461,Z5308,Z1461,Z1461⟩,⟨(R u111 (R u104 Z2485 104) 111),Z6186,(R u111 (R u104 Z2485 104) 111),(R u111 (R u104 Z2485 104) 111)⟩,⟨Z3521,Z7078,Z3521,Z3521⟩⟩,⟨⟨(R Z780 u12 12),Z4960,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1651,Z5457,Z1651,Z1651⟩,⟨Z2666,Z6602,Z2666,Z2666⟩,⟨Z3756,(R Z7322 u28 28),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3783,Z7339,(R u1 Z7 1)⟩,⟨Z787,Z4980,Z787,Z787⟩,⟨Z1657,(R Z5467 u106 106),Z1657,Z1657⟩,⟨(R u56 Z2672 56),Z6646,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4138 u20 20) u84 84),Z7628,(R Z190 u84 84)⟩,⟨Z1049,(R (R Z5095 u20 20) u84 84),Z1049,Z1049⟩,⟨(R u104 Z1845 104),Z5639,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2952 121),Z6821,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z387,(R Z4335 u107 107),Z7829,Z387⟩,⟨Z1182,(R (R Z5183 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2105,(R Z5791 u107 107),Z2105,Z2105⟩,⟨Z3322,Z6934,Z3322,Z3322⟩⟩,⟨⟨Z609,(R Z4616 u107 107),Z609,Z609⟩,⟨Z1474,(R Z5329 u90 90),Z1474,Z1474⟩,⟨(R u104 Z2498 104),Z6226,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3528,(R Z7118 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,Z7440,(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z5010,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,Z5504,Z1706,Z1706⟩,⟨(R (R Z2718 u84 84) u120 120),Z6723,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z271,(R (R Z4170 u20 20) u84 84),(R Z7689 u28 28),Z271⟩,⟨Z1082,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1082,Z1082⟩,⟨Z1868,(R Z5676 u107 107),Z1868,Z1868⟩,⟨(R u57 Z3033 57),Z6848,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z446,Z4416,Z446,Z446⟩,⟨(R u57 Z1245 57),Z5215,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2245,Z5843,Z2245,Z2245⟩,⟨Z3372,Z6973,Z3372,Z3372⟩⟩,⟨⟨Z652,Z4679,Z652,Z652⟩,⟨(R u126 Z1542 126),(R (R Z5364 u90 90) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2576,Z6366,Z2576,Z2576⟩,⟨Z3575,Z7173,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,Z7508,(R u1 Z42 1)⟩,⟨Z884,Z5042,Z884,Z884⟩,⟨(R Z1760 u106 106),(R Z5545 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2769 u125 125),Z6757,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4220 u107 107),Z7717,(R u7 Z305 7)⟩,⟨Z1115,(R (R Z5136 u20 20) u84 84),Z1115,Z1115⟩,⟨Z1922,(R Z5715 u106 106),Z1922,Z1922⟩,⟨Z3119,Z6884,Z3119,Z3119⟩⟩,⟨⟨Z519,(R Z4478 u107 107),Z519,Z519⟩,⟨(R Z1364 u28 28),Z5256,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2300 46),Z6014,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3424,Z7003,Z3424,Z3424⟩⟩,⟨⟨(R Z700 u110 110),(R Z4921 u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u127 Z1583 127),(R Z5390 u90 90),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2612,Z6446,Z2612,Z2612⟩,⟨Z3620,Z7240,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4092,Z7581,(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,(R (R (R Z5073 u20 20) u84 84) u90 90),Z943,Z943⟩,⟨(R Z1815 u107 107),Z5606,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2864,Z6795,Z2864,Z2864⟩⟩,⟨⟨Z334,(R (R Z4274 u90 90) u106 106),Z7780,Z334⟩,⟨(R u7 Z1143 7),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),(R Z5761 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R u111 Z3247 111) 127),Z6905,(R u127 (R u111 Z3247 111) 127),(R u127 (R u111 Z3247 111) 127)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4560 u106 106),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1389,(R Z5283 u107 107),Z1389,Z1389⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6118,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3489,Z7059,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4943 u90 90) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5434 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2655,Z6530,Z2655,Z2655⟩,⟨Z3665,Z7294,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3799,(R Z7360 u28 28),(R u1 Z14 1)⟩,⟨(R u76 Z796 76),Z4985,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1666 1),(R Z5473 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2680,Z6694,Z2680,Z2680⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4148 u20 20) u84 84),Z7639,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,(R (R Z5100 u20 20) u84 84),Z1058,Z1058⟩,⟨(R u104 Z1849 104),Z5655,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z2957 121),(R Z6829 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4364,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,(R Z5197 u90 90),Z1210,Z1210⟩,⟨(R u46 Z2141 46),(R Z5797 u107 107),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3326,Z6939,Z3326,Z3326⟩⟩,⟨⟨Z625,Z4631,Z625,Z625⟩,⟨Z1484,(R Z5335 u90 90),Z1484,Z1484⟩,⟨(R u57 Z2524 57),Z6298,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3545,Z7126,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,Z7464,(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R Z5015 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1726,Z5514,Z1726,Z1726⟩,⟨(R (R Z2740 u54 54) u61 61),Z6732,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z289,(R Z4191 u90 90),(R Z7695 u28 28),Z289⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5121 u20 20) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1879,Z5689,Z1879,Z1879⟩,⟨(R u121 Z3048 121),Z6856,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4431 u106 106),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1277 121),Z5228,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2253,Z5958,Z2253,Z2253⟩,⟨Z3378,Z6980,Z3378,Z3378⟩⟩,⟨⟨Z657,(R (R (R Z4905 u20 20) u84 84) u90 90),Z657,Z657⟩,⟨Z1554,(R Z5371 u90 90),Z1554,Z1554⟩,⟨(R (R Z2586 u54 54) u58 58),Z6386,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3593,Z7193,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4051 u20 20) u84 84),Z7514,(R u65 Z62 65)⟩,⟨Z909,(R (R Z5059 u20 20) u84 84),Z909,Z909⟩,⟨(R Z1764 u106 106),Z5566,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u126 Z2806 126),Z6768,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4231,(R Z7744 u28 28),(R u7 Z316 7)⟩,⟨Z1123,(R (R Z5141 u20 20) u84 84),Z1123,Z1123⟩,⟨Z1931,Z5727,Z1931,Z1931⟩,⟨(R u126 Z3200 126),Z6888,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4498,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1372,Z5262,Z1372,Z1372⟩,⟨(R u111 Z2332 111),Z6038,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3430,Z7020,Z3430,Z3430⟩⟩,⟨⟨(R Z704 u110 110),(R Z4927 u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1590,(R Z5395 u90 90),Z1590,Z1590⟩,⟨Z2623,Z6462,Z2623,Z2623⟩,⟨Z3641,Z7247,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4108,(R Z7588 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z964 u84 84),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1820,(R Z5611 u106 106),Z1820,Z1820⟩,⟨(R u56 Z2885 56),Z6802,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4283 u90 90),Z7793,(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R (R Z5165 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2071 104),(R Z5766 u106 106),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u127 (R u111 Z3257 111) 127),Z6920,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4568 u106 106),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1393,Z5288,Z1393,Z1393⟩,⟨(R u127 (R u111 Z2430 111) 127),Z6146,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3500,Z7068,Z3500,Z3500⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4950 u90 90),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1638,Z5441,Z1638,Z1638⟩,⟨Z2659,(R Z6554 u28 28),Z2659,Z2659⟩,⟨Z3716,Z7299,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3805,Z7379,(R u1 Z18 1)⟩,⟨Z800,Z4994,Z800,Z800⟩,⟨(R u65 Z1692 65),Z5482,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2695,Z6714,Z2695,Z2695⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7656,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1070,Z1070⟩,⟨(R u104 Z1855 104),(R Z5665 u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6833,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4380,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5201 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2151,Z5817,Z2151,Z2151⟩,⟨Z3339,Z6950,Z3339,Z3339⟩⟩,⟨⟨Z632,Z4644,Z632,Z632⟩,⟨(R Z1496 u125 125),(R Z5345 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2541 121),Z6322,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3550,Z7145,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,Z7484,(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R Z5021 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1736,Z5530,Z1736,Z1736⟩,⟨Z2748,Z6741,Z2748,Z2748⟩⟩,⟨⟨Z293,Z4199,Z7703,Z293⟩,⟨Z1105,(R (R Z5127 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1897,Z5700,Z1897,Z1897⟩,⟨Z3071,Z6862,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z477 76),Z4447,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5239,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2264 u12 12),Z5974,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3386,Z6986,Z3386,Z3386⟩⟩,⟨⟨Z679,(R (R Z4910 u20 20) u84 84),Z679,Z679⟩,⟨Z1559,(R (R Z5376 u90 90) u106 106),Z1559,Z1559⟩,⟨Z2596,Z6406,Z2596,Z2596⟩,⟨Z3610,Z7203,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4064,(R Z7529 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5063 u20 20) u84 84) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1787,(R Z5588 u106 106),Z1787,Z1787⟩,⟨(R u126 Z2818 126),Z6775,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4255 u90 90),(R Z7752 u28 28),(R u71 Z320 71)⟩,⟨Z1127,(R (R Z5146 u20 20) u84 84),Z1127,Z1127⟩,⟨(R u104 Z1954 104),Z5734,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z3206 126),Z6892,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z576 76),Z4523,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1377,(R Z5270 u106 106),Z1377,Z1377⟩,⟨(R (R Z2346 u110 110) u125 125),Z6074,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3446,Z7038,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z713 7),Z4932,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1595 127),(R Z5401 u90 90),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2642,Z6490,Z2642,Z2642⟩,⟨Z3647,Z7265,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7593 u28 28),Z141⟩,⟨Z969,(R (R (R Z5082 u20 20) u84 84) u90 90),Z969,Z969⟩,⟨Z1827,(R Z5619 u107 107),Z1827,Z1827⟩,⟨(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),Z6809,(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4296 u90 90),Z7802,(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),(R (R Z5170 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u104 (R Z2079 u103 103) 104) u120 120),(R Z5772 u106 106),(R (R u104 (R Z2079 u103 103) 104) u120 120),(R (R u104 (R Z2079 u103 103) 104) u120 120)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6924,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4583 u106 106),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u76 Z1439 76),Z5294,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u111 (R (R Z2449 u103 103) u107 107) 111),Z6174,(R u111 (R (R Z2449 u103 103) u107 107) 111),(R u111 (R (R Z2449 u103 103) u107 107) 111)⟩,⟨Z3506,Z7073,Z3506,Z3506⟩⟩,⟨⟨Z774,(R Z4957 u107 107),Z774,Z774⟩,⟨Z1644,Z5452,Z1644,Z1644⟩,⟨Z2663,Z6574,Z2663,Z2663⟩,⟨Z3732,Z7309,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,Z7419,(R u65 Z22 65)⟩,⟨Z808,(R Z5003 u107 107),Z808,Z808⟩,⟨(R u65 Z1700 65),Z5489,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6718,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z267,(R (R Z4163 u20 20) u84 84),Z7669,Z267⟩,⟨Z1075,(R (R Z5109 u20 20) u84 84),Z1075,Z1075⟩,⟨(R u104 Z1861 104),(R Z5670 u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u57 Z3020 57),(R Z6841 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4391,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,Z5208,Z1235,Z1235⟩,⟨(R Z2212 u47 47),Z5833,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3353,Z6959,Z3353,Z3353⟩⟩,⟨⟨Z646,Z4659,Z646,Z646⟩,⟨(R u126 Z1530 126),(R Z5355 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2548 121),Z6350,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3568,Z7157,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,Z7497,(R u1 Z38 1)⟩,⟨Z869,Z5030,Z869,Z869⟩,⟨Z1750,Z5538,Z1750,Z1750⟩,⟨Z2761,Z6751,Z2761,Z2761⟩⟩,⟨⟨Z297,(R Z4214 u106 106),Z7711,Z297⟩,⟨Z1109,(R (R Z5131 u20 20) u84 84),Z1109,Z1109⟩,⟨Z1914,(R Z5710 u106 106),Z1914,Z1914⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6868,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4473 u106 106),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1341,(R Z5248 u106 106),Z1341,Z1341⟩,⟨(R u76 Z2287 76),Z5994,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3413,(R Z6997 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z686,(R (R Z4915 u20 20) u84 84),Z686,Z686⟩,⟨(R Z1579 u63 63),(R (R Z5382 u90 90) u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2607,Z6422,Z2607,Z2607⟩,⟨Z3615,Z7216,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4080,Z7562,(R u65 Z70 65)⟩,⟨(R Z938 u20 20),(R (R Z5067 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1791,(R Z5598 u106 106),Z1791,Z1791⟩,⟨(R u56 Z2828 56),Z6786,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4266 u90 90),Z7769,(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5151 u20 20) u84 84) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1963 104),(R (R Z5755 u106 106) u107 107),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u127 (R u111 Z3243 111) 127),Z6897,(R u127 (R u111 Z3243 111) 127),(R u127 (R u111 Z3243 111) 127)⟩⟩,⟨⟨(R u76 Z580 76),Z4540,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1384,(R Z5275 u106 106),Z1384,Z1384⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6098,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3470,Z7054,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z733 71),(R Z4938 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1606,Z5423,Z1606,Z1606⟩,⟨Z2647,Z6506,Z2647,Z2647⟩,⟨Z3653,Z7276,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4131 u20 20) u84 84),Z7605,(R (R Z165 u12 12) u20 20)⟩,⟨Z1041,(R (R Z5090 u20 20) u84 84),Z1041,Z1041⟩,⟨Z1834,Z5632,Z1834,Z1834⟩,⟨(R u57 Z2946 57),Z6814,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4322,Z7814,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1172 71),(R (R Z5176 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),(R Z5781 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,Z6930,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z596 76),(R Z4599 u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5317 u90 90) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u111 Z2487 111),Z6190,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3522,Z7084,Z3522,Z3522⟩⟩,⟨⟨Z782,Z4968,Z782,Z782⟩,⟨Z1653,Z5458,Z1653,Z1653⟩,⟨(R u56 Z2667 56),Z6614,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3775,Z7328,Z3775,Z3775⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35002 ok35002)
