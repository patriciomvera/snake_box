import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s30029 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457393) (lf 90117) (lf 90117)) (node (lf 14966579355) (lf 8634058111277509328950) (lf 14966579355) (lf 14966579355)) (node (lf 141300197695665) (lf 909828290536620064) (lf 141300197695665) (lf 141300197695665)) (lf 8120770601)) (node (node (lf 1138699) (lf 1035930175722176523) (lf 1138699) (lf 1138699)) (node (lf 22542605918217) (lf 128650914381908) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 1071967774337515594) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 958565)) (node (node (lf 5436219409) (lf 864776895999770652) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 936859781019861066) (lf 4228243495) (lf 4228243495)) (lf 53331750412361) (lf 3162391)) (node (node (lf 1515669) (lf 94566053642284) (lf 1515669) (lf 1515669)) (node (lf 34638576050203) (lf 7453232280287582666764) (lf 34638576050203) (lf 34638576050203)) (lf 53332690034719) (lf 3277119))) (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 10805813393) (lf 102262635135034) (lf 10805813393) (lf 10805813393)) (node (lf 15235342531) (lf 7453376408669798318116) (lf 15235342531) (lf 15235342531)) (lf 1071986469458493610)) (node (node (lf 95118293082253) (lf 9329115208) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267570048622602) (lf 666609718516678668) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 44535388921869) (lf 2007261)) (node (node (lf 5570224147) (lf 1053928082765594652) (lf 5570224147) (lf 5570224147)) (node (lf 35737416622121) (lf 7453205256490795139080) (lf 35737416622121) (lf 35737416622121)) (lf 6107603027) (lf 3490077)) (node (node (lf 120409073885339) (lf 100063611633716) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559227) (lf 7453223277486374420500) (lf 12953559227) (lf 12953559227)) (lf 6913040483) (lf 3260743))) (node (node (node (lf 1409392645) (lf 94560953106443) (lf 1409392645) (lf 1409392645)) (node (lf 12013887651) (lf 1053947873035190336) (lf 12013887651) (lf 12013887651)) (node (lf 112163408068740) (lf 7453376409769309945894) (lf 112163408068740) (lf 112163408068740)) (lf 16040943791)) (node (node (lf 253963) (lf 125351037239307) (lf 253963) (lf 253963)) (node (lf 24741897609229) (lf 909811795379175450) (lf 24741897609229) (lf 24741897609229)) (lf 130306155323533) (lf 3187075)) (node (node (lf 46732801122309) (lf 1053944574500093992) (lf 46732801122309) (lf 46732801122309)) (node (lf 105564995960976) (lf 7453340364479616499720) (lf 105564995960976) (lf 105564995960976)) (lf 1827015) (lf 3195179)) (node (node (lf 1279039888305586188) (lf 112156629106740) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11732417495893667069982) (lf 7453250300183650320406) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1099008066820260036) (lf 3424597))) (node (node (node (lf 73735) (lf 981879282806915083) (lf 73735) (lf 73735)) (node (lf 125355399856260) (lf 119854821228616) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120453701) (lf 936849889374634032) (lf 44535120453701) (lf 44535120453701)) (lf 1007715)) (node (node (lf 1433735) (lf 837755296490520604) (lf 1433735) (lf 1433735)) (node (lf 103915460010125) (lf 1103492970520854566) (lf 103915460010125) (lf 103915460010125)) (lf 7449731147) (lf 3326217)) (node (node (lf 12282159251) (lf 8053751848) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 828743704692031500) (lf 1499191) (lf 1499191)) (lf 121510733373595) (lf 3424565)) (node (node (lf 2214846491) (lf 837769594302578742) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 7453340374375221149722) (lf 35738356162593) (lf 35738356162593)) (lf 127008761233574) (lf 3375457)))) (node (node (node (node (lf 286727) (lf 3473779) (lf 286727) (lf 286727)) (node (lf 8191210140627843104918) (lf 1026920778652483638) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445602264933595480224) (lf 7453376406470775062560) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 13355992209000575549482)) (node (node (lf 614411) (lf 918839882200645643) (lf 614411) (lf 614411)) (node (lf 2751782921) (lf 8634103167064992415834) (lf 2751782921) (lf 2751782921)) (node (lf 129206509478091) (lf 7674737351848366751806) (lf 129206509478091) (lf 129206509478091)) (lf 8121147495)) (node (node (lf 14026940557) (lf 85768350007324) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 6493884492663606050824) (lf 11879702695) (lf 11879702695)) (lf 5436448841) (lf 3293463)) (node (node (lf 1515657) (lf 94566053838892) (lf 1515657) (lf 1515657)) (node (lf 11585104751532957843482) (lf 909828289194442764) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1576312102422429726) (lf 3408193))) (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 864779649745649808) (lf 8634103149472806371386) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1613893) (lf 828759099599880230) (lf 1613893) (lf 1613893)) (lf 15906726061)) (node (node (lf 112710479093893) (lf 112158239719435) (lf 112710479093893) (lf 112710479093893)) (node (lf 102815948431523) (lf 792710508083281932) (lf 102815948431523) (lf 102815948431523)) (lf 1495239061920104460) (lf 1810621)) (node (node (lf 12013707411) (lf 1026915279751708712) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605713) (lf 828753600028393480) (lf 35737416605713) (lf 35737416605713)) (lf 1794259) (lf 3244321)) (node (node (lf 8043492070650799079562) (lf 981886979388424244) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559197) (lf 7453277320681902964756) (lf 12953559197) (lf 12953559197)) (lf 15504023779) (lf 3244363))) (node (node (node (lf 4630683653) (lf 9060286504) (lf 4630683653) (lf 4630683653)) (node (lf 29140078338083) (lf 1026926276210622528) (lf 29140078338083) (lf 29140078338083)) (node (lf 43435608825923) (lf 8781559997477323096102) (lf 43435608825923) (lf 43435608825923)) (lf 909393)) (node (node (lf 647199) (lf 8053850123) (lf 647199) (lf 647199)) (node (lf 1351104630041640972) (lf 1103490771094913056) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 8117504253868195217548) (lf 3260675)) (node (node (lf 10537312389) (lf 1026926274868150312) (lf 10537312389) (lf 10537312389)) (node (lf 3959857203) (lf 7453376393276635529224) (lf 3959857203) (lf 3959857203)) (lf 14966907031) (lf 3375405)) (node (node (lf 103914386186389) (lf 128649974677556) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953575611) (lf 7453367393773962166294) (lf 12953575611) (lf 12953575611)) (lf 1099008066820014244) (lf 3359067))) (node (node (node (lf 1122439) (lf 1053936877918584843) (lf 1122439) (lf 1122439)) (node (lf 56628540203047) (lf 112158239785036) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453641) (lf 7453376415266868084784) (lf 44535120453641) (lf 44535120453641)) (lf 811059)) (node (node (lf 1695919) (lf 85769960357916) (lf 1695919) (lf 1695919)) (node (lf 8707655931444491223180) (lf 909820591472197674) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14027448523) (lf 3260685)) (node (node (lf 1237141) (lf 1035953265466703912) (lf 1237141) (lf 1237141)) (node (lf 11437512784544503578662) (lf 7453151215494289850380) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 120410684874907) (lf 3408183)) (node (node (lf 2080595991) (lf 981884780365283382) (lf 2080595991) (lf 2080595991)) (node (lf 175926222913568) (lf 7674755346455666966554) (lf 175926222913568) (lf 175926222913568)) (lf 991335) (lf 3490145)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (node (lf 53328528777233) (lf 864793391090106426) (lf 53328528777233) (lf 53328528777233)) (node (lf 5033746499) (lf 8781559994178788212768) (lf 5033746499) (lf 5033746499)) (lf 131407546245291)) (node (node (lf 1663115) (lf 105562445086784) (lf 1663115) (lf 1663115)) (node (lf 3288670217) (lf 125352379449440) (lf 3288670217) (lf 3288670217)) (lf 129207314768067) (lf 1007723)) (node (node (lf 11879587985) (lf 918820093944234012) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 7453151213295266594824) (lf 12819226795) (lf 12819226795)) (lf 101553310987325458780586000) (lf 3244315)) (node (node (lf 32437673615379) (lf 1053936878858616876) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015911276699) (lf 7453376395475658784780) (lf 105015911276699) (lf 105015911276699)) (lf 1827023) (lf 3522881))) (node (node (node (lf 1597587) (lf 9060483083) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 105558754000960) (lf 2886000675) (lf 2886000675)) (node (lf 46734412161093) (lf 882806693175001126) (lf 46734412161093) (lf 46734412161093)) (lf 1957999)) (node (node (lf 7526974222789667537028) (lf 128649974677515) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129205167022243) (lf 747678910258659348) (lf 129205167022243) (lf 129205167022243)) (lf 121510062301387) (lf 17248805055)) (node (node (lf 12013756563) (lf 128649974415400) (lf 12013756563) (lf 12013756563)) (node (lf 4362477609) (lf 7305676339897124077576) (lf 4362477609) (lf 4362477609)) (lf 14698569875) (lf 3227941)) (node (node (lf 1286173) (lf 105558753935412) (lf 1286173) (lf 1286173)) (node (lf 35738356244535) (lf 7674737328758622568468) (lf 35738356244535) (lf 35738356244535)) (lf 15772475619) (lf 3539277))) (node (node (node (lf 10000375941) (lf 112159514787880) (lf 10000375941) (lf 10000375941)) (node (lf 29140078338053) (lf 112158239719496) (lf 29140078338053) (lf 29140078338053)) (node (lf 12027628456416746422278) (lf 7453340383171314171946) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 202317522141232)) (node (node (lf 1187975) (lf 125352379449355) (lf 1187975) (lf 1187975)) (node (lf 103915460059301) (lf 909815093914058784) (lf 103915460059301) (lf 103915460059301)) (lf 8707854109071898083468) (lf 3482023)) (node (node (lf 1252017190627065862) (lf 119852807815208) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12282388627) (lf 8781559980984648679432) (lf 12282388627) (lf 12282388627)) (lf 52232909840411) (lf 3506477)) (node (node (lf 121506572181645) (lf 1053962166686400564) (lf 121506572181645) (lf 121506572181645)) (node (lf 105015911309487) (lf 7453205266386399789082) (lf 105015911309487) (lf 105015911309487)) (lf 6912794663) (lf 3490139))) (node (node (node (lf 1122313) (lf 8053489675) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 1035940072535146572) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4899512329) (lf 8781560002974881234992) (lf 4899512329) (lf 4899512329)) (lf 2007251)) (node (node (lf 2214731789) (lf 85766739230748) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 936845487771353136) (lf 1433647) (lf 1433647)) (lf 13893198023) (lf 3211535)) (node (node (lf 12416376969) (lf 1026915279751774252) (lf 12416376969) (lf 12416376969)) (node (lf 105015777091735) (lf 5682272791614206427148) (lf 105015777091735) (lf 105015777091735)) (lf 990912328639266970) (lf 3391803)) (node (node (lf 6375596055) (lf 8043699250522946633782) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 828753601639006240) (lf 106115691389105) (lf 106115691389105)) (lf 8121016361) (lf 3506533)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 10625756950164884652048) (lf 1053944574500208698) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161584323) (lf 828759099465662500) (lf 14161584323) (lf 14161584323)) (lf 131407411765419)) (node (node (lf 81000833945388945089052676) (lf 105561169854475) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831877675) (lf 1053967665184194660) (lf 58827831877675) (lf 58827831877675)) (lf 8634058123378647646346) (lf 2105589)) (node (node (lf 1204243) (lf 1035913683048071196) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 7674521149379438624776) (lf 16040583343) (lf 16040583343)) (lf 114912791199888) (lf 3375389)) (node (node (lf 85232590957989897410068490) (lf 981884780365135924) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844221082) (lf 8781559983183671934988) (lf 855787295844221082) (lf 855787295844221082)) (lf 193520556818464) (lf 3195205))) (node (node (node (lf 872488965) (lf 1053928084040663068) (lf 872488965) (lf 872488965)) (node (lf 15235063971) (lf 981890277923520576) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115941660810297348) (lf 999900283486847014) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449927759)) (node (node (lf 139275) (lf 1035947767908483083) (lf 139275) (lf 139275)) (node (lf 8633913991695749628042) (lf 909809595953266710) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 112713566560397) (lf 17181687998)) (node (node (lf 29139004465171) (lf 1026920777309929512) (lf 29139004465171) (lf 29139004465171)) (node (lf 864788446912544912) (lf 7453277314084833198088) (lf 864788446912544912) (lf 864788446912544912)) (lf 1531287650685190164) (lf 3260711)) (node (node (lf 18143888187405) (lf 6443040820) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211743) (lf 7453205264187376533526) (lf 35738356211743) (lf 35738356211743)) (lf 1876069) (lf 3260753))) (node (node (node (lf 13221666949) (lf 9329115176) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565667) (lf 128649974677576) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736546106338197510) (lf 7674755355251759988778) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1007735)) (node (node (lf 1302667) (lf 126453166309478) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 101166210785318) (lf 97318390243469) (lf 97318390243469)) (lf 6376005711) (lf 3211529)) (node (node (lf 1237139) (lf 8053653544) (lf 1237139) (lf 1237139)) (node (lf 1387172460461703204) (lf 6051198665889813790732) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 12765696388194831515674) (lf 3244337)) (node (node (lf 8117414157133615939724) (lf 125352379449396) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 7453250302382673575962) (lf 12819325087) (lf 12819325087)) (lf 127008828350631) (lf 3244383))) (node (node (node (lf 9740205152082650513412) (lf 1035927976698888203) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1035927981061849222) (lf 119854821228628) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979623499) (lf 909835988728627270) (lf 58829979623499) (lf 58829979623499)) (lf 1728691)) (node (node (lf 3288473609) (lf 837755298235498524) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 114361558327376) (lf 7449485359) (lf 7449485359)) (lf 16040714439) (lf 3326223)) (node (node (lf 12416458901) (lf 819749698234925100) (lf 12416458901) (lf 12416458901)) (node (lf 855784546461073558) (lf 7305631306099873546252) (lf 855784546461073558) (lf 855784546461073558)) (lf 14832738461) (lf 3522875)) (node (node (lf 12819112095) (lf 1035927976699134006) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744801) (lf 7453250305681208459296) (lf 141300197744801) (lf 141300197744801)) (lf 8120999977) (lf 3506539))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 12819095703) (lf 981884782378696758) (lf 12819095703) (lf 12819095703)) (node (lf 141300197630113) (lf 7305766425083811184672) (lf 141300197630113) (lf 141300197630113)) (lf 1925227)) (node (node (lf 106507) (lf 1053944574500093963) (lf 106507) (lf 106507)) (node (lf 2751782949) (lf 1053962166686449754) (lf 2751782949) (lf 2751782949)) (node (lf 99740291233317385855918090) (lf 999913478834339920) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 958549)) (node (node (lf 9731940489) (lf 8412580074508629049372) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 936859781422514250) (lf 7449468967) (lf 7449468967)) (lf 5436465225) (lf 3211543)) (node (node (lf 12416458889) (lf 918828890037256236) (lf 12416458889) (lf 12416458889)) (node (lf 32439015923739) (lf 7453250294686092181516) (lf 32439015923739) (lf 32439015923739)) (lf 12913153249393756454942) (lf 3309887))) (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 12953329821) (lf 981886981401952314) (lf 12953329821) (lf 12953329821)) (node (lf 14161633475) (lf 7674737337554715590692) (lf 14161633475) (lf 14161633475)) (lf 1062978719843958954)) (node (node (lf 112710479126669) (lf 1026932871938015243) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532266470469812234) (lf 1103463281961631756) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 42336231399437) (lf 2007229)) (node (node (lf 5570256915) (lf 837764092583575592) (lf 5570256915) (lf 5570256915)) (node (lf 4362477615) (lf 7674566185375712411656) (lf 4362477615) (lf 4362477615)) (lf 5704933443) (lf 3522845)) (node (node (lf 120409073901723) (lf 864793387331960884) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107373) (lf 828753600833699860) (lf 12685107373) (lf 12685107373)) (lf 7181475939) (lf 3293511))) (node (node (node (lf 2483134469) (lf 3489988619) (lf 2483134469) (lf 2483134469)) (node (lf 15235113123) (lf 105561170018368) (lf 15235113123) (lf 15235113123)) (node (lf 125357547602052) (lf 7674737338654227218470) (lf 125357547602052) (lf 125357547602052)) (lf 16040911055)) (node (node (lf 385035) (lf 126450683084811) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 936833393143447578) (lf 26941055082509) (lf 26941055082509)) (lf 121509793800333) (lf 3195139)) (node (node (lf 10182836931262867980292) (lf 102262634922024) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105564995944592) (lf 7305793433487435923464) (lf 105564995944592) (lf 105564995944592)) (lf 1826967) (lf 3244331)) (node (node (lf 88521223397525) (lf 112158239719476) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732412989545260630046) (lf 7453277321781414592534) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1099008066820260004) (lf 3473749))) (node (node (node (lf 188423) (lf 94564442800139) (lf 188423) (lf 188423)) (node (lf 125355869642884) (lf 8053850184) (lf 125355869642884) (lf 125355869642884)) (node (lf 4899528773) (lf 7305766433879904206896) (lf 4899528773) (lf 4899528773)) (lf 1007699)) (node (node (lf 1695879) (lf 864776894657396764) (lf 1695879) (lf 1695879)) (node (lf 130303739076749) (lf 909818392448942118) (lf 130303739076749) (lf 130303739076749)) (lf 6375989319) (lf 3178765)) (node (node (lf 10805764245) (lf 119853210615848) (lf 10805764245) (lf 10805764245)) (node (lf 30239992635415) (lf 7010429357724455305228) (lf 30239992635415) (lf 30239992635415)) (lf 122610245066955) (lf 3473717)) (node (node (lf 2214846487) (lf 864791189650931766) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028272) (lf 7453367395972985421850) (lf 175926223028272) (lf 175926223028272)) (lf 130857387475110) (lf 3408225)))) (node (node (node (node (lf 155659) (lf 3539315) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 1035927977907241014) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 7674737335355692335136) (lf 1597507) (lf 1597507)) (lf 13355992209000575352874)) (node (node (lf 1155211) (lf 105558753935367) (lf 1155211) (lf 1155211)) (node (lf 26940786647049) (lf 1026940569861783642) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221763) (lf 7674755366246876266558) (lf 120410282221763) (lf 120410282221763)) (lf 8121147447)) (node (node (lf 10805715081) (lf 1026906483658915868) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 7305541231908302716936) (lf 12819243183) (lf 12819243183)) (lf 6510223437) (lf 3326231)) (node (node (lf 1269787) (lf 8634103141776224976940) (lf 1269787) (lf 1269787)) (node (lf 11585104749883086422042) (lf 936849886958714892) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1827035) (lf 3440961))) (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 1026922977675739194) (lf 1335331) (lf 1335331)) (node (lf 42336097181763) (lf 7453277330577507614758) (lf 42336097181763) (lf 42336097181763)) (lf 15906676941)) (node (node (lf 112711552835717) (lf 119852807913483) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204227498147) (lf 792710508485935116) (lf 129204227498147) (lf 129204227498147)) (lf 1495237412451287052) (lf 1153055660864929980)) (node (node (lf 14161191059) (lf 94566053412904) (lf 14161191059) (lf 14161191059)) (node (lf 4362477613) (lf 7305658325498614562824) (lf 4362477613) (lf 4362477613)) (lf 1728707) (lf 3277089)) (node (node (lf 8043618172539944263818) (lf 102261024309300) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12684992669) (lf 909828289731313684) (lf 12684992669) (lf 12684992669)) (lf 15772459235) (lf 3391821))) (node (node (node (lf 9463472261) (lf 9328721960) (lf 9463472261) (lf 9463472261)) (node (lf 29140078370853) (lf 1035933475465379904) (lf 29140078370853) (lf 29140078370853)) (node (lf 56629748359235) (lf 7305703380186586021930) (lf 56629748359235) (lf 56629748359235)) (lf 909361)) (node (node (lf 647215) (lf 1035953265466703883) (lf 647215) (lf 647215)) (node (lf 1351106279510409228) (lf 891800695404544032) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 8707800064226900869260) (lf 3318163)) (node (node (lf 85771907383428) (lf 105561169854504) (lf 85771907383428) (lf 85771907383428)) (node (lf 3959873587) (lf 7674737322161552801800) (lf 3959873587) (lf 3959873587)) (lf 122059885166742) (lf 3391789)) (node (node (lf 88521223348365) (lf 8053751860) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575607) (lf 7674737329858134196246) (lf 12953575607) (lf 12953575607)) (lf 1892455) (lf 3391835))) (node (node (node (lf 1237127) (lf 94566053412875) (lf 1237127) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 8634058123372137234508) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899528713) (lf 7674737344151785357360) (lf 4899528713) (lf 4899528713)) (lf 679987)) (node (node (lf 7600842271574581133446) (lf 774704902646890524) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709976289488486540) (lf 101166881923120) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14027448519) (lf 3293453)) (node (node (lf 10805764233) (lf 125352379449384) (lf 10805764233) (lf 10805764233)) (node (lf 11437512784544503578646) (lf 7674512144379207122956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 999920078253867210) (lf 3424567)) (node (node (lf 4228112411) (lf 100062001168438) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421881) (lf 8191264180520473935898) (lf 106115691421881) (lf 106115691421881)) (lf 843849) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 53330676293661) (lf 102260219117626) (lf 53330676293661) (lf 53330676293661)) (node (lf 97322144410151951708749891) (lf 828753601907441700) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 130307900137643)) (node (node (lf 1155085) (lf 1026926274868150283) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 126451891093600) (lf 1400875) (lf 1400875)) (lf 8043708269824413548682) (lf 1007707)) (node (node (lf 14027071633) (lf 85768350105628) (lf 14027071633) (lf 14027071633)) (node (lf 16040452267) (lf 7674512142180183867400) (lf 16040452267) (lf 16040452267)) (lf 14027440332) (lf 3277083)) (node (node (lf 85231410240267290920763402) (lf 100060390408244) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 7674737324360576057356) (lf 105015911211163) (lf 105015911211163)) (lf 1826975) (lf 3547567))) (node (node (node (lf 1597603) (lf 774704900767711243) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 105561169920064) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 891813892429758502) (lf 55531042086981) (lf 55531042086981)) (lf 7449960551)) (node (node (lf 7527046280383705464964) (lf 8053751819) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6862972516324592599178) (lf 792714906532446228) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 114912724082829) (lf 16040845503)) (node (node (lf 14161240211) (lf 8053489704) (lf 14161240211) (lf 14161240211)) (node (lf 91880723694654925561987088) (lf 7453250292487068925960) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1531287650685304900) (lf 3162407)) (node (node (lf 18143888236565) (lf 105561169854516) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244527) (lf 7674755343157132083220) (lf 35738356244527) (lf 35738356244527)) (lf 15504007363) (lf 3178833))) (node (node (node (lf 11074117765) (lf 9060483112) (lf 11074117765) (lf 11074117765)) (node (lf 55528894341157) (lf 119852807913544) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 7453367404769078444074) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 958563)) (node (node (lf 1302673) (lf 125353654681700) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 792723702625468452) (lf 95119232770189) (lf 95119232770189)) (lf 1695823) (lf 3547567)) (node (node (lf 1252030385236402182) (lf 125351037042728) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12550824099) (lf 5534689831825006821388) (lf 12550824099) (lf 12550824099)) (lf 12765696389844703002698) (lf 3522861)) (node (node (lf 6936696433977169445004) (lf 119854821228596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105015911309471) (lf 7453223280784909303834) (lf 105015911309471) (lf 105015911309471)) (lf 61029808136231) (lf 3539291))) (node (node (node (lf 9740061023700435124228) (lf 9329115188) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005875298467) (lf 1053954471044661324) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436416009) (lf 909831590682116158) (lf 5436416009) (lf 5436416009)) (lf 2007219)) (node (node (lf 3288473613) (lf 85769960456220) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 111063023394890) (lf 3288719403) (lf 3288719403)) (lf 14966972619) (lf 3244303)) (node (node (lf 1237129) (lf 94566053478444) (lf 1237129) (lf 1237129)) (node (lf 101717107859607) (lf 7453160222693544607756) (lf 101717107859607) (lf 101717107859607)) (lf 999919527894007962) (lf 3440955)) (node (node (lf 6375858207) (lf 918834385984782390) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389089) (lf 7305658338692754096160) (lf 106115691389089) (lf 106115691389089)) (lf 991333) (lf 3539301)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 10625756967207516225552) (lf 102262635036730) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235326147) (lf 909828290805055524) (lf 15235326147) (lf 15235326147)) (lf 129207851638955)) (node (node (lf 81000834017446539126980612) (lf 8053653511) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831861283) (lf 1053968764695822438) (lf 58827831861283) (lf 58827831861283)) (lf 8634058124478159274122) (lf 2105581)) (node (node (lf 1543675923) (lf 85769960816668) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 7305604282303086018568) (lf 1450033) (lf 1450033)) (lf 14027440272) (lf 3391773)) (node (node (lf 102815008792731) (lf 100062001020980) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844155546) (lf 7453160227091591118868) (lf 855787295844155546) (lf 855787295844155546)) (lf 1585320401457250336) (lf 3162439))) (node (node (node (lf 1409359877) (lf 85769960259591) (lf 1409359877) (lf 1409359877)) (node (lf 11476983971) (lf 105559559405632) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 1071957877524906022) (lf 125907840311491) (lf 125907840311491)) (lf 13503516619794991923246)) (node (node (lf 253969) (lf 1053962166686400523) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 765696607303057434) (lf 1417261) (lf 1417261)) (lf 121509793849485) (lf 15973728446)) (node (node (lf 46732801122323) (lf 100063611633704) (lf 46732801122323) (lf 46732801122323)) (node (lf 105564995961004) (lf 891813890416492552) (lf 105564995961004) (lf 105564995961004)) (lf 1827027) (lf 3309863)) (node (node (lf 1279039888305635348) (lf 8053653556) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 34638576148511) (lf 7453223278585886048278) (lf 34638576148511) (lf 34638576148511)) (lf 6778560549) (lf 3342673))) (node (node (node (lf 13221798021) (lf 837764092583575563) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565637) (lf 8053751880) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503777987) (lf 8191264189316566958122) (lf 15503777987) (lf 15503777987)) (lf 974947)) (node (node (lf 1433739) (lf 128650914381835) (lf 1433739) (lf 1433739)) (node (lf 130304007577765) (lf 134702523793446) (lf 130304007577765) (lf 130304007577765)) (lf 7449747535) (lf 3227913)) (node (node (lf 12282224791) (lf 112158239719464) (lf 12282224791) (lf 12282224791)) (node (lf 1387172460461703188) (lf 6124985642184786214924) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 122610379350219) (lf 3309873)) (node (node (lf 8117414155484147122316) (lf 126451891093556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 7453277323980437848090) (lf 12819292335) (lf 12819292335)) (lf 131407143297191) (lf 3277151))) (node (node (node (lf 9740205152083120300038) (lf 100063611633675) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1035927981531652230) (lf 8053850196) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979639883) (lf 936857586492899398) (lf 58829979639883) (lf 58829979639883)) (lf 134155586912434)) (node (node (lf 5435957257) (lf 8043618171436002656284) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 909831586185822270) (lf 3154468903) (lf 3154468903)) (lf 16040845519) (lf 3178773)) (node (node (lf 1319061) (lf 837764096744439852) (lf 1319061) (lf 1319061)) (node (lf 12953526455) (lf 7453205258689818394636) (lf 12953526455) (lf 12953526455)) (lf 121510666272924) (lf 3162431)) (node (node (lf 14966595743) (lf 1053942375477051446) (lf 14966595743) (lf 14966595743)) (node (lf 106115557171377) (lf 7305703374689027883040) (lf 106115557171377) (lf 106115557171377)) (lf 991305) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3539313) (lf 286725) (lf 286725)) (node (lf 14966579351) (lf 100063611977782) (lf 14966579351) (lf 14966579351)) (node (lf 9445602264933595545776) (lf 7453340377673756033056) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 61030076604459)) (node (node (lf 221195) (lf 102262634921995) (lf 221195) (lf 221195)) (node (lf 26940786663433) (lf 119854821277786) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 7453367415764194721854) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 958517)) (node (node (lf 10805715085) (lf 864776898415689756) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 5460866824533992112136) (lf 7449600047) (lf 7449600047)) (lf 6510223439) (lf 3227927)) (node (node (lf 1319049) (lf 94566053740588) (lf 1319049) (lf 1319049)) (node (lf 11585104751532957909034) (lf 7453277316283856453644) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 12913153249393756454942) (lf 3350935))) (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (node (lf 106113677893777) (lf 1053944574500405306) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235375299) (lf 828755801064947750) (lf 15235375299) (lf 15235375299)) (lf 15906726117)) (node (node (lf 112711552868493) (lf 1035940071326973963) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884532267569981440010) (lf 666609718919331852) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 44535388872717) (lf 1941725)) (node (node (lf 10134659219) (lf 94562832187432) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605737) (lf 828752500516749320) (lf 35737416605737) (lf 35737416605737)) (lf 5704933395) (lf 3178785)) (node (node (lf 120409073868947) (lf 102259413696564) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107357) (lf 7453232284685629177876) (lf 12685107357) (lf 12685107357)) (lf 7181492323) (lf 3342663))) (node (node (node (lf 4630618117) (lf 100059182333963) (lf 4630618117) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 981890279936835648) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125358017388676) (lf 7674755353052736733222) (lf 125358017388676) (lf 125358017388676)) (lf 16040911023)) (node (node (lf 385031) (lf 128649974775819) (lf 385031) (lf 385031)) (node (lf 1351106279510458404) (lf 792721503602212896) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 130305886822541) (lf 3227907)) (node (node (lf 10182981046450943836164) (lf 105557948629032) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466419) (lf 7453367386077380771848) (lf 1466419) (lf 1466419)) (lf 1630359) (lf 3260715)) (node (node (lf 88521223397517) (lf 119852807913524) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405495) (lf 909828289865531414) (lf 106115691405495) (lf 106115691405495)) (lf 1099004218327990436) (lf 3490133))) (node (node (node (lf 319495) (lf 1026915279751708683) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 125352379449416) (lf 56628003282983) (lf 56628003282983)) (node (lf 40136939708425) (lf 7453340386469849055280) (lf 40136939708425) (lf 40136939708425)) (lf 1007667)) (node (node (lf 1433759) (lf 85766739132444) (lf 1433759) (lf 1433759)) (node (lf 6936768500368374268044) (lf 909820591069544490) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 7449731143) (lf 3195149)) (node (node (lf 10134659209) (lf 119854821228584) (lf 10134659209) (lf 10134659209)) (node (lf 34638307581975) (lf 7231790286609372577804) (lf 34638307581975) (lf 34638307581975)) (lf 122610245066907) (lf 3506485)) (node (node (lf 4228128799) (lf 864791192066850870) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028256) (lf 7453376403172240179226) (lf 175926223028256) (lf 175926223028256)) (lf 1071983720075411622) (lf 3440993)))) (node (node (node (node (lf 286731) (lf 3252619) (lf 286731) (lf 286731)) (node (lf 53328528793629) (lf 1053942376416755766) (lf 53328528793629) (lf 53328528793629)) (node (lf 4765294659) (lf 7674755349754201849888) (lf 4765294659) (lf 4765294659)) (lf 13355992207350703931434)) (node (node (lf 1269899) (lf 105562176651328) (lf 1269899) (lf 1269899)) (node (lf 3288670245) (lf 1035947769116541018) (lf 3288670245) (lf 3288670245)) (node (lf 129206375243971) (lf 8191264200311683235902) (lf 129206375243971) (lf 129206375243971)) (lf 7986798647)) (node (node (lf 11879456905) (lf 1053928081825792028) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 7453115184498247565320) (lf 16040468655) (lf 16040468655)) (lf 6510223433) (lf 3162395)) (node (node (lf 32437673631771) (lf 1026915281094344748) (lf 32437673631771) (lf 32437673631771)) (node (lf 105016045559979) (lf 7453340366678639755276) (lf 105016045559979) (lf 105016045559979)) (lf 14967070927) (lf 3473729))) (node (node (node (lf 1597579) (lf 9060024331) (lf 1597579) (lf 1597579)) (node (lf 2617548835) (lf 1035930176930496570) (lf 2617548835) (lf 2617548835)) (node (lf 46734143692867) (lf 7674638259462424887334) (lf 46734143692867) (lf 46734143692867)) (lf 15906676909)) (node (node (lf 112711552966797) (lf 6443139083) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167038635) (lf 909804098395127820) (lf 129205167038635) (lf 129205167038635)) (lf 1495239061920055308) (lf 17248936159)) (node (node (lf 10403111059) (lf 4832264232) (lf 10403111059) (lf 10403111059)) (node (lf 3288702993) (lf 7453232278088559411208) (lf 3288702993) (lf 3288702993)) (lf 1728659) (lf 3326241)) (node (node (lf 8043618171440365453450) (lf 102262634922036) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864795044787617948) (lf 7453340371076686266388) (lf 864795044787617948) (lf 864795044787617948)) (lf 15369789635) (lf 3457357))) (node (node (node (lf 11074084997) (lf 112159246352424) (lf 11074084997) (lf 11074084997)) (node (lf 55528357437477) (lf 1053947873974894656) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630151028807) (lf 7453277332776530870314) (lf 56630151028807) (lf 56630151028807)) (lf 7449747505)) (node (node (lf 81605370723245044590002182) (lf 1053967664244621323) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 909815093511405600) (lf 97318390292645) (lf 97318390292645)) (lf 8707854109071898132620) (lf 3416479)) (node (node (lf 1237015) (lf 112155286896680) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 7674755336560062316552) (lf 12550856883) (lf 12550856883)) (lf 1794139) (lf 3440941)) (node (node (lf 121506840682637) (lf 119853210615860) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575599) (lf 7674755344256643710998) (lf 12953575599) (lf 12953575599)) (lf 7449927751) (lf 3440987))) (node (node (node (lf 1368199) (lf 126450682724363) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 981896877006602316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416069) (lf 7674755358550294872112) (lf 5436416069) (lf 5436416069)) (lf 111830139851395718072385586)) (node (node (lf 1187857) (lf 774704905868115996) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 909823889604427824) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14966989007) (lf 3326221)) (node (node (lf 12416458903) (lf 126451891093544) (lf 12416458903) (lf 12416458903)) (node (lf 101717107957927) (lf 8191020978444014092300) (lf 101717107957927) (lf 101717107957927)) (lf 999920078253867162) (lf 3522871)) (node (node (lf 6375596059) (lf 1053942375476953142) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421873) (lf 7305649331493499338784) (lf 106115691421873) (lf 106115691421873)) (lf 843817) (lf 3424613)))) (node (node (node (node (lf 548899) (lf 3506553) (lf 548899) (lf 548899)) (node (lf 53330676293649) (lf 102261024423994) (lf 53330676293649) (lf 53330676293649)) (node (lf 13356277955) (lf 7453232293481722200100) (lf 13356277955) (lf 13356277955)) (lf 131407411962059)) (node (node (lf 42334217805837) (lf 1035933474257109003) (lf 42334217805837) (lf 42334217805837)) (node (lf 25841543503907) (lf 128650914381920) (lf 25841543503907) (lf 25841543503907)) (lf 8634004080183119200394) (lf 1007675)) (node (node (lf 14027202705) (lf 85769960718364) (lf 14027202705) (lf 14027202705)) (node (lf 12819226791) (lf 7305586267904576503816) (lf 12819226791) (lf 12819226791)) (lf 114912791199888) (lf 3293467)) (node (node (lf 85232590831888008332066826) (lf 918834384642424884) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 7674755338759085572108) (lf 102816351084699) (lf 102816351084699)) (lf 53332689952801) (lf 3457347))) (node (node (node (lf 7158066364012550996100) (lf 1035913683047514123) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 918839882737614912) (lf 11476967587) (lf 11476967587)) (node (lf 46734412128261) (lf 909828290939273254) (lf 46734412128261) (lf 46734412128261)) (lf 7449960527)) (node (node (lf 7527046286980976582794) (lf 9329115220) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8633859947400709554314) (lf 101165002874900) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 121509793849541) (lf 17181819102)) (node (node (lf 7748434236364146507923) (lf 100060390408232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 828759097586614280) (lf 106114751783085) (lf 106114751783085)) (lf 1531287650685304852) (lf 3211559)) (node (node (lf 18143888236557) (lf 5637734452) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244511) (lf 7453178242589612261398) (lf 35738356244511) (lf 35738356244511)) (lf 15504007331) (lf 3211601))) (node (node (node (lf 13221601413) (lf 126450682626059) (lf 13221601413) (lf 13221601413)) (node (lf 88253503491431971867082756) (lf 6443139144) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736542807803314182) (lf 7453376411968333201450) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 958547)) (node (node (lf 1433745) (lf 1053968763756265483) (lf 1433745) (lf 1433745)) (node (lf 130303739125925) (lf 909817292534661156) (lf 130303739125925) (lf 130303739125925)) (lf 5436465227) (lf 3383707)) (node (node (lf 10256632915856606773254) (lf 126450682888232) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824083) (lf 5682263784414951669772) (lf 12550824083) (lf 12550824083)) (lf 12765696389844703002650) (lf 3178801)) (node (node (lf 8117288054694580748428) (lf 8053850164) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819325111) (lf 828753601236353050) (lf 12819325111) (lf 12819325111)) (lf 131407143526599) (lf 3162463))) (node (node (node (lf 9740205138888510980100) (lf 100060390408199) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 819750800901554310) (lf 119853210615892) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 909834889216999492) (lf 1663051) (lf 1663051)) (lf 1859795)) (node (node (lf 5435957261) (lf 819740902141902876) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 134703731900490) (lf 3288719399) (lf 3288719399)) (lf 16040714443) (lf 3260687)) (node (node (lf 1515671) (lf 819749695013699628) (lf 1515671) (lf 1515671)) (node (lf 105015642742935) (lf 7305604284502109274124) (lf 105015642742935) (lf 105015642742935)) (lf 14832853197) (lf 3473723)) (node (node (lf 10805829787) (lf 918834387595395126) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 7453232291282698944544) (lf 106115691323553) (lf 106115691323553)) (lf 827465) (lf 3359083)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 10805829789) (lf 918836586618650682) (lf 10805829789) (lf 10805829789)) (node (lf 13624729795) (lf 7453340379872779288612) (lf 13624729795) (lf 13624729795)) (lf 1071986469458690250)) (node (node (lf 81000834017453136398098442) (lf 9060679752) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90067113590792198824411146) (lf 909801899371872264) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1679437) (lf 2105565)) (node (node (lf 1812111379) (lf 1026906485001322524) (lf 1812111379) (lf 1812111379)) (node (lf 26941189365801) (lf 7453178234893030866952) (lf 26941189365801) (lf 26941189365801)) (lf 14027423888) (lf 3440925)) (node (node (lf 102814874558611) (lf 1026920777309929524) (lf 102814874558611) (lf 102814874558611)) (node (lf 846779546229620890) (lf 7453178241490100633620) (lf 846779546229620890) (lf 846779546229620890)) (lf 193520556703776) (lf 3211591))) (node (node (node (lf 2483101701) (lf 85769960259595) (lf 2483101701) (lf 2483101701)) (node (lf 12013854883) (lf 1026926274868314176) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 7453340380972290916390) (lf 125907840311429) (lf 125907840311429)) (lf 16040943847)) (node (node (lf 385041) (lf 119854821228551) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 909811794976522266) (lf 26941055131685) (lf 26941055131685)) (lf 114912724033677) (lf 2105537)) (node (node (lf 29139004465157) (lf 102260219002920) (lf 29139004465157) (lf 29139004465157)) (node (lf 97318457409680) (lf 909828288926007304) (lf 97318457409680) (lf 97318457409680)) (lf 1728711) (lf 3326247)) (node (node (lf 1279039888305635340) (lf 112155823800372) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 96111964126363120197550110) (lf 828753600967917590) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 13134604253569890156580) (lf 3375445))) (node (node (node (lf 7231862348606289805445) (lf 864785690750451723) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 94569074278532) (lf 1035947767908483144) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503843527) (lf 8781559999676346351658) (lf 15503843527) (lf 15503843527)) (lf 974931)) (node (node (lf 1695883) (lf 128652189565034) (lf 1695883) (lf 1695883)) (node (lf 103915728511117) (lf 101166210834470) (lf 103915728511117) (lf 103915728511117)) (lf 5302214727) (lf 3260681)) (node (node (lf 1302679) (lf 6443139112) (lf 1302679) (lf 1302679)) (node (lf 11363716796102272647188) (lf 6272559594774731063308) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 122610379350171) (lf 3375413)) (node (node (lf 8117414157133615890572) (lf 128650914381876) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7084410014100092207262) (lf 909828290133966874) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 130857387704518) (lf 3318163))) (node (node (node (lf 9731907717) (lf 918836583665713163) (lf 9731907717) (lf 9731907717)) (node (lf 8486322024707295297670) (lf 125352379449428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979607107) (lf 936859785516154954) (lf 58829979607107) (lf 58829979607107)) (lf 2007157)) (node (node (lf 3288604689) (lf 837755300651417628) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 1103492972131467326) (lf 4228243499) (lf 4228243499)) (lf 1712209) (lf 3195157)) (node (node (lf 12416360585) (lf 8412580083304722071596) (lf 12416360585) (lf 12416360585)) (node (lf 12886417590) (lf 7674566187574735667212) (lf 12886417590) (lf 12886417590)) (lf 1826911) (lf 3211583)) (node (node (lf 10671579287) (lf 100063611879478) (lf 10671579287) (lf 10671579287)) (node (lf 106115557105825) (lf 7453277327278972731424) (lf 106115557105825) (lf 106115557105825)) (lf 991273) (lf 3309935))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 548869) (lf 548869)) (node (lf 14966841503) (lf 8634103147273783115830) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933595545760) (lf 7305793446681575456800) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 13355992209000575549514)) (node (node (lf 352267) (lf 102263910498362) (lf 352267) (lf 352267)) (node (lf 3288670247) (lf 8486529214475047567450) (lf 3288670247) (lf 3288670247)) (node (lf 120410416455883) (lf 7453376422963449479230) (lf 120410416455883) (lf 120410416455883)) (lf 2007269)) (node (node (lf 11879456909) (lf 85767544700956) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 6124949611188743929864) (lf 11879702699) (lf 11879702699)) (lf 53331750395977) (lf 3277079)) (node (node (lf 1515681) (lf 981879284820557868) (lf 1515681) (lf 1515681)) (node (lf 11585104751532957909018) (lf 882806691430170636) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1576312652513787934) (lf 3375425))) (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (node (lf 12953329809) (lf 102262635233338) (lf 12953329809) (lf 12953329809)) (node (lf 8338874188302428700867) (lf 7453250308979743342630) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15906726093)) (node (node (lf 95118293049477) (lf 1053954470104891403) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816082665643) (lf 693631316683603980) (lf 102816082665643) (lf 102816082665643)) (lf 1495239061920104516) (lf 1941693)) (node (node (lf 10403094675) (lf 918828887084204072) (lf 10403094675) (lf 10403094675)) (node (lf 3288703017) (lf 7453223270889304653832) (lf 3288703017) (lf 3288703017)) (lf 6107586627) (lf 3211553)) (node (node (lf 6862900449933387776138) (lf 102260219002932) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559213) (lf 7453250299084138692628) (lf 12953559213) (lf 12953559213)) (lf 6913024067) (lf 3195211))) (node (node (node (lf 2483200005) (lf 102263909990440) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 105561170116672) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 8191264187117543702566) (lf 1630279) (lf 1630279)) (lf 1076488969238724782)) (node (node (lf 385055) (lf 9060679776) (lf 385055) (lf 385055)) (node (lf 1351106279510458380) (lf 891800695001890848) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 8707854109071898132676) (lf 3252619)) (node (node (lf 10537312403) (lf 105558753935400) (lf 10537312403) (lf 10537312403)) (node (lf 3691421747) (lf 7674728314962298044424) (lf 3691421747) (lf 3691421747)) (lf 14967005383) (lf 3309867)) (node (node (lf 86322065875085) (lf 6443139124) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405471) (lf 7453340372176197894166) (lf 106115691405471) (lf 106115691405471)) (lf 9003074083391570215076) (lf 3539285))) (node (node (node (lf 581639) (lf 1035922479140667403) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 128650914381896) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436416071) (lf 7453367408067613327408) (lf 5436416071) (lf 5436416071)) (lf 811091)) (node (node (lf 1695903) (lf 85768349745180) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 1103492970789290026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7449862223) (lf 3244301)) (node (node (lf 12416376981) (lf 8053850152) (lf 12416376981) (lf 12416376981)) (node (lf 65424633159703) (lf 7305577262904345001996) (lf 65424633159703) (lf 65424633159703)) (lf 122610245001371) (lf 3522869)) (node (node (lf 6375612447) (lf 918834384642572342) (lf 6375612447) (lf 6375612447)) (node (lf 1441187619047604256) (lf 7674737332057157451802) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 843877) (lf 3473761)))) (node (node (node (node (lf 548875) (lf 3408249) (lf 548875) (lf 548875)) (node (lf 53330676293663) (lf 864793388674187322) (lf 53330676293663) (lf 53330676293663)) (node (lf 5033730115) (lf 8191264183819008819232) (lf 5033730115) (lf 5033730115)) (lf 131407546245323)) (node (node (lf 1400971) (lf 105558753935371) (lf 1400971) (lf 1400971)) (node (lf 2751766537) (lf 1053962167626055770) (lf 2751766537) (lf 2751766537)) (node (lf 129207314784459) (lf 8781560010671462629438) (lf 129207314784459) (lf 129207314784459)) (lf 206716307161204)) (node (node (lf 14026940553) (lf 85769960620060) (lf 14026940553) (lf 14026940553)) (node (lf 11745452199) (lf 7674476113383164837896) (lf 11745452199) (lf 11745452199)) (lf 53331750363153) (lf 3195163)) (node (node (lf 50031738724379) (lf 1035922480349102124) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276715) (lf 7453367388276404027404) (lf 105015911276715) (lf 105015911276715)) (lf 14967070879) (lf 3506497))) (node (node (node (lf 1335443) (lf 112159246352395) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 1053944575440011322) (lf 2885984291) (lf 2885984291)) (node (lf 46734412128323) (lf 855785095410728998) (lf 46734412128323) (lf 46734412128323)) (lf 15906480301)) (node (node (lf 6346382602072256233604) (lf 126450682986507) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129205167055019) (lf 909804098797781004) (lf 129205167055019) (lf 129205167055019)) (lf 114912724082885) (lf 17248936127)) (node (node (lf 14161207443) (lf 125351036878888) (lf 14161207443) (lf 14161207443)) (node (lf 35737416572945) (lf 7674593206973476683784) (lf 35737416572945) (lf 35737416572945)) (lf 14698569923) (lf 3195173)) (node (node (lf 8043618172539877081226) (lf 105557948629044) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564735) (lf 7453367392674450538516) (lf 1564735) (lf 1564735)) (lf 15369789603) (lf 3490125))) (node (node (node (lf 13221568645) (lf 112155286634507) (lf 13221568645) (lf 13221568645)) (node (lf 55528894308389) (lf 981896874993221704) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630151012419) (lf 909828291207708714) (lf 56630151012419) (lf 56630151012419)) (lf 663601)) (node (node (lf 1187979) (lf 125352379449351) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 1103492970118201376) (lf 97318390292621) (lf 97318390292621)) (lf 8707854107422429315212) (lf 3449251)) (node (node (lf 10256632915856606773254) (lf 5637734440) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 8191264170624869285896) (lf 12282388643) (lf 12282388643)) (lf 52232909905995) (lf 3457325)) (node (node (lf 103914386137229) (lf 1035947767908483124) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575583) (lf 7305631313796454940698) (lf 12953575583) (lf 12953575583)) (lf 7449927719) (lf 3473755))) (node (node (node (lf 1630343) (lf 8053489671) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952419553286) (lf 112158239883340) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120437257) (lf 8191264192615101841456) (lf 44535120437257) (lf 44535120437257)) (lf 2007267)) (node (node (lf 1140957193) (lf 837755296490618908) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488437388) (lf 909823890007081008) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 16040730831) (lf 3162383)) (node (node (lf 1319063) (lf 128650914381864) (lf 1319063) (lf 1319063)) (node (lf 105015777091751) (lf 8781316788803793485836) (lf 105015777091751) (lf 105015777091751)) (lf 999920078253801626) (lf 3359035)) (node (node (lf 4228112407) (lf 100063611781174) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421857) (lf 7453223284083444187168) (lf 106115691421857) (lf 106115691421857)) (lf 8121016393) (lf 3457381)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625612834976808796176) (lf 1026922976333332538) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13624713411) (lf 7453250307880231714852) (lf 13624713411) (lf 13624713411)) (lf 131407411962027)) (node (node (lf 80999653353768227677749252) (lf 1053947873035026443) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32438747504683) (lf 1035953266674679908) (lf 32438747504683) (lf 32438747504683)) (lf 8634058124478226456714) (lf 25502367860)) (node (node (lf 7674638256168252833928) (lf 981870487116922908) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452263) (lf 7453160220494521352200) (lf 16040452263) (lf 16040452263)) (lf 114912791199888) (lf 3326235)) (node (node (lf 85232590957989897477251082) (lf 100061195714612) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 855787295844221098) (lf 8191264172823892541452) (lf 855787295844221098) (lf 855787295844221098)) (lf 193520556818512) (lf 3178821))) (node (node (node (lf 1089541) (lf 1053928081825431563) (lf 1089541) (lf 1089541)) (node (lf 12013838499) (lf 918839885153534016) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 936849888703545382) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449960495)) (node (node (lf 7527046286980775231620) (lf 1026940568519524363) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913991695816810634) (lf 1103492969312894996) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 130305886871749) (lf 17181819070)) (node (node (lf 1220629) (lf 100061195714600) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 7305703361494888349704) (lf 106114751766673) (lf 106114751766673)) (lf 12544308434414017740820) (lf 3227943)) (node (node (lf 15944730714125) (lf 119852807815220) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356211759) (lf 7305631311597431685142) (lf 35738356211759) (lf 35738356211759)) (lf 15772442819) (lf 3244369))) (node (node (node (lf 11074183301) (lf 8053391371) (lf 11074183301) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 126450682986568) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736546106405347334) (lf 7674737340853250474026) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 958515)) (node (node (lf 1695889) (lf 126451891093515) (lf 1695889) (lf 1695889)) (node (lf 130303739125901) (lf 909817292937314340) (lf 130303739125901) (lf 130303739125901)) (lf 5436465223) (lf 3178761)) (node (node (lf 12282159251) (lf 128649974579240) (lf 12282159251) (lf 12282159251)) (node (lf 837769598262853778) (lf 5903624713299868942348) (lf 837769598262853778) (lf 837769598262853778)) (lf 12765696389844702937114) (lf 3211569)) (node (node (lf 8117414157133615939732) (lf 1035953265466703924) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819325103) (lf 7453232287984164061210) (lf 12819325103) (lf 12819325103)) (lf 131407143526567) (lf 3211615))) (node (node (node (lf 79791760605864921497911300) (lf 100060390408203) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 1053962166686400596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829174317131) (lf 936856486981271620) (lf 58829174317131) (lf 58829174317131)) (lf 1859763)) (node (node (lf 2214731785) (lf 7084387479601361141788) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 111063023444042) (lf 4228259887) (lf 4228259887)) (lf 14966972615) (lf 3293455)) (node (node (lf 10805747849) (lf 8412535047308448284716) (lf 10805747849) (lf 10805747849)) (node (lf 855785096552530086) (lf 7453178237092054122508) (lf 855785096552530086) (lf 855785096552530086)) (lf 14832853149) (lf 3506491)) (node (node (lf 10805829783) (lf 100062001266742) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744817) (lf 7305676353091263610912) (lf 141300197744817) (lf 141300197744817)) (lf 827433) (lf 3457387)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 106113677910173) (lf 102261024522298) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161600707) (lf 7453367401470543560740) (lf 14161600707) (lf 14161600707)) (lf 1071986469458690218)) (node (node (lf 112709673787525) (lf 8053653515) (lf 112709673787525) (lf 112709673787525)) (node (lf 90068884478223274941366282) (lf 909801899774525448) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 44535388921925) (lf 2105533)) (node (node (lf 1812127763) (lf 1035913684256079900) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622125) (lf 7305631303900850290696) (lf 35737416622125) (lf 35737416622125)) (lf 1728595) (lf 3473693)) (node (node (lf 120407060603027) (lf 1053942375476805684) (lf 120407060603027) (lf 120407060603027)) (node (lf 855786745484361882) (lf 7453205263087864905748) (lf 855786745484361882) (lf 855786745484361882)) (lf 1859683) (lf 3227975))) (node (node (node (lf 4630585349) (lf 85771236081692) (lf 4630585349) (lf 4630585349)) (node (lf 15235080355) (lf 1035933474257272896) (lf 15235080355) (lf 15235080355)) (node (lf 125358017388738) (lf 7453367402570055188518) (lf 125358017388738) (lf 125358017388738)) (lf 16040943823)) (node (node (lf 647185) (lf 119854821228555) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 1103492969715548186) (lf 26941055131661) (lf 26941055131661)) (lf 121510062301325) (lf 3162371)) (node (node (lf 46732801187861) (lf 102261024309288) (lf 46732801187861) (lf 46732801187861)) (node (lf 864788446912544912) (lf 936849886690279432) (lf 864788446912544912) (lf 864788446912544912)) (lf 1728663) (lf 3162411)) (node (node (lf 1279038238836817932) (lf 981896874993221684) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732417495893935505438) (lf 7453232285785140805654) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 125909316706469) (lf 3391829))) (node (node (node (lf 1105927) (lf 918828887084204043) (lf 1105927) (lf 1105927)) (node (lf 125355869642914) (lf 1053962166686400584) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035941177349128326) (lf 909828291610361904) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974899)) (node (node (lf 1302663) (lf 85765396955164) (lf 1302663) (lf 1302663)) (node (lf 130304007577741) (lf 909818392046288934) (lf 130304007577741) (lf 130304007577741)) (lf 6375989323) (lf 3293449)) (node (node (lf 1499287) (lf 126450682986536) (lf 1499287) (lf 1499287)) (node (lf 1387172460461588500) (lf 6493920523659648335884) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 121510733439131) (lf 3391797)) (node (node (lf 1302559) (lf 7527109351664846848054) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 936849887898239002) (lf 1581121) (lf 1581121)) (lf 130857387704486) (lf 3342687))) (node (node (node (lf 79174032212100) (lf 1026922976333217803) (lf 79174032212100) (lf 79174032212100)) (node (lf 26940786663461) (lf 126451891093588) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 999910180299456586) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 991349)) (node (node (lf 5436088337) (lf 864776895194464284) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 909831586588475454) (lf 7449468971) (lf 7449468971)) (lf 53331750412365) (lf 3227925)) (node (node (lf 1220745) (lf 864785694508711980) (lf 1220745) (lf 1220745)) (node (lf 1531963) (lf 828753600296828940) (lf 1531963) (lf 1531963)) (lf 53332690034767) (lf 3244351)) (node (node (lf 12819095707) (lf 981884780768084022) (lf 12819095707) (lf 12819095707)) (node (lf 106115288670369) (lf 891813892027105312) (lf 106115288670369) (lf 106115288670369)) (lf 598057) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p30029 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x384e27680ea9a83350404d4e11861a0d026ebc061019a0184379880d0e0a375c0a74e0f87c2085a706c0871a85382e3cd86d68f3b34b43ce4ddb8822376a6a2cd450199382617d8d129c0f04547014e058f3a1e9e40d87a69c07023c18380ea892f024424b4e0180c2033437788190dae01dc00282628f3f033437786f31032203436b879f00ea001c228449b8122126a6ffc06d061203aa6fec46f0a2137e60f580851bf137ee1b2873a9bf3047c6fbc3651a8537d61528011032537ce01c809a9be3035c1a04def9ace1d0a6e9c0f909ba374a6f5c4d500c210446f54ded80c237ae23484529bd303343798d6700ed379e16c8d3e8df31be40664de58e8620346f1c70502a137862ca85849bbf0aec19e415180c205426eec0d301ca0cf26edc605090937661d882169baf0d8413a4dd59ace1eda6e9c29108d61b1e03086c69ba31bbc066426384c609b26e7c4bd1b9b10542204dcb80c20a0401e80729b930e041de47599ace1d62698cd310dad371e07b828505ea1cea6e2c061007e11c403a4dc383be034c07283c11a370f7c1a0473b80c235343ee873b04d600440028d1a9a9b018436f87091a9935166a2826e9b8301840a947818ff61e026dfc0d301ca0d026dec3df1b770aec19c4d359a6a0ce26dcc3ff1b6f0b641a14db5823e07a4043838106ca064c6d08db39a921c42694c017019a34a43614db18fba1d1a6d6c1eb010a36b23d2c7850f4936be1f883409b5b0ef40c987830fba1c526a0cd4101990b4e02982d31b5708d412e4da98de203326d3c1b1042d35a66b482169a7308cc69c4da580c203bc04b80751b47359c3734da1823e053a14ec3810539200603688009b3f021c14e4d9d864a0fa23b8c8210ee1366e03080f703c6085c0a78d999a921ca26cbc7fb0e89365608883409b271eec3c286ec9b23025c6c7c7470fba1baa6c6c0ed0681362e08382d90671362618483409b0f022c08382d91ab93616408878a9b070b6419e4d81861209d240fc697101e208440f4801861220026bfc29f1a3b34743a147cb90421f2a6becd490e8535ee19883e29023204c40846f78dee03323dfc8210f7d338e342834906b51dbe39f8ce306651cd611887351a251b561f186d50edd35e61a483589aef04146874d7589de03aa6b9c1030d9533f6342834919f935c614f8d6f819a34a43a04d6d90321cfa6b5c80d0e6d35a63948d67901a1b6a6b0c065050a35826b2c06302a1350e0318d4299fb0d6467e83869ac720ac3b74d61807601ca372c81b0dc932ae33686971956201a6afc1091abb014c0574d5b810e01941188d510e6b0a7c39a8d5990361d026a2cd450e6d355e0328d509a831bbc40c86e28d97022c02580ae8d831ccc39d86c10d961b5c3d18d409aab1bcc06646c7819a1bbc37986c10d8e1b5c3cf8d419a8201da6a9c80d0f3d3546118826c9a9f104422c4d4d80e6000c0a7475790361d5a6a5c09109d203aa6a3cd470199352640687049a8f1c146a2c80d0de5350e06686f302ab1b1c38281548eb71b2c3ad4d41800e114a69fc05304b9343e04581cb1a1d34f640c87009a43018c6904d3b80c600f407b8d1180e6033468886d69a730c54036836f04e934de3fd87129a6b0f7c10b4d179a2e1cca699c1e9029d34c6360870102a134be40c87329a5b206c387479b90321e6a695c0cd0de61b1c3cf84509a53206c3784d278e4a0862692c3df09a6085c0668d110e4906ae04681aa9a47034c19c4d21823e347e06686f31a3b1b1c38281508e0f1c1c3fd87389a37053c0398d198e02345e40c86d68dfb206c37e4d158d961cea131c73b019a1b2c37b425f84be007c13141af811a06ba689c23104d506be09681ae9a2320643774d0f80a202ba686c06d062a200611982748da31b444004d0b804200cc12e4d09809e32fa40ec81d0d2d1db604681ae8da71b4c3b64cfd99fa1dba683c23d047e19ea682c0a309a1340e0c781ba9a0314342cb475f90421d7a67fc6970b3633fc40f478799aa00d236ac6d50f0d33fe41087e28ec3084c1f246cf8ec20f94367878a99fb20ac3ae4cfb86b6335e34b8cd70ec133e61f28cf78f121b36366881f0d2d1a3e33f868e8f83204c3e04cf5826219ea3e4c82b0f9133ce1cc839b06a60ad2678c71d19df204c3b04ced84860c4c15a4cb58cde32d2675c3110565147618782b48a27144c06b851c99d308dc11a839c99cf0e641ce808f046a0c4415a42d1846a0b441594cc7883a331a672c09109e2107424d4ce390321d52670c3a307391dee40c877a99bf1af41d386aa99bb1e8466dc7fb0e0d336606e80e30069335e409882299ab08dc11c867a99a713ec07547d590321f52668c97f07462842667c4ed0a3533361a080e50451332e034810d00fd33261ff8340998f024427884929977024420b8cba998b13ac661c06f082a117a660c4eb0a3532fe034810f00fd32f603484eb08bd32ee25784e9092532e634b83e3103e20843c44cb78c5e19c42bc83ab0d5532d61d48cb38af21aaa658c69308f232be2a98cad8d2e1f24655c82b10390ade18982b6995308ec1594ca78d2611e43054ca5858a328e34b874f10062092650c69308f2156264fc5db1929327609981a8993719fc345868e993319fc347865f06b1325e34a834b07620e1264ac23b061e09f2649c32b05893246284850d14dd) (ReplayFast.packedGroup 6 0x2fd407c81eb07020f847258ba502ce30d239fc3e103ca03e41188065010e0bdc0458d610dae1b6c40c880d0dde1cfc39480cd053e086c10b82bb057a14140d88bd31abe2fa239bc2f7010e08c41c082a50e82206c3788743101a1cdc36d86c503d6019408e8d9903662c8407c8285007603346a8801700ee134c2e5840b0896117c6044e4d9c862e7a725c1b31c931c3c10b4d91810e0bdc0ea81551b2208c40b681631c8e20343a182a507022f72723c6db167a39165d58e4181f235826e4c64f17d136460aa816d186907560aa81d502e2317a0eac1551b22372472041d383aa1aa40e94e4182e2313a714c0651c521d0a6e4c16b1b9138fe71f81b503662da271fcb7b036e2e7a6d0c2f71b4137266e48e3d82e22f726e4c23105ee37246cc811d1c3705c40b28baa9beb15fc63f4dc982e205946d6cc0103662eaa6d0c0fd07c20cca6ccc08703d60e0471f81929b2305c461a47578b2a311a387c0870e561c9c3fd881b0e8a1c3c6fa46cb8eae1d02197cd91054105560aa832f187a31945f08c51178e0bd404282310892301407e86cb171a0afc0da829f0e8e1f743758097008235fe5d6870182fa31ca365cbe1023e07a404286cb02060af470e8c1c8d9708c417a80651afd11260c18c72865f0cbc5ed8c2b189a2f0c04281eb0702047c032830104620d94722432f865e11243658bd917822e0c0798da117f20f840da81eb0e6a366410b46cb85ee021c11886cb176a2dcc0f5838101e60afc15287470fba1bac38a8bc503062ee40da80970006064a365c231010e0bdc0f783650e021b2c5bb8bd1057e0f8414f8e3d0e811d563a18705901a1c1439a47019a7e1b2e1b281ef0462021c03282f70702391a224c2f7184e2f5c5df8b81010e07ac1c0811f057e0a843a387dd0e2a064c0da81b717ea05dc5d2432f88920cbc5ec8bc103d6040c17b87350e02206439287551b422fe407e83e1042e06c436582bb050e0cca6d0c183189d0cbe1978bb51a7e368407e8bd09b430d940f7823105ee34fc5e883e11b5a20346d08bdc9b5b021c08187290e86085c14f81b105761b2a6d0c0650e0a389c6aec17d173934fe0c18bdc865f08c4043806505ee07ac1c082a50e861d04406881b0e0a1cdc393877d1a7e03f46ae83651a260cbc6e44d5d978a060c5dc4d3f83d61cd45e2818317720f8410b81b302fa2e6a39ac1eb00ca0d946d04449984e2f5c5df81eb0892343c07e8bf5177e047c1c0808702060bdc1508735065206c46d681831c61343e08f86f380c63472224cbbf023e018c0f58c270702040c17b8449036234fa224cbbf023e018c0f58381010e064c388870f101a206c38287271b4238c40c18e0f17e905560aa8449187a31945f08c5116822f1c08f81e901f208c4042828505ea01946f18bad1aba343c3798c049a1f041468782bb1afd35766f18bad00a207a407c8231010a0a1417a80650362072c6028de500f6357408484731915379608f81e90dae206438081509abb03e403d8d5d053e1d0440d86f10e4e033410c84d30a02146c6454d5d81f201cc01f8c8500f6022c15d80b3097a322c38984691aba32326f1c11f1a6307a407c80651a623582379c6f31ab60a7c2e587430e82203440d86db0de201cc03d80cd007e113472046f381f20bd4032808b05760af460e8053015e04246458713191a378c40686f3019a135c6aec541190d1c4e70d85950dde2064392832b043511260aa84491856309c5968bd7177e021c1c081eb023e1c4c0c98d5d17ea06cc5d28de500a2021c17b82a5054208ac11782bb04ba30526aec1b100c20bdc0828d3f9a3a1cd6043808b054a0a8411782bb1aba3052389c381010e0bdc38987fb0e8a0a94150822b045e0aec69f8c1488930c042248e3106ca2ed45e18b17178202140f5838104620a943a18741101a206c36d877d0e6a2ee4721c3e1077d1cd607c81791ac22e6a224c3011c862c745ed8bb501f20a140f7873a82ab11240aa8e310e6a30ac6138b2d17ae2e0417b8087070203e401c82bf05421d1c3ee86eb012e06d40db8bf51c7305e45d2473586ca38e45da415588921cd4224808503d6390c6158c27165a2efc5c082f70702018408f82bf02aa0a82721c1eb010a01941808e43189a2f0c1c082311c8f047c722c2a502ab05543a14e43860201940f580851c860e0411882a50e86203438287371a260a146d08b169c870c040f58bc116660a1407c873a889330f46328be118a22d045e38b8d00ca0bd40428231050a03e40f4811f00720afc14f8d5b0e861d043a385cb101a206c3ee86c50db61bc4375801700ee033404d842b089239062818c85190e3314645473597ae2c745ed8b7717b20194180828501060afc39a4e3f9b2e0a9271ec81b0efa0f0271dc3a30735365e6cb87129c730214032830106ca2f0c58b8bc116e60a1407c8381046200e41528743101a1b6c0394e378226145a71acd4d0f071f743c14e33860201940f58dc91a261cdc406877e9c6330d4717c365178938b640c870c9c57020c07982c30086025a714c80d0e621cdc12b85e704d9389e08d814e9c4b041c1a04e2386f60d02710c08d0402385270fc1f701d51bd606686f50ff61f6c2c14d6f9ade0a9215bc08f056d3876034804d00fd386e08084d90199386637a80cc9b6b01946da4e17822a13ac0754e15822a)) (q (ReplayFast.packedGroup 6 0x389e0818e269c7336645fa8e39165a394461a4e5f8a0a086a72ecd6700f5396e0f081b300761bc2728ce5103022e9272ccd3d02a1395e20a84429cab08bc01e8e53853e37bc0394e5180c203f40f08ae315be0bcc04381b3023a00ec03986d70db21b7471687930dfa1cac0ca814504321484727c57f195d38e66cc8bf501fa078417980871c722e0415f81b5186a05c40be8bbf174a074c0318041012e389c37186e9021e1e4c3958c4511ca393628082189c9718a41754e47808608bc6c7c0971b1e0a7a71ccbf5020630d4713c1e102e22efc08f8e271c3a3052713c2f3057a08bc379c6f3053d1c3604382bd045e1c3270bc6e71c1335246b24dfd86c20dc46658bbe9bf333e43864df385222cb220dc41b083219ea6f6c05305c613140594ddb83da1e4a6ebc0731a32332a6cccd99165a0a4461a8d99165a03e471c816d177e374e01d811d03d237460398dc78dae369669e8d649b33060c61a47318e621d0a6c8c1b71ab5360640587e90b2d35e63d7880a9ad3148421885329ac31ce466d814e9abf05e47214d5b823a20aa6a8cceb1a9f1ce466d8cca9a8b05e461a4d4180da375a389c1010e2534760f88d1c8e1b0bcc3864d3b81063502131c06504c534ce0328d4499fb02246e946c180ce1b02666c1e31a7520ae17e8d98853b021c14e482981f637f2413c0891bb520961808df89047137c6a748218106369240dc111199920660f18e26902701bc70b415183c60542406c1e31b8d200e26b8dec8ffb020c6f947fb85f6356a3fbc69519f901de030807680e70184039407980c201e203ac06100e901ee030807a8c171a44305460d8d221832304c6910c11181e34886068aaf1a4c2ab45538d26154a2dec6810b79064e042819284d70194135409b8106026a151c08705450a7e043829e832b02140ca4199810a066222ac06708a9114e0338452812f020c04b448181121202228c06708a11166033845888af019c22b4197810a065a138c06504e109b6032826c84df0194137415380c6054a0a7c063029d11fe044847e8907022424140998106026204ec08301391fb628584a686bb1a141ae435b8d0a0d6a1afc68506bd14e634185388a6f1a0c29b45358d0614d21acc68506b10a9604382a4890b022424243858d2a0e122acc6930ab11556349855487171a541c543898d2a0e221c3c695070d14ce34185328ed7204c3b547eb90261fb23d5c8210f551d2e410874a8e37208438d46c5901a1b12398c80d0e611bfe40686fe8f2720646e846bf90321afa3c8c7930f211de63c987788ecf1e4c3b347538f261d4a391c7930e451fa63f587e88fa31fac3e847c58fd61f123d7c7eb0f5d1c863f587208827200c20947f590061fda3d6c8030f591fbe40187ee8d9320ac36447df90561fd23c2c7850fbd1eee3c287ba8fbb1f743fe47db8ff61f6a395c7fb0e551b0e40d86c28f33206c3cc472f90361cba34bc8290d2d202e41386969013209434b480790461a5a336c80b0cd91e56404866c8d93201c33644138f2a104a00bc6c9002d1b1636280168d871b0c00b46bf8d7e005a378c0f700c21bc2689c38103d60bf41de4ced80c2078407c8285007606cc3784ceb80ca3822665c11f00c634ca654c1e11b21327e0368d80993b1a146bc4c95811e33b228ec08f0a3931960478cea85a3023c168476f821e3302249c091092502de04580b68167022c05945c38d0e170a3a3c06d193d09d60368274892b024424a44998122126213ec06d04f909e6036827884ef01b413b427b80da09ea15cc08f05710ace04782b2856b023c15a473f811e32a222fc06f08bd02c604580b0815f022c05740b5811602d22e0c6870b81172634385c88b8b1a1c2e245c78d0e171a03fc06900fd1cde0468c9c835302340d441a7811a069a0d6c08d03591cce0268cca83ab01b464a4155863235d2066c15503aa30f463280cd180a2f846288aff15f61bbc5a086cb175a059c639470d8ede0a7a365c28501fa0784118808505ea019408e81b30076358436b88190d7e1c3439980170d963642377c17118e503360b18bad17c205ac5a08c6518a203340f685431919033601d828501f20474118808505ea01942a28543190e033464646cb832a354468985a70a4e0e0c3468caa865f18ac35541d582aa075439f874705ee1bbc1978bd7163a2ddc5ec8bd1050a020c15f8231053e1b2c6d0432f83d60cbc032873716662e0c5fc80f9050a00e41f081b50de335a4039432f810a0bdc6138b2d17ea2e041c080f9036a00e415f832e8ddf391c6af40cd89c6033413186ef0de2206440d86d70d8601dc22580169c8f058c17b80871c8e2e745eb8b1d16ee08c415f829f0db71d0c40686db1c81391e043816305ee07ac1c082a104620a943a1880d02da391a721cb11036e2c32150c08717022e9415f811d036e0a846cb81928e7f055439f874797b630ac626808503d60e041808231054a1d1c3ee871518be05b45fe8d9102ce2ea26c8c085023a06cc0c9473f83aa055439f8d5f97b2309c59981eb0efa2fe41f08d5f174e059c6274d5f81f206cc6b48d608efb05b4627474f8ec61d06401874e8e7f07540aa8d911abe1cdc58e8bd10e7e2e740b38bdc8e6f08c404382f700d607ac1c08737054a1d0440d877d1c96059c7218c009c970e040f582f71c99357e17b8b2d17ae) (ReplayFast.packedGroup 6 0x59c5da880d03c60d8c56b82bb016612f45f1803f00e61b5c6b68e2905490d9e580832d197a0d9c0c086da95af03f4084823100ca0bcc043829f0e8635646b38d491b5201cc2698003007e145c25e815117912ae601f80728db71b6c029810904620bcc72e82bb016612f456b86d71a7a35b41528695160605d46938ab90d952c0665e82871602372272cc34b1c530e1c6fccd63103937d636b86dd0f263a2439583df1cbd37ce72c86d68b7f16fc33d4d998f261be436b87a51b312c061968cbd06ce06045804ced83c203f4118806505e60a7c6d987431be62f32581c11f02a12c06032823101fa07845808db3160633b4693c175173533b61958cec960703f46934b0196022c0c3658bb2865b0cb40c38bd09bc708c4179803b1c822b5436b86d917a634bc6b686fd00a609ac6ab829f054a1a3415d87f7069602bc1c381b10ee6050c3b5811b06d536ce1798087053e1d0c6ac8d671b52140c03d4d9980ee001c22846db95aa1b6c0d98ba09a4f11cc6f2807a997b00245eb4c6f89b232f41038c6e997b134c26d80eb063231c2640c7931a4d1bfe0258ad101fa0784004823100ca0bcc04380cd1b66320415d80b3097a378c6aa82630b9636645d58c75197a047402486fe9bc7134c28d4c8181fa0784118806505e6021c3fd829f0e8a356469b872b1b522eac31c81b3023a320410c81950d6637d26d9c23101fa082c02581e100ca0bcc0438db3057602bc05981b10af2075c35384c71bc6098c2e58c7d0e2631fc6cc84f71985378e03282311b66078417984d31bc61ca46b58d570b96330c6cc4de381fa0cac10b4db381fa07841798087053e35646d48bab036603f4179829f0e8a1cac63e8ce98a0a08625a2cce904b92c9e0d8814a86cf03340048ad103020d9a37fc40b0d890d9e0f0823105e60d9c081810916222d340d9811d1d02378a1b3c08b01fa0784118806505e6021c0c48a9d153e2c440d9811d1cfe38a41c18b2700a637e45a68e53053e0aec05984bd168a01241b386f71aaa098c68a86ff0d8a09ac2d3868d1cd50d9e1798231162204740f081b31cfe2d14024808700ca03f454e8a9f1c520e0c2698e61169e139c2718b5116920c6403780eb04062c5c6a883671b66086439486ff1ad61b146ab85a71cd536ce2bf8d651b660652730c6b316a213942a08b489ca707843a187451ab2352469b872b1b52065410c857f169e1acc5a884e51aca2d242a48b169bf303f417980871bf20a7c3898b4f0d6639826fccd591cce36a26f1c0d301aa03f40f0806505e6021c6f183dd07be085c39287930c9a13647324de386c20dc46a88b1695a30024143832c959b009412e432d801208c404380cd075e0cb407c8de31ca62b345688b7b057e37e2746c17917113a2e039803917113a261188d2f1ada09ac15283611d0f0dfc1ee4e539bc60cb407c800904620bcc743817917120afc01c8e529cbb03e411882f30ff60a7c3a185eb1cb93a1e6f1832d0012061c11882f317122eac15f8e411bde0a7a73dc6ab0c56097a6f1cde31cf606046004e859b8e3a0e239807a9d030dfc73fc1931b2e0a9273ec37f032539ee6f1832d15aa2fbc0298ad1159a03e4004823100ca0bcc04380cd173e0474720803b0dae1b646978d6d0d7e1bf41358d57053e0a942d3868d05760e0c73581b1031a02bc3c98109181a136c26c8c110d66303a6f1c32d1bc6002273ccd6700ed391627c8cc29bc705ec0c38de31a2a1b7c7224de3830e378c0298ad5020a08c4179826b1aae1a34118806505e6021c5798af717560474720803b0dae1b6435f8d6d0dfa169c14f82a505760e0c05781b11cd7050c73581449bc72b5460d8ad502f205b45d08de317752b5e07c8e4100e600fc5d74ad581f20bcc15e8e548db708c403282f3010e1b6c15e8ba115aa2b5c08e8e4100761b5c36c8d2f1ada1afc37e826b1aae0a942d38143028a1a341c18e6b993a148c364875c8db703e411882f31caa0a7c36d8ba09cd30f7418c86b49b33174463c470d881a114a196c70d017603b4004832d164239ac11882f3057a0a7c3a18c011a9205f40b88b9f1b322ee2196c32d1cd138e63578620865b05dc1968e39001139de26080b29ceb2bd435585cf1cdf1abc6404e3984620bcc14f87431a9202ec0b5818317562f146ccc11d1ac91c36004823105e61c346cc8b7b16420afc14f8db10dd638e4174cb7b1c7e0ba45cf4d9984620bcc6cc8b0d057e0a7c3a18db11a921bac7378163162e39ce0f48e71823e3592737cb0d1c860ba45884d9982ee060c0b58b89057e08c41798d989cdb13e40754d99853e1d0c6a48d9885d3010404b42e585d21a9c1724e3982fa3002386c0cd1c721c345904e6b9c3a2fba386c3af159a2b443868bef02063872386ccf90e1938a611882f3057a38a414f4e399c7239a60c38b3c9ccf136426d8e65969e1acc5a84e6399b63592730c64d16a138a611882f3008e38a271cc0cd030604140fc808b00d2193c3258c7d02aa32026cccbab178a04740f48d64801336645fa80091c7137ce08f8e60801300246f94e619a920542713c12b0cf5002661a8e2702fa0022150c37f07be0f72004c2f301fa2e0415f81b51c8e07840438ba50542047402080970dce1b8c37486ff1c5a35b439581450286065414f82190a423274004875d0f2639463e4857f0aa5))) (q (q (ReplayFast.packedGroup 6 0x146c622432d86160fd41a041cf801206c45688b2d039e361c1478c148547061c61a41cf8012041c0458ad1165a2f5c6138ae1065a2fd407b82a3167230f41858757007a00fc01d8c15187e2e946c382d91bda07440e786ab07ee0cfa3abc0f703c2018404280730dae1b746b38d3d0e5608643ab8b03177d2ea610383dc8eaf01ac10180eb09a6355417f8c4902aa0b843ab8c44970b0184727879296732bbc36b807315ef000c002882a95df0e0417e8e2d1ada2bb400882a4854703dc0f08107036206cc6c38ba5182a0144117803d015e02c403982bb05ba0b7c36b8e551ada1f5406582fd05fe0a8c61e8c49031e2b8435786ab0d6612fc6238de118890cb61968c3495af0fd41858d8a865b2b5c0458ad1165a309c5eb8009065a072c5d2811d00762bbc36b807300f203ec6228af7105630f418581f9102611ac6204af7845608bc6f38c1495df2f5c08e83ff184e34f47168aed187a0c2c0fc816d1bfa2efc1ee81e91cf92bb61c081eb03252b5e0d88c35065b00245eb8ad1165a361c60a803d02da2efc19680fb188a041c1ff8367868203a41b34ad587e20c2c1a04ad1831230d211cc2db0c4608e42d5826095730c2c1038e148ff70c2c0868d828e63081c1704727845e0a7c39882568e27078472442e3881a1142004c2e30012317a0aac20300d6055237fc6e50e4d00261718009189d1b2e01c81b50de118e6209879485c30c6466940cd8b56188a004c2e317ba002411882f5019a0afc14f8db10dd61d1439580f3010e01941718ad103c206d410c86f718ce0274269849d09fe2cf463e810f0a2903361718bdd05c62e24568800905c6033437f8b3d03c21b2c55c828501fa2f1410182e101aa042463e8ad700f611a42a28c7885c30a1456a8c1b00a203f411882f500ca1c4c63e836305c202bc05981cf097a130463a803f00e61b5c6978e751aad0b8657a8231010e0bd403282bb05c20a7c3fd8d591b5218e4737471381fa021c6d987130a8631fa55ccab90212193c63e4ad781fa021c17a80651be92ae6142814d0d9601440f080fd15da2b5c15d80b3097a379455c8c7495db0a140a681e101fa021c17a806518fa33b46f2871300f631fc234854118f11b2e5798af70d962eaa37fc17f0206002417182870dfd2ab60b28bc485c703341718aad18562f6c6268b8515de2ff40f080f118a62ce401c8aed1752059c5e1811f05123742637c0f10dba1cac65c821698a705f45c28c2b05f62f6c5fe81b501e231a45d4804118560bec0f08231023a39fc1c183af18a634f40b88d65178531a61608e4695df31345ed8b8503062ce4576817917512bb65778aed05122c02633c03901de363a580c1b7023a00e40778231010a0bec03280730dae1b646978d6d0d7e1bf46758d57053e0a9434685a705820e0c7354aad85c6033400482f5160203f45568bd916ee08c415f829f0e86359c63382f517b22ddc1188d5d01fa06e40208c68955b31bc5568b83007206d45728ae9050a078407e83af0de201cc36b86d91c5a1bf434b87791a4e2e9c0b38bc1023e203464b81929a4f0474654814318db0d241c24aad85ea08c4556803918d92ab65568aaf0d9606045b44ce9894a0262637cc6f03122cca65ec16716d131c61b083dc98df08c407e820b05ea019465e8d2719d231bc6384ce9961a2c5c0208167162131c60be8c71008233a2693ccbd04620bd46368b0d19d305c45b94cbd84620bd40328189197931be0be810f05ea38fc6378ce9008238745d04ce996d201246848b8e997b047c04280fd161a0afc0da8e53053d31c61058e3f03c2021407e8b6917660afc14f87451ab21cac6748da898df0af4723804716d131b607e81b518d30afc6c74b0180120bd41718b0117b22ddc5e88231057e03cc14f87431ace060c633cb1d050a317601c8072960300241718ad117062c045fc4c5b88e601da580c18316660a140798b0102da2f02580c039065b01cc36b8d3d1ce500265eb8009184d0b8e066818905c630ac5ed8c4d1672061c5fe832d18da0a245804c559b4a314e37d87250286085c5e4c3590ebe1e241f14b01821203dc0f0808505f608c4032808b075e2c0403986d70db238b46978d6d0f261bf46758d57054a134c1a5868d17922f0c1b5806b0406059c3b480eb17521f2c18c811d0366051463886bf032a148c27385529793047c6e84b0182120bec1188065006e00fc63384bd01660aec14f87fb0e8635642e58d671b52331403d844d18d10cb607b81e101162c045e1820302ce2ea4144803b01ee078404282fb1cb601cc1ef86d7065a03547444b0185122c02379c2bb0de52c0608f8e8486cf041428d432d81f60bec03280730dae3a243c980e118dd0b8e0c480cd05c6309c5ec8b3300ca0bd414280f9065a2e9c0b38bc103d2047c1b38c5902ce2f0407c82851b8e014403d8dc508d6314c6e78c548db7371c6e5436782ce2f045ec81e9010a0d9c26d84d918ba1acc62d43678f261b5c741432d81f22f6404282f500ca0ebc08e803b065a2fe40f081b31c821b5c36c86dd1c5a1e4c37e872b195206540a1814504320d241c285210afe1ddc3e88552865b2f6408e816d1a622f02171ccbd050e0cb2170c2e305c21aaa1b1c10903a212fc058432d9602042465e823105e6062406683af065a03f41b38abd15822c746f18b9d00a2) (ReplayFast.packedGroup 6 0xcb417d823100ca2a7c17486eb18d21ccc60d4adf8b561702375c1b518010ba6049830b010e0fc40be83391c7e0aec14f87451ab236c43958da90dd60ba404b809d0432010402284ff175e34245d94a9d8756076a37dc1b702ee2eaa14bc2fb04622a7437d829716f607840b28e3f16d2047473f837f17120dc6101830b07e20dc41ee4297840601a418582fb0462021c032808b02e203ac2698c0103c20a5c37b8e19036236c439582171b7a0a7a37dc2fb0462019454f86fb16e62e2408f830b07e20ce415d829f0e863524665836102fa38fc73f8adf06fe2ea45cb46fb953e2b5437d8bc5011601a418582fb0462019408f8e7f06fe2b8c1038c7f15be2bbe6ef829e95c70bec043806501d6134c6aa8d4919960d845718c008df72b5454f82fb04621bec15d829f0e8635247388bc495c703ac69283dc95bf047c68e4a9f83c207a45dc4a9d82d62a740d8894103062f124a0c1f907ea0c2c17d823103d2047c73f837f07ba0d844a08cca953b07e41858183178a0bec118806503d20a5c5c449418e060ce46ac870f85760a7a14bc069010e022c6b980eb0576134c6b84123839e0bec118808700ca0024091810d020e044408a8b1d16822c845868a25169a0e040da870f1cfe0a945778219000635643718da909fe0262091c1cf02462f8458e86ef052e2ddc69f8bd103ca2b0455e82fb0462021c0328365032e2e7402081b91032046c381870919b6005c37286fd1a2a386404c814504e210bc29185a7089e104c40442978dde34fc5e882971c3a2f4a14bc365089206c414b870185f608c40328819008e046c38187090dfa356468a8143053e092c675444985f608c46b982bb053e1d0c6a484490ddf38f45da444980ca0d9440c8297973a065e0be8bdc8247073c17d8231010e01940048297089228943aa86ef153a2a7c5a08b21070220ac38782a5024608643a28d591a6e36a440e8e51032d1bbe18d89410dde0bec6348a2504622f1c08f8e7f07061c045e3811f180a28945d6804118a925061188d911b6a25023aac09305f608c40da8e3f164230141c082a50e86352439a8165177111261188a2908922d046c88db50ea914161868338889311241188d911b6a1412514c09305f608c40db857f1682390c1c082a50e86352439a8163162d15fe22482fb04620e0415287431a921cd4282c16b02ee2e6a1dfce3119d50a5e0e782fb0462021c0328009052e0efc512850516822c3459083811b6a022c38782a5162e08643a28d5900d634dc6d4819709a615fc5a782050a9203ac5a4830d09ca2d42282c1cf046214140e7800914521bbc514870114522f1c17d823118e628940258d0f053e0aec6b980b30af2075c568c3fb068528a6118882b1b6a04744a0ce1b173605f45e243bf852e073c11883bf168220ac6da811d0eab2c5c0b18b10877f0a5c0e78231077e14165c6882b1b6a04745b9816516d10efe14b81cf03061d540e582dd98e608c4415811d17550a5e00481cf05f608c414b894105ba0bec1188505068208c417d81b11ae60aec14f87450f0228941ef83bf180a06cc6bf43bf85f60e041df4941852e06c40e782fb0462021c032875516822c341c081eb01160a943a18d591a9236a439a84d3162e1dbe0358e1e8eab073c17d82310eaa2e341c082a50e86352439a816b16e51d5617d82311ae60aec14f87431a9205ac0c18c730e6a2f12151c1eb03d22f1a14bc1b1039e0bec118800905460a5c16ecb4116420e040d982a516221d0c6a48735162e059c59e429785f608c4032829705ba14163aa8b8c85bb289418681b1010e361c6b982bb05ba0b7c3b7829f073618846848d590b9236a42828381191e13946434505928217dc5144297861a0bec11880650a0a0a5c5ca4505944a0c340d882fb0462021c0328d7305760b7416f829f073618843a18d591a9236a42828ad0944b07ac0f08c048a0b136c64783810a0a2892568cc8b181a1cd40d98bcd02ca2eca3aace3f07020594152875516e51bee0d88d73015e2c8402881b316210a8e00480e504520cd41ff8b891ae62cf214bc087171a2e641c081eb09b635ba0e7c00915be2f5c5718c2715a22cb40e78b81007203bc37d830b15ee2c0c5fa81e1174a0a8c1a08115188a11cc03a88210dae1b7414b8e2d0e56064c0cb82190246165465742a380122f5c5688b2d039e2e045818bf503c22bdc077803900c202141518115188a11cc03a86d70db21b743c986e50e56026427f82188547002415186fa974b0fc461a4b0380121bec389c3f50616365237dcad1165a073c5c080ef0072309c5eb8009187a0bf41c08b0315de1b8c36b8097013201d415d849d08e6311437d811517ea1c4c1ef833915c303a428a46fb95a22cb46138c3d05fa073c5c080ef160631a460a803917ae2bbc36b80750dc6026404b82bb0df62e942398c45093a07ac0308085001204445df80e909a60ce470c878115c12efe08885168df72bbc37d811d1b220514115843104ba016c61f4b0397ae073c5c08af7836a06dc5fa8d4517492b861ef83ff1a26058c71847578d7a1ada0e7c009020e073c151c30b1b5e30d20e7c1cf184e2f5c61e8af717ae309c1518bf5187a0bf40e78ad1165a03dc1c0871307be0784387821915de1b5c0048107010a01d43ab8db718291d5e030822f054a35646d484d30a02)) (q (ReplayFast.packedGroup 6 0x2fe40d9836b82ce2e9a170cc9d0e9e0b120c8c123166606360c48c4e8247073c0048123031a06441708b7705120daa1c1c11506810dae01c80730dae2f7411882fb1ada0a7c15d830b07e2348c74442e183220c2c170828117a62f741f88d8a85c306445ee810706160fc46c58bd306160bec6dd8e5483230a241b581ed03c20bec0c882e1153e2dec607803900e61b5c6978d570d6630442e9854918110b860c8838306d6077c18582fb07ea13020c8c38306d611340c88107011607b40f080c903be0c2c17d8a9f181e01ac26282e1157213dc6088c0d1812174c23486c11aad11360f081df06160bec6e586d71d120fd4600438386d607a40f081df06160bec1f88e890dae372c039803900760e0c65e8b7287070fc41858d8b177605b45f7436b85120dac2d3823105f611341c182a5075e1a5418d8b8918021b2c5798cb88b4f0dac1c1830b05f60fd40fc84c19d121b5c745438384620bec226829f05760a941bf830b07e20dc419c80d31d120f7436b836100e6354401c8b7286d70c2c1b583830dba1cac26082811c4a0f7c1f88c1b1802369c6c344c185f60e0c36b82311ada0a7c15d82a50d2a1b7439584c11802169c5d58af30e1d169e185810700a202bc0d88d34898b01ac10180ea89830e0c36b82fb046235b414f82bb020e0c2c1f883388707041c1858dcb1c4a0fc46c18c1a86d70fd41858e2483232b5c60d418d8246073c17d8231001206345f0836b070607945e8811109821b5c6b6829f05762f740c883ff06720c3435b44c196ee00e41ddc28900e50e0e091818d0012073c1b58be105122ddc01c82fb046211346fd8073054a2ed436b8d2f19d60ec45ee816d17a21bc40dc84c086d72f84083836b03ca2f441c1828117a636e45ee438383ca2f441c186d71b9601cc5e9803b1b0e072c5ce438385f608c46978d6d19d60eec152436b820e2afc5f0836b17a20e0c1408bd303a22f721c1cbdd05f637ec5da82310706131436b86dd1a5e35b43958ceb1bb20a92262c073007613060b38b9c8707041c55f82fb010e01940d88d8717a639546e582bb0dae02d43c9819107062fa426084bf06860fee1fd86aa8707135c26c8be50a922faa1b5cbdd020e0dac1408db917a50dae5f082fb1bf605b45da418d8246073c004818d020e044408a836b171a0a241c1444f807211bc25280750827368c04c438398e62bfc57d8b0103022eb21b5ca2505f608c4043806507020a943a187451ab2359c6a48d370e5636a439a836b15da000c08e80750706104c0b38c011c9a31f2209cbb91c9a2f321c1cb9f1c9a2eca1b5ce3f06d62dcc0da8bb8831b048c0e7828903190dae0b386eb17110a8e1518b8884732dcc6c88b9a83a3361c16c8053016615e40c88ad11cf506462008342831b048c0e782fb0462021c032800903a2053422781eb144a2bec57f8239171a00e403986d70db234bc6b686e50dfa33ac6ab82a50d1a0e0c0c6819102c6026435f8bad0b4e0514291842f0f2a1744209423983d62bfc57d8a2505f608c40438065047235dc5d6811d007601cc36b86d91a5e35b435f86fd19d6355c15285a70d1a0e0c0c681450a4619b4369836a889f00240e7812303a20bec118808700ca113c22682a50d2a0e041c18afb171a00e403986d70db21b7469787930dca1bf43958ceb1aae134c34684c5175a058c60281b50132086424e84ff0a32322a262ce2d0989113617d808700ca1d0c6ac8d671ad636a4039807b1aae134c01f8039089a172c5c78cc31721113e00481cf0246074431c8c730c720bec11c844f180a2bfc57d870f02ce2eb2571c6270c451c3e17d8231010e019408e803b036601cc36b86dd1c5a1afc39581950432149c5c2444f811601ac17d8231010e01940fb8d77175a047401d80730dae34bc3c986bf1aae134c22780eb190e0c34647854909ce323231cc2fb0462021c032838116720a940d887431ab2361c6b38d6b1b52372c039807b1aae134c01f844d0b96307c6618c20898b04740db86bf032a02640a285a7089e149c2178638854736445d541d185f608c40e88bc707022ce415281b10e86359c6e58073177600e426241d185460bec18d873b06ca2bec57f870f180a07445c68039036a31bc03941d185f60a8c39d8365023e1b6c60e81d11b6d1c3e17d82a30e760d94639811f0db6307457f8afb03a236dc5c68b0102f22eb20e8c3df05f608c40e88bc707022ce471982a5036238bc3a183ff1ace2ee46e586cb177613166c38b7283a30f7c17d873b06ca31cc1ff840107f6301472d8bad0d962e340e8823985760b6472a8c1c83a32bf402880af016606c40e886f10d5600fc2628c848247073c004812304722c74086830b0e1e0d0256ac32d17a11c3e1f88bdc84730bec118823901a604340838111022a2c345908b4d036a07843878b17167a059c1b88b1106fe047473f470f83c20c2c17d8231010e019408f8e7f06fe1c3c1ee83611996336c7338e188e1f0fc459e423984721c3a41ccb17167a1cce0b3837116220dfc15287451a6e32a40b68b208e1f2b5459e42e99abe250214bc70f067108e6185829701260cb4174820302e21ccc0b281d304720784600423985f631a40348231010e019460d804d18022b8c392821707be0ce415d8239053e20e46ac80eb09a636a2571cd6d15dd1cce0b886ea85d3) (ReplayFast.packedGroup 6 0x1b6e34188ae8da70d241c5466d846a0ad231cc66d0c721b2c45286270c56235421088ca8d97022404184c08c73022404387ad0c72232c31288d50d22183432988088c731ec43a98083010e108446a86290c72219a210c089010e1082336c08901061fe43fa87af0aca189c31588d511961a4434088088c730b2412688548aff207c3474565914a130628584a8889b021404181bc8897021404183a5106a06f610981bc88931dcc408868e8843168c30644038a4215621fec7ad0e3d0fde03287a31aa634546aa800d04d90fd6045810501d50fb600e825c877f15d42b8437180aa02c21b3c41108d60d8e229832d9c1601da174c1fb0226384a170c063104633740a742dd9a7a1b8a151c1b9012d0a5e17b83e107790a0e3438260847300fc07c829108e201da0f5c5b10c39074617b83e10dee1e0c1de41cf81e6128c0228d3a839b00fc23284530397382c03a4191809602c20c6c5290ad505e60fe812d034d05de31784ce82d7159439b4167812e1bfc10c416583de0d940a740cd8c4a03320b1c1a7035604cc2b541238baa19ea05cc421083e19ea004c009039e048c07680bd0172058c59980f701f603bc5fc8c5917062f645738165182e361c029819102ed05960b38281045a31440b2877d178105961b287350e0e09aa0b1c18d0173048c05d80bd01da073c004823102ca03dc07d80ef01722afc5e88be916ee05ac0b18b9d00a235dc0e5819106c60aec0f5829f04521d0c0fc81f702f235ac1df8be082c705ac045803b02c60c2c1fa81f910263a245f286d700f211945f18197897a144a0b5cabf05022f4c0e88bdc82c72f840b18bb502da2f720b1c3650236358467540b98246059407780fb01ee02f40e7800901722dec5ca8e8d02c62e340b3c3f506160e0a0b1c23107020a943a18d490e6a08e40b682a28173048c0b280fb01ee073c00480b902ce058c0bd819682cf0a040e68d7703960b6460d83ff1035058e05c812302ca03dc0e78231017a058c6028381054a1d0c6a487351772059c6004163846235dc15d829f0e8635ac675816302f238c463940b982460594004816b017107365678bef03a230020b5c0fb01ee05ac0cbcc0d180205f618583f1070505ae076832c8173048c0b280fb01ee073c11880b9017602f4032800902d630145cf8c0d0702047401d82a51cfe1d0c0d88d671ad61b146c3840b17de0a0403c8d570896172c0b88c0882d705940e78231024602ec05e800902d60a040be8c731756306c1c0811d1b0e06c473f417d82fa04740cb8afd03a230720cbc23107020a943a18d490e6a20ac0d88d8702da2eea0becab703a22e820b5c12302ca03ec05c80bd039e00240b5817d1756047401d819718e505de0e6817703d7100c1fe86aa832f08c40328381054a1d0c6b38d6b0d8a01e46ab840b0896172c0b88c7882fb02f407d816b07fe03b41b3417786820d0c07480ad0a3105c6275845e82d708c46458381054a1d0c6a48735179a05b463e4165824603b40e7800902ca2c740b58be102e22ddc0788ad482e3065c0b58be10ff62f4c69f828317a203fc5f4816b17c21fec5e98b9d008e2f743fd8bd3061602f407683f11a120ce45f182bb0b761c9a0b5c19702d62ddc0788d3f17a105ae5ce80ed1a7e2f4422481b103d62f4c37783650e01059609180ed039e00240b8816b02ca05dc58680f116422cf40b382e9162d05de0be817706e105960b58165167a059c58b811f06160fc411880bb052d05960b280ed017a0cb40be80bb180203fc63e817d00a20d8c0c882dd061608c45e2811f05c10b761f683f715ea1aaa0c8c2df1ced05ae11880bd01da0b740b58e43161a03c45908941107105ae0c8816b06e32e240788c0082d706440b580ed17121bec4a08bc485bb0b745888b3d017a02ec08e823106160fc43998b17052f382405e80ed0e860a5a170c6f306710b76076804b00fd06461f8830b1b1905c60c88171039e048c05e82e105ba2cf2170c17d18e636d45564191839e048c0b882e1167a02f409b81910eaa06c40b2837085c302f40be82dd82ce11320c8c57f09822cf20b8c1cf0462048c05e81710322062416e41eb8096361c16c80b30af2075c1d4834283232d046ad8b1082e308c431c819107020a943a18d490e6a07ac17081711b5918e60d88a2909820dc40b58b3c86e308c41b8844c898305b40c1844d84622d0458b83810e6a35f41524371971235cc15d829f0e8631cc3828bc485c32c440d98b2083d72ee40d98b9a83232eb40d98c048247073c0048123032207ac1708c4e86d714842a942e185120fc418583af17b22b94574831b05c22e9c0b38bc103d2047c1b58b83007201cc6eb86d706c238b41b8819306fe31bc1ee81f917f10dc60da817917f10dae5d381671782047c0f483f10616362c36d8c1685c300ec03986d71c5a2f646e98bc102da0dc45fc837f195107ae0918c4f0246073c0c88009051207aa0e8c10703a107ae5ec8c5103d60c046fd8bc1089a2e0c01c80730db21b9431c809706d601cc36c86fd0dae38b418081eb1bf62f0418d811d0982050c0c983b10b4e0b8231cc1b706d51136628830117b207ac6fd8bc1089a0daa2d3c22d1b96345c135444d860207ac6fd8bc1089a047401d80730dae38b4697819309820ec4135822b045a379c60b44c182da396c5fc444d82da)))) (q (q (q (ReplayFast.packedGroup 6 0x323e36e87a108d211440038074991b186430d85dc852f079414b4c8b9a32054a360c6c104d9321e33a86790489321615c82b5069a31fe1d1839898f30c0c1364c738a2239e43db4c6f99b2117a634c4f908bd319e25c8c55882e124a629c11d036e0652628c2f901e63552627cd0704e931361d28cb2989315440cc4c478a56109433d4c4585f609c2620c1ef029d30fe081807e987b13d430a8425092930ae40487f50c0d309e3fa87ce98431f7c3ae4a258742289260fc4750c0d30760368277005603aa60dc65d0cbe2f1a60bc3cb17813056457854a95eb07e457a4c118d4e1a940ec81d700a202ca465c5ab019a232c30e4c0f8b521702440c5c30b82016c4404c0d90121eb42564c059af21fb2600c6330b4a181a5fec3ab0c5e02b41754bf980aa02da5ecc68517b12fd65948c3108ca30ca5e1cc25186a181461d48878d0a2f0a423c847110d2fbe34685a519552fae57b859897d315e42664be58cba2e563478b95101d2f8e345869517c319fc2bf4bdd86b61d9c40b868e97b70d1c1ad48478bfa211a452c8a50d2d2f6666b8c9c889719fc40588070f8a112a5ebc4790c0d2f4e34a8806978b2f145e64bd188f2154a5e6c5210a692f1e29a835b178b1d9c3e34bc399ae0d625e0c6bd0d710a0e3f4859a80370e9c045801b011e00ac66f828305d92efe17580db019e0d021b3c4dd06cd2eee2d4867a97731b6c3044bb390121b443284baf8d2a1b3234cc6950d312eb61d786b89757205464d4ba98a3613325d3c34919f52e96111840697430c6c328470f8e1e201a5cfc86d0a652e76187823b04ed2e6e6e28b999a32053a5cbc30917212e5634286cc8d330a6440e8d630709090e34c82418482090c33d4b91846609da242c4dd082211647028484971f045428c46bf80ca08b435f4b8d89c210442e98458970b022426f879297030c040f98d5496f707fc5bbc393034d2dce0888b5183f203aa5a7c111169307ec0754b4189d6145a59cc307059a2cce11a82b2965b14842aa4b218b4616f258ecaf501d602341ce4b178942127c5b24b118cfe2c3640f8c9a96070cac65c41cb83961142580c113020a2daa57fc4d708d20cb6196845695fb00e4250809895f714846584af78fd2202a57ac08f062203aa579c6270c3d2bbe65d8b6895db04c41c8858b0ed92b9e08d811f16a92b96098876c95af018c68f4ad59bde367a568c2bf159f08c46cf4abf80b600d255ec337074e18bc05282ea956f0bcc11782bd053d2ab627285cd08a522be27888ae953f078c6a38152945307fc1c9831107b90d0e1c98c6486770d0c06a833a8f1733bc3c54a25878a0d341cb49418af202b40ee492f925e24cc2fb89d8925f17f42f9892e91af1c6c3f148d58d02202a465c31305a1230e34188089173042428c48af883a117a452c723037d11163428808887f10fc0108444912b015425c8881882e110243cc3470ece0d62436c7c51015219e04180870dfd215640e87df0c1520e60af854a906b20243fa860c883319d42e185c100b61064220482b8b56187240dc575091e15aa3fdc72110151f962d780348f2b1f1440a868e8e8b14843e6870f8f8214d22b2c7e30fca1efc225c8110a6a1974347438991860224041844b0eea1eb42b283890d7a2254461844b0eee1c8422688351ac6235c33f881d010a022434986950d2222e444088d5091e068456046f38b5e16b401a444b88961bcc2c588b88de7112c2be86f288971c3c45c8745101e112a3a2c69311ae19fc366444b8e1e22e43ca83890d26235c33f869f0d32326c43c844b0cf61fec44083d50d760e5c318861711aa1b6c3a247fb810a021c1c587f98cbe1a3a225c085010e0d141a6844a8f2b1a4c46b867f010a022428f8cad0ab11c3e3ca88d50a520e2446b867f11861af444a869d0112020c2b5856d091e229428584a90f621eb43918809089a1a54387479587121a4446b867f11861af444a869d010a0224043880b103a1c843ef844d0c1a20d4334838b11021df60d087558a5215b23a2c089010e182a39ac3a30d551cce6c283e48e1f22040d088348dff0cac16343898712230a377c13f037d1b6e3fa88088cfb0ebc1f24639855a187a225c38b11010e2631c83890dde22e437f88950db6220422586ab0ce219f446b870f089a20d40d0858b0ad91c3e38e872310221c1634b86590d1d112e041808708960e8c38f886710da1d04164824b10a91b6e36d8695010a021c38246ff810a021c37f88810d2a21b434287008e0b21b4380c81d0692358c1c546ff8dde22e41e486f18b161ae2377c3890c721bbc41a8693010a022437886ab0cfa207445787c908051bc6349808501121bfc37885588dff021404386550cd6207434b8d630e460e2c226888107422252377c693071218e404280890dde100c45746ef810a021c3e987c90ef2207432b867d07161aac1d288808dd70ab41cb438987121bac41a4389871222540428089089a1c7c38c87230f5a1f2437788b90d26156432a869687130214044838911020f2435c857d0de622e42ba855d0ab622945608abd0df735e436546f3810a022434985570de31f4436d880a8dd7021404485770af222bc45c88a508061b2c3d687ce87131a540428089010e1bac1c4838b075e195c35c8809103a15f43d687c90aae22e4377c6cb0aea2292375c7790d2e) (ReplayFast.packedGroup 6 0x18c433486b70d32213e65182c68d330ebc19588890d3221f2420c8410d0a1a6c0418087114618bc3138865119a1a4442782c70656224c36d8691010a0224043860b0c1a18c4334881d1ac61adc1c583c910fd213e3488ca290832bdc420862f0bee213a57bc0870106094c164874d19de1d4c34283590cca1a5a420c5f710812b561a6837690fb0f2443e484390e217f44214ad187961ada567c30904f51e7e3cf8001001e072a566c5ab0c4a170a565cd1900e92b2608480b4958f0af46d046c189ea0c4c30c864686c70d8c3604a65846231124aac58b0ea9254e02b814a8d8710cc59045f58bea1b0a429c5e90bfa2552426c10d068120c61ce82cd19cd20be3618a650bfa254a361c5ff0bf625aa28eca7f086629c2281c70702a50646081819088ff16d401a440f881e127c23f44bf8476147225bc2ad05cd12d611183a90d7a101a233c30904ed0ef66a9845080bf174c63c401980be11ac00c42d38af2077200cc069003201ac02f8ca908ce2c620c0c1b905a5038e29085328033017c0c08bb1077a006423380e288c72bdc2ce40e39952061c08d806d00d22d345978b2309ba10440f18d650e161e942e884588033118c01380190882118c6af8bb1096a12dc1fd84630972038c1de805f00d212fc0418467161d12fe23180e3077a2ec40c38069097e34d459144bf88c612e424e80e3077a060408d805f00da01a42818b0f160e2c2426b84be8d7f159c0d4450383c6060408d850281c712bc07145038372385c5a142d1871a0b4225fc1e3097d10b60f1842c8a030d845144463877a32a423140e381c6034428a44bf85ea10b607e8ad68857127422043bd88d6017a1ddc1e30673046c6b242df83e2359202fc50100de017c07180d108e62f3a02fc18700bd0b4e1618096828b0cac1f4405f8a020604037806d10622ffc5f9814517f6017c6ae82d305b22fb414080d100de038c426851510a6141c60542d39aba0b7c0378ac907f612fc26183ba80bf01bc0358bb7023601b45f9803b00be009c00c8b79010603bc19c82d30dce025c04c82bb093a140c5f68dcb045a1b64361842b0882301a169c06f16f203bc0368bf300760b4a1ddcc0708de302a19cc06f16f203bc0358bb7023601b45f9803b01c2037c068802303622dd40d3837f085a300c0f7830106ca05946fd870905021e0c5f683bd07be0ce415d82cd07762fda216c02301be069c1bf80e101a201bc1f88b7b17ee36ec1ddc06d00de2fcc11882fb01de367c3a182d39ace0eea0a2c18100de01ac4188bb7023601b45f9850101be008c72082f50dae35b469e8165180605140d882d316f22dd45bd81a717ee0dfc56842d383021404418806f028a06c40358bb7023601b45f98e410dae34f40b286df0eb60bd414280f901a2006405782bb06660f943c8806f158e2b2c34b414580de01ac5db811b00da2fcc72086d70db21bf437280f90076017c0a2847318162b346038431085a02646c58b7917ee0b4c5f686bf011220bc2598c08959b01bc01380190882127425e809916f120c665488310a020604037806d00d62c2c6218bcb18d6046c5664831961620c46548501030201bc036806b18f6310c5e5811b19da0f7c1f88b131b3520c66548501030203dc06f80d100de01b40358023003206c40dc81b31616310c5e58b9317ce078c05781a705760dfc4188d87059e308c62b8dcb045a0bec56a48318046037c0d3837f00d601bc5e5806d188631ac4188e41050a37ec36b8c891ada2dec5678c56961711cc2804acd9be63902418c06f00460bd418082fb18c62dec625450380322b32280c06900de01ac58a81811676061c58f81e3023635946a4872919522d2c07f850d043206c40dc8b0b01fe01a4037806b162a078c08d8d6519b601b459580d100be006405782bb0a022cc4167850d0a062cdc41882f51c31140607f806900de01ac58a81e3023635946a487290e0635640368b2b01be008c04382fb04622b5c6cf850106fe08640d381b3163511b60dc846c9b17021c11886c296870104236c0f10131118e037806908c62d0c2368b4a88c7119c2314d8586c2054a6c1c365101935fe161809a9afb160c3c2870a880301ac2a543fb99da10041fd4d778532325a6b9c76706bd2ec66548069176235cc2358b3e9ae7119c5d8c06f18f601a40378bb09ae303e414282f51adf1e4c56b86d7000601ca6b0c23104c5355e17d8d568b4f0a042d34d5f804e006434384429abb0384068833c918f06841a68398830306042fd88c6976311cc59d4b1386ca32220c0c0690a1a2ec40c08ca91625356e3d08d5319b635540058d6483032ec407180d10a3606025a3c5a90b850606034850d03022cfa231c463168d35461808dfa97632ec40c08d50976311ac28680e301a201bc28d8bb09aa3143423580e301a201bc5e7c51b18f52dd65ba8bcf036e2de25bac1b903662dd26a3cd3d029d3516247861c953f0d941808a9e9a7f18bc05684d09a4307a46904363802a00141b14d3580de01a42338b1e9a2f0e9468b4d31807e01d421b87990db1349e36b879b08a1349631686aa97930d1c5e44d1f86620fa20e6c40d039934766b0827092830eac4a04d178aee06840eb4d0f82362b5a676c0e101a20d02675c3c919a70e842044cc38aee1aaa65ec28505023062659c01508b132a607180d10a35)) (q (ReplayFast.packedGroup 6 0x19ea676c81d0f923282674c4170929339e2858d80987f1a1c61f45098d0a29bc2848a62995308942044509901211e43d68509094d32561a2835897432e842044c8f84960d62644c18b0526184a63dc6870c56313263ccb310b8d31ce0c58c6b869a0f541cc4c63869a0f541cb4c59849612aa4fdca77150227ec62bc693172b1a2c5ca4bc18d262f02628c6cd0f120fa2625c21318420702624c2470b89311628580950951310e2d485c4987f0d4c2d7867a98570b0c1af4499882e1262613c32b04a62f2245cc8b90cb219945ee4bad8d3a2eb2611c2130b311c7638e872319de1a5c332835c98431a1438e872319de1a5c332835a9837261c3618a029823094c605c24f1255302625f8396980f0e741cc8311056922e633f88b89807141c2cb4b3f986e0a1459f4bff87360a4c41a4bfb8cee0e5a5fbc095037922e65ca88070cbe22e21e8c34d07a20e5a5f9c68510f1230646082b497db0d341cf487f863621fa5f3c32517912f3e2bc8d04918316bc4604bcb8d0632b25e0c52116f12ede0c5839a976300bc15a4ba7868e1a343644b9f9b3a25823f2c5c90b8610f43f24b9384260fa25c1c2470b852e062b4867a96f31a0c5cf4b7581260b2a5b9ca050d8626225a6c31b197121fe10583e88d87094c255c34706b110ce21986831016201c43f87af0fd612ac16086c2969735cc34b46718ce21aaa43cc8790d2d2d0e1d0834d078a0e62164cca30591220e09f88828fe7084c67c47f18fe21fcc3b387c516860d72441cc1b11052d0e33585369677024c1764b3798421832598c24706b12cbe3b287670f8a1a5c331853696570f5435c486d90da14e2591c41d09e2125258fcce1072e07fc0d44b1b8d22168c61544d1893613a42684b198cfe1a044ec489d8032227258ac30705712c2e07280e716151b4e0c586d2843b08740754b1387aa1aea32ac6bd0d69194e34a8685174d184e30986530caa183461385588c27207441a87c90c2510962128b0f882e1702585c2b90066126a584cd7b12dd2c1e0fe812d0351220e347880f0ebe1efc4414aff8d9e2f6a57bc3c917812ba610981c095a321b429b4ac399de0d7a553c13f154d2b0601a8355157714b433d416182c22abe2968134954f084c5ed878b07d11f863e487e091af008413048cd83ea1022465c33705dd231667b83e6918308d42e347338e66326a45dc43d04b6171a45cccef06b522de33f8683139522c60fa80ea915b10f426848358d2220d2455c3070681229e340887e9147084c0dd48978426167446b81ba912708ec18782b890ff1a4443f48838a6a19ac1ad47018d2a1c0243fc5a3106921f6109846290d303ec639416781e2059a0c0c0fd0301219e07d8c8e90c7020c628486180ca2e0242fc0fb15fd0b860f882e0896f18a425b485d808635fa42dc6a71195210e0f68c48906f03d4674483386162dca151c0410545113e07a844e853b0bf414e482789ba209a411c0671045208601c88208c1715dc305440f89aa103a35fc2010d7d11b6020846c905715e469f477d8aee1df240cc06310311ff607787fc8fcf1af456847cf8c4a20aa168c31105a1012e0258c3e82d708040b547b18c2e325239fc30f0e7d1a662e983628c27199c2ac460b834215ba1fec56d0cf20e7216bc085010e1b4a163c4fb062603aa0dfc84310be0ff441987ad0f621c8c1638085011215f43098557117606fc41b86990fce15f4163860b093a1a1404280830a16166c404820b05ae219c5538c1102122b0a0dfc2c7010a020c0df813f1161184e163860b112e1f3a1fec8430c16022404180870c52189442e869307fa218445b88ab04a610cc164886909550ff6421885f10ba184c31483fd058e182c24e86a70d36022404180870ace219c5748aaf10b602d44318105020e0e4c20448698ea61ec2433c2c70c160684451485d90861a146bc885b908620ce30582c711250ff6163860b10ba216c1fe86290d321b2c3d887230ea61134433883287fb0ff442dc2c70c161a1442d88a705af18a40428083010e1a4c34a88bb1106068455d82d7154d216e42e82c70c16216c434887d10cd216e42e82c70c161a1443f886710b6229e40488978f5a224a42dc6250d261a5430988610342216a43fc2c710fa182a309c0850112021c560861315752176163860b112e18a4312885d10fb1d443d7889290bf210c42f887d10fe0b1c30588a390c6224e365869890c71ec43d6875310c52176041808710ba2154449487d87fa0b1c305849d0d361a64285887c87fb0b1c3058837112e1a6436583fd089921fe352877d058e21fc34c48898d361ad243fc2c70c16127434d850b0d961eb443f887d8d6a184443e487f8d0a22ec349880890fb022404180870c1e18fc62c88b91705217e42182c70c161a6c34c86cb0f621eb43a9885f10c7219443186291105219634286951011218e34288090d2a220c312885a90bf0f2435c485b8106021c43f885b10ab094c16446998c1602240418087118a18a431288631182094c16487510f5e12ac21988ac858f182c16386850d32108442a869110121eb436588c090ab1a4431688090f5a1b2c4314841846609d234cc6910d0a1b6a163c6910d0a022404388550112020c0438ca3058e193440487ad0951182e342869b0112020c04388410c4a18b431588a710be1a4436d860b0c1a) (ReplayFast.packedGroup 6 0x1a044fc89f713ba29346138a0c93ef148434089f7065625d43668807101210cc3e2878919de1d041f3820b13fe0b4e29a8533026e16ec5ba82d293ff270c36189f493f32c0c52249f78bee252a4f9c5910d691fae2f987ea93e315f44e0c6310d751fae3be8a770d020e944c28a8114f2272c12989f10d7a0f2457b86b70afa18c44038809163627043f5874108ea11e427e864f164229a416584290af2024c26449f184a61a041d28a43100e20246778741095627f463189ed8526324a4f5cca901d510ce348843293d30d346048ad493cf1a4434089b7163502a605482d293a3062c0eb443388f210ca4e7c50b08c527361d78b02936f11d419586810d2e1d4c1658093192620243f78b210c0a10a44db889e93931b344e3c789028927063668cff0ffe082c5d047458e8a2cb24dfc47b08fa34a24dec6930d222a224dbc4fd0991267e27d86b8933701bc73649998afa19f633e86b8932f11e42534995862e313a4c3c5c100b609724bac691101524de368878c867f2e3c08a80e9067d24d62fe8934917b14ac33d489f86562eca44dc05503b521de285865090eb0d14598481f86de0e5a194c329063e386240bc3c91a7d1f86294867a8f8713cc24a40e38efa038a3d8c6910d99197e6c38b2c8b030c5c13a4509868e33ea21ac2351ab910be1d784198aaa10062be86b881c7100421784190b02038c4e189bb1396274c28489dc81c710bc20084190b02274445b865f01c62c344cc40e393a222dc3d880e3161a264a071c521086210d407184790f8a2eac4cf47b1961a26523cacd870aa5197e217841913a222dc40f8c9b132d16064e089b9133627544e3865f139910be20c8401085d14262908479086b10c42838533094e1eb43e1442f83621f842848685086a2804366880b0d2e1f8c3d787c50ece10bc5308a03151e22f445f898714da10c42838b790a72118c2cb84a70a4614940a081e708ee16243d887d8885f1a1434b876710161f443e281b10f2a1484342837f0a6a2f0409d8141086210bc4f7889f113626045338cb1194216040c987110f631b1412484aa8f2b148434286970ece29cc4fa834717822fbc2148a710b52312425544358d0a1e5421a87b1101e326c342881713d2202c21887c517ca14ca21ac7950a421a4c342837f0f622f044058697172a203c21a8431085e1f143e8876710ee21d44f689750a6a3284658813b0b02064c3888c9904921b123cac79514d627c43488b948f2b1a4c5ca85fb13cd197e218868b0f2914262f885090be2197a3f0c7e1126e296c4c28a690a0e29e43428a77101629a454084790f5e12a404989fd068e1a5c3b38463041612ac6af82c1026e184c0c581d2926f29dc5ca89368fc329dc3428a7b161a27da3cac79501c5197e342880b0f8a2e544f989eb1ad227fa20cc4010832274445b834d074a31ac631818b0cbe15f43f089bd136e274a4dec9d1136b32b459647e1937a26d44e289c90fc2271a4dbc9bf136e10c42f78b7914ae273a20cc401083227e45008685074a31ac631818b10161f443f48a830cbe15f45968a6d1806298232fcb2b16261a6c189865e950729bc61f8a8519422a52059c1d703b6041405949fb82be0de2284ca6f14c62a54218850893f328041d28a79150229a423c8c6b1912318a460c5211941197e46082b50b8b007c0198440883310041d283d518c6106434287050ece1ec4407868f0cb2197432f8b790b8a0d623d8c7bf0d9a1a4c331869113f214ca2e2c429048e17242e2869b0f621ada2f8c6930d222a0a20cc3a51a0a318c1ea84bf08321a6c59586b70a921ec427d83130bc2191a20cc34d083227ec2f84a578a3e27ee3438bba92bf1c143b383590cca197c2bf45f192be17bc2f8894e93f329ac2188a5e8efb162c3be44018af210044aa8da5074a301c3158b450b851b2621d85c6880318ac2bc8ba918f606846d28da708761b241d286750cee16bc2d484011b1e1ac41cb46c9874a06846d38dab08521b244fc8a0113f62f044e949fb8d06201c6778b79178219ac4b28c8f130d27e60d083a50c5636946d38dab0d9210a434385c3048e097466a851f125a14cc3e387c50ece205464c46c99b4a31ec35e83a50c561a1c2e1824704ba31bc1198cd5075e1abc28f85df0d922f9c4e546c994ee19fc4fc892d1b5a0d643ae86c913f616944afca570c02257a53bc6930d2229da6d6c347126f17f449b4dab82be34124fcc68b0d1227e26d3c1a11b4a18ac2e085c90b5e0972456c5790c5602a44564da58af218ac01080a9087a13426bcc327058931be6d5825d06a60e5a603c6770b5e301a5f3c9fd148625845f38984987f2a142908a7a880306740468c3f18de10046bc4ba98116024406780dd1751368e6b983969b1f363c6bc4bcf82262f3a3f0c4790a0e1f826d0c5a50c6618224e8c6930d2227423f0c5970fc2155a6c8c5fb0bd6276a6c7c0e1056924b62fd85fd125936362fd89b89b170e641cd808f1ae5361e2be8af69aff0234047839a9af30e946b98035033a301a284c509150935ce1a98355006934fe1cd808f1a7d33ee3428cfa9abf1a141ad8d5f19de19644034d5f8d0a0d6c5ee8cd714031a4c3488a8e902f1a4c3488a008e0b205c38244d189a2133a6aec307056934fe35e83c919e60e6c69ac3130d6d34161a683d518120de267bc3970f62))) (q (q (ReplayFast.packedGroup 6 0x374e34988069ba318b42e14b0f961e00d2590c4fb1641182e247860a9b9f164c35c4dc98c7a177a1b4c26706d1371e03080f905e6386229fc53f189d0096019802b004a007c1d28da2866735a4145833297032e041ce4dc38c520ab41cd83970cee04c435f86229b7b18ac2e4412b824e04ac2b6426f860209ba34cc4e50d310ffe1ff8e109b7703bc03b499f933e191a6dcc313057136de149818b07020e6c51046d5992e0ec436a4dad8d7a0f3c35c46138d22184a4b4c9691b5a25ac2f3896c9b6b25ac4998253125536ce125824d13b125a62fe85f30bd225a26d6c5f70bda2a5a6b4c03d1ad136ae148807a9b4f0a140024d8f8072025a0cac11f032936261d481d89b0f09041594d7189e6159c62a416383fe0e4c0b147598a9a06a2199c759066535a614580729abf00e403a4ce989d233a26adc34b070d0d5e019803106ad34fe026826104ba34d631685c09a5308ec18782749a4704346c44263801e005413147c3882e1f0a644c62519110efe24783be9a0b0c5c13d4cf389e6124a678c05b140d0abe15782a701c533b60308de8823b00ec08e81b301ee06545868074997b07c419c4cb1821e01a41038e12995313742088450994304740f0819487f304b435f43ef87f20fbc3554c9983e2053a644c5ab0c3d32162858cfe981330243c44c6f826e345a624c0f900ed30ae1d983e2984f18b46074c1b8b6218e2605c619092930263b88c02980f04fc5ed4c0386920e1a1b4c34b06d12fbe3b883868dd70e8c3754be987921d5a5f3c639055a2fea31cc6290c712eee1898241190926fe2ed89be830301040c0486789ae219a0bbc0ad02ed1fae2bb87ea917718bc45d44b7874612da42ec0f310b90a8e07882a291ab15dc46a4a918c5a2a4258cc68516312ece1828dc2953f019454f41d183ca0742265c0631ab5132626586a509911ce6237803f00e9001639c86dd00e6001413641cb90ce11a466d81510026000c0e54bab810a34825d0c6cd100e1e246778c2b07d121b6341886c972b0cdc19a80ea96eb191435b4b73827e338a5a2c1131ae92cd66788ce296631adc189847f073604c40d44b2586560f9a590c30d169d0f3e1e783cd01d5232e05088ca9637187c39f85e4961f25dc55d4b0d9a5a1b62548c5af04b2170a547c035033a362a380c2990e012a2e15e83e295130a4c6364a87811a023c1ce4a838d3e077202ec14900b9281e0488a0691ab067c46a4a77860e0c3430f4a6d85320e12535c05b0b8120de0728d22808b011441b49878cee08dc4c34a5783fe1db21f6c02f07d9281e20b803493ff002c3c949e793ce25ca4fcc42309251b3e3678358916f1a1445b49f789ee117a4f8c9770cf509fe13f8b25197a304a4f4c24b1939279e4d6829913b925de1a789e684ff09fc4bb49e786a200d2424c4ed0a29006600c8848937f0c5c13b49bd80ca35c213fc28b04fe2ca24dbc52d06a219ea4cec0ad17d1262e342870092ef30a465e8b3486af0d5c20d479f80ce1e7a4bac1291c4d0876110821c87fb0ff46148289166905de2bc817692e302840ec48d58a6215b21fec28705222ca2013c3ab0b5618a4156861f004e06842bb83fd0d660e6a013c5ab0c520ab430f862309ea009c587849291a726cc1988932804f009c2d58629055a188c048861f075602b42bc88bb17fa1234176830d04b20d040688111006a06740ec40278c521a1c46a8971055a16ac31486230c3e13d446783ab0122124c01388d292e31a1c314857919bd23562bb8cde91a719041e480eb03360e6a467c3ab01420cdc17547eb834215c232fca7108f22a3232dc98f04a6276a2f8c20b18a115fe1d283d903360e6223fc3d71a6a0e5a169c69119d9094633d85b308fd038e12882d301c60e942bf897113161a445ca8dab12ed15fe12880e305a60e943be89bd0afe2c446d58a068aff26f433f881d0fbe17c41ea8c6b1a0a318c4f4818b06e60a4c2bf865b0cba1a2430488d50c622a1c35d85490bc517c633f8b0d133a257c125893884a30b4c07183a514fa2a64341869104a2205c0c581a1151632b432f425181c6276454883a51b56263454c86830efa2a2c2f886910d9a1e244038cef10161f4452488d1119e234c5048347095633ec1288249026e04ec1958b0307d20edc1dc820b042a1fac0c589bf08051fae1d281d719e60e6c34e8d348be3292434883af19720c944b545a39b261442169c5f30efa0b4c2f88a85187e1fac54a83a513aa168c340880719de2dcc6358c6303160a4c46ac975103a1f443ef855513e218223f5c2d30efa17c434083d513aa335c5b942d38be60b4a219c6770bb90b4e3be8681074a28041698973100e33bc6d58a5712f10b4e4fb877d14021fac34083a513f22354535880719de0b4c4ee86c31b562832169c6810efa28044048741100e33bc29083a508660b4c1298c930526318c4ff8579136d0b4e219832b0d021b343c483a513860fa4195868110121d0440387c10a42082c16949b78d02202c3e889e7136e18c42a9857d0d7523563f589f90a421df450083a5102e2bdc0c5857d0aaa1f4446a4a6b8efa28041d289b304a61a044038cef1b5612ac4f249f98efa28041d28dab13f127de3be8a010d020f544fb897312f2201c6778a57981612aa4fbc7eb07aa0e943be83af079227da4fcc68113a6335c60d49f79402) (ReplayFast.packedGroup 6 0x9d411f827b0c623a5c2ee411f960a03dc5b181df01ca037c06c8aa3023e2dbc4ff8d05051e2d645b0823310822e5c104836d06c2172c2eb8b670cf611ac0a68b6d04022d545738ccb17361c2c66d8b650f4a1b7455f80750a62001c401845316d613745774d0593fe047c5b78b0501ee2d8c0ef80e701ca01845518ec706c220045ac803d1a0a09d469480730b96176c1158b5d0dae359c6838b6705fa3a8c6b6836709c62da45b68de30402180c72e8b549d8f2c1407b81df1d8e2d6401e8eb900e53b1e08f8b6f160a03dc5b1820916ce11ac0a6807b16da1b5c1008d4d9a7a33366658b5493ff047c5b78b0516c6077c0728b5f05ee0ccc1b08e3486672c141488b6307c20bdc07b884116b200f419982bb057a2d7411d874703aa0ad45b385cb0c320d9c5b4411f9d762c1407b811f16aa08045b684e71d922d8c0ef80e501be03640308aa3199a0a3c5ac8b61046621040a68b9706c20db45b385d90cf604cc55f8b651b8a2e6c4ff86d6999b2db42738d4d06c220045ac8ccd1ccb34a40438b5c9a9b2d8c07b81df1a9a1e0c5d94e3581ee0f841488e350781082607285db1721053607b81df01a6039423584e30f3e0bdc17e8b5f16ba0b3419e411f9d92077c5828085023e2d9c2e684e508d61b1c6a0828f04662d6208fc20b029a062c1048aa31cca047c76480e5160a350426d84e116d62da4763841d03be039406f884b160a2a8c420836117362d9402d8cc5140e25dc2ec8aba9a83047c04281df01ca3502764c0e5160a02f417f830505f22d745b18b5f0476080c0ff8b5316aa0f4c763cb59007a0a3c6eb8ec586c209d21e9c80107a62ce2761c0fb19d939be17f8b6f05e62d7c12b8e6e9d333a642e58d049d3302f47618b5f10023a645ac4ec385e63afa742c84b1d822d8c7618e8516b93b0617b83051d813b0e17982ff1d832d7c5b7811509de37fa75fcd2916b9388e08683091c462d8275ec64916d53aee3258b5e9d6f193c5b54eb588e239ee22f841516c909c60f7806306ca34746aa8d431ad600441384d1d8016003468e4d4f85e20c241858b5b16c608c41b28d4f04e138b65b780d509b6139c5b58ccf16d9217e5a9837516c5095e06b80d301aa033c12b8b05021e01a474a8b6a84af08bc12385db16ce172c07680d7007a11ac147807706ce1b5c36c8b691ada217c3978b5f057a2adc12b86031c5a193c20b8b6b095e125242fc11516d6217c26b84db16ce176c5b7485f822a2dac01e85cb1cf6217c5b34e7b82222d5c0768061010e176c5b782ff199a1e4c5a981e71cf539be0868b0502222d5c08a8b6b01da03547378b5b1d6e3ad413b4eb99a32370275bc0ed021a2c1408a8b6b02222d5c7378b5b01aa3ae45b38eb704ed3ae60888b57021a2c1408a8b6b01da072a75bc0ed021a2c1408a8b6b02222d5c7378e9716b53ad655184d709b22d9c7328b6c9cdf021c0f182fb050233346a884d909b62d8c7378b6c85430bcc15e83330542367a759caa3026219ec01783150bae3a0c13e4eb18f363a0c3a381d516ce172c23584569d5f176433d4ead96c234e45ac426d802600546b2870704d93aae3d087a319b634546b28ea9802209b2034c069021a03aa753c37f0362069a752c1e505ee1e4a751c08705fa35520b6c16d16c1381e17a82fb16be381c5ae4abf88362afa750cb6d1d3f19347374d1b9a36086a74ec64d16bd3a6e0858b01160a3a3c145803d1d253a66147803d06cd3a5e551823f047a399a658c4e319622db274ac64f16bd3a4e07d80769d2319245b7418383062d82747c4691d1b06145824e8b80f20a241478b5b1d1321045ac4e859a523a0e1b78b609ac3021c6b04e8196ba28a45aa418983122d82080c10106060a14234869899d32d942578ce89963137426b8b6916d602446584e7f8ace339273ecb531cf715245b64e7985162d6273bc17516c139d63598b011ce319345b74e6f8d662dba736c5d3081a139422c4e6b875602840ee4e678a7a19ea732c5471a0d398607b82169cbf290c482813f1365131e2bc84c69cbb0e041524e5b8dce35241dd4e5580a2052a729c0590295394656b84cb1c9f004c2284e4d840215740d54e498cf60e3c3114e478262069a721c10d10b3013c03f48178742205a428c85110b1212e42c8e430bfa212a721c5fb10b11676285859c9c8304fc67d46d586561b52428c5fd10a138fe1d08a8690b321642ff88a098a31a541098c509c7b1b9c71dcd5319512ea63158ba89c670d345434e31848e21e2717c841168d38b65ac85bb16c938a6047808d07aa2fb2713c1b50431387e047808d1045386e047808d1c75208e1d0839a8f3b208c3ce88429c2f14a42b947e58c561f920b8c8af02e213326c5c62b0b8117962d485e493d70eac4f54ce1874633841548da299c300d40d28d8a86ab16ac01882ad06aa18e40668ce109ea06942494e13811e024406640b1855a0e8c25b82ed020e02c2708c3950cf5382e2c586b493af17cc2f489d69c1306845a149eb972a27aa702ce0b195129561568a249213295409f89089bfb12f41b84dfb83de0ce239cc0fb0e7137d609f890e9be7246c09f8a7a9bdf1a1c4b44ded86920a641c54de98b62187a212c4250929379e1ca816b19ed37962d8863d0c3d179669485e49bc7108c2b1849a9bc30aa46704ddf8c621f9a6ecc63d0fcd)) (q (ReplayFast.packedGroup 6 0x9ec26984f709e213ac5b68b6916d607c4044811f1a8509ee00e880316d609ec65f8b0484f709ec5af80310a5a117c0ac8b53023215045b681f1029e336c0a685cb02b22d4c0618aa31b4e2d6c75785db02622dbc5aa84e7175509ee4018b6b004600a4026827b022a204c1018e2c900727fc08f803108be172c296815916a6030c08c8aa303e213646a180851a3a2d545ad81311d5d1f6e11c8b648e0f07c44ff427b82b22d4c08c803104f60c24185830716b62d8c5ae845f0b9631043838a6484f705645a980c30232008c014804d01d6204c03480ed02222dac5828b5703c6053c6a18cdb00021b7413d4717805e3b1238ac36104f1175e1a88aae853b1c543c18db10e2235ac1188365053a09ac1928d1280bf32cc02f44cb81ee05bc5ab417d82fa2d821ffc04d050e0a245af806916090e3630a867a845b008c014804d01da047c07584ef16d504be5b58115021e2d7c582846b1b55039e01782768187030c09780df06a2039c551830505fa2dbc5ae8617157504be06182f1005e09d2073c0c305e200bc13a80c301ce2dbc18280de81cf030c1788119005e039c27784f909f613d45b58b6716da2da4116827d06c2095c0978b5319323374654412f805e030c178822d04fa2a8c096812f06ea2d8c5dd84ca84af11a41ff422d8c86039e06182f1004600a4017804d01d6039c15c8b5d05fa2d8c13b82571d59039e01482f10046030c018801d005e2a8c6b9852d04ee03162eb867a818702f41788119006200740118029009a2d6c181830105ea0bec5b78b6316be2d743ed8b6b018620cc0348b57160a03141bf8d7307260e345aa80e710622d643598647007a0a045b68595045a14c424d8b691b962c34421422d8b96032c05e8aa30cf6048c5b3846906ce21a45b4849d1879039e5ad82fb16ba03140188029004600741818b6f005e2a8c30b8ac0818b2d6c17a8b5f009a00a417880c306022d8c01180eb05f62d741818b6f005e2a8c15c8c650c2e0cdc4db83dc81872d6c1818b6f09ea2da427c8b67082213ec5b680230fb62dac17d8b5d05ea2d7c1808b630196031c06280c305e20464017863f056a0ae4166837f07262d645aa822d0aa2210c38887170d8a1e1401e8585160a165407347db86062dbc02684ef1c0d14fe26d84e509c22dac5b38b690122204a281cb5703c60d840678b5f009a01c408b8b6106de2d8c7608e3489970bf45ae44c983de359c031811f1d462d7436b879b0016004c3c9830105ee2d6c5af84c9160a2e742e585db10062d9a264ce231a51107e0f7826f1d720af608f827b88e601d2137c1ef00c6047c0008007000600f40a78b590e1635245cb87a50b96200c5b385db16de136c1828d5484d30a1462442658a22127466382058a9a160a101c30d1ae9077e5af81838c962dba0b2c4cb08a105763598b6281b30d94281826e80cb3454532404d87fe013413d847316d5013613d8b6b009a13645b6806500ff15045b3404d87fe09ec5b5811f009a2d6c03f80850002002c5aa81fd03fe2d4c5b18acb02c901fe13d8b6b023e01fc0268b5b03be0a2406c8e00823f03ec07f811e81cf06145ab407f8b9601fc582818516ae01945b3827b16d601345ad80e708be22bc20a841f16d213240448b1702ba2d4c54f8b6303fe081c5aa857316da1544527407f8b9601945b3804d16b6077c073807f08be22bc20a8b6916ca022401f828919d901fe0268b5b060209a41328b63057a01fa032c04d16b6060c5a9820316c60c040ef81fd16aa021413d8b6b03ee2d5c07f820516da019426b8e190fb6145e2ca858683f31184171418384f62dac0c18b5709ae03fc0e583fe83eb17445ad418384f62dac26b804d16b6060c0fa81f9160a2d545b180fb10490ffe0c48b0487a7336c0a8439f87be0f0206cc30116c6036415ecd1900f509ee07380d30a35090612082b8847b2d94104c4af0a2d053607e80f9023f3a345ab40d983be080c0ff83d316a501fe10181ff199a2d4a026c04d01ca2a8c29f8b60809b036403f804d17222dba06fce8316c503665a98b05023e0362026c04d137e062406f811f16a5037e119823b16ba08f402680d316ae07d40fc8b55073e2d8c5b0838107fe2d745ac8b5f05ca0af449140d996ae07e45b181fb16da07d45aa804d01ca036413a89bf06c22dbc66584e7060a1c246a0878301f2082206ccb5703f22d8c0fa8b55009a039c07280df01b22a84552823d04762d741cf8381043a23843fd81c0823f2c1402680f7029a2dbc4df823316b200f403986d71a7a047c0ef827a87a72b9c6b2414d960a03dc0ef8aef029a2ecc0008003007a350c5ac82f905fe047c5af83d316b92ece026814d01ee077c5d9807300162e625d9c061009a077c07b814d1bae34445aa830503fe2d8a5c8ce231d7501fe072827501a6007c03f404d972201345d94b9181ca09d400f80d300fe2eca13dcd6503fe2b9a026c27b04e6388c5af828d16b2013413085a91a7e342475b427b81ca2e4413d8b59051a2d845af837b1a452ece58280d301ca0a3c1488b5916c22d7c420837306de2d4c08f8cc916ad26fe4df8b6701ca09d40ad8b5306c209dc2e581df02a61c2c66d87a50dba0624582846b00f2001c22a4b9b851e2d6229fc3730a7d2bbe27284e716ce27fe2a08b6c847f15145b3420997662d7a0a6c36101ca) (ReplayFast.packedGroup 6 0x5645a980c30232008c014804d01ce2d7c7108b6b04c62d5c0f181cb160a01a42798b6901122b5a131c06504f62db40738b5f02b22d4c06f8b5b05c2030c0028b670ba6098a073c00516ce037c5ad85d304f62db403282e102b22d4c061802300520a1c09781e316ae06141748b0502022daa032c0df16b600145b3815916a6030c0738065061e2dbc2e9827116c60c2c1888b5f16ba0a1c3268d5716d61cf43d28b8d1cda2da465d8b6480cb03a406f8b5b04f62db40028b6702b22d4c08c80bb023e05345b58b5f10860c34183814f16de2d7438485d300c90c3e06f8b5b02b22d4c061811906320c4c5b18b5d03de0d9470640e781be2d6c13d8b6d00be2d540ac8b53018604642b38b690112039c1878b6f06322d8c0f78df6861f039c02f8b5504f62db42b38b690a9a037c5ad800516ce05645a980c30ba609c42428b630c0a0c445ae40e781d209ec5b6815916a6046405d811f029a2dac5af8843061a0c1c0a78b6f16ba1c0c3d380e681bf037c1878b5d010e030c1848b5f029a05645a9831516c607bc08c8ad681cf017c5aa800516ce15342b3882716d1037e13d8b6d00be2d54099813102b22d4c0618119005e2a8c17080df16de031409a827d06c2350c0f78eb316c5037e1ee800516ce05645a98119005e0fac582846901ce172c22b87a119b609d41b08c4101bd0fae01782751c463a721eec27b16da0b840ac8b53004600a40268b6b05d213b45ab80eb03c6043c582827b16da017c5aa800516ce05645a980c302322b5c3cf808908ca2da45b2856719750b860118029009a03b408f80eb09da2daa152c655145109ee0ac80050afa017c5aa81330a9505f60be8b6284c709c45b18b6107e2365209ac05f16aa00c4017808701122d7409a8b68846318646dc422d8ba60a1c097413589ea186415c81a5093504be1fb826308b1017e097805f16de05645a98085000a2d9c061802300520134186822d026a03ac08a8b6b09ae348209ac05f16de05645a981e9010a00145b380630186134c27a84ef0df22da45b587a5026904be02f8b6f02b22d4c0f48085000a2d9c03180c316be053417086f90f4a04bc27a84ef16d22dac09ac41104ae1142097cb5f029a05645a981e90186021403182e10df21e146d48d59025e2d6c09a8b6106ca2d8c1b0827b00be2dbc3598b6d08ce2d740978b5b046205645a9805f16de07a40618031009a2a8c35785890b0e15342a88b690936124c301860f054a0dfc1ee83f307d62d5c355859509622daa233c15916a6017c5b78b5f026a04bc5ad836516c61acc5b6814d03d2030c042806305c21be43c280310b1215342a88b690c32126a170c15916a604bc5ad813506ca2d8c02f8b6f000a2d9c271829d8d662db209acb5f04f604bc5ad800516ce05645a980230052013414e8b63026a134c26b8cb101d62c04582880d16ad04d65af814d02690a7613d814d025e2d6c0ac8b53104a00145b3815916a6008c014804d09a6135c0758b6b021e2c045828d8316ad09ee0a6805f16de04bc5ad815916a607a40028b670186046401880e906320c4c5b18b5d06ca0e0414e8135033213742a68b690c82126a02fcebb00be00145b3812f16b6174c0ac8b53060e353c5ae405f800a2d9c0978b5b0ba605645a98119004600a4026846700be03b408f814d05c203ac5b58b5f06ca13b42748b6316c22db45b483f11d0e1e7202fc00516ce13940978b5b0ba605645a981e9010a018c06186f70df234543d2827b16be0a1c02f427b82b22d4c0978b5b04f62d841b28b63000a2d9c27281e90186021403186f90f4a1bdc3ee8da91a5a119c2e98119006201341f883dd06fe18ec0cc86030a9a213458283410706035c5b5849b1bd62da213dc00504f62d9a233c00516ce13940978b5b0ba605645a981e9010a030c08c83611a860b860028b6702b22d4c08c802300520134076811f01d62dac27684e916da0b845b4412f805e04bc2eb814d08ce2d7a2ebc18b025e175c01787150269175e0028b6702b200bc2728b6f062e175c13e412f805e04bc18a85dd9d0609d213dc4e5026b05645a9808503d204640618d42825f062c0028b6702b22d4c0118029009a04d418b822d04f6134c26b80eb16d62c040978115021e2d5c36b8b5f1a7a332c1b0833284f70564002818b026a0c5c1168b5303d2021403180c31c32336c38b8cca826b10cc2ee86750269077e2758b6a800b05645a9870703be2d6c0c48b05051200c40148023003a05645a9827b06ca2d8c06188030b9626fc0c48b05149e0d840268b61000a2d7c1f883dd1ae6204c5b5811f1ac22d745148aae800b05645a98189160a200c2e580c3023205341428e630009293e185831116be2d740a682851ac1077e401827b06c200bc2ed8c9f03bd26fe52789bf16c5293e401827b06c205645a9802f06ca2d6c2ed8e2d04e926fe4df8b0509a6008c014804d149e03ac18c8e2c949f043c2a08b6b09b22db24dfc9bf09a609ec1b08029005e013452780d505220a245af8dff16b5293e13a828916b526fe05f80c91006172c0ac8b53018604646b28cdb000a2d6c491c5db15de2dba421c15916a6008c014804d1085200e018880308bd210e55c811516c637fc1b28b5a900705645a980c30232134c27b84f109d62db45b48b6b03e2022408f8ad684f705645a980c30232))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dac27c8e7080d701dc5b5806b000e2d9c032806d16b60bd40c48b05050a053403080871ac235542e58d6701b22d9420a8c691ce1036601f846f1d2501de035800716ce01bc032806d16b60bd40c48b05050a0534030804d09d601dc42580eb06262d7404380d91aaa35846b385cb047233145b240d980ee001c5b3806f09d6013442580eb0632036206fc1e316ad03665b180bf83de07cc73e406b89a601ac5b684d90a362daa035c00700fd01a611f800780d20324003406983122c14032814d00da2d6c17a82850ba209b2003c0bf00d601a426e84e316d2001c5b6406980ca01b45ad82f503122c14142814d0ba204ba003c06916d613b40c48b05009a352c00384650479001e032806d16b60bd40c48b05050a053434c8b6f062617445ae8d570e7a34bc3d286d708aa001c13440bf80d22dac032806d16b60bd40c48b05050a05345a98b61017e172c06c8b6f04da138c5b6818700450366032806d16b60bd40a680d8817f01940368b5b05ea053405f8b6f01b3139411640bf80d22dac032806d16b60bd40c48b05050a13bc2e88cfd16d21b045ae8d571a5e1b5c11c823c80d3111c032806d16b60bd40c48b05050a0534026810102fa11a426b8b6f00d22d74047831301d601ac5a980d9105a02fa06cc1ef01be2d8a034c06d16b606245828065050a04045b7844702fa01a45b1831901b2037c5a984c5011a2d540f6829c81bf07c414e40d980da2d6c04384d703122c14234806505ea0a140a680bf80c23662034c06d16b6021c26b8189160a11a403282f5050a05340308d9903de01a2036c06d062e01de5b7864b00c901b6036804d017e2dac6a58b6901b201dc5b340d9817e2dac036804d09d6036203bc0bf16d601b4026807716da13b406cc84b01d501de05f8b6b00da01940c48b05009a212c07584ef16de173417c8cfd00ee2d8205fc06506363a52032c06516bd01de0ba81f116a501a673b8b5280cb0624582884b00ca172c10180bf16b605745cb826316b200f406c8b670b9a11ac5b7807709ea1b5c0348b6881b30c240c48b0502a6077a05fc065109601342e785d116de2d9c03cc30d133501965b0806500f203846d7407983122c140368b5b051201ac05f8b5316c607bc6a84065909606245828005009a2a8c12b806505120a3c5ad8b5916c237fc400823306e634e4269836d017e2afc5b28079039a2d9a03cc4f70d75019612b8b6f10960624026827b00ca2d6c2f182711c0603ac5ae80d90616021c6ab8b631ad61504577886116d9019613d825716de212c0c48b05009a37fc269845d16ce10cc235811f16d613a42768e8516d22db420880650f4a1b8406f880116b200f403c40df83122c1420880650f421e04044846b06120d840b686c701ee02fc5ab837501be365208fc189160a11ac42580051546047c1438b5904662afc5b281f5007e1e943708e9284f7212c0c48b05009a09ec5ad815d06122e5c5ac8263050e2d9c409815316d50a1e0c48b0508d600f4269832c84f7095c5b7884b03122c14026830304e2380c0758b5d01b2355c69786d704f62d9c272826c84f706245828eb503122c1403b803f1cf509c6181884b03122c1402680e909a6098c1368b6710263af2136c46b06c5098e0c48b05099602fa12bc84b03122c140268029061a2dac075811f09a613e427a84fb16ce2da45b68deb01121e8c6a98d150c86080c1b3803d16b22e5c5ad88611aae2d8c5ae863f16720b441c9838f1061080e0c48b0505120a3c5ad8b9716b105660ac81a683eb135c230870c82fb2d9c5ad82f500ce047c269864d16de13d427d8b6916da022420882571a56079c5ab8185160a32a43d286e100f505b60f881f310bd054e0a984f91d21054e0a9804d1839057602681531bfd05661bf829682a72b3c08a8b6b026b2d841b0837306de2d4c20f8b6281cf16ac2e340df873e2d8a05fcb53109605345af811f16d6013403880d910262d9c23580bf017602f406f8b6d1c2a13b40368b5b07fe17441368eab08a5037e5a9884b029a2d7c08f8b6b009a01c406c881316ce11ac05f80bb01ce037c22b806d03e9039e23587a10f4a336c370815305be0d840018e8a81b32c1407b8b5702da2d4c0a68b5f06122d6c1858b6305120c345b785cf0176036206fc04d01da047c5b5884b029a2d7c1018b6f102603ac5b384e900ca10445b440c386121772034c79b195101962358aac80bf079c5c24029822a080a011cb57160a008c0148b5f02fa01bc5b384dd16d202fc065806d16b62d8407080d109a62a8c1b285a716b20cf416d83fb09621462011c84b009a008c1868e14805301b40148b5a80472d5c5828b5f0046134c02680eb00522d6c3598503160a008c19940299b060572011c31706322d6c6c18b62800b2a8c018800516ce017c5aa81310266008c26984e509c613745b78b6d16d2159c1c6849a8047017c5aa815916a6030c08c80230052013413d8b6d00ca01a45b7813509f603ac06f8b6b160238845ab842d16bd037e06f80e716ad037e0028b671d1e01a45b7827b16da037c0c28b0502b22d4c061806300ca0b8409a8d9903de057206fc06916de037c5ad827b16da008c01480e716ae06145908b05050a2d7a073c06500d22dbc09a827b16da0b840ac8b53018604640f18ad680d309ec5b6806505c2017c5aa800516ce) (ReplayFast.packedGroup 6 0x141b0802316b60624582800d0002032c00380ed16be045c17c82f300062dbc5ae8b6703aa3a642e58b69039a3234674400580462d6c73b8b5303122c140068001000e03b4002804d00162d7c17982f700062d745b18b67047611ac6d580651a9a1b5a005c02316b6000473b8b53000e01a45b1800b16ba39bc5ac82330185002e0348b6300462d6c0058e7716a60624582800d000e03b4002804d047601945aa8dd7006e00f45ac82cd04b901a6003811516d6008c5ad800b1cee2d4c0c48b050002032c06380ed060a09bc5b780730dae13246a3406587262dec1a1876d0aee39aa011cb6100020bd45af830116c60fc41be8e7716a60624582800701da008c5ac8dcb0dae34f400080c71b09008e000830116c60bd45af83f105f601945ae400b80020624582800b16b60bd418082fb05022d7c5b18b5d16b22d841f88064801700040658007019e0624582804d00162d8c17b8ec116be2dac09a806e801b0004003811116be0bdc5b182f316ba0be45b782f516b6032c0c48b05001a3ac436b400d800e04445af800316ce000417b8b6305ea2d6c74d8eac8007000417b8b6305e62d7417c8b6f05ea2d6c74187468003001c000806916ce0034001807b1601003603f8b5f03122c14142800d16b5000e000818900fe001c08b802316d22d5c0348b671cee2d4c582806b16b6000c36b8d3d1a5e22bc2e58ea902a1008e73b8b530312138426f802280072d5c0358b5b1cee2d4c0c48b0500fe001c08b8b5f000201a45b380ed00e601b40018b65198a172c1e98da680d701ac00380d51d120624582807f16be01ac00380ed01aa01346b486d70dbe35b43ad80bf16ba2b1c03b8b62817f01fc5af806b000201a45b387470305003603f8b5f00020624582800d1cf101fe0008007022a01fc5b5406b80020d840358b5b00fe39dc5a9800703122c145b58b01022a2d5c4068b5e80d70d840648e7716a6001c0768189160a01ac5ac807f16d604545af8c8b1ad101fe0348b6700f713644ff406b800e03540348b670466248c13b40699cee2d4c003818909ae13942718b6b1602008e5b7802316d90036119800701aa06245828277001a0a445af400d800e035402681150a7e2dac5b784d70bb62d9a000c00d00d22d6c000800b9d0606245828d0d1735000673b8b530016037c0058e7716a607c45b6800d00d22d6c000806b16be39d40034077845e0a82005c00d00d22d6c0008e7716a6001c0768189160a01846888003007a350c5ac836101a1000673b8b53000e03b406a8189160a00140268aa3010e022404280c10002002c5ae8b6916aa01cc11d839316f61b5c1a188930eda34f43148561029e39ac1f78c7080d3003473b8b53000e03b40c48b0500c22a84552807707be01a436b86dd00fe1cac5ab81e31cc21e4c04288a480d301a400380ed03122c14039807b0002038203fc3f316c101de03b8b5f00d2003405f80e1000e39dc5a981e316ae2c040f88b6d1d3e003203dc0071cee2d4c0f18b57160207c45b680ed03122c1403d8e8f00fd038603b8b5f1cee2d4c0c489bd160902fe73b8b53000e03b40c48b05010e02140608b5d16aa140439d407780d2003473b8b53000e03b40c48b0502222d5c0f1873b16c20d841f8806b010e0214740406b9cee2d4c003811116ae078c0768189160a01846b74069800e035c06a80cf07fd003673b8b53000e03b40c48b0516c607bc006806916b500360068b5f00d62d8c037c189160a20045ac803d000e39dc5a9811516d607bc07680611a522d747518d67057900360358189160a0034145828500ee2d641198b5a801b001c0768189160a018473b8b5316c607bc0068d551ad635240378b5b06ca02fc0088c4080df01ac0c48b0500de00f45ac80d18466001c06a827480df39dc5a98b6303de06245828061000e03b40068d1080db0624582803f00dd00360358b631cee2d4c00380d5010e00040068b5d00da2d6411a807700de1b5c69780bf10822d6a05fc36504d501de00380d503122c14142827516b501be00380ed031201cc582406d80d639dc5a98b6303122c14145806d16b60d94422406d9cca01ae73b8b5316c607bc00380ed01a20624582800506c201ac5ad806f010e02240058b5d16d208ec03b8b6519e22d640368b6b022a02fc5af406d800a021c5ae823b01122da400380d119e22d64005800106c239dc5a9806d16be038436b8d3d188103860c48b050516001c0768c5a817f053c68c8d6880ef01bc005800106c239dc5a981ef000e03b40c48b0500ee2d7c08a8b6b08de2e6403a407780de02145aa800b06c239dc5a981ef000e06245828005009a193c5808b5707c2053c6cd870903621e0c0ac406f86c239dc5a981ef000e03b40c48b0500c21e4c6aa86d70e4a352403b806d00de1f6c5af40779cee2d4c0f7800701da06245828061000a01345b58b01022a2d5c5af8ccb07c207445aa8ea71cc101be73b8b5303de0624582800701da03440678005154601b45af8b6106da01bc5ac803d051611cc676406f84662afa036c189026a2c12035ce7716a62d8c0f7800701da0624582806985123542032c2cd0675001e0038b6300d601dc5b5806500d22d4c0f88ea0800f01ac00380bf16cd01ae0358b5d011e01dc5b5800716ce01bc032804d00da03ac1898e7080db01940038b6700ee)) (q (ReplayFast.packedGroup 6 0x6f61d388d2804703041d18117027a0cb44d689d3031e1a4c01189ca822f03041d5832d027a0e9c34f82bb022e33445228349031e397c52181bd070e0ebc2008744837b1dcc3e08bcc829f148434a870e822f053c060832d027a0e8c08b8a271446288410981bd0f120fa41988942837b1efc5e641178d3e338c3ae87650f92358c39081bd031e045c54241bd9806228c1d78a85187e10620a7c68501820eac196813d074604fc53d836f071a06f209ec3ab0182243c2ff88e8822f338c3af87890eca1fa434f821307d5030608b80c11171045e060832d07460e9c34f813d022e26ac4d189a9134e084c5e6856518461f1c2be87910cf9045e6c6832d022e1a54060844b1389045e09e83a701821a7c0c781170426053c3a289b0829f084c2be86b9075e0d9c4d841178d2a19fc08b413d8756237c30088f0827318f40f540c1925a0e9c060814f067a278c1968891111a09f41d186a307fe147c09c8a410b5610141fd867b082e25dc45d8cf3198e20e209cc3dd01820cb41d383ab04fa0cf451d8a39120204f409c83ff0422149c32e814f0d3e11240c78139027a222c447834918060e2c1d782fd0536100436285570efe1f2c3f18599041a0f02108c5270cba0e9c1d58901031e222c44783490d2a19fc1d184750a9e1014520847b0892300c1c5829b17d61b1410682111d45101642d8acc87ff0e9c06083ab067a053c4f1815f07ba0cb451c8901031e28ec13e83490d2a19fc1d186a30d3e0ffc4db83fb035a10143f18df9031e222c447834918060e2c1d782fd0802165c2cc80ff041a06e41e0877f0f02352470c881909fe13545b88a3509722ed2202c7710f9610bc60143ff8cfe167c1ff85a90d1228fa1ffc69519550fee35385c087ef167c1f743f38d2a2f6213ec0c107560e9c1f9813f04fa17e447143f3874e030451e85f9128d0fc61098d1e8183030419ec13f06790fb62d48068867b17ec1d585fd11c903061d5833d065a03042fd8a5281830f74060867f031e06f2060c3dd065a0eac06083ed14ea063c48943ed8756242409f860111cd03061d58909065a0f7434f86a701820ebc1f9813f122e148435c857d0aaa1f346778c9d0bde091c1f683f087e70eac484860112b9030615d87f718060b943b987770ee2204439087d10f121a3c1f1828d0cba030407e85550ab2079c26f85870fae1e14372872d05460864377895c86d303d41b442e598120f920dec69518a22f6434b898b0636091c391829305ca024c0de43f18be617ec48543ef885201a21f6cb4712310fae4cc8c2287bb0cb41d183eb13521a4c1d588ef13560e9c1ee867f10fa14344d243eb87460eac1f5813f0bfa23821f5c3a30bfa24f20a7c3eb074e0e8c1d58be307ba1a7c1f6813f029e26aa1f6c32d07460eac47d8c5711dd0fae1d183ab17c623e41d383a307562f8c1ee869f143e053e109836119361ccc40a83af0fd2373c611857d029d0f7647b89a3027e283a1edc429048e01a21e9cd3d07750dbe4d6836f11f90e7e19888e8871b063c53c813f13a50dd62f9882e86e7063c1b2c13f06c90dbe09f8a2086db03bc62e43698942135469d4367979a063c3de87c51ac620543fc8386867b17ec4834333827e30840dd432d87560e8c19985290d521a8c34f858b1c16255435c832d07b615ac27a81790c2a0cf42a5433387460e9c354869f0b160ccc4aa4365966a06ea1b1c213027e2bfa19ec5d50c8d0cce35c81ff029d0c0618082fd18490cb6294858b12aa1ae433d81ff1c8d09f6481813f147909a60f0827c839b073413440c386a2030a08ec1e102390c560f18dc0861f0e8c6e14309810e371a181c0f91b550bee1d488ca83f3135c0fc42f5822a1412174c5b11b910b860778d5e85b700e46dd42d183663282164c62515bd06be0fe81ae857b04246fe42a187ae2cc214ec3a5151d0a5e342895e851f19fc382428b8d062cba144c4eb1c6d0a1e6be83388503015c3c3427d81e2389a13dc2bf1b1d0826274820884e30c4c30c866c84df16143ea872484db1a54462414d8a42202c5e087d1029a154a134c26901c509ae2ba895484d318bc626415d8d7a057211ec23d13b9098e346836882a70ea40a9425d973a0e5a122c2730489095e09b89d0847f1a1c692423d8bfa24c211dc13f0a7106ee09f81ba847315d4315848b0876133a116c09519460b2a101c3ed12a5077e1a4835c83ab0c5413e41d18d061c3a0aec15d0d7107363138c4c83970ebc35d40e78c4a039a0c4c58b15ed02fe3ab861f075e02fa0c3c58b0a52206a0c1c6310ead05f626b81ca82db190c35a415d8d7a101c2028b210d6d056601780330b8a1f94221415386f62e920a7ce690d71053624f8d8080a3076402881d6826b015c02981da825f0a646d0411f87460ab41aa8027163d045e3fd8d028203049c0d440e18c460bb427a8c6681bf189c6a240d18c520ab41d182ec81971a1465c40c3968628941e2812d173a0de2060c5fd12c502fe149838480ff0eac0eb407b9312142c4c14077812213cc5a4406f8d0a1c02036c095059101ae3a7835880d318b42e3406599ae3162026c629055a188a01ec48f15c500de34980238d0626d2006c62f1339002e26c81f30f25001e18c8b50800b0ea420440038d3a2a0a000c00506c2008c5ad8e7716a60004003800310022d647378ebe8007) (ReplayFast.packedGroup 6 0x94401a4731915e31a43e7446994a2142c5314435965230cc2348c368583304c5bf82c118490b361668434829f1a0c0a7471d807600e4000471781ee086a38ac2991309191e18686468e1f023c0458bbe8a6f199c29b470d80962ca2384c3b11af519fe12784aa8917114c24584c48c1f0bb458a82ee8893164c307427b874e11220acc0ef04f500ae01581588a2f136428b417d81ee05f22c2c5ad0b0909ce2da8272892707fc24942f587460bd22d6c5ad0cfd1c1e3428bae8e0b1a145d047018d222ee2070c0e10c3d1be60308d108def0ebc6db42a181ca0a820acc01f02b103f607e8ea48a2f079c28b40b18c5202c2379c685174d176e70d85da8b9b35fc2e6455787b20f5c2ab46df8eae0f3e2c883ce841b19e4627820c885f19cc21746c78a422f4234cc05700691a3e34886968d171a3c34585fb02ea2f82347c5fb0d1d0d5e1ab84408d1f05b449a467f8876362a029c05300ae07722e4c0ad15390c5e01a85d311790b2631d82c90d6d05b60b6892c85930c5c1bc418d8c5617220b6c69902da17ec2fe894f0bf605d42148be516f105b61ba85a90cfe0b2462185c11b161a6c352862d02da342c24a818d0bf617f44ab894f12a225340ba89250a4211e424d857d182e1ae44e6868e831b162c0c643e787ce15aa347c5fb0d1d1a8e06a8ae08d3317ec429468f8bfa2512346c6770d19172642585c908761612346c9870b851a263188c1e8cfb04fc0e8425d869a09744fd45d980aa077225ac6750bb2152a1bdc37b096919861ea84668c8b13ec2ee43cb8c8a190c075415d87960572295c3a317cd094629582508cbb0eac32cc0ad0af2076232bcb0706f1192e1e483a1182e1f9c6f38a2482bb0dec0ae463b933e1ada311c69f0d6d185631e86ba8c1f1644075460b8c16183c250849f170d183e63a84a51711182e5c58c7d094631da0b6c59102d918063c581448bf312ac5ed82470beb04dc2f8c94110fe114a262c3ab098917be2c5857a816b041c05a42c7875e032a00cc019058d101600c840487cf00641f343eb80320faa140c0190501057600c815c80ef006403b415980320562128c01904a117a600c8d4a8bc7006455f45e1803233c2014c0190051001e00c80068bbb00644f545db803233822ebc01913e1174e00c86f28ba3006456045cf803236b22e6c0191b45169e00c8b94879f00641e7459980322c8214ec0190539087600c821c8b2f00645034587803235ca2c2c0190fc9159600c8af48ac70064701456180322d3a2abc0191639154e00c883287eb00641fa454f80321cc22a3c0191c2903ae00c80ea806b006401a42118316084229fc80719de12ac5ed8247026e114c4a0831b0be114e610989ce8a6717542a545278c5e337a282c3e305260c6c5fe41cb8c62072a281c58b182d14061d78c0289f3151c6c34311857236e418886b689a316c458d44c58c5e02b417644b78a1631f217ac2ad17f6013205bc0b717f2014c073429780322d1417a8ac4851f0a3c1c983be851f189c24786b30c41058e40d860b0cea15d4247803d02c615ba0bac4f902ea1a4452c84c50efa243411e813f096d05d627c81750b160a5a0bac4d10b56189427c85290b16061c0ba86b90d3a14020bac4f90b1614a426885ab0c4a1a1c262828f1c9205d460a4501910215aa268c4f90b1625a414bc63d052e1aea25bc691047a22e4533429789a213141ea837d051f140426283d5075e13e43be828f1376264c4788733042626e2147c665052e04dc1ad87650ece1f1409b8663051e14d452d429789f213143be8ab5052e37d452d429789f22ad4262877d0a020ebc348828f052e24243c8824707c61d8418d832b121a12dc475450189a226bc51984d109f213143be88ff0cca19645ee813f146113fe31e8c1a89f31a4c276ca610bfa2542268c69309a229843488a5f098a0f2435e86b70c7a17a452e44d18b162bdc26244cb8c7a1ad225ac3cb0969131634a89a50d2a131450d44c98c521aaa262c69514261a543488a190cc6196414b868f048e203c3df85330852039c2f98a1689871ae435a83af0c620e143348608896316c431e88890c3d126e3498cae89270e4c0d5448b822222aa139c2730bbd006600c85fd1139121635e86aa88cf0e94463446589ae114222cc54d0925115e1d88a8b192d114e1d5845288ab1a5c33085bc88a702b431782ee817702ec03a444b83ce0862224c22512e1111e158839c8887016444d44338cf60e546c3442f8cee19e42f089950865107e5ce8ad485170a2c1ad86650cd62b4213cc279046716bc11985c2883312843fe4407831e262a202c08d11610dd61ba85f5105e17dc4ac4401812a00020b2c443088218ac5a3400f9ca2003c0b243ff8ac613cc4fc43fb89aa12842888d9301350fae45e8b0e87cf14c4297803487bb24ac195894a8783254c72985c68723130c1b8438d809a13d431c438b87460ab4725436f8d0a04fc5a5436789ea302a163c08f058d0cf60428dda865b07fc1c88e4680e700ec07b807285cb0cec630429b810e0bcc6aa427d8d7a0f2400241c18d0a1c740e042118ff6228a106c6770bbd07ae056862f09a106f627a8c54827b062c1724117848e1b3a060c4291781008e060832d07460e9c34f813d022e27544d989d3135a084c0c780230afa1ae41d781bd04da0f9c32b8bef0f11))) (q (q (ReplayFast.packedGroup 6 0x142c0e986510c2e0c6c6e882ef152e024c2dd8c0c861f1fcc549428b81860eac31489db0d0a00045258695169a0b9a0e9c0c30756276c34283f3175e091c3ff84c505ce29c418d88768187263c2b489da800b1a0c14540018002276c0e9851c8003074c0618005145a00043488a9b0d7a0c3a0e9c2230002074c19a800504fa28b20e9c0c3000a28b400088d90d7a074c35e819b10460ab431d41d38bba035c295863a818700141e48a2c800b276c002891f0186282c1a586951c8229fa002c9db000214dc35e822303a60ebc002833507e6091c566863a83a7030c50580010a6e18b453f83a71526088c1978a710d0a0d2c34a880b0a16230c34b83f319f61ebc3688779048e04dc6018c6d03160a4c0e982e701260c6c254865108ea18140668a9a8a6f2a5c29b868117a514de67789db0186282c33f896c88ab1a144ed400193b6000454d869108aa147606186f30a6d000628e8a970d0e1154379891f131e18942d585bd14e202dc04a834f000116f62de80c30a6f1424505451d88aa1bcc0618a0b068e29fc341865b0a3a0d7453887670a6e2a6c34b85bd8d26061c54645378d061a3a28ec49d14fe1bcc28e835d0fe21d942de87c50a6d11564c780c31416276c342845515361a443104455931e276c34280c31416115454b86870c4a18446778dd30f462a3222ac98f13b61a1430480c31416196c28e86c30ec61d9c3f784548c43201c677861198b225b2304c98f0c12030c50589db0d0a0cbc54b865b0d860fcc3b38a2d0d2e0efc3498a8c8c13263c54d89db0d0a030c5058691100e33bc19786c3152d030e1bd80c28ad30b141f940c3818628b42a3c9db06921a543798cfa8a072a5c2fb896c86ef092c6bc42c5849625b20c1c6850d221c043348cfa818728940c182a9054e0d341e280c304ee0dda061c0c3069a2d0c1e283a10ad20de40fe82c50a0606a2162c183069a23642a3418382a62a6c5128293078a263c4b689db064e092c162874d0e9233bc3ef8c8f0cd2060c304432991ea04fc4fe429592b6270c125898284931ba426f808901e20a8c70c821704920a541948ca4890b18844ec442f81c6054e6ec8def02a503862178db4816303840584153944a0f140a9869b0c221ada0a9c3a102a61212217c42f1b6630444b941538d4229540a98e090c95054e364869d078a054a364c3a1078a2d0c52a869d0d921a841a68e3f03521cdc00e80310e66030a364cddd119910be4b58db3131900b6016842f04a10cbe1d486870d7a0cba21ec3a507aa31ac6318661033a038405882b10552038a18bc687062d038621e80e71b4902c631585d30d920a7201ec62d0b56009c15680e701c200f405848278c76009c1874825848e2b32311cc6307aa188a3fcc7f912920c9c4be481f84b6096401a471d8e3a01d240dc67b19aa04c42f0481980ce022426e8d549027016c02a860e8f471af43d148118c0a1942407cb8319250936126893a901b2e0c652429b8d0a2d2a079c0f30535200e12383f289ab135424f882889c734f43cd84e31c9e0b7a400c0e91be11fee61984e318711fe6198832b1251091615482448b0b2a4401a825b0b0916be31685af04b2171a0b0c35102c11fde2d287008fd7016c01a47e58b82170c02d83ea865f15e419747dd874631aa3edc5f711d109b618d826c8e7b248409f8a808de729fc09f891e8a03062c28046eb827e2582339c985027e23b2338c1b9059519160c78c02891b12340bb46218bce276a2abc34d07aa1baa175c08f01160baa277c2a900490aae15584c4877f189c2bc83a5077e19c42ab43bf83420efa263c19d028e075a204c627091213bc26341498af218bc00d83a90d7a149c3398547196a32dc05689411b12049c31081490811188652b80df0d66206a2a3c6bd07520f242bf847f15ee191435b41498d721adc100830d0a8e1db42b384cc815305240544557891e1faa019c03311ad14ae3c1852a84af338c12b8c0281a31f6c14e40ab8c4e0e8c15680d101560294147808b0b0e173439e85570f06122431045a18b421bca3edc2b10b991cfe31e873e82c7123c02682f50cea058a3e3c03103510eb601183ac8e6716c42eb45b588922bda122c5b504890a3e2db873282c70a3c0b1473b8d7a1cea187c30f0d7108b6193822c8f7f089c20447bd918208f23d1c3a91985165e1d28c6287cf165c1f3405d814e01721fdc0f507f517660a485d8883f0e8c1ea841f18c509761ea825c87ff18741ff86ba869f25d41e04245869e0912325c64b16851e7e316868719bd1e763168b468f0318b417740e187460ab407040b18162015406846578cae31fa2b4cb9d103d0a1e0f88286856732243e782b301d23152006c3830ad200321eec78107b91e2e31e8c888f0f1a8c1c145338cea14cc35d478186621e02258c5f713190a9625886150c7a0a923c1c6410c7e03aa1e6c6bd079a2dd23c0c32712fd1dfe149847501991dce4a185f714550efe2478575077e15bc33a86ad01bd09e6312827883d715e40f547718c661c02267cc47099d007e00f80ae8ec32614534809512291d6e1d8897a8e9f1a543488a2e8e8f299c528847914c11d1604a884e8e7f16c4579873f0bbd1cf61cb81ff07391c565408715144111a664884688e7718fc4f94733891a2b8a25ac4b504a1116e24680cc885f116c21742519576) (ReplayFast.packedGroup 6 0xa441b64011813630ec0878b2902262fc40848b7f022a30a427e80ed019e2b6c008821f02b22e8c0c0816508e230c20b2ccc5082a01642ea81650a7a08ca0c0cb2908d630ca0a4c271184900460898bf1043e05240088c350302073a008c0ed09fa0454614810916fe044c5f8810f1652026c61d821f02b22e8c0a48545177a1b6439786e50dae34f401c80cf15b61074457853d02460ff46b2812900220a04609894f12b238ac161888304a906060898bf1013630ec10f80ed09fa0454614810916fe043c594815917461b7439586d700c2034c02f82f705e630bc6128181042e06c40da8bd5024e2dda0c0c115064630a20acc6dd0e561b6437286d700c22b6456e81b903020a8c10c821702b2304c15d831f184a09c46c0805f1869052661986dd0e561b5c69e809b1876043c594806102262fc40848b7f022a30a4076814909ba1fec61a8543177a39cc6b28bd502321afc35981b11c1e30ba0a4c6d70f36359c0798c2508a20b8c654840b186230d425783668137043c594810916fe00e40768149044a2fd403a8225186613940d78c39022a30a417c810f165201840848b7f0106044c5f880ed0dae026c3c981e117a908960d781cf8a8230e20d7c11518520be40878b2900c204245bf80390106044c5f880ed09ce079c6d487930dca1c9437c81af174606e41518325042d06be0898bf103ce04245bf8083021e2ca427380ed022a30a417c8149186201844318d6701fa2fd411280cf15b6015c2a28bbd0a7a10b466a8119006a107461a81cf0576342a07ec2e11651026e36c86e50dae0524618811518520be40878b2900c204245bf80390106044c5f880ed047203f43c98c2f03c62ef4096809b094630d42b383f9035e06c40ac83931849026e04d8099057e06c45bd8c24847313942708c33186a39fc17488ae846725d4140422581062ca401c827f0df105260898bf10292087e0f381e3187207ae2a18bbc8293052461984e5022a30a417c810f165204245bf8039010603b437c810f165204541488c2883a711b45d14149822a30a417c810f165204245bf80390106044c5f880ed019e2b6c20a85410a8a14f461c8bbd09ce079c37c842d04fe046466a87ea81bf08cc2c0401b8c5e0524293801b044a087c337878301bd067e0ed82930da504f61d8813c82ef0f8c49b8650818716943b8400d833e25041d58659024e023400684c50b5a207a006c19f12820eac32c812703d602340568687001a207c21d823902ee311c1ca8b0b15c900360cf89410756196409381eb011a030c229800d1b4a174c034843b006a0aa40e9400d88a60c1c1d5819f0cb2250409381eb01861a1c0d0800d0481074e6df876c833f067c0e981eb0d0e16ac4ba41eb83d616ac45d8e13103e0aac01a41eb887612320e9c5ad075615e405681db033e384c34385ab03a604cc67a419f8b5a15e45d480ad075618b43438a910b0a051c0ed819f033a04c409981eb0b7e183a145c68b149a28341d88a2e83a7030c40f848a818715e434385268003000452580c3145a074c48f828b14fe2a4c10989db0de630841998ae90316024c3ee8a0b154e142418d869107162a6a145c98f03a6247c53f89db0de60a2c162836e8517198c3328bc683a7140c54982c714e2142c14780c3145a0a2c07181d30526115454d830f0efa2a32187c69110161ebc23c899707ee20d2163c28f018628b414580e308aa2a6c3488001149623644ed86cd0d2e10f43c487670bf2282a147c0011496030c516828b01c625b419889db048e074c149845515361a4406586cd0d2e20741d787890ece1f7c1f484ab06be0d641058a0b026e19a423389410cbe18320e9c0c3145a0a2c071845515361a444ed81d3098a091c2cb88791415074e000828b13b6074c54d869114960b1c14741d38002074c525428f94e2030c516828b01c6115454d869115260e941cb839b13b619dc1a681a110161a5c5058a8d0f5e1d9c255847907b61fb2145c0011526030c51683a51496009c31285ab131e0cac14580cd191211d4318828f14e2142c32887ff100a1d7c3d587910fda0f8c21483af0b8e0e5c1238c9513b50a3e1458c890c62030c5168027131e0e940008a4b077e31ec1478a8d13b61a4c34286af113e173427e88ac851729fc14989db018628b4013898f0002292c2d5862505161d8c3c688c3028a1a4c332820b151a31bc1ad428b8e82203a0e9c33112d9030e2a380c313b60d24342800114961a540e983f30d2e33ec12387910be9074e0008a4b01860eac4ed86850d2a0fcc34b82470ece1de40e98cf9019631b4105831b0526095c35282e683a70a2c54d8a7113b61a540008a4b0d0a2ebc3ff86970f222a4c2858505061e074a282c3af0d721adc2be863119fe0f8432841d393b60d2434a8cfb026e21943d680c30d361a74001807f0126062c260898b0c0a0a4c0e9430f8416347c4b6428b861e14741d789db0d0a1a541f98697048e1de4544828a827b04f409b8ce30eba1d7c6b187890a0a31b209ec579015a0eac4a081db041604f2187c91f0a3a0ebc4ed86850002292c34a830e8a3b151c28e8a930d7615f40008a4b0186276c1a486850d2a0fcc34b8cfb048e1e4409b85f119ce29c228ec54701860eac3188001149618a44ed83490d0a1a541f98697175e33ec12387910ffe04dc2f88a711526)) (q (ReplayFast.packedGroup 6 0x40202bc011186e129402b8c30813b004461b8115187203cc5f8859509b205640768041037208cc61880570b46026202bc015002230dc06b849d0942315461a4015822a027433c8011186e153400a80c717aa15b435286a90aea03545bf81b5036e2fc45d1810b022230a406c805700b209fc60982ef18620b0c252892681b302742a68015018e2f5406a8b7f036e2e8c0948b2681ab02742a680c717aa00540d8810517e206cc5d181291ca9031e00a81b1002230dc08a8c3909b202740698131065a069c617839503e630940638b7f0206041c0828b2918522fc4184859507c21cac38b40c7813a00540d8832d185e04c406981a7072a309408a8c3903e6004461b84d901da031c614810d165201841208ea2818f027400a81b10262034c0d38395184a021c1968c2f0602045461c81f3002230dc076831b057e031c594810b17e2165411283e10435031e0088c37022a30e426c809d0cee19e40ac80ed15b601c403080391d860da469d827f186a129440d8c30802b004461b8115187213640ac80ed02562dfc1188bf1021604445948c29002a036461980c70a8a2ef4084819501aa2f52084c03900c2020c3888d371ace1ba470c82db063a025a06ac1111852042c594815901aa2082063c11501b230cc61c81f10a8a2ef200ac23117e20444085812b16fe045461c8235018e042410f8c33002a30d211ac0ed002230dc0ac8115187213640958b7f04622fc40858b29022230a42c180390fb21f5c6b386e505b60c9c04b4233894a168c0224231822a30e40f38011186e16540768219044b045461c81e7002230dc2ca84d904dd04ae0088c37022a30e426c80ed020a2fc42ca81e70b061e14396821881ab027433b867901aa2b6c15d82bf025504560088c37022a135c0b2c541186504ae2198c24822b02740088c3701a604542a0854318662ef40958b2910ce336c0b2412b98660564076810d021630a45f881e3001e0be409541659ce62bb45ea4115985e033c06b80d5022a2fc42b08c2905ee056407685410a8630cc5de81ef001d0456617815901da079408a8b29021a30a417b85410a8630cc0078bbc822b004461b8541022a30ca095c6b3187504060808bd481fb0894288409d813a0434095409d81fa30cc04e80d701aa033c0b28bf10ac204aa102c2050dcd08963db82059aa607e20b2cb290022045461b414997aa35c461a41158a8605f45de40fd8a8202760088c37187202742ca8bf101e7044409540d9802230dc61c850b01b230d406980d501ae004461b859517e20fd45bf8111185203cc15d82c3057e304c612827102c903ce06980d501ae004461b859517e20fd45bf810b1652044461481590ffa1b9c6b3825481b3004461b859517e2044461480d301aa035c1fa8b7f02162ca426c81590822036471e841881b3004461b84a102b2035415d82c3057e304c612866d0c0612043d48d67064e0b6a04ec011186e30e426c815901b230cc0e98b7f013a2fc40858111165230a401c8015186a128410f83fb063a21a200ac10b165200e40888c29044a004461b84d902b203b400a851110d21ed413f86e50ffa0aec15f8148802b0444614810b1652004461b84d902b2035c24e84a504ca30c46128417092a180c00a82390e85005615f82f300ce0a7c55b822b002a304c2f083bd01e607b40f88bd5025a2ef204ec08300ce004461b84d901da079c04e8d550482045204ec225002230dc26c8159040a2ca40868c2905ee0bcc6178c2501fa1edc3da8d530dca02746548c34813b004461b80ed01aa1864132885d182608d4336823105760e4c119809c84cb12742528367082e30c207ec159002230dc0768adb0a22127425080fd186908160f38011186e13640ac80ed01ae09043db87d90a22127425084a5186a30c41028c548483056411ccd6705c1089661d80110c9230da0e9c107025730a4008864f186d03f6623836681b3004461b8c3909b208e407e8c35083a04ac5bf8103020e2ca461482f905e6089461d8c250f6e0d9c6b380a5097209c4618827f01b104ae61c823901fa30d40088c3709b204ac37386ed1ace1eec1128c29021a074c594412b987208e407e8c35083a033c1208b29021a042c6148bf105f20bcc61d8c2506ce186424e8ce510ba11b42ba8c13174604ac11a8698848303f461a80c7002230dc26c815901da074c36b86e10faa1eec1324233836a2f520e9c15905c103f60088c3709b2056411987b70f6a359c3d386e503a630a4083810d01fa2dfa0e9c159002230dc56d82f705f20bcc6178c3b184a09045bf84a110ba304c11a82911862016c12a8b2902160a3c0e98bf08523103c022854d0aa206c42498bd4851f035c0678415006a117c2ea897484ab0a4416d424182b2040c1818b28846705640088c3701da144425082328473004461b810904672dfc0838112844b05640088c3701da144424e8cc7002230dc56d864d187630f43f04109802230dc61c84d902b203b40418545177a018c0f88108843f2ca401c80611852020c0088c3709b2056407680d509420fec288886905760afc3d9827f184a0cf40058b3317aa0e4c61741098f261bd43d9854d0a2212742508108835f30a40b2c64d187505660088c3708e60456594810d0227193c6144109998e30d204dc64d1851004608a8109021e30a45bf8b290022) (ReplayFast.packedGroup 6 0x2dfc0158ba30372004c274801100161c0c37281050a29003e01f84b3186e01045f8801f1872003c619800b0e161e1428b401f82ca003e0208bf1007e12cc61b849d00562e8c0038c31001e2f5404281e100ee026c02c80450122004417880eb040e30bc182830105ee30ec6148619059e007c15a409b80562e8c0208bf1001e2f540f0808500b2011401f84b3186e12ec24e800718620244008882b03ae0e9403b82f101d6081c6178305060230ec30c82b680ef118426b840d00ce03fc02487931aaa1e5c6a984370bce07d2007c059008a00fc2598c37000e30c423084d700822fc407f80910022080407582f10a862ef40f1800e80b300fc2598c37000e30c423084d700822fc407f849d1872165407e4045807e12cc61b80071862118426b804117e203fc24e802b174613cc2438c39008a079c2ca82190a2206c40d987b317aa138c5838bbc807f041c61b804117e2001c618802b174600fc2a0854318662ef426b846105c6013e66e83ba807f01045f88107186e03fc0038c311872079c2ca8045043206c40c88b290e7200fc36b4045807e1c92020c01100822dfc02284e909661462022c045186d00560728c37165203ec0308011009e30bc0f78059002a158c7518c2480b3044c61b404f986e0c640634045800e30c401f86d70e720614594403f800e30c43cd8d3d03f200fc6194041830a024c0038c31165203bc02085411872002c66d86dd1b8901065948007186200ac5d18c3317ea1c7436b879b1a7a0b8c06487fb067207aa003c895000e2dfa01cce0500e9004e61b80f500562e8c0208013165200e461a84a115fa036437384351a9200fe2a0800b187100e60038038802700e461b802b174606145f88173177a004c07a8041007d00e661b8c31089e2ca40228039186501161028044807f12841dd82dd013100e607a802b174601042a08c3900161c0c3728045013230c424e804f1b99004e0038c34801700ac5d185450205001e20b802b1746001c01f85410a8a30e45de81f106721c0c66d86e50dba0b84594804f030a2fc4215846c800f001c61b84af020d001e00380591651001e07a809d1866135c0158ba30082219c03a8d370dae1b643cd86e508a2004c03b8bbd0a8630e40058bf1000e2f540f681b718a6026441081930a9a127415d837f0932171421f81bd0565002e0158ba30372165401c40079866027407a802b1746010403a84d70dae1e6c228801300ee2ef40fe85431872019c04180910022026c27a80eb000e0bc40058c2e813730cc0158ba3008203d403a86d700ce020c61d809b185e0c14005409b8e26026a03bc86719b602440158ba3002205f46fd82df17e230bc61c80770a9e0c2c0d74059912a2dfc04e84171866135c0278441093a00ac5d1818502e62fc45de846d03c60164371409d882e13f40158ba3086a013c44a818508822dfc5f88173093a11b472d8bbc807f15040088c39013a216401f409d89e2004404e8cc70a9a04641048c36823300ac5d1801109b215145de82870a1e1654283805b17e22dfc0e28370813b13c4008849d095e12e461b8b7f01ea136402d8bbd10b2027202dc08300562e8c008811b03e22b5c19c82f10e061014372846d17e100fe594854100562e8c01d8bd500b6127425784b9186e02745bf80f5177a06dc01f809880b722bc20b8cc70eaa110421f86a500b62d1a08acbbd002f078c0158ba30236018c0dc80410112004456c8add07761c0c6a48cdb0dca1bf4394846d028612742518c31009e1104424840b1872092400b410980562e8c259810516fe1b9c372808301e2352408a8bd50212151408541159ce604360b98bbc821300ac5d181090a86042e1dd8bbc821330cc033802b1746004461c87fb03ce36a419c82f1177a07f42f4410789d2004428a410580562e8c24e84b308da2dfa081ccbd177904062a88c5280f3212c008864f0c9230a403c8c3a81e71ce46ea84d4807303bc17080390dba30e4395844a81b30b84077841281a713ec07540598f3634f422880131ac900e607f803905c21b6436e86e50e56026457e8269093a052201fc2dd1ce500ae0158c3102fe2ca401f817b17e203dc0b48bbd026e016403a86d70db234f43cc831502a2004c09083750b7234c421c849d0a6a144c3e28c37102a326c2344059805630c400880d917ea00be6608c36805700ac619817f165200bc0bd816917e22ef40be8513186d00be0158c33165200bc61b8b29097a2dfc2578c3508d6034a017c02b186605ec5f8817d02d22ef2015c05915b6395c20a8441093a03cc5ea802b1ca600bc08c8129024a2ef408085a9157504060f48415115e117c4fb8e450e6230d407484d3187239cc2a887031a5a1e9c0cc848306fe0ae45e1402b80b210542208e570af22ea40a380591cae105401a85d315b600ac11b8e6681e7016472b8415088218ac0088adb011a049c01a85d301e62fc42a0817f18722ca40f3814b036215e40e381c916fe05c435580390a7a117412182810582146c0b38595186d03ce09381c307810366237817f165103566548c3281a7104426e8d2705c1031e3248c3a813b151421a40578a8a30ca00ac4db09b230ec2cc8c38802300440e98b7e8023045461c80f317e2079c0088c370b2a13640ac80ed00ae14443dc872b043202745d180f317e2005406981b1036a)))) (q (q (q (ReplayFast.packedGroup 6 0xe840ae887110f61bbc41e822304fa215c62c886b066e0cd42da41158112021400d88bf1166100c3e9877902270b5c438410d98b2215a00dc085010623244388189110a0b5c3bb8721003620f437788b2803721c40c4888505ae1dd43fa87ad0e82020c0438577021a234442a842110d6236c00d86cb115104361d486bd0d0e06fc661410b855a18a471c82f480c3018403c4109922228dc1098a6e820f008c35e8af70792162c2c985911afe0a842d38449044e016a082c5cd0f8e0e6a081c0350b0e3782080c94b11d2084c4b340ff8d2e33ec3b3834906be250c125897a81fb22dc34b40fb89de038a07cc73b0b9e002c320844881ef1a543498a7903122882069c1fb01a503d617d800a81e7142c34188c319721b4428240ef84960fca072c68501960fcc34b831b048e1de454482e681b32f145ed403b9c2600ea06ac3a5098d03263e78010818f18bc3158010805b16a4343862d1522013c2e88251069a00b205ec9ed191102ee3458958815f38c456640ad94660cac4c0409d874a0e5a04dc685100e092c561408b8b4a2f5a03ccd8d13a901de1be8038805f18f45f4802e80eb1a1429f4073919e1a9413d407182d63842025c3c5009500ee01d803c80cf16b42c24065942a17fc49f406392f21d6c4bf40618a122812020c04112f1017e1d384c880b71af4675405994ee389202bc6870b5600f445d8259055a116c2e84055827e0012027ca6b0b85012e1a6865680930ca44d04045878e334a020c24d141100fe0c38a02805f1af4343863d079a00bc265403b8b56013412c825b06aa124401a403984ce001a017c6250f1613e4268402b8af20eac056819f098900a64eb8484803f091c5a3401784b60c5a00aca7b0bfa2572009c68500c90046008816d06fa0cec2f987f915d617cc0b685fd162224e2008c011096224aa008c33b07ba097c0708c1906fa2b4c4978b190d2e32941f980110f221d4c3b382930ee62c0c0a282cb06be0d341d781b9072e0e943ed891c8023252c2fb8a48801f008c3c0400b8dbe1952003c00f1872001c61880131652005c008800b19b61b7439c802e801f150400b400780262ca400b800f17e2001c61a802b1746004400a8c3709d6007c5de802916fe03bc2a082891872127426f81f10016016c3818bd51a5a0402014c4bd1681007e00b8cc509d6212c0158ba300262ca401d800f17e2001c61a8089002207dc2a480570ede30e417884df003e30bc0f986bb005230a41fe80f90df1007e00b84eb1096004c0078bf1000e00440aa85650aa6177c5e183fd0b62255a00ac017001e2fc400a8bbd03ee01e200ac013165211cc0158ba3007603ec03a86d71a7a359c27e884b002e003c5f88011067239cc0f88bd5187213dc00a8404802f003c5f8816f00262ef46198007186a00ac5d18b290076060465487a10f4a336c37080bb0671004e007818517e1003e00b801316fe003c030870c801f003c00b8c370b2a03fc0038c3509be079c044802b174600e46aa8da9190235640d881b317aa007c0208044803f005c00f8c31186e03fc0038c35001e137c0f3808900562e8c20a803f008b343c5de403f8022005c0098b7f003e30c402a80af0576022c0968b0702f200d42ed837f072608ac6cf8c24807300e45de803f0a8a010600b8c33008205cc21a4041800e30d42088d53002e119461b403f802e004c5bf801f18620154045800f186e165407f81e70afa001c0158ba300221ca410c821b036206cc19180af07222f5461482cf05b204b458383e7190e15aa01cc2f1002e003c61b859501fe079c0088039185200fc6a487291a3500fe01583bb174500e60158ba30236003c00b8c370b2a03fc0f3832304361ca46a482de803f005c0098b7f001e30dc2ca8007186a03cc3864017808230c40078007186a00ac5d1801716fe128c23686e70dca352401f800b1865005e00b8041001e079c0038c3500562e8c01c8c33003e20640248d49008a2fd201cc017000e30d400784df03ce02242a2800b177a336c03180391c31012600b800f03ce001c61a801f1c76206201fc017000e30d400784df03ce0224033801f1b5100e607b870c802f02f40158ba3008230c40248007186a005c5de803f165215146198bf5007100fe0868017800e30d40158ba30776012c5948017007d012e66d86dd017a00ac5d1804118620124008807100ea33045fa4041801e079c0158ba30082012c5de83bb1a92336c39486dd00b20bc405e821707be3424594804f00e50166007804b177a00ac5d1811b000e30d426f81e701122b5c21680f71852390c594404b80963424594805788d6015a027c321070630a2025c04b17aa023402781fd00b205cc5944059800e30d4007802b17460044030803b01ee01d436b879b00be0bc407584eb01a9013e0158ba3177a013c594803b01ee01d41e986d6809f001c61a8115032e2dfa025c00f000e30d40158ba30aa204741688b290e223524022c173021501060158ba3036206e415e8b7e801f30e42a0800f0082004c01f8434808330e40088cce807f012c5bf400f801e30e2009c02b174606e4009401f81e203dc3868b7e801f15046198007186a00ac5d185431952013c5de4007800e007c0e74007801e2dfc0208bf100562e8c0dc8013000e30c40248107093a04245948bf501b1007e0208bf1001e) (ReplayFast.packedGroup 6 0x13042a88c8481f71a2c03eca2f047a01764c880ef12dd014e345866101fa0e94635818b069a15fc1ea88dd01c603ec54080370afa057c12e89fb0d721aec1e581950d3a01f4110805300b9073e1bf823d035f1a2c517874f0d0a2c0c67c81af0d2e26441058d630ece0eac07286a504ad073646a80fc83930d340a9410d821a02620bac153071a01344fc83a3009a0ab40ba41c79c2e03f202cc62905ce016417641c588ea070e2b580fc837f0c8c615412d825a1d0a0dec431004906e608f896e803734b400d41b78d4a1a7428280e4836b1c14625416782ce09820d9c6cd0d2e0fcc3c4877908ad06be342881c835315f4673414f829e09ac07e41a783160a4c309419f83160cca041c0830b8a204a015cc9d19c6091c01541478d22051a041c08306ad0496041812480e3020c038405f8106017a0ccc0830fc9065e0418c46832b020c25a4191810608320c4c0830a4d061604183ea8303020c0e6417f8106178a091c083024505f604185d682f7020c2e8417581062e020b9c08312e905c60418cf682df020c45e416d810631320b5c0830e6902e604180b882d3020c66f4167810633520b2c0830d55054e041867a82a31994348823d1322293408cc60106b500ee1a6803a822715d407e40c58c4a037c06241118bd6009207ec16501f90436372801a81fb13b42ff896481eb0df417240e18bfe0092062cd291bd102ee34581188163172c4b440ad97e624ea04ec68b01c1020e3438374809704441144025817617f44dd8375004a2944062890f009628cc342817501060eac316880910161b443f4809d1436039453184690219027634280c5121e05d440487f501060094528802714ce02743a38c01000216a45318c05085234d204ec0c50efa243a041c04b015a260407e80c5121e012c519868502ea1a5c1f98b03194a1d9c50d83af052602741ac4025818a243c0258a330d0a22840ba808314361a5c3c8875306ea00344c080ad160605141d7820b004a04dc07e829a804b0e942bc81dd03ae345c049819d0dfe0b2c1498247004a02c2041c0c5121e0dd40068083130103160258a330d0a05d4366878914c60fc405d404b937603d44878a5b027e05d432984450a12286c3a0804b13dd020e07780ba8097012c4c089bb144a0a4c1bb80ba809726ec07a890f0d0a05d434b87670096286c5b98a5a809703d44dd868502ea1a5c3b383a706ea1af43cf83c90d0e044c4f7834d16861f9c60b808302a205ac062804a822726ec07a890f180e296a07ac37501ea286c4dd868502ea044c5338153015e27ba089c0f51436298c30180e3001a11a40b481670f961af41e486b90d6e15f4318811282d303d40c48a1a82cf180c07a8a1b14c21d1c3ca852114b503d653189bb114202ec0b38375001a18b4528811507e618c412380f482cf03bc4c04151874611fc41340d187aa27ea054c353088d021631285ab0d0e165c15883a518d606741a6857f1c520f542bc843d0bc6021407580a3179e054405480d082cb17ec276405b81a6016a0b1c93b015e25ba01fc03f1419034e35e83c90de2089c11183c91c3e0e8435e8af70d6e0a840694159967e31820aac6b909f61ada0a8c41b099d052e2558c9d13bd03461d280d08293290c2fe8946828f33ec33581d080bb176402e40fd849602ea07bc0f701fa272c0a389cb116e03f434b8767029620243a08597052605220a5c14b139503f6349869514421df453c40f781ee00545218915042603f4540815101ee290c4e588b716061994367824704a62b3453e415181ee290c00a8915042622dc15d83af02420514349878914f21c6c3a581870de229a43b0869f17ee1bdc37f40fd81ee290c00a8213116e1ec43c48b9e81ef03dc45b82bb10121d0407e8151020b1af41d08af7102e0f240c480e30542164c0d48bb1020905464e582bb0e2a05261bb896081fb03f44e58149029728844f48960829303dc4e58153028f27f4009896081fb1d9c07b80fc82871a1c1a7401b803636a2096c01b0d8904ae00d8d32822b142c08a40bd8a16227c4048acd0c621d0412380bc82271f8c3ff81130b3504a63668cff0ffe044e10581130ca1049e195880c80d701ac6494125885e192a090c2131391047e11e824f153104762f688e8823717b44a141198dd624ca082c1ab03520074082411587e61c1c3ff828d0ca1044e18d805a813b0d1404e410d875e167467383e10afa27043284089904a0fca015c1370055021e4e188f3012a25ca042c6270912102430e403b8076047a00dc68b0035020e635855d1655006e00d8899021a20f40418087010a21ac37f811b0ea1021608c88db010a022404181150e3e1c643d68d63022622140b188a90982232208ac01b1132043408a883c8233006c44c810d107a1a4408c880b02371c8408a41198d0a21c2042c10d107a006c44c88bf010a045622688c8810b021404487190f920452086c871021a22fc3498685195a02140448115880622ca086c10d10f604543308884822b21c434286951bf20b5a086c8711192043443586850112021c08a88db0d22229c468800d0df622a208ac115110a009c46884ff0bce0e2208ac01b11321a14042869507623962086c01b1132020c043810d0ec61d0437f40819796100a00dc081010a0224041801b117e22cc20187cd0fa633bc3918115110a)) (q (ReplayFast.packedGroup 6 0x320c2a88bde806b01e40a881c700be084c09481fd041e00d40908194806b0f7c0ca82370d261a44089823d05160ad431381a50346070c1958675053e2b8c30e831305621e0c14b8035013e1332107c15100f2084c02f8195043e2fdc390878f041d071e03c83df00be06540c581c70d261a4411e832b0516087c043850b00962bc45648aaa8517044c15a82bc838f017c0ca815100f2084c3668789041d04a60a8805f032a1a545d786970f121c8c34a837f00f2084c021821f164a0cac3a2838117ed017e11a81fd02a20a2c162823503fa1a5402f88070d2e1dac3bc86bd046a07f41388655182e1ae40fd83af1ab6062c094812b0c860dd43168425038d04a660b81fb0d7a132c00086bd046a07f435c83af04c604a202fc23503fa05440c786bd058a087c34a881d0f920b040fc805f0f790b1611a81fd0d2a054440e87c9058a1af40c4811303f2063c596857d182e1ae40fd83af05190b1611a81fd02a20a2e5d7878900f20814109828a858709e413880fc858315342bd42bf8a9a125a0d5c54d035506b62a681ac81fb15b407e42bd8ade03f215cc57101f90ade2b980fc856b123c07e41a3834603f2159c49101f90ab62af80fc8557163c07e42a38b1a03f2150c55b01f906960d280fc8343068407e429f8a5e03f214ac53101f90a462bb80fc84f314a407e40c5818a09e2147c67507fd015e7098056851b1a5472c428b9a3e04a2012c50d00490a26006837484e714e40a84235846a0dd212ac213190908d60948237005908562d481c8805b17b40168000841f36740944043808604aa0c3c18701f904ae6c880248087010c15d873e821b0c9c094404383fa1a54001812b0c62010c35e87e70d6e07ec1d7834b14da358c45b881c808704ac00186370c6a0aec12a81fd0d2a01e424e8235040a0cac45b8697194a213c3c88043160604840a283b5042a0432095c2bb04aa000c0fe8695041e08141ba88b70c5604aa107c69500f21af445b881d1016358c3ef87e9098615f4680802482570cac380859f10190406285821e816b18f45f4404b906e05440438205042602d4025833f16f903d634286cd040e227c31888090e821e2410486030c66000407a86a3025603540098101028904ae13982b50c4503d63428207113e18cc00086370c6a180c318832b01ea0d841398623028a0a4c6ae84bf041e08541bb812b185903d6103832b01e90186030826500f10a1e34286cd0f1208e41f880ba8433092c0f942118422086a08cc5090445042610f8219041a086c08481b50cca0462108c219041a08443ee4281840e084c0f6427f916e202213ec349068e078213dc0fd030e000a138c58b01f909be07b81f08297052c10f426b9972086a134c7f300f909963458df2815b1a2c056403f8d1600fa08dc68b0235058e345816281ef1a2c07b40878d16021a08ec68b02390126345804882031a2c08041098d16042207fc68b01fd0186345806080831a2c02040638d16018a130c68b06510006345800084bf1a2c14a42558d16279a129c68b0ce509463458772849f1a2c234424d8d161d3a124c68b0e29090e34583dc84831a2c1cf407b8d1601ea11cc68b1cbd08de3458872846b1a2c43742338d1620ea118c68b107d08ae34588b484531a2c50842278d16291a112c68b14d1088e34589f484431a2c4c1421f8d16270a10dc68b146d08663458a6e842f1a2c474420d8d162442104c68b1235081e34588ec840b1a2c4d941fd8d1626b20fdc68b134107e634589ca83ef1a2c4f241f58d1627f20f9c68b12cd07c6345898483df1a2c4c441ed8d1625fa0f5c68b140907a63458a1c83c71a2c4bd41e18d1627820e9c68b1441073e345897883771a2c48241b98d1623f20dbc68b128506be345895a832b1a2c4b9415f8d1624aa0a8c68b11e504a63458932823f1a2c4a540fb8d1624ea06ac68b11e9029e345896080fb1a2c48a4053900e20746778d630055000e3458053149a01f451781050d16014c526807d145e000c083407d8d16000c11e8a8106921a54720892080a71a2c11e8053014e0f541a680d518fe062c0018921152a084c54081bb0e421e3c03e40d58d16000c4908a9504260f7c11e86851322048439e8150814f1a2c54a868b047a000c4908a0d1502301c3af878900fb0fc44b740538d162a543458a2f047a000c490821315022dcc1b983650ebe03f40c5878912aa162c5d683e480071a2c03e8a4d047a000c51783490e9e06bc443828b00a606e203ec68b12de1a2c03e8a9500ba29cc35e823d000628bc46e83f3022a091c08f86310c5a195435b82fb079d01f6345800300f90176197837480071a2c001877d030229cc54a850b140208f4342805d149a0f2457b86b70afa18c4094405d8d1608f4342877d152a280436687ff0f12000c0c08a730a16141458440038d161df454a80e3140208f434288dd0d7a0dd45268053001a283453986cd068e142c3c48cfb110e04dc12380030416347c4b740038d3a000c06a8093014e30342e983ee80a7017407e805301f50176345823d0cc228bc0e783af00ba1a2c5178a95047a0034539858b0d7618c408a896e81f71a2c07d800d14e60eac15d8a2f0e9e073c1d98a950b7208f41a486850a16221c32986cd008e04dc3ff81b702be262c070872682bf202c3d783ab0316076c03f80930416) (ReplayFast.packedGroup 6 0x22dc02f404d8b560114354869d011201dc038804d0372016406a407180ca07ac02ccb2b18d601c4631404d80ee011402680890d52084c042805903e2078c0e78c730665016634e832b028a01643c7857d0505021603d850b044a04fc0844077808a013403b869d010a1ae41d780a3065607bc1b181f0814720945e44085808a17ba03bc6850d3a082410682070a1602bc195869304e2016635a86b90c620ebc0bb404d811216ac70980450582016401ec355007a0134159881e80b3011416085ab0d521a740dc8065010a084c13c827102a61ad435c82b7068a0ebc30c811700b100ee35285ab008a050c0dd8239043608a401d80b7080207b201dc5ab007618e427f80df03ee000403b811e813f06e409f81d2812316ac0ba88750079021634e8e4d055a1ae4196815280b316ac02c405b9af6085a022c2910d2622dc34b879110121b4434e8085008a052400a80a70a0a35ea022c2910d26011445b881d0f92016c352836b0d8e11d40018139005a1a4c0a6408585221a4c45b881d0f92016c022808506d6127c5e0408f820201e2042c50b0029011635280090af2087c0f483f3048e06bc1ba85ed008901a612f83f280b715f414886930d4a00242bc86a90d3a1ae445b83af00b6087c0f4821b16060394110405b8d3a15f435c83af0522016c02882910d261a9400486a903a607e4072814880b709bc028c1bd1781013e047800701c602d44b440398b420002014c69b0301009e1ba800701c6003e3128009801e00240348969000e1a32004c02900b6001c1d280e300a20a4c00484750d2601a400088b7004e013c1cc80850d5e185c0b683750072024409380af032902160518000809f001c45b808500a2038c15883430d26202c3e8818b0aaa15f435d83750c2e013a048c5ed023d013e1d28a8702de013c14e4039839e00e40f54051801211d400380690002038c06680b08053001c19d83a5000e0f245f48af70a7605c2004c051000e02143498069074a22dc01380e30c06126c34b880b0afa1d9c3e88af70ab2062c054839b073a07541a286770012187c31f86af02da1164048819500f2081410f80bd0051024600080b1082e31e2028c007010a22dc071849b0afa2bdc02885b7011e342c2e1408f800e0042028c8b7000e02141d2849b0afa1a4c40587d10ab2062c04882af011e038c04f8677071e161c30e86b90c7e1a7410e805081471f3c058409f874a001c0428693116e202c3e8855903160e6424d857d01222bdc07182b1011e027c34e86b50c2e0dd4027817a813f059435780c8812301a400383a501c60ac4157808f0d82186c35d86b507b20e3c34e8197013e11640488135088602860738374813f122407580a3043a0762048ccd902e602ca042c52104dd01a600380e3016a004400380e31bca0abc0138e2f05d100e60fb80bd044500b600085ed03e5009e1d280071c66038c2cb82b1069a009c589861703320dd2013c3a5000e009c0b28597055e038c356802d010a0dd2016c3d5051e07242d585b112d1009e00383a518d606840c5869d165615f401b826e801f068414882c2800f0dd4316800f02d20a440038af6801f18b411a802700d2001c016800f0b2e2c4c1498039008b2d1c00040398c621a143fb8002801f0df401683a50c5a08d40138003001e200417382930f3a000434280c2801f00b41d2862d001e0114177400f8c5a01a4003802d0072009c00682bf074a003c050851901d6066c127809f18f901160168069000e009c00682bf046a000c18d8b8f01220ebc02240918d0a1a4413580cb08f212dc11340458c5a1aec5a3864680730e9415783d705ce0c3435d402d80d20e940068027000608d401680e9055e0f4415f8044805b096c12c83a500d2001c0078235004e000c006802d01ae0afc01c85a9008a0d340c24045848e1a441be80ad17e6088c0fb81eb0a1611e41988c7d171e317a01cc259048e009c0018691046a000413b80910bda02b2016c259048e0e940348007001e003401380030d2208d4022800104ee02441be80ad005a00e41114091869a0342022c045069a2c4c2bf83ca808b0d04123837d015a09d4289824f1c3a0562016c2970001003e31680cf01b60bac57b8340800f001c214857d046a1a140138003001a003c5e08224801f1a4423c8afb180a0052003c027074a001c35e83c900b6034c70d81550d6e169c323804507d9001e00380dd01d2035c2244007804e000c0168479001a1a440038093049e12a43d6827e800f00b4013800d034608d4001800f000d005e3198c270001001e3488479000d003e2d783a50c5a1c3c1be800f069a31ac1f6819d002d003e12e837c800f16bc316860b0d462e3c28c8c0f04ee003c62f810f083e001c1238b3d050a02b2034c235004e000c00683a503420a443ee823f01220a8c15586b10d5a386c1cd839905260a9c33c83450cee03ac15c80a108ea2c8c3e181db0bca01a409b8001048e0d742d28b3681230a440d083a50402073407e80910cea108c08142978d0a1a4431986db011500b6006802d035d0a2e2f68000805b0034428802c820718b4081881f0886171a100c1a105220af2022c3c704020114166839a84fb073c04a8222847b09f41ad420f81aa19140f041c78d8e000a0d2c1bd16f102ee05d8216834713cc15f412983f207c412580a6813f))) (q (q (ReplayFast.packedGroup 6 0x1b4328404d843e001c34a802d116e06a2025c007116e005c35e8695009e219440e87f51ac60134001804b0532101c13884c280970134001802d000e22dc11081f100f6012a026c0070d2a013c1a4804d1c8207c2026c0070d2a00b445b80ef06ea01340d7404f800e01a40038049005a001c45b8695103a1f2400b804f03e20dec0e7815f022a18c41ba8655015e15f40e38270809f005c1bd8007005a03bc07b850b0d2a22dc4038cef193a027402581628093081c0778216807b1a1434a8807103a118c6778d6304160f8412b4017800e1a5401688b7007a087c00b81f9009e011402881bd0a3e09c40e28c04807b0dd400388b7005a093c01e80030092012c34a834919f604dc0a488b710121b443d689cf0a72082c03e804500b207c41d5862d00fe0774072818b01260f844c588110981016634a88b7100e33bc64e82bb0251012e34a881d1ac6201c3e088090f5a01440de89cf19ce21b411d8c05095a2de40f380f10afa050423a84770b12147c3eb82b70dca062c6f68096809303840d7403d800e1a5445b880719de32741238acd06e900b6003803d00f20fcc12383750c5a2d1c016403d80f207bc10c83f3000d00be077811e802f016410f4007800e001400b401d8026035200bc00703d206dc14581fd03c606dc12583270d0a005c31e8251191200bc149822900d61994652401786ea16a400b850b00c9005e12681fd03c606dc1258327002e10a40fe81e3036e092c1938685045a202434b80ff003a06e43a08791026e08a402282cb028a1704049820b0d4e077200ec32703fa1a1440480130da207846ef8650802f093400181fd0d0a202c4048ca50f5e1b4440884a6800f007400380e1036d004608d8000800f004400381068023001c11a868500061a4400b88090da2004401e826501860a1c11c850b04e22c4c31882410ca100f61d18c6305260f5411a81830c6209c435d4011800e08d434280030d22005c34b8767007a018400884750092012c284853903ed012e5ed80d48093001c11a86850d2220243fa8261180a30045f984290002091c621837480231a440038061046a1a1434b876710161c8400882870472098403e827117e6091c13c81c3056e0e8c352869d01e61ae418d839305cd004600382350746012400881bb03ee0d1c13c827106ba070c15b82470d3a1ae4352818b07262cec377401197b60354451827904e20042024cbdb03e9005e11a8685000e000c348801708f2030c108803c802f001c11a86850d2220243fa82c107460dd411f804b007a012400b404b87461f740d38c62809318c43578607194e199c1498bb705a5005e3488007046a1a14024857d10121fd41d186bb075e0f5c02580810316005c653808b052600040c8839c802f030400b404b802a09a40a440498d22202c3e8836b00c2052412a807c807b030c08c401d803a1a4c01e823509fe1a1434b8767012225a201ec1d3003a01440f4401d86ea18a401e81b7003a0acc024401d807a06dc314801d009304e4145401d807a07f4342806503d2142c0db8e130b56012400e829502fa03140f0804b04520df4057833115f21e1c575404b83fa1a142d586290d7a05a414882a1013e132c05781430002099c55840499c26207c566403d9c2616ac01e403b83160b0a019c1130311008601d83a318c60aa400383d50fba38cc1a68b9d06f2056c0ab875902fe012401080330172065c14f85d3084d00ee1d18c6305aa0aa4719834d007605fc02485b30b8200ca024c81f06e900ee3ee801d026608540b3400f8b52003a008c18b056d003e45d8184800b001400780e2800b02b4024803b01ee001407080ba800b0cec1218011000a10a40de81091b7a091c1018ab305350126024803b824a00ea024c1f1040e02b40f78281033e00ec1ea834d18d62fb434f86b7016627ec31e8b9c807702b404d86850076012c0e780d503d607dc02486650241012e056809b0096081c0f881ef03da090c553404b815a012c04380958d261a4413d4087868e02dc67d404b815a026c01d8347009208240dd820d0a16012c5f980f5048e021c1ba404b815a026c01d834700921a4c34882710586000c152811d0001012607b813f1c823084349869104f209c416181c30006062c15a86ef012a042201dc0ad013600ec1a3804b037605240248e4080971a74342804b040e094c0f78bdb04261d7c677878907ca0ebc35c8dd304e1012e1a380f700923904009821680931a4c34881130096000a01dc0ad0136012406a81eb03ee084c05a86930d22044c001827d007601040e040b5815a026c0fb81eb01aa084c0e780490369026e05a80ad019202f404d81f101b2073a04dc09b0a1203ea064c693017b09c457b40b5817a000c05d85ed016a0002061c225027e083205ec0ad0092094c34880b7802602ea059c003015a094c0a381f0815b00d408280b5025500d60a88195116e081401a827100f21a4c09040a9804a07ba043cacd000502160e78077849603ea038c6bd0d6a190c2e7406d821a0652021c19506fe010a027c1a503f1003e007804e80b309cc102404b86ea00ee022804b0376086c10282270d0a00ec34b8acd009a1d9c0f68091100608a201dc695007501364048acd0f5a091c622877f00d9012e022804d043e01e40478059016e0654043804b06562aa455580bc80b3) (ReplayFast.packedGroup 6 0xe9c317804b0b2616442d38051048e0bbc17380a50032002a006c0090092002434286950d2e1d9c1a4837f00a2390409440018006002434a86850d9a1da440e8d630002305c34b876706920dfc02881291c82081c00e821680031af435c83af18da0a4c6018c17002e0dfc0198abd031e083c118821704c601c400040098006017400b4007800a07f2001c00d0006002400382390ca60192001c009000e003411c80030ca608a42ab81f70a1218a434986950452005c15a8113021605aa006c04d000e003c0048017093a003434286970f220044103832b1606051403086850d2e1d9c64e8bf3004d004600b8003002213fc02b89688023003c00380170046082400486850006189c0dc80e5075e00946c0857d02221854000400f80060024006813f00aa10a4026829b048e0282006c003001a003c1238017015604a2007c00f001a0024003807d00061a1400881f50aae07c4009869705361e443a9867107d1004e3328359002a1d7c10989c6802312ac3af878917260052006c007001201f40e9800d001f0cc4053400d8d0a314400a400983f21a0c003805f0069000e0038017116e000c02f8043015a07f2001c017000600241ba862b0b4a000433488b70d221a5c3b3801f06b10026006800700fa22dc00180090f621e2405383f1002900360018691001a147c33585210a46149467d801702261a4400388b710121fd409f81410466221c016827106fe00140e182bb08ea20d430382ff0035003600388b70006002400b800d027e050409d8231002200141d1801304c209741a68021048a003c1ba4013846608c434888090fea1ec43c4801717e6016c1d783b70772004c089827904e2070c34486ba8027001415d837f0d2220743e480130316156401b847d0afa1aec3188701003708bc0968d9e802700141d1837f0d2220743e4839b17fe0a4c153847b0e0218c435d857d08922cb4076801b03250046003813f116e000c34880090d2e1d9c00b8051075a00b40dc8031002603541d88011040e18bc0724013848e04dc00b8161031a0dd2006c0030d220742004c0030d22001c10281bb029200243358e408013001c10281bb0cfa0522003c0170012001c1b081b1002608a4014800d04a100a60e988b703c6013419581fd093a1b345818789028a0164013c1e510121d0414d8ca50596050417e80f101320f0c3bd86e28027031c0098043001a24ba009c3f3116e004c01380290d3e091c34a88b7000e00ac5818375075e06345668b4702ae0d44164402b916e004c070815e805322dc34a86cd0f12004c0228029005607bc45b80a90d2a1b343ff8d81007a19442be81cb197100ae3298137048e05141ba820b03ae07740c5898b00de0a4c001804f019900a645b8013004f00bc0f640138d2a014a004c0290011001e013800680231a5434281b2800f005c0088007002605240fa83b1027a07c419586d50492028c1ba4013800e005c00886950d0a207434b8d630ece004c01c802b03d900e60098011005e001a009c0070d0a004434a88090e8220746b186cd0f12004c01c803f0076073c14c8077192500fe14480168073148400386850d2a1a5c3b388090e82005c02280030c4e00e401f82931316062c0238063039e01042d5880e80c71a1434a86970ece20746b1802b002d011e0ef8c93026e17240e7403f802e0fcc12384c5010900e600b80030c4e1a1434a86970ece20746b186cd0f120ec45f98709192e2f6c0df8b03008e0a4c3938de50071004e003868500221a5434b8767103a358c00b8013007e0ec41468bf3192e2f6c65c8cf905a2365c55b401380221a54003868510121d0440e8d630d9a1e2400b801300020dd4006862b0b5200ec0e78299101d00ee3848d7702bd004e3428695103a1f7c00b8045025e004c00680b08027073c031803b05190046003822903c2019c0f18011049a004a008c1e3002e0784313801102720ad43498013802606da033c017009a01d2003c06703fa019c0048029000d019e10281fb076222dc34a881d051a358c0c58c970526019c00b865d17fa082c1364067840a07ec45b869507622c0c0ca4065800a08a2030c24b042d016612581b680a3327404f835e809f12e4073404d812a005a018c179035a06ac018852d026207fc2c9854b02a61aec2998c68805b1a140258017022609c413c81870586070c126818b02f2152c457804d1bf200b2026c09f037201941148025112d00b61388017022609e4161818b005a300c34d83af0d76048c098837500ce1a32025c017011a08c41158847027e053a016c2710586140435c401780960dd445b80070d2a013440e8d630e0e1da41a48017074e1af4316802d10a205741118051000603e42d583370f7e02fc0d783af0c7a013a028c02d002e0e9c428800702ba18b434a88b7100e33bc1bf8603035e052c2f682470002020c1f6402d8c5a005c3cf88b7000e1a54026881d1ac61f2401686310eae19541d7857d04e231b41608293119e322400580030d8e08aa016c02d0a1618b400b80070e0e1ffc1d386bd06fe194418d8a9101120c4440182e6809b22dc10f802d000e1a540d4804c809f098c000404d916e001c34a881d1ac6017c11b80170d7a305c35c81fb075e0d2c1c3812b070a062c038829300e5012e45b8017000e1a54025808f10121b4402686550c62)) (q (ReplayFast.packedGroup 2 0x400b8043000d000e0008003002e062445b85790589000600186850002002c00281e3001233bc00b8dd300650026001800b000200140f183a7108e002404f815d047900160028009020e000a005c2bb00020024342800b013e013407f400b85760012000c0090d0a1a5434b876706fe000c00b8001001a) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30029 : (runProg 6 (evenMask 217) (s30029,get4 s30029 0) p30029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h56 h64 h76 h84 h90 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30029 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),Z5484,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1650,(R Z7447 u28 28),Z1650,Z1650⟩,(R u52 Z2686 52)⟩,⟨⟨Z194,Z4403,Z194,Z194⟩,⟨Z973,(R (R Z5784 u106 106) u124 124),Z973,Z973⟩,⟨Z1894,(R Z7758 u28 28),Z1894,Z1894⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z344 7),(R Z4981 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),Z6653,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2035,Z3422⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z5256 u100 100) u124 124),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1461,Z6965,Z1461,Z1461⟩,Z2405,Z3610⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z795 76),(R (R Z5549 u106 106) u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1701 65),Z7546,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2769 u125 125)⟩,⟨⟨Z287,(R (R Z4508 u100 100) u124 124),Z287,Z287⟩,⟨Z1047,Z6029,Z1047,Z1047⟩,Z1928,(R u126 Z3205 126)⟩,⟨⟨(R u1 Z402 1),(R Z5052 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1187,Z6787,Z1187,Z1187⟩,(R u57 Z2089 57),Z3456⟩,⟨⟨Z635,(R (R Z5325 u90 90) u124 124),Z635,Z635⟩,⟨(R u126 Z1530 126),Z7089,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u57 Z2509 57),Z3647⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4123 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R Z5613 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1760 u100 100) u106 106),Z7612,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u127 Z2866 127)⟩,⟨⟨(R u7 Z308 7),(R Z4651 u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1082,Z6271,Z1082,Z1082⟩,Z1966,Z3318⟩,⟨⟨Z460,(R Z5111 u84 84),Z460,Z460⟩,⟨(R (R Z1233 u84 84) u120 120),Z6850,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u108 (R u107 Z2220 107) 108),Z3519⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5366 u90 90) u112 112),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1578 u63 63),Z7232,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R Z2607 u116 116),Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4223,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5685 u100 100) u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1819,(R Z7692 u28 28),Z1819,Z1819⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 Z328 71),(R Z4907 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1119,Z6426,Z1119,Z1119⟩,(R u7 Z1993 7),Z3359⟩,⟨⟨(R u107 Z535 107),(R (R (R Z5155 u84 84) u106 106) u124 124),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1341,(R Z6891 u28 28),Z1341,Z1341⟩,Z2330,Z3566⟩,⟨⟨(R u7 Z707 7),(R Z5429 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,Z7364,Z1614,Z1614⟩,(R (R Z2663 u116 116) u123 123),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3839,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z754,(R Z5497 u124 124),Z754,Z754⟩,⟨Z1656,Z7468,Z1656,Z1656⟩,(R Z2741 u54 54)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4427,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 Z980 52),Z5824,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1900,Z7777,Z1900,Z1900⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z4995 u100 100) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),Z6720,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u56 Z2042 56),Z3428⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5296 u112 112) u124 124),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R Z1471 u30 30),(R Z6995 u28 28),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R (R Z2427 u43 43) u63 63),Z3615⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z808 u112 112),Z5573,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1712,(R Z7578 u28 28),Z1712,Z1712⟩,(R u126 Z2807 126)⟩,⟨⟨Z291,(R Z4547 u124 124),Z291,Z291⟩,⟨Z1054,Z6057,Z1054,Z1054⟩,(R (R Z1948 u46 46) u54 54),(R u126 Z3209 126)⟩,⟨⟨(R u65 Z421 65),(R Z5067 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1196,(R Z6808 u28 28),Z1196,Z1196⟩,(R u121 (R u107 Z2121 107) 121),Z3471⟩,⟨⟨Z647,(R Z5332 u90 90),Z647,Z647⟩,⟨(R u126 Z1542 126),Z7122,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u121 Z2535 121),Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4142 u84 84) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z869,(R Z5641 u124 124),Z869,Z869⟩,⟨Z1766,Z7622,Z1766,Z1766⟩,(R u56 (R u52 Z2884 52) 56)⟩,⟨⟨(R u7 Z315 7),(R (R Z4667 u112 112) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6322,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z1972,Z3323⟩,⟨⟨(R u76 Z477 76),(R Z5121 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1242 57),Z6863,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u107 Z2233 107),Z3527⟩,⟨⟨Z684,(R (R Z5378 u90 90) u106 106),Z684,Z684⟩,⟨(R u127 Z1583 127),Z7266,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R Z2612 u116 116),Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4239,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,(R (R Z5715 u106 106) u124 124),Z935,Z935⟩,⟨Z1825,Z7712,Z1825,Z1825⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z332 71),(R (R Z4919 u84 84) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1125,Z6471,Z1125,Z1125⟩,(R u71 Z2007 71),Z3376⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5178 u84 84),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R Z1363 u28 28),Z6895,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2339,Z3574⟩,⟨⟨(R u7 Z716 7),(R Z5446 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7383,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u56 (R u52 Z2671 52) 56),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z773,(R Z5519 u124 124),Z773,Z773⟩,⟨(R u1 Z1672 1),Z7478,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2749⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4432 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u52 Z989 52),(R (R Z5841 u112 112) u124 124),(R u52 Z989 52),(R u52 Z989 52)⟩,Z1914,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z368 71),(R Z5010 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),Z6742,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2052,Z3445⟩,⟨⟨Z611,(R Z5308 u124 124),Z611,Z611⟩,⟨Z1485,Z7016,Z1485,Z1485⟩,(R u127 (R u107 Z2444 107) 127),Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3947 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),(R (R Z5588 u100 100) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1723,(R Z7589 u28 28),Z1723,Z1723⟩,Z2825⟩,⟨⟨Z295,(R Z4575 u106 106),Z295,Z295⟩,⟨Z1067,Z6119,Z1067,Z1067⟩,Z1952,(R u127 Z3247 127)⟩,⟨⟨(R u65 Z430 65),(R (R Z5084 u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u56 Z1200 56),Z6822,(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R u121 Z2128 121),Z3491⟩,⟨⟨Z652,(R (R Z5342 u90 90) u106 106),Z652,Z652⟩,⟨Z1554,Z7153,Z1554,Z1554⟩,(R u121 Z2544 121),Z3679⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4148 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z881,(R (R Z5661 u100 100) u124 124),Z881,Z881⟩,⟨(R Z1787 u43 43),Z7654,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,⟨⟨(R u71 Z319 71),(R Z4687 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1107,Z6327,Z1107,Z1107⟩,Z1976,Z3335⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z5130 u84 84) u100 100),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u121 Z1277 121),Z6873,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2310,Z3533⟩,⟨⟨Z696,(R Z5393 u90 90),Z696,Z696⟩,⟨Z1590,Z7301,Z1590,Z1590⟩,(R u52 Z2623 52),Z3739⟩⟩,⟨⟨⟨Z141,(R (R Z4307 u90 90) u124 124),Z141,Z141⟩,⟨Z943,(R Z5745 u124 124),Z943,Z943⟩,⟨(R u52 Z1834 52),Z7722,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z336 7),(R (R Z4940 u90 90) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,Z6515,Z1129,Z1129⟩,(R u71 Z2016 71),Z3384⟩,⟨⟨(R u76 Z580 76),(R Z5202 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1373,Z6901,Z1373,Z1373⟩,(R Z2346 u125 125),Z3591⟩,⟨⟨(R u7 Z723 7),Z5456,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,(R Z7413 u28 28),Z1637,Z1637⟩,(R u52 Z2675 52),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z780 u12 12),(R Z5528 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1694 65),(R Z7512 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2761⟩,⟨⟨Z269,(R Z4463 u124 124),Z269,Z269⟩,⟨Z1032,(R Z5858 u124 124),Z1032,Z1032⟩,Z1922,(R u126 Z3200 126)⟩,⟨⟨Z387,(R Z5037 u112 112),Z387,Z387⟩,⟨(R u71 Z1175 71),Z6759,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2080 u112 112) u120 120),Z3451⟩,⟨⟨Z625,(R Z5319 u90 90),Z625,Z625⟩,⟨(R Z1496 u125 125),Z7026,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3633⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4108,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R Z5609 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1736,(R Z7594 u28 28),Z1736,Z1736⟩,(R u56 Z2831 56)⟩,⟨⟨(R u7 Z302 7),Z4631,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1075,Z6209,Z1075,Z1075⟩,Z1957,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨Z446,(R Z5096 u84 84),Z446,Z446⟩,⟨(R Z1229 u84 84),Z6833,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R (R Z2162 u44 44) u46 46),Z3503⟩,⟨⟨Z663,(R (R (R Z5356 u90 90) u100 100) u112 112),Z663,Z663⟩,⟨Z1559,Z7196,Z1559,Z1559⟩,Z2560,Z3692⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4184 u84 84) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z897,(R (R Z5668 u100 100) u106 106),Z897,Z897⟩,⟨(R Z1791 u43 43),Z7673,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z324 71),(R Z4704 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,(R Z6409 u28 28),Z1114,Z1114⟩,(R u7 Z1986 7),Z3352⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R (R Z5136 u84 84) u100 100) u124 124),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6887,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R Z2320 u46 46),Z3547⟩,⟨⟨Z702,(R (R Z5406 u90 90) u124 124),Z702,Z702⟩,⟨(R u127 Z1595 127),Z7337,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2655,Z3753⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4351,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z967 u84 84),(R (R Z5766 u106 106) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1879,(R Z7748 u28 28),Z1879,Z1879⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z340 7),(R Z4969 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R Z6551 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u71 Z2022 71),Z3390⟩,⟨⟨(R u76 Z584 76),(R Z5220 u124 124),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1393 u123 123),Z6939,(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R u126 Z2394 126),Z3596⟩,⟨⟨(R u71 Z739 71),(R Z5468 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1642,Z7428,Z1642,Z1642⟩,(R u52 Z2681 52),Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R Z5486 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1652,Z7454,Z1652,Z1652⟩,Z2719⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4407,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u52 Z974 52),(R Z5819 u112 112),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1895,(R Z7760 u28 28),Z1895,Z1895⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z361 71),Z4985,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),Z6655,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u56 Z2036 56),Z3424⟩,⟨⟨(R u76 Z589 76),(R Z5266 u124 124),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1464,Z6976,Z1464,Z1464⟩,(R Z2423 u43 43),Z3611⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z796 76),(R Z5564 u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1703 65),Z7547,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2770 u125 125)⟩,⟨⟨Z288,Z4531,Z288,Z288⟩,⟨Z1048,Z6030,Z1048,Z1048⟩,Z1931,(R u126 Z3206 126)⟩,⟨⟨(R u1 Z405 1),(R Z5059 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u56 Z1191 56),Z6788,(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R u57 Z2091 57),Z3458⟩,⟨⟨Z641,(R Z5327 u90 90),Z641,Z641⟩,⟨(R u126 Z1535 126),(R Z7097 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u57 Z2512 57),Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4127 u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R (R Z5615 u106 106) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1762 u100 100) u106 106),Z7613,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u127 Z2868 127)⟩,⟨⟨(R u7 Z309 7),(R Z4655 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,Z6275,Z1088,Z1088⟩,Z1968,Z3319⟩,⟨⟨(R Z461 u12 12),(R (R Z5113 u84 84) u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6856,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u108 (R u107 Z2222 107) 108),Z3521⟩,⟨⟨Z679,(R (R Z5371 u90 90) u124 124),Z679,Z679⟩,⟨(R Z1579 u63 63),Z7242,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R Z2608 u116 116),Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4227 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5691 u100 100) u112 112) u124 124),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u52 Z1821 52),Z7698,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z329 71),(R Z4908 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1121,Z6427,Z1121,Z1121⟩,(R u7 Z1995 7),Z3372⟩,⟨⟨(R u76 Z573 76),(R (R Z5165 u84 84) u112 112),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1355,Z6892,Z1355,Z1355⟩,Z2332,Z3568⟩,⟨⟨(R u7 Z710 7),(R Z5433 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7371,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2664 u116 116) u123 123),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3841,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,(R Z5501 u124 124),Z758,Z758⟩,⟨Z1659,Z7469,Z1659,Z1659⟩,(R Z2743 u54 54)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4429 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z982,(R Z5826 u124 124),Z982,Z982⟩,⟨Z1902,Z7782,Z1902,Z1902⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z365 71),(R Z4996 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),Z6724,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u56 Z2044 56),Z3430⟩,⟨⟨Z599,Z5299,Z599,Z599⟩,⟨(R Z1472 u30 30),(R Z6996 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u127 (R u107 Z2439 107) 127),Z3616⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,(R Z5575 u124 124),Z811,Z811⟩,⟨Z1713,Z7582,Z1713,Z1713⟩,(R u126 Z2815 126)⟩,⟨⟨Z292,(R Z4559 u106 106),Z292,Z292⟩,⟨Z1056,Z6059,Z1056,Z1056⟩,(R (R Z1949 u46 46) u54 54),(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z5071 u84 84) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u56 Z1197 56),Z6811,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u121 (R u107 Z2123 107) 121),Z3472⟩,⟨⟨Z649,(R (R Z5333 u90 90) u112 112),Z649,Z649⟩,⟨(R u126 Z1546 126),(R Z7131 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2538 121),Z3672⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4144 u84 84) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z875,(R Z5645 u124 124),Z875,Z875⟩,⟨Z1768,Z7636,Z1768,Z1768⟩,(R u56 (R u52 Z2885 52) 56)⟩,⟨⟨(R u7 Z316 7),Z4675,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6323,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z1973,Z3326⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5125 u84 84) u124 124),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u57 Z1248 57),Z6864,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R u107 Z2241 107) u123 123),Z3528⟩,⟨⟨Z689,(R (R (R Z5380 u90 90) u106 106) u124 124),Z689,Z689⟩,⟨(R u127 Z1586 127),Z7273,(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2613,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4247 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z938,Z5728,Z938,Z938⟩,⟨(R u52 Z1828 52),Z7713,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z333 71),(R Z4925 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1126,(R Z6495 u28 28),Z1126,Z1126⟩,(R u71 Z2010 71),Z3378⟩,⟨⟨(R u76 Z577 76),(R (R Z5181 u84 84) u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1364 u28 28),Z6896,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2342 u125 125),Z3575⟩,⟨⟨(R u7 Z719 7),(R (R Z5447 u100 100) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1633,Z7385,Z1633,Z1633⟩,(R u56 (R u52 Z2672 52) 56),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z774,(R (R Z5522 u100 100) u106 106),Z774,Z774⟩,⟨Z1680,(R Z7491 u28 28),Z1680,Z1680⟩,Z2755⟩,⟨⟨Z247,Z4447,Z247,Z247⟩,⟨Z1023,(R (R Z5845 u112 112) u124 124),Z1023,Z1023⟩,Z1919,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z369 71),(R (R Z5014 u106 106) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),Z6743,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3446⟩,⟨⟨Z620,(R (R Z5315 u90 90) u100 100),Z620,Z620⟩,⟨Z1487,Z7017,Z1487,Z1487⟩,(R u127 (R u107 Z2446 107) 127),Z3620⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4055,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R (R Z5596 u100 100) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R Z7590 u28 28),Z1729,Z1729⟩,(R u56 Z2826 56)⟩,⟨⟨Z296,(R (R Z4583 u106 106) u124 124),Z296,Z296⟩,⟨Z1070,Z6127,Z1070,Z1070⟩,Z1954,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1203,Z6823,Z1203,Z1203⟩,(R (R Z2157 u44 44) u46 46),Z3498⟩,⟨⟨Z653,(R (R Z5350 u90 90) u124 124),Z653,Z653⟩,⟨Z1555,Z7158,Z1555,Z1555⟩,(R u121 Z2547 121),Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4162 u84 84) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z882,(R (R Z5664 u100 100) u106 106),Z882,Z882⟩,⟨Z1788,Z7661,Z1788,Z1788⟩,(R u57 Z2935 57)⟩,⟨⟨(R u71 Z320 71),(R Z4688 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,Z6359,Z1108,Z1108⟩,Z1977,Z3339⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z5132 u84 84) u100 100),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u121 Z1279 121),Z6884,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2316 u46 46),Z3534⟩,⟨⟨Z699,(R (R Z5395 u90 90) u124 124),Z699,Z699⟩,⟨Z1591,Z7314,Z1591,Z1591⟩,Z2632,Z3741⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4308 u90 90) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z958,(R Z5748 u124 124),Z958,Z958⟩,⟨(R u52 Z1837 52),(R Z7735 u28 28),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z337 7),(R (R Z4950 u90 90) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R Z6545 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u71 Z2018 71),Z3385⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z5206 u90 90) u124 124),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1375,Z6911,Z1375,Z1375⟩,(R Z2347 u125 125),Z3593⟩,⟨⟨(R u7 Z725 7),(R Z5457 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1638,Z7416,Z1638,Z1638⟩,(R u56 (R u52 Z2677 52) 56),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z783 u12 12),(R (R Z5530 u100 100) u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1695 65),(R Z7525 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2764⟩,⟨⟨Z270,(R (R Z4505 u100 100) u124 124),Z270,Z270⟩,⟨Z1041,(R Z5864 u124 124),Z1041,Z1041⟩,Z1923,(R u126 Z3201 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z5040 u112 112) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z6772,Z1182,Z1182⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3452⟩,⟨⟨Z628,(R (R Z5320 u90 90) u112 112),Z628,Z628⟩,⟨(R Z1497 u125 125),Z7047,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R Z2478 u46 46) u64 64),Z3642⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4113 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R (R Z5610 u106 106) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,(R Z7596 u28 28),Z1744,Z1744⟩,(R Z2851 u63 63)⟩,⟨⟨(R u7 Z304 7),Z4635,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,Z6247,Z1076,Z1076⟩,Z1959,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z450,(R (R Z5100 u84 84) u124 124),Z450,Z450⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6841 u28 28),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u108 (R u107 Z2216 107) 108),Z3505⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5361 u90 90) u100 100) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1565,Z7209,Z1565,Z1565⟩,(R u52 Z2576 52),Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4199,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z909,(R (R (R Z5670 u100 100) u106 106) u124 124),Z909,Z909⟩,⟨(R u107 Z1805 107),Z7675,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z325 71),(R Z4715 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1115,(R Z6410 u28 28),Z1115,Z1115⟩,(R u7 Z1987 7),Z3353⟩,⟨⟨(R u76 Z525 76),(R (R Z5146 u84 84) u124 124),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6888,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2323,Z3550⟩,⟨⟨Z703,(R (R Z5410 u90 90) u124 124),Z703,Z703⟩,⟨(R u127 Z1597 127),Z7347,(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2658,Z3754⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4363 u124 124),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z968 u84 84),(R (R (R Z5772 u106 106) u112 112) u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1885,(R Z7749 u28 28),Z1885,Z1885⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R u7 Z341 7),Z4971,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),Z6577,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u71 Z2023 71),Z3412⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5233 u124 124),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u76 Z1426 76),Z6940,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R Z2396 u106 106) u112 112),Z3606⟩,⟨⟨(R u71 Z740 71),(R Z5469 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1643,Z7437,Z1643,Z1643⟩,(R u56 (R u52 Z2683 52) 56),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3832,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R (R Z5492 u112 112) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1654,Z7455,Z1654,Z1654⟩,Z2735⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4415 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,(R (R Z5821 u112 112) u124 124),Z976,Z976⟩,⟨Z1897,Z7770,Z1897,Z1897⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z362 71),(R Z4989 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),Z6713,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u56 Z2038 56),Z3425⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R Z5275 u106 106) u124 124),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R Z1469 u30 30),Z6986,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R Z2425 u63 63),Z3613⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z798,(R Z5568 u112 112),Z798,Z798⟩,⟨(R u65 Z1704 65),(R Z7568 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2803 126)⟩,⟨⟨Z289,Z4535,Z289,Z289⟩,⟨Z1049,Z6031,Z1049,Z1049⟩,Z1937,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z5061 u84 84) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1193,(R Z6796 u28 28),Z1193,Z1193⟩,(R u57 Z2093 57),Z3469⟩,⟨⟨Z644,(R (R Z5328 u90 90) u100 100),Z644,Z644⟩,⟨(R u126 Z1536 126),Z7101,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u57 Z2518 57),Z3651⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4131 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z859,(R Z5630 u124 124),Z859,Z859⟩,⟨(R (R Z1764 u100 100) u106 106),Z7618,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,(R u127 Z2869 127)⟩,⟨⟨(R u7 Z312 7),(R Z4659 u112 112),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6307,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z1969,Z3321⟩,⟨⟨(R Z462 u12 12),(R (R Z5115 u84 84) u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1235,Z6857,Z1235,Z1235⟩,(R u108 (R u107 Z2224 107) 108),Z3522⟩,⟨⟨Z680,(R (R Z5374 u90 90) u106 106),Z680,Z680⟩,⟨Z1580,(R Z7251 u28 28),Z1580,Z1580⟩,(R Z2610 u116 116),Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4231,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z924,(R (R Z5696 u100 100) u124 124),Z924,Z924⟩,⟨Z1822,Z7699,Z1822,Z1822⟩,(R u57 Z2944 57)⟩,⟨⟨(R u71 Z330 71),(R (R Z4909 u84 84) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1123,Z6469,Z1123,Z1123⟩,(R u7 Z1996 7),Z3373⟩,⟨⟨(R u76 Z574 76),(R (R Z5170 u84 84) u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1358,Z6893,Z1358,Z1358⟩,Z2334,Z3569⟩,⟨⟨(R u7 Z713 7),(R Z5441 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7377,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2665 u123 123),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z762,(R Z5504 u124 124),Z762,Z762⟩,⟨(R u1 Z1663 1),Z7474,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2744 u54 54)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4430 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u52 Z983 52),(R Z5830 u124 124),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1903,Z7784,Z1903,Z1903⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z366 71),(R Z4998 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),Z6725,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u56 Z2047 56),Z3441⟩,⟨⟨Z602,(R Z5301 u124 124),Z602,Z602⟩,⟨Z1475,Z7003,Z1475,Z1475⟩,(R u127 Z2441 127),Z3617⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3903 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R Z5579 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1714,Z7583,Z1714,Z1714⟩,(R u126 Z2816 126)⟩,⟨⟨Z293,(R (R Z4563 u106 106) u112 112),Z293,Z293⟩,⟨Z1058,Z6077,Z1058,Z1058⟩,(R (R Z1950 u46 46) u54 54),(R u127 Z3245 127)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 Z1198 56),Z6812,(R u56 Z1198 56),(R u56 Z1198 56)⟩,(R u121 (R u107 Z2125 107) 121),Z3475⟩,⟨⟨Z650,(R (R Z5338 u90 90) u124 124),Z650,Z650⟩,⟨(R Z1547 u90 90),Z7139,(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u121 Z2541 121),Z3675⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4146 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z877,(R Z5648 u124 124),Z877,Z877⟩,⟨Z1771,Z7637,Z1771,Z1771⟩,(R u56 Z2888 56)⟩,⟨⟨(R u7 Z317 7),Z4679,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,Z6325,Z1103,Z1103⟩,Z1974,Z3331⟩,⟨⟨Z493,(R (R Z5127 u84 84) u100 100),Z493,Z493⟩,⟨(R u121 Z1274 121),Z6869,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2295,Z3530⟩,⟨⟨Z693,(R (R Z5390 u90 90) u112 112),Z693,Z693⟩,⟨(R u127 Z1588 127),Z7278,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u52 Z2619 52),Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4295 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z940,(R Z5730 u124 124),Z940,Z940⟩,⟨(R u52 Z1830 52),Z7718,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u57 Z2948 57)⟩,⟨⟨Z334,(R Z4935 u124 124),Z334,Z334⟩,⟨Z1127,Z6509,Z1127,Z1127⟩,(R u71 Z2012 71),Z3380⟩,⟨⟨(R u76 Z578 76),(R (R Z5185 u84 84) u124 124),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1369,Z6898,Z1369,Z1369⟩,(R Z2344 u125 125),Z3579⟩,⟨⟨(R u7 Z720 7),(R Z5450 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1634,Z7404,Z1634,Z1634⟩,(R u56 (R u52 Z2673 52) 56),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z778,(R (R Z5525 u100 100) u112 112),Z778,Z778⟩,⟨(R u65 Z1689 65),Z7495,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2757⟩,⟨⟨Z267,Z4451,Z267,Z267⟩,⟨Z1024,(R (R Z5848 u112 112) u124 124),Z1024,Z1024⟩,Z1920,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z370 71),(R (R Z5019 u106 106) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),Z6757,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2078 u100 100) u112 112),Z3447⟩,⟨⟨Z621,(R Z5316 u90 90),Z621,Z621⟩,⟨Z1490,Z7022,Z1490,Z1490⟩,Z2463,Z3627⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4103,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R Z5598 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1730,(R Z7591 u28 28),Z1730,Z1730⟩,(R u56 Z2828 56)⟩,⟨⟨Z297,(R (R Z4584 u106 106) u124 124),Z297,Z297⟩,⟨Z1072,(R Z6131 u28 28),Z1072,Z1072⟩,Z1955,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z436,(R (R Z5090 u84 84) u100 100),Z436,Z436⟩,⟨Z1210,(R Z6829 u28 28),Z1210,Z1210⟩,(R (R Z2159 u44 44) u46 46),Z3500⟩,⟨⟨Z654,(R (R (R Z5353 u90 90) u100 100) u106 106),Z654,Z654⟩,⟨Z1556,Z7182,Z1556,Z1556⟩,(R u121 Z2548 121),Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4171 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z885,(R (R (R Z5665 u100 100) u106 106) u112 112),Z885,Z885⟩,⟨(R Z1789 u43 43),Z7667,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z321 71),Z4695,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1109,Z6377,Z1109,Z1109⟩,(R u7 Z1981 7),Z3341⟩,⟨⟨(R Z519 u43 43),(R (R Z5133 u84 84) u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1280 121),Z6885,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2318 u46 46),Z3545⟩,⟨⟨Z700,(R (R (R Z5401 u90 90) u112 112) u124 124),Z700,Z700⟩,⟨(R u127 Z1592 127),(R Z7322 u28 28),(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2651,Z3750⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4321 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z964 u84 84),(R (R Z5761 u106 106) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,(R Z7742 u28 28),Z1871,Z1871⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z338 7),(R Z4964 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),(R Z6546 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u71 Z2019 71),Z3386⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5210 u100 100),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1384,Z6925,Z1384,Z1384⟩,(R u126 Z2382 126),Z3594⟩,⟨⟨(R u71 Z733 71),(R Z5462 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,Z7417,Z1640,Z1640⟩,(R u56 (R u52 Z2678 52) 56),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z785 76),(R Z5540 u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1698 65),Z7533,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2766 u125 125)⟩,⟨⟨Z271,(R (R Z4506 u100 100) u124 124),Z271,Z271⟩,⟨Z1044,Z6005,Z1044,Z1044⟩,Z1924,(R u126 Z3202 126)⟩,⟨⟨(R u1 Z392 1),(R Z5045 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1183,Z6773,Z1183,Z1183⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3454⟩,⟨⟨Z631,(R Z5321 u90 90),Z631,Z631⟩,⟨(R Z1498 u125 125),Z7062,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3644⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4115 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R Z5611 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,Z7599,Z1757,Z1757⟩,(R u127 Z2862 127)⟩,⟨⟨(R u7 Z305 7),(R Z4641 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,Z6269,Z1077,Z1077⟩,Z1963,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z457,(R (R Z5105 u84 84) u106 106),Z457,Z457⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6842 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u108 (R u107 Z2217 107) 108),Z3506⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5363 u90 90) u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1574,(R Z7217 u28 28),Z1574,Z1574⟩,(R Z2585 u54 54),Z3707⟩⟩,⟨⟨⟨Z87,Z4203,Z87,Z87⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5682 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1808 107),Z7677,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z326 71),(R Z4716 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1116,(R Z6411 u28 28),Z1116,Z1116⟩,(R u7 Z1990 7),Z3355⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R (R (R Z5150 u84 84) u106 106) u112 112),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R Z1312 u28 28),Z6889,(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2325,Z3563⟩,⟨⟨Z704,(R (R Z5413 u90 90) u124 124),Z704,Z704⟩,⟨Z1600,(R Z7356 u28 28),Z1600,Z1600⟩,(R (R Z2660 u116 116) u123 123),Z3756⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4379,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z969,(R (R Z5777 u106 106) u124 124),Z969,Z969⟩,⟨Z1888,(R Z7754 u28 28),Z1888,Z1888⟩,Z2965⟩,⟨⟨(R u7 Z342 7),(R Z4977 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),Z6578,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2030,Z3413⟩,⟨⟨(R u76 Z586 76),Z5241,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z6941,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,Z2401,Z3608⟩,⟨⟨(R u71 Z742 71),(R (R Z5471 u106 106) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1646,Z7438,Z1646,Z1646⟩,(R u56 (R u52 Z2684 52) 56),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),Z5495,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1655,Z7461,Z1655,Z1655⟩,(R Z2740 u54 54)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4416 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u52 Z977 52),Z5823,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1899,Z7776,Z1899,Z1899⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z363 71),(R (R Z4992 u100 100) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),Z6718,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2041,Z3427⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5290 u124 124),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R Z1470 u30 30),(R Z6993 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2426 u43 43) u63 63),Z3614⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z801 76),(R (R Z5570 u112 112) u124 124),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1706,Z7572,Z1706,Z1706⟩,(R u126 Z2806 126)⟩,⟨⟨Z290,Z4539,Z290,Z290⟩,⟨Z1051,Z6039,Z1051,Z1051⟩,(R (R Z1945 u46 46) u54 54),(R u126 Z3208 126)⟩,⟨⟨(R u65 Z418 65),(R Z5062 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u56 Z1195 56),Z6800,(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R u57 Z2100 57),Z3470⟩,⟨⟨Z646,(R (R Z5330 u90 90) u106 106),Z646,Z646⟩,⟨(R u126 Z1541 126),Z7112,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 Z2521 57),Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4136 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z864,(R (R Z5636 u112 112) u124 124),Z864,Z864⟩,⟨Z1765,Z7620,Z1765,Z1765⟩,(R Z2874 u120 120)⟩,⟨⟨(R u7 Z314 7),(R (R Z4666 u112 112) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6321,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z1971,Z3322⟩,⟨⟨(R u76 Z467 76),(R (R Z5117 u84 84) u106 106),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1239 57),Z6858,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u107 Z2226 107),Z3524⟩,⟨⟨Z683,(R (R (R Z5375 u90 90) u106 106) u112 112),Z683,Z683⟩,⟨Z1582,Z7259,Z1582,Z1582⟩,Z2611,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4235,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z926,(R (R Z5703 u100 100) u124 124),Z926,Z926⟩,⟨(R u52 Z1824 52),Z7706,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z331 71),(R (R Z4914 u84 84) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1124,Z6470,Z1124,Z1124⟩,(R u7 Z1997 7),Z3375⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5176 u84 84) u112 112) u124 124),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1361,Z6894,Z1361,Z1361⟩,Z2336,Z3570⟩,⟨⟨(R u7 Z714 7),(R Z5443 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z7378,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u56 (R u52 Z2667 52) 56),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z768,(R Z5511 u106 106),Z768,Z768⟩,⟨(R u1 Z1666 1),Z7476,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2748⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4431 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u52 Z986 52),(R Z5833 u124 124),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1905,Z7786,Z1905,Z1905⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z367 71),(R (R Z5000 u100 100) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1167 71),Z6726,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2048,Z3443⟩,⟨⟨Z609,(R Z5305 u124 124),Z609,Z609⟩,⟨Z1484,Z7010,Z1484,Z1484⟩,(R u127 Z2443 127),Z3618⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3931,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R Z5582 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1717,(R Z7588 u28 28),Z1717,Z1717⟩,(R u126 Z2818 126)⟩,⟨⟨Z294,(R Z4571 u106 106),Z294,Z294⟩,⟨Z1064,Z6079,Z1064,Z1064⟩,Z1951,(R u127 Z3246 127)⟩,⟨⟨(R u65 Z428 65),(R (R Z5082 u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1199,Z6813,Z1199,Z1199⟩,(R u121 Z2126 121),Z3489⟩,⟨⟨Z651,(R (R Z5340 u90 90) u100 100),Z651,Z651⟩,⟨Z1553,Z7146,Z1553,Z1553⟩,(R u121 Z2542 121),Z3677⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4147 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z879,(R Z5655 u100 100),Z879,Z879⟩,⟨Z1777,(R Z7646 u28 28),Z1777,Z1777⟩,(R u56 (R u52 Z2897 52) 56)⟩,⟨⟨(R u71 Z318 71),(R Z4685 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,Z6326,Z1105,Z1105⟩,Z1975,Z3333⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5128 u84 84) u100 100) u106 106),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1276 121),Z6871,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2306,Z3531⟩,⟨⟨Z695,(R Z5392 u90 90),Z695,Z695⟩,⟨(R u127 Z1589 127),Z7300,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u52 Z2620 52),Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4305 u90 90) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z942,(R (R Z5736 u112 112) u124 124),Z942,Z942⟩,⟨Z1831,Z7720,Z1831,Z1831⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z335 7),(R Z4938 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1128,Z6511,Z1128,Z1128⟩,(R u71 Z2013 71),Z3382⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z5188 u84 84) u124 124),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1372,Z6900,Z1372,Z1372⟩,(R Z2345 u125 125),Z3589⟩,⟨⟨(R u7 Z722 7),(R (R Z5452 u100 100) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1635,Z7405,Z1635,Z1635⟩,(R u52 Z2674 52),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z779 u12 12),(R Z5526 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1692 65),Z7506,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2758⟩,⟨⟨Z268,Z4455,Z268,Z268⟩,⟨Z1025,(R Z5855 u124 124),Z1025,Z1025⟩,Z1921,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z386,(R Z5029 u112 112),Z386,Z386⟩,⟨(R u71 Z1174 71),Z6758,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2079 u100 100) u120 120),Z3449⟩,⟨⟨Z623,(R (R Z5317 u90 90) u106 106),Z623,Z623⟩,⟨(R Z1495 u125 125),Z7024,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3632⟩⟩,⟨⟨⟨Z35,Z4107,Z35,Z35⟩,⟨(R u65 Z845 65),(R Z5606 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R Z7592 u28 28),Z1735,Z1735⟩,(R u56 Z2829 56)⟩,⟨⟨Z298,Z4627,Z298,Z298⟩,⟨Z1073,Z6146,Z1073,Z1073⟩,Z1956,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨Z440,(R (R Z5092 u84 84) u106 106),Z440,Z440⟩,⟨Z1222,Z6832,Z1222,Z1222⟩,(R Z2161 u46 46),Z3501⟩,⟨⟨Z657,(R (R Z5355 u90 90) u100 100),Z657,Z657⟩,⟨Z1558,Z7195,Z1558,Z1558⟩,(R u121 Z2550 121),Z3691⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4183 u84 84) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z887,(R (R Z5667 u100 100) u106 106),Z887,Z887⟩,⟨(R Z1790 u43 43),Z7668,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u57 Z2937 57)⟩,⟨⟨(R u71 Z322 71),(R Z4703 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1112,Z6379,Z1112,Z1112⟩,(R u7 Z1984 7),Z3351⟩,⟨⟨(R u76 Z522 76),(R (R Z5134 u84 84) u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1282 u90 90),Z6886,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R Z2319 u46 46),Z3546⟩,⟨⟨Z701,(R Z5403 u90 90),Z701,Z701⟩,⟨(R u127 Z1594 127),Z7326,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2652,Z3752⟩⟩,⟨⟨⟨Z164,(R Z4323 u100 100),Z164,Z164⟩,⟨(R Z966 u84 84),(R Z5764 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1874,(R Z7743 u28 28),Z1874,Z1874⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z339 7),Z4966,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R Z6547 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u71 Z2021 71),Z3388⟩,⟨⟨(R u76 Z583 76),Z5216,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1389 u123 123),Z6926,(R Z1389 u123 123),(R Z1389 u123 123)⟩,(R u126 Z2384 126),Z3595⟩,⟨⟨(R u71 Z736 71),(R (R Z5466 u106 106) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1641,Z7427,Z1641,Z1641⟩,(R u56 (R u52 Z2679 52) 56),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z787,(R (R Z5544 u106 106) u112 112),Z787,Z787⟩,⟨(R u65 Z1700 65),Z7540,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2767 u125 125)⟩,⟨⟨Z286,(R (R Z4507 u100 100) u124 124),Z286,Z286⟩,⟨Z1046,Z6007,Z1046,Z1046⟩,Z1925,(R u126 Z3203 126)⟩,⟨⟨(R u1 Z398 1),(R Z5049 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1184,Z6786,Z1184,Z1184⟩,Z2083,Z3455⟩,⟨⟨Z632,(R Z5323 u90 90),Z632,Z632⟩,⟨(R Z1499 u125 125),Z7076,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2507,Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4116 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z853 65),(R Z5612 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1759 u100 100) u106 106),Z7606,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R u127 Z2865 127)⟩,⟨⟨(R u7 Z306 7),(R Z4643 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,Z6270,Z1079,Z1079⟩,Z1965,Z3317⟩,⟨⟨Z459,(R (R Z5108 u84 84) u112 112),Z459,Z459⟩,⟨(R Z1232 u120 120),(R Z6843 u28 28),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u108 (R u107 Z2219 107) 108),Z3517⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5365 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1577 u63 63),Z7221,(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2596,Z3708⟩⟩,⟨⟨⟨Z88,Z4211,Z88,Z88⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5683 u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1814 u100 100),(R Z7691 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z327 71),(R (R Z4905 u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1118,Z6425,Z1118,Z1118⟩,(R u7 Z1992 7),Z3357⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R Z5152 u84 84) u106 106),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6890,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2328,Z3564⟩,⟨⟨Z705,Z5420,Z705,Z705⟩,⟨Z1606,(R Z7357 u28 28),Z1606,Z1606⟩,(R (R Z2661 u116 116) u123 123),Z3757⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4399,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z971,(R (R Z5781 u106 106) u124 124),Z971,Z971⟩,⟨Z1893,(R Z7756 u28 28),Z1893,Z1893⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z343 7),(R Z4979 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),Z6579,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2032,Z3415⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5245 u124 124),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1447,(R Z6961 u28 28),Z1447,Z1447⟩,Z2403,Z3609⟩,⟨⟨(R u71 Z745 71),(R Z5481 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1649,(R Z7446 u28 28),Z1649,Z1649⟩,(R u56 (R u52 Z2685 52) 56),Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30029 ok30029)
