import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s28576 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119859250413626) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 9372063005305799114848) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995625029) (lf 747672310840082440) (lf 51132995625029) (lf 51132995625029)) (lf 2056381)) (node (node (lf 1695889) (lf 116559775957036) (lf 1695889) (lf 1695889)) (node (lf 102816351084699) (lf 137998641790996) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 693636811892932630) (lf 1810525) (lf 1810525)) (lf 3162407)) (node (node (lf 88520954929301) (lf 8412670155297269645356) (lf 88520954929301) (lf 88520954929301)) (node (lf 55531042054213) (lf 134701180649508) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162520101) (lf 101166478983210) (lf 59930162520101) (lf 59930162520101)) (lf 3359067)) (node (node (lf 1008894837821472912) (lf 8412670170690432434248) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1053962173398221003) (lf 8255291440) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 69826438291535) (lf 105563317338136))) (node (node (node (lf 1409359877) (lf 139650862661696) (lf 1409359877) (lf 1409359877)) (node (lf 7449485359) (lf 1103472077786349576) (lf 7449485359) (lf 7449485359)) (node (lf 14967005335) (lf 882780301137838088) (lf 14967005335) (lf 14967005335)) (lf 3187075)) (node (node (lf 1187977) (lf 116561655005256) (lf 1187977) (lf 1187977)) (node (lf 8523341883) (lf 1103472078725873686) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701915) (lf 747682206444732442) (lf 69825498701915) (lf 69825498701915)) (lf 3309873)) (node (node (lf 50031738740763) (lf 7379562422871689527354) (lf 50031738740763) (lf 50031738740763)) (node (lf 8412670172896167502018) (lf 1130496976098770982) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208400242012121219110) (lf 882809992917844030) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457381)) (node (node (lf 15235080355) (lf 8265096220299510841420) (lf 15235080355) (lf 15235080355)) (node (lf 121509793849485) (lf 138001460691006) (lf 121509793849485) (lf 121509793849485)) (lf 2007267) (lf 136349643374616))) (node (node (node (lf 11074183301) (lf 136353133035596) (lf 11074183301) (lf 11074183301)) (node (lf 1369129474381430800) (lf 1103492968507588616) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 48933972287513) (lf 666609716570521612) (lf 48933972287513) (lf 48933972287513)) (lf 3293449)) (node (node (lf 14161240211) (lf 139652204838996) (lf 14161240211) (lf 14161240211)) (node (lf 1144019321196232862) (lf 1130493676758532122) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 17114587343) (lf 909828290536620064) (lf 17114587343) (lf 17114587343)) (lf 3350935)) (node (node (lf 6375612447) (lf 8265096210403906191418) (lf 6375612447) (lf 6375612447)) (node (lf 1646665) (lf 137999850258470) (lf 1646665) (lf 1646665)) (node (lf 136354878750920) (lf 891817185730150462) (lf 136354878750920) (lf 136354878750920)) (lf 3342703)) (node (node (lf 6912532515) (lf 9372062994310682837068) (lf 6912532515) (lf 6912532515)) (node (lf 13893198023) (lf 138001997561926) (lf 13893198023) (lf 13893198023)) (lf 2007253) (lf 9150593950447406153752))) (node (node (node (lf 9887797121270329483268) (lf 126458870415456) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16644571321) (lf 137998104920076) (lf 16644571321) (lf 16644571321)) (node (lf 50033349713947) (lf 76973196640268) (lf 50033349713947) (lf 50033349713947)) (lf 3277077)) (node (node (lf 2080579607) (lf 8633913990591875072044) (lf 2080579607) (lf 2080579607)) (node (lf 5570601027) (lf 1130494776672829472) (lf 5570601027) (lf 5570601027)) (node (lf 6913040483) (lf 828755801064947750) (lf 6913040483) (lf 6913040483)) (lf 3424585)) (node (node (lf 14966841503) (lf 9371846814931498893376) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 16443179056) (lf 1663051) (lf 1663051)) (lf 137454725906634) (lf 3375485)) (node (node (lf 129204361732267) (lf 9372062998708729348180) (lf 129204361732267) (lf 129204361732267)) (node (lf 1728595) (lf 5534689829625983565832) (lf 1728595) (lf 1728595)) (lf 25233924214) (lf 102266124582956)))) (node (node (node (node (lf 548883) (lf 128655343566906) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 9372063010803357253738) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132995510293) (lf 882780298319101960) (lf 51132995510293) (lf 51132995510293)) (lf 137455329837244)) (node (node (lf 113261375897744) (lf 126455380754476) (lf 113261375897744) (lf 113261375897744)) (node (lf 9224218816401005428890) (lf 1130507970007253012) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321749) (lf 738672808166719510) (lf 6510321749) (lf 6510321749)) (lf 3309863)) (node (node (lf 101715631349911) (lf 9371900847131911159852) (lf 101715631349911) (lf 101715631349911)) (node (lf 97926681079912863791333380) (lf 1130507971080994852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603340847750594596) (lf 891806190613872682) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3211615)) (node (node (lf 1008911880453030032) (lf 9150566955237920948296) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 59928551710789) (lf 134703329247300) (lf 59928551710789) (lf 59928551710789)) (lf 13503584176538449985582) (lf 119856968712216))) (node (node (node (lf 2483134469) (lf 123158724870216) (lf 2483134469) (lf 2483134469)) (node (lf 4228243495) (lf 1103475376321282056) (lf 4228243495) (lf 4228243495)) (node (lf 16577716375) (lf 5534689831825006821388) (lf 16577716375) (lf 16577716375)) (lf 3252619)) (node (node (lf 1812111379) (lf 116561923440716) (lf 1812111379) (lf 1812111379)) (node (lf 106115691405487) (lf 137998776008726) (lf 106115691405487) (lf 106115691405487)) (node (lf 12913288357382577569822) (lf 8191210137324945391642) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3473717)) (node (node (lf 10404369013426501148690) (lf 8265006138411358617658) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8412670172896167501956) (lf 101166210834470) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16577781959) (lf 999903583229689918) (lf 16577781959) (lf 16577781959)) (lf 3457383)) (node (node (lf 1351717) (lf 9150539935839179931724) (lf 1351717) (lf 1351717)) (node (lf 121509793800333) (lf 1103490773510832196) (lf 121509793800333) (lf 121509793800333)) (lf 2023651) (lf 9150359763266782461976))) (node (node (node (lf 1188963496839159812) (lf 125358553464916) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 2523172) (lf 1130525561388253192) (lf 2523172) (lf 2523172)) (node (lf 66526963769369) (lf 720652912099065868) (lf 66526963769369) (lf 66526963769369)) (lf 3244301)) (node (node (lf 5704458261) (lf 136354072559706) (lf 5704458261) (lf 5704458261)) (node (lf 175926223028256) (lf 138001058578458) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690051161) (lf 891800693055733792) (lf 53332690051161) (lf 53332690051161)) (lf 3547567)) (node (node (lf 4228112407) (lf 8265123232001670463546) (lf 4228112407) (lf 4228112407)) (node (lf 48933166948361) (lf 138001058709546) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030211084331) (lf 107759522218052) (lf 61030211084331) (lf 61030211084331)) (lf 3424627)) (node (node (lf 11678310562) (lf 9150566961834990714964) (lf 11678310562) (lf 11678310562)) (node (lf 1695949) (lf 134703731114058) (lf 1695949) (lf 1695949)) (lf 991351) (lf 1523770))) (node (node (node (lf 94567664820356) (lf 126459138850916) (lf 94567664820356) (lf 94567664820356)) (node (lf 1531963) (lf 1130512367516958732) (lf 1531963) (lf 1531963)) (node (lf 122610379350219) (lf 693635712381304852) (lf 122610379350219) (lf 122610379350219)) (lf 3277079)) (node (node (lf 86871620378770) (lf 7527172396562072010796) (lf 86871620378770) (lf 86871620378770)) (node (lf 14161584323) (lf 138001058627616) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 891813892429758502) (lf 15504023779) (lf 15504023779)) (lf 3293515)) (node (node (lf 53330676293649) (lf 9150539929242110165056) (lf 53330676293649) (lf 53330676293649)) (node (lf 58829979607107) (lf 134703328297008) (lf 58829979607107) (lf 58829979607107)) (lf 7315742821) (lf 3473789)) (node (node (lf 102816082649251) (lf 9371954915616207143002) (lf 102816082649251) (lf 102816082649251)) (node (lf 1745107) (lf 5903633718300100444168) (lf 1745107) (lf 1745107)) (lf 2056315) (lf 116559775957036)))) (node (node (node (node (lf 1335429) (lf 112163071557696) (lf 1335429) (lf 1335429)) (node (lf 95119165653132) (lf 1103463281693196296) (lf 95119165653132) (lf 95119165653132)) (node (lf 117112149942421) (lf 882806691161735176) (lf 117112149942421) (lf 117112149942421)) (lf 14093884496544902529118)) (node (node (lf 3288473613) (lf 119859250413626) (lf 3288473613) (lf 3288473613)) (node (lf 12953559213) (lf 1103490770289606676) (lf 12953559213) (lf 12953559213)) (node (lf 14832853205) (lf 855785094336987158) (lf 14832853205) (lf 14832853205)) (lf 3244331)) (node (node (lf 101715094446217) (lf 9371927868729675431980) (lf 101715094446217) (lf 101715094446217)) (node (lf 117111747289283) (lf 1103492970386636836) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789605) (lf 12348751920) (lf 15369789605) (lf 15369789605)) (lf 3342687)) (node (node (lf 2886000675) (lf 9150593976835685220424) (lf 2886000675) (lf 2886000675)) (node (lf 12249052438445024641036) (lf 16443179096) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 974947) (lf 128653061865496))) (node (node (node (lf 4630814725) (lf 136352864600136) (lf 4630814725) (lf 4630814725)) (node (lf 12819226795) (lf 134702523547656) (lf 12819226795) (lf 12819226795)) (node (lf 135254830104726) (lf 6124985642184786214924) (lf 135254830104726) (lf 135254830104726)) (lf 3318163)) (node (node (lf 10134659219) (lf 128656551526476) (lf 10134659219) (lf 10134659219)) (node (lf 140200686117023) (lf 1130511268676403222) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114603743) (lf 999883785980543002) (lf 17114603743) (lf 17114603743)) (lf 3424567)) (node (node (lf 119857371898002) (lf 9150449853951027707962) (lf 119857371898002) (lf 119857371898002)) (node (lf 1468229558448218178) (lf 1103489671985922086) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 16711999717) (lf 108863999901766) (lf 16711999717) (lf 16711999717)) (lf 3457387)) (node (node (lf 125905692565667) (lf 8412724216084984234060) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989323) (lf 134703328460868) (lf 6375989323) (lf 6375989323)) (lf 2056403) (lf 9150485864056349065240))) (node (node (node (lf 83572548509828) (lf 139652204838996) (lf 83572548509828) (lf 83572548509828)) (node (lf 4228177943) (lf 1130484879725854732) (lf 4228177943) (lf 4228177943)) (node (lf 12691900407449987383320) (lf 828755799320117260) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3211535)) (node (node (lf 117108257235077) (lf 126459138850916) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115557171361) (lf 1130514567479771162) (lf 106115557171361) (lf 106115557171361)) (node (lf 1585320401457348696) (lf 855785095276511268) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293509)) (node (node (lf 10805829783) (lf 9150593969139103825978) (lf 10805829783) (lf 10805829783)) (node (lf 110514274869385) (lf 1130512369530224682) (lf 110514274869385) (lf 110514274869385)) (lf 61030076801067) (lf 3408249)) (node (node (lf 126455515504802) (lf 8634085149367948017748) (lf 126455515504802) (lf 126455515504802)) (node (lf 1679561) (lf 138002266177610) (lf 1679561) (lf 1679561)) (lf 17114800375) (lf 1736788))) (node (node (node (lf 112161729912964) (lf 128658296356966) (lf 112161729912964) (lf 112161729912964)) (node (lf 105016045559987) (lf 1103503963892465676) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610245066907) (lf 828753600833699860) (lf 122610245066907) (lf 122610245066907)) (lf 3195163)) (node (node (lf 48929945346069) (lf 9150485875051465343020) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235342531) (lf 1130512368859136032) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 101166210727974) (lf 15772475619) (lf 15772475619)) (lf 3277139)) (node (node (lf 87046201075363972919787536) (lf 9371972915721065496640) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12175328519692063694914) (lf 134703730999344) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 7315693613) (lf 3383707)) (node (node (lf 1053937981860438178) (lf 9371981937213971415130) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1794259) (lf 828750301493461000) (lf 1794259) (lf 1794259)) (lf 1007675) (lf 126455380754476)))) (node (node (node (node (lf 1597603) (lf 125357211287616) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 1103466580228128776) (lf 1433647) (lf 1433647)) (node (lf 1098995421161226388) (lf 7231979435594699227144) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140204511772894)) (node (node (lf 9731940489) (lf 139650460008506) (lf 9731940489) (lf 9731940489)) (node (lf 69823350956091) (lf 1130525562193559572) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832804045) (lf 909809594007109654) (lf 14832804045) (lf 14832804045)) (lf 3178801)) (node (node (lf 828746454143238280) (lf 8634103141776224976940) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 117111478853765) (lf 1103503965503078436) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029808365607) (lf 108857557303344) (lf 61029808365607) (lf 61029808365607)) (lf 3514795)) (node (node (lf 12013838499) (lf 9371981927318366765128) (lf 12013838499) (lf 12013838499)) (node (lf 14832738507) (lf 1130511271360757822) (lf 14832738507) (lf 14832738507)) (lf 811091) (lf 112160387203096))) (node (node (node (lf 13221568645) (lf 123158993305676) (lf 13221568645) (lf 13221568645)) (node (lf 11215908654132681342992) (lf 1103489669972656136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332425) (lf 7010429357724455305228) (lf 53332287332425) (lf 53332287332425)) (lf 3178761)) (node (node (lf 10403111059) (lf 125358553464916) (lf 10403111059) (lf 10403111059)) (node (lf 1144019871287689390) (lf 137998776336406) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 17114587355) (lf 765699903489130528) (lf 17114587355) (lf 17114587355)) (lf 3440955)) (node (node (lf 1302559) (lf 9150485882748046737466) (lf 1302559) (lf 1302559)) (node (lf 13893165251) (lf 1130514568285077542) (lf 13893165251) (lf 13893165251)) (node (lf 16711999689) (lf 122058139484248) (lf 16711999689) (lf 16711999689)) (lf 3244397)) (node (node (lf 125355399856260) (lf 9371954907919625748556) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449862223) (lf 134703328641092) (lf 7449862223) (lf 7449862223)) (lf 1728691) (lf 8412670144302153367576))) (node (node (node (lf 109961364504713) (lf 128657491050586) (lf 109961364504713) (lf 109961364504713)) (node (lf 170432221659158) (lf 1130493675819008012) (lf 170432221659158) (lf 170432221659158)) (node (lf 51133398278171) (lf 101164465897484) (lf 51133398278171) (lf 51133398278171)) (lf 3326223)) (node (node (lf 954846693886673028) (lf 139653681234026) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115490054304) (lf 84670650630170) (lf 106115490054304) (lf 106115490054304)) (node (lf 15101321377) (lf 882795692824231972) (lf 15101321377) (lf 15101321377)) (lf 3227975)) (node (node (lf 12819095707) (lf 9372062984415078187066) (lf 12819095707) (lf 12819095707)) (node (lf 1646789) (lf 138000118513706) (lf 1646789) (lf 1646789)) (lf 109412288176133265261609002) (lf 3506553)) (node (node (lf 10994736874783114616866) (lf 9371972926716181774420) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1843401) (lf 16845226072) (lf 1843401) (lf 1843401)) (lf 2089207) (lf 1884262))) (node (node (node (lf 647215) (lf 139653681234026) (lf 647215) (lf 647215)) (node (lf 103916399648923) (lf 1103472078591655956) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675162) (lf 101165002588180) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178785)) (node (node (lf 18143619751945) (lf 8412634126500250615852) (lf 18143619751945) (lf 18143619751945)) (node (lf 1613893) (lf 1130525562998865952) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 909818390100131878) (lf 15772442787) (lf 15772442787)) (lf 3539285)) (node (node (lf 123705863905425) (lf 7822338331533634011208) (lf 123705863905425) (lf 123705863905425)) (node (lf 129207314784459) (lf 16845045808) (lf 129207314784459) (lf 129207314784459)) (lf 61030076833871) (lf 3506559)) (node (node (lf 1417261) (lf 8634103170363527299168) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 738665111585325064) (lf 14698569875) (lf 14698569875)) (lf 2056379) (lf 105565599039546))))) (node (node (node (node (node (lf 286725) (lf 123157785346106) (lf 286725) (lf 286725)) (node (lf 59926672416805) (lf 9150639028225121796196) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132995624981) (lf 7231889363602151653384) (lf 51132995624981) (lf 51132995624981)) (lf 2007261)) (node (node (lf 1433759) (lf 119858310889516) (lf 1433759) (lf 1433759)) (node (lf 9224227824150620029098) (lf 134702523645972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321755) (lf 8191048005539336503318) (lf 6510321755) (lf 6510321755)) (lf 3211559)) (node (node (lf 84122774184073) (lf 8486457131592242069548) (lf 84122774184073) (lf 84122774184073)) (node (lf 55530236715013) (lf 137999715532836) (lf 55530236715013) (lf 55530236715013)) (node (lf 55531981545509) (lf 855777393594843178) (lf 55531981545509) (lf 55531981545509)) (lf 3391835)) (node (node (lf 1008911880453079192) (lf 8634031099575349706824) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1053962173263995074) (lf 16845226032) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 69826438291503) (lf 109961363914776))) (node (node (node (lf 2483101701) (lf 112163608428616) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 1130493675550572552) (lf 3154468903) (lf 3154468903)) (node (lf 14161600663) (lf 891787500392595464) (lf 14161600663) (lf 14161600663)) (lf 3195139)) (node (node (lf 1319057) (lf 125357748158536) (lf 1319057) (lf 1319057)) (node (lf 69823216705583) (lf 1130493676490096662) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451359) (lf 84668301312026) (lf 69825364451359) (lf 69825364451359)) (lf 3375413)) (node (node (lf 1270046982769172498) (lf 7527136375461634375738) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 7822338331541218279556) (lf 134701314867238) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208400238163494748198) (lf 891817192172601406) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3506533)) (node (node (lf 12013887651) (lf 8412670172889455689804) (lf 12013887651) (lf 12013887651)) (node (lf 14832738501) (lf 1130525565012131902) (lf 14832738501) (lf 14832738501)) (lf 2007251) (lf 7379472332187444281368))) (node (node (node (lf 13221666949) (lf 139651667968076) (lf 13221666949) (lf 13221666949)) (node (lf 12550824099) (lf 1130514566271811592) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865689) (lf 8191020978444014092300) (lf 66526426865689) (lf 66526426865689)) (lf 3326217)) (node (node (lf 7748434236364146507923) (lf 125358956118106) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 1130494776270176282) (lf 1581121) (lf 1581121)) (node (lf 17114587295) (lf 101165807894560) (lf 17114587295) (lf 17114587295)) (lf 3408193)) (node (node (lf 2080595991) (lf 8634031091878768312378) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 134701583302698) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 909831584239665214) (lf 1925227) (lf 1925227)) (lf 3482023)) (node (node (lf 6912598055) (lf 8265123246295321624660) (lf 6912598055) (lf 6912598055)) (node (lf 14966972619) (lf 1103503967784779846) (lf 14966972619) (lf 14966972619)) (lf 2023543) (lf 9150638986443679940632))) (node (node (node (lf 95117487743109) (lf 128657893703776) (lf 95117487743109) (lf 95117487743109)) (node (lf 16644513944) (lf 134702523580428) (lf 16644513944) (lf 16644513944)) (node (lf 104576584825608357357961290) (lf 5903633724897170210836) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162391)) (node (node (lf 1252017190694215698) (lf 9371783753541599313964) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 5033746499) (lf 1130496975696117792) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 101166210220070) (lf 7181475939) (lf 7181475939)) (lf 3162443)) (node (node (lf 1318945) (lf 8043735284817523802176) (lf 1318945) (lf 1318945)) (node (lf 50033081294923) (lf 16845832240) (lf 50033081294923) (lf 50033081294923)) (lf 137454725906602) (lf 3391869)) (node (node (lf 102815948431523) (lf 8412724223781565628506) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107603027) (lf 5903624711100845686792) (lf 6107603027) (lf 6107603027)) (lf 206716307161176) (lf 105564659515436)))) (node (node (node (node (lf 548899) (lf 136351925076026) (lf 548899) (lf 548899)) (node (lf 103915460059277) (lf 134699302215688) (lf 103915460059277) (lf 103915460059277)) (node (lf 12544200349672429731908) (lf 891787497708060680) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 2089087)) (node (node (lf 1187857) (lf 128654404042796) (lf 1187857) (lf 1187857)) (node (lf 9224227823600260169882) (lf 1103489670777962516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321741) (lf 828753600967917590) (lf 6510321741) (lf 6510321741)) (lf 3326247)) (node (node (lf 101715094462601) (lf 8265123224305089069100) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926681115941660810297348) (lf 1103489671851704356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13134568224772871192612) (lf 909820589123387434) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3244383)) (node (node (lf 1335331) (lf 8412724213885960978504) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 134703463465030) (lf 42336231399437) (lf 42336231399437)) (lf 13503584176538181550126) (lf 123155503644696))) (node (node (node (lf 4630618117) (lf 125357748158536) (lf 4630618117) (lf 4630618117)) (node (lf 7449468967) (lf 1130496974085505032) (lf 7449468967) (lf 7449468967)) (node (lf 16577519767) (lf 5682263784414951669772) (lf 16577519767) (lf 16577519767)) (lf 3260675)) (node (node (lf 5570207763) (lf 119860458373196) (lf 5570207763) (lf 5570207763)) (node (lf 106115691405471) (lf 134702523662358) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321435) (lf 882790195266093082) (lf 15101321435) (lf 15101321435)) (lf 3522869)) (node (node (lf 120409073901723) (lf 8412580091001303466042) (lf 120409073901723) (lf 120409073901723)) (node (lf 1630279) (lf 138001058676774) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 891820490707484740) (lf 15503777959) (lf 15503777959)) (lf 3359083)) (node (node (lf 6778298403) (lf 9371900864724097204300) (lf 6778298403) (lf 6778298403)) (node (lf 990904631520952460) (lf 1130512371275055172) (lf 990904631520952460) (lf 990904631520952460)) (lf 2023635) (lf 9150449835259330035736))) (node (node (node (lf 9740205143287027277828) (lf 126458065109076) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 2523156) (lf 134699302109192) (lf 2523156) (lf 2523156)) (node (lf 66526426767385) (lf 828753600296828940) (lf 66526426767385) (lf 66526426767385)) (lf 3260685)) (node (node (lf 5704425477) (lf 139652607492186) (lf 5704425477) (lf 5704425477)) (node (lf 106115691421881) (lf 1130507970409906202) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690051105) (lf 909815091565248544) (lf 53332690051105) (lf 53332690051105)) (lf 3178821)) (node (node (lf 6375596055) (lf 8486484160886587736122) (lf 6375596055) (lf 6375596055)) (node (lf 1477229061188665352) (lf 1130507971483648042) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 59930565173291) (lf 108859033845830) (lf 59930565173291) (lf 59930565173291)) (lf 3506547)) (node (node (lf 126455515504802) (lf 9371927890719907987540) (lf 126455515504802) (lf 126455515504802)) (node (lf 1695945) (lf 138002265997386) (lf 1695945) (lf 1695945)) (lf 8523800679) (lf 1572928))) (node (node (node (lf 112159850864772) (lf 128658162139236) (lf 112159850864772) (lf 112159850864772)) (node (lf 34638576050203) (lf 1103492968776024076) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733439179) (lf 828750302298767380) (lf 121510733439179) (lf 121510733439179)) (lf 3293463)) (node (node (lf 1253401) (lf 7822320301741961707564) (lf 1253401) (lf 1253401)) (node (lf 15235326147) (lf 1130507970812559392) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 909828290939273254) (lf 15772459235) (lf 15772459235)) (lf 3342667)) (node (node (lf 10625612834976808763408) (lf 9371900858127027437632) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12175256455500821782594) (lf 138001863180336) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 7315742797) (lf 3506557)) (node (node (lf 129205167055019) (lf 8634103167064992415834) (lf 129205167055019) (lf 129205167055019)) (node (lf 14698586323) (lf 828744803935240200) (lf 14698586323) (lf 14698586323)) (lf 1040507) (lf 119858310889516)))) (node (node (node (node (lf 1597573) (lf 116561118134336) (lf 1597573) (lf 1597573)) (node (lf 103365704237196) (lf 1130484879457419272) (lf 103365704237196) (lf 103365704237196)) (node (lf 121510330671253) (lf 891813890416492552) (lf 121510330671253) (lf 121510330671253)) (lf 14093884496544902529086)) (node (node (lf 2214731785) (lf 125356808634426) (lf 2214731785) (lf 2214731785)) (node (lf 105565801365676) (lf 1130514567077117972) (lf 105565801365676) (lf 105565801365676)) (node (lf 14832853197) (lf 101165136805910) (lf 14832853197) (lf 14832853197)) (lf 3260715)) (node (node (lf 101715631349897) (lf 8412724198492798189612) (lf 101715631349897) (lf 101715631349897)) (node (lf 125908377182403) (lf 1130514568150859812) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369543845) (lf 12348932144) (lf 15369543845) (lf 15369543845)) (lf 3408225)) (node (node (lf 6644129827) (lf 9371954905720602493000) (lf 6644129827) (lf 6644129827)) (node (lf 12249124504285601153036) (lf 138003608961118) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 974931) (lf 136349643374616))) (node (node (node (lf 9463472261) (lf 139651399532616) (lf 9463472261) (lf 9463472261)) (node (lf 12819226791) (lf 138001058430984) (lf 12819226791) (lf 12819226791)) (node (lf 135254024700054) (lf 6272559594774731063308) (lf 135254024700054) (lf 135254024700054)) (lf 3449251)) (node (node (lf 10403094675) (lf 136353133035596) (lf 10403094675) (lf 10403094675)) (node (lf 140200551866543) (lf 1130512368188047382) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321375) (lf 738678305724858400) (lf 15101321375) (lf 15101321375)) (lf 3522871)) (node (node (lf 119859250970779) (lf 9371810782835944980538) (lf 119859250970779) (lf 119859250970779)) (node (lf 1468229558850879559) (lf 1130511269750145062) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 15504023753) (lf 108864000081990) (lf 15504023753) (lf 15504023753)) (lf 3506539)) (node (node (lf 125905692565637) (lf 8486511192379956658252) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731147) (lf 138001863344196) (lf 7449731147) (lf 7449731147)) (lf 2056371) (lf 9371846792941266337816))) (node (node (node (lf 900803498022609028) (lf 123159932829786) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7986470951) (lf 1130485979237498892) (lf 7986470951) (lf 7986470951)) (node (lf 1794139) (lf 76971719917580) (lf 1794139) (lf 1794139)) (lf 3244303)) (node (node (lf 83572884127876) (lf 136354743648356) (lf 83572884127876) (lf 83572884127876)) (node (lf 106115624304824) (lf 134700509888538) (lf 106115624304824) (lf 106115624304824)) (node (lf 12986944728738600517664) (lf 909828290805055524) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3342661)) (node (node (lf 12819112095) (lf 9371972912422530613306) (lf 12819112095) (lf 12819112095)) (node (lf 1646791) (lf 1130514568553513002) (lf 1646791) (lf 1646791)) (lf 61030076604459) (lf 3424633)) (node (node (lf 1400875) (lf 9150593983432754987092) (lf 1400875) (lf 1400875)) (node (lf 13758963857) (lf 134705073340504) (lf 13758963857) (lf 13758963857)) (lf 16712130791) (lf 1785946))) (node (node (node (lf 253969) (lf 136354877866086) (lf 253969) (lf 253969)) (node (lf 105016045559979) (lf 1130525561656688652) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245001371) (lf 765693306419363860) (lf 122610245001371) (lf 122610245001371)) (lf 3244315)) (node (node (lf 18143619768329) (lf 9371846803936382615596) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161633475) (lf 1130514567882424352) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 7305793449980110340134) (lf 15504007363) (lf 15504007363)) (lf 3391829)) (node (node (lf 106113677910169) (lf 9150639008433912496192) (lf 106113677910169) (lf 106113677910169)) (node (lf 120410416455883) (lf 138002265882672) (lf 120410416455883) (lf 120410416455883)) (lf 7315497005) (lf 3408255)) (node (node (lf 1053944579064430763) (lf 9371999951612480929882) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1728707) (lf 720650713075810312) (lf 1728707) (lf 1728707)) (lf 2089211) (lf 128654404042796)))) (node (node (node (node (lf 106663500726404) (lf 126456722931776) (lf 106663500726404) (lf 106663500726404)) (node (lf 3288719403) (lf 1130488177992351752) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 7305766411889671651336) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204511772862)) (node (node (lf 10805715085) (lf 116561118134336) (lf 10805715085) (lf 10805715085)) (node (lf 8523358271) (lf 137998642298900) (lf 8523358271) (lf 8523358271)) (node (lf 1008927827197329612) (lf 999881586957287446) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3211569)) (node (node (lf 828750302635278472) (lf 9150611975841031946284) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 125908377247941) (lf 1130525563267301412) (lf 125908377247941) (lf 125908377247941)) (node (lf 65428391780423) (lf 111056580591664) (lf 65428391780423) (lf 65428391780423)) (lf 3375461)) (node (node (lf 15235063971) (lf 9150639012831959007304) (lf 15235063971) (lf 15235063971)) (node (lf 13758980237) (lf 1130512370872401982) (lf 13758980237) (lf 13758980237)) (lf 1666398940256026706) (lf 123155503644696))) (node (node (node (lf 10000375941) (lf 125358016593996) (lf 10000375941) (lf 10000375941)) (node (lf 1369129474381430828) (lf 1130511267736879112) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 66526963769429) (lf 7231790286609372577804) (lf 66526963769429) (lf 66526963769429)) (lf 3211529)) (node (node (lf 12013723795) (lf 126458065109076) (lf 12013723795) (lf 12013723795)) (node (lf 1144019871287689374) (lf 1130525562327777302) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 14967070879) (lf 87966836195360) (lf 14967070879) (lf 14967070879)) (lf 3522875)) (node (node (lf 2214846491) (lf 9371846811632964010042) (lf 2214846491) (lf 2214846491)) (node (lf 15503777987) (lf 134701315194918) (lf 15503777987) (lf 15503777987)) (node (lf 2040037) (lf 12348932184) (lf 2040037) (lf 2040037)) (lf 3162479)) (node (node (lf 1026915284114751620) (lf 8634103159368411021388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695947) (lf 138001863524420) (lf 1695947) (lf 1695947)) (lf 9224480056518695862450) (lf 9150539907251877609496))) (node (node (node (lf 1155085) (lf 136354072559706) (lf 1155085) (lf 1155085)) (node (lf 170432221462550) (lf 1130494775330652172) (lf 170432221462550) (lf 170432221462550)) (node (lf 51133398212635) (lf 7305766414088694906892) (lf 51133398212635) (lf 51133398212635)) (lf 3178773)) (node (node (lf 116558232961156) (lf 139654620758136) (lf 116558232961156) (lf 116558232961156)) (node (lf 1597507) (lf 137999044952090) (lf 1597507) (lf 1597507)) (node (lf 15101304993) (lf 891802892078989348) (lf 15101304993) (lf 15101304993)) (lf 3260743)) (node (node (lf 14966579355) (lf 7822320312737077985344) (lf 14966579355) (lf 14966579355)) (node (lf 13490495625) (lf 1130525563669954602) (lf 13490495625) (lf 13490495625)) (lf 109412288167125515646877738) (lf 3539321)) (node (node (lf 10994736881380318609451) (lf 9150621005030519259220) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1646737) (lf 138003608354910) (lf 1646737) (lf 1646737)) (lf 2023655) (lf 1917034))) (node (node (node (lf 1216014783430770704) (lf 139654620758136) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 103916399583387) (lf 1103473178103300116) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029609626) (lf 855765298966937620) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211553)) (node (node (lf 48930482233365) (lf 8633995055385167888428) (lf 48930482233365) (lf 48930482233365)) (node (lf 46734143692867) (lf 137999447605280) (lf 46734143692867) (lf 46734143692867)) (node (lf 8634112179769926238370) (lf 999890383050309670) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178841)) (node (node (lf 123708011454617) (lf 8633995070778330677320) (lf 123708011454617) (lf 123708011454617)) (node (lf 129207314768067) (lf 134705073340464) (lf 129207314768067) (lf 129207314768067)) (lf 61030076833839) (lf 3539327)) (node (node (lf 26941055131685) (lf 9150612004428334268512) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 828753600028393480) (lf 1744981) (lf 1744981)) (lf 893021) (lf 109963645616186))))) (node (node (node (node (node (lf 548869) (lf 125356808634426) (lf 548869) (lf 548869)) (node (lf 59926403915789) (lf 9372063007504822370404) (lf 59926403915789) (lf 59926403915789)) (node (lf 51133264076821) (lf 7305676339897124077576) (lf 51133264076821) (lf 51133264076821)) (lf 2007229)) (node (node (lf 1695903) (lf 123156845821996) (lf 1695903) (lf 1695903)) (node (lf 9224227824150620029082) (lf 138001058529300) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869909) (lf 828750302432985110) (lf 6241869909) (lf 6241869909)) (lf 3227943)) (node (node (lf 101715094462613) (lf 8634031084182186917932) (lf 101715094462613) (lf 101715094462613)) (node (lf 55531042086981) (lf 134702523777060) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162274341) (lf 7305793452179133595690) (lf 59930162274341) (lf 59930162274341)) (lf 3440987)) (node (node (lf 1008911880453079184) (lf 9150539933640156676168) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1053962173398212802) (lf 134702926594110) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 13503584176538450182190) (lf 112160387203096))) (node (node (node (lf 4630585349) (lf 116561655005256) (lf 4630585349) (lf 4630585349)) (node (lf 4228243499) (lf 1103473177297993736) (lf 4228243499) (lf 4228243499)) (node (lf 16577716423) (lf 909801897425715208) (lf 16577716423) (lf 16577716423)) (lf 3219847)) (node (node (lf 1204243) (lf 128656283091016) (lf 1204243) (lf 1204243)) (node (lf 69823216705567) (lf 1130494776001740822) (lf 69823216705567) (lf 69823216705567)) (node (lf 12913153249393756454942) (lf 101165405241370) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391797)) (node (node (lf 1270064574955216914) (lf 7822284280641524072506) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 8412634141899923931268) (lf 137999849750566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007367) (lf 909831590682116158) (lf 15504007367) (lf 15504007367)) (lf 3359079)) (node (node (lf 15235113123) (lf 8486457149184428113996) (lf 15235113123) (lf 15235113123)) (node (lf 13758931085) (lf 104461859930174) (lf 13758931085) (lf 13758931085)) (lf 2007219) (lf 7822194189957278826520))) (node (node (node (lf 13221798021) (lf 119860995244116) (lf 13221798021) (lf 13221798021)) (node (lf 12550824083) (lf 134699301928968) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769417) (lf 666609718046916620) (lf 66526963769417) (lf 66526963769417)) (lf 3178765)) (node (node (lf 1220629) (lf 126458467762266) (lf 1220629) (lf 1220629)) (node (lf 35738356162593) (lf 1130496975293464602) (lf 35738356162593) (lf 35738356162593)) (node (lf 9371954918371161129118) (lf 855771896036704288) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3440961)) (node (node (lf 4228112411) (lf 9150539925943575281722) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 138000118186026) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030211084387) (lf 999903577189843006) (lf 61030211084387) (lf 61030211084387)) (lf 3359091)) (node (node (lf 1324114368627269666) (lf 8412697198885266473044) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 14966972615) (lf 1130525565549002822) (lf 14966972615) (lf 14966972615)) (lf 8523817079) (lf 9372062965723380514840))) (node (node (node (lf 112711552868493) (lf 136354475212896) (lf 112711552868493) (lf 112711552868493)) (node (lf 136352328261784) (lf 1130507969470382092) (lf 136352328261784) (lf 136352328261784)) (node (lf 104576584816600607743361050) (lf 828744804740546580) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211543)) (node (node (lf 10268893331) (lf 8633941012189639344172) (lf 10268893331) (lf 10268893331)) (node (lf 13356277955) (lf 137999447097376) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 855785095410728998) (lf 7181492323) (lf 7181492323)) (lf 3195211)) (node (node (lf 53330676293663) (lf 8265096213702441074752) (lf 53330676293663) (lf 53330676293663)) (node (lf 58829979623499) (lf 134702925594672) (lf 58829979623499) (lf 58829979623499)) (lf 137454725709994) (lf 3416479)) (node (node (lf 129204227498147) (lf 8634085152666482901082) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107586579) (lf 828743704423596040) (lf 6107586579) (lf 6107586579)) (lf 25233924184) (lf 109962706092076)))) (node (node (node (node (lf 1161964990027153412) (lf 139650460008506) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 103915460010125) (lf 1103458883646619656) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544200349672429731860) (lf 74772696662024) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 69826975227967)) (node (node (lf 1140957193) (lf 136350985551916) (lf 1140957193) (lf 1140957193)) (node (lf 12953559227) (lf 882786899080019988) (lf 12953559227) (lf 12953559227)) (node (lf 6241820749) (lf 765694405930991638) (lf 6241820749) (lf 6241820749)) (lf 3162411)) (node (node (lf 88520954912905) (lf 8412697176895033917484) (lf 88520954912905) (lf 88520954912905)) (node (lf 97926681115943859833552900) (lf 1103490771363348516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1603340847750348836) (lf 999892582073565226) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3277151)) (node (node (lf 2617548835) (lf 8486511190180933402696) (lf 2617548835) (lf 2617548835)) (node (lf 59928551661581) (lf 138001998348358) (lf 59928551661581) (lf 59928551661581)) (lf 110621361574202983892762670) (lf 125354526933016))) (node (node (node (lf 2483200005) (lf 126457259802696) (lf 2483200005) (lf 2483200005)) (node (lf 7449600047) (lf 134699301601288) (lf 7449600047) (lf 7449600047)) (node (lf 135254830104774) (lf 5903624713299868942348) (lf 135254830104774) (lf 135254830104774)) (lf 3285391)) (node (node (lf 1812127763) (lf 123158993305676) (lf 1812127763) (lf 1812127763)) (node (lf 140200686117051) (lf 1130507970141470742) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202833862875) (lf 891797394520850458) (lf 140202833862875) (lf 140202833862875)) (lf 3359031)) (node (node (lf 120409073868947) (lf 8486367067296275890234) (lf 120409073868947) (lf 120409073868947)) (node (lf 1468216364308684866) (lf 1103486373450989606) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1108012517094375590) (lf 107764488273988) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391851)) (node (node (lf 6778363941) (lf 8265123241897275113548) (lf 6778363941) (lf 6778363941)) (node (lf 1695823) (lf 1103492972534120516) (lf 1695823) (lf 1695823)) (lf 2023603) (lf 7822320290746845429784))) (node (node (node (lf 1188989885118226436) (lf 128657088397396) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 20669825044) (lf 137997836992520) (lf 20669825044) (lf 20669825044)) (node (lf 12691792317210304249880) (lf 7010510422517748121612) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3293453)) (node (node (lf 10182981044251920580612) (lf 125359358771296) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115691421857) (lf 1130511268944838682) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332690018337) (lf 828753601907441700) (lf 53332690018337) (lf 53332690018337)) (lf 3195205)) (node (node (lf 6375858207) (lf 8634058113476532584506) (lf 6375858207) (lf 6375858207)) (node (lf 13490512069) (lf 1103489672254357546) (lf 13490512069) (lf 13490512069)) (node (lf 59930564976683) (lf 999910174259609674) (lf 59930564976683) (lf 59930564976683)) (lf 3252619)) (node (node (lf 15436406946) (lf 8412724220483030745172) (lf 15436406946) (lf 15436406946)) (node (lf 1843407) (lf 1130525565817438282) (lf 1843407) (lf 1843407)) (lf 1040503) (lf 1638472))) (node (node (node (lf 918828891648401540) (lf 136354743648356) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1414197357364863018) (lf 1130514566540247052) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 121510733373595) (lf 720657310145576980) (lf 121510733373595) (lf 121510733373595)) (lf 3326231)) (node (node (lf 18143619768341) (lf 8265042159511796252716) (lf 18143619768341) (lf 18143619768341)) (node (lf 13624729795) (lf 1103489671583268896) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 101166210547750) (lf 15369789635) (lf 15369789635)) (lf 3391821)) (node (node (lf 10625756950164884619280) (lf 9371927879724791709760) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12175328513094859710530) (lf 134703462531120) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 7315742765) (lf 3539325)) (node (node (lf 129205167022243) (lf 9150612001129799385178) (lf 129205167022243) (lf 129205167022243)) (node (lf 14295916739) (lf 675614716802023432) (lf 14295916739) (lf 14295916739)) (lf 1007723) (lf 123156845821996)))) (node (node (node (node (lf 1335443) (lf 119859653066816) (lf 1335443) (lf 1335443)) (node (lf 846771849111306380) (lf 1103464381204840456) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098999269653364932) (lf 101164197281800) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 14093884496544902398014)) (node (node (lf 3288473609) (lf 126456320278586) (lf 3288473609) (lf 3288473609)) (node (lf 1564735) (lf 134700107235348) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 855766398478565398) (lf 15101305045) (lf 15101305045)) (lf 3309867)) (node (node (lf 720660063086346376) (lf 8634085127377715462188) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 117111747322053) (lf 134701180977188) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099004218327990436) (lf 891820483057057840) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3440993)) (node (node (lf 11208532131) (lf 8634103157169387765832) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939107644646129676) (lf 16443179118) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1007715) (lf 139648178307096))) (node (node (node (lf 10000343173) (lf 116561923440716) (lf 10000343173) (lf 10000343173)) (node (lf 104465350082726) (lf 1103486371437723656) (lf 104465350082726) (lf 104465350082726)) (node (lf 135254830006422) (lf 666609713886167052) (lf 135254830006422) (lf 135254830006422)) (lf 3547567)) (node (node (lf 12013707411) (lf 119860995244116) (lf 12013707411) (lf 12013707411)) (node (lf 140200551866527) (lf 1130514567211335702) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862815) (lf 828753601639006240) (lf 140202833862815) (lf 140202833862815)) (lf 3359035)) (node (node (lf 119859250946194) (lf 7822320309438543102010) (lf 119859250946194) (lf 119859250946194)) (node (lf 1468229558850871362) (lf 1130512369261789222) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 2040039) (lf 111063023157322) (lf 2040039) (lf 2040039)) (lf 3539307)) (node (node (lf 94569074278532) (lf 8634085144969901506636) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989319) (lf 1103503967650562116) (lf 6375989319) (lf 6375989319)) (lf 1859795) (lf 9150503878454858579992))) (node (node (node (lf 109960827576452) (lf 125358956118106) (lf 109960827576452) (lf 109960827576452)) (node (lf 7986470935) (lf 1130491476795719692) (lf 7986470935) (lf 7986470935)) (node (lf 52233044189211) (lf 855785093665898508) (lf 52233044189211) (lf 52233044189211)) (lf 3260687)) (node (node (lf 954846693886673028) (lf 139653278580836) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115624304800) (lf 137999044771866) (lf 106115624304800) (lf 106115624304800)) (node (lf 1585320401457348640) (lf 101166076510244) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3162439)) (node (node (lf 14966595743) (lf 8634112156672061128762) (lf 14966595743) (lf 14966595743)) (node (lf 13490512009) (lf 134701583630378) (lf 13490512009) (lf 13490512009)) (lf 58830516477995) (lf 3449251)) (node (node (lf 58827831877675) (lf 9371954912317672259668) (lf 58827831877675) (lf 58827831877675)) (node (lf 1843405) (lf 138003608223832) (lf 1843405) (lf 1843405)) (lf 2040055) (lf 1835104))) (node (node (node (lf 647185) (lf 139653412798566) (lf 647185) (lf 647185)) (node (lf 105016045559963) (lf 137998105427980) (lf 105016045559963) (lf 105016045559963)) (node (lf 120410684874907) (lf 81369766428692) (lf 120410684874907) (lf 120410684874907)) (lf 3277083)) (node (node (lf 48930482233367) (lf 7822338316140471222316) (lf 48930482233367) (lf 48930482233367)) (node (lf 15235375299) (lf 134700912541728) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 882796792335859750) (lf 15504007331) (lf 15504007331)) (lf 3473749)) (node (node (lf 123705863954585) (lf 9371999937318829768768) (lf 123705863954585) (lf 123705863954585)) (node (lf 120410282221763) (lf 16442392624) (lf 120410282221763) (lf 120410282221763)) (lf 13429720636300764741676) (lf 3441023)) (node (node (lf 1053944578930204834) (lf 9372063002007264231514) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1728659) (lf 7231862342004387381256) (lf 1728659) (lf 1728659)) (lf 2056427) (lf 136350985551916)))) (node (node (node (node (lf 1089541) (lf 128655746220096) (lf 1089541) (lf 1089541)) (node (lf 3288719399) (lf 1103469878763061256) (lf 3288719399) (lf 3288719399)) (node (lf 1098999269653250196) (lf 855758701897170952) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1148555360443547838)) (node (node (lf 1187981) (lf 119859653066816) (lf 1187981) (lf 1187981)) (node (lf 69823350956063) (lf 1130488178931875862) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826911) (lf 720660608680460314) (lf 1826911) (lf 1826911)) (lf 3244337)) (node (node (lf 828750302635262088) (lf 9150638997438796218412) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 117111747289221) (lf 137999716040740) (lf 117111747289221) (lf 117111747289221)) (node (lf 65428391780391) (lf 122052099637296) (lf 65428391780391) (lf 65428391780391)) (lf 3391845)) (node (node (lf 11476983971) (lf 9372062992111659581512) (lf 11476983971) (lf 11476983971)) (node (lf 121509793849541) (lf 1130514569895690302) (lf 121509793849541) (lf 121509793849541)) (lf 2023669) (lf 125354526933016))) (node (node (node (lf 11074117765) (lf 126457528238156) (lf 11074117765) (lf 11074117765)) (node (lf 1369121227842879504) (lf 1103490769484300296) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53332287332377) (lf 7305577262904345001996) (lf 53332287332377) (lf 53332287332377)) (lf 3227913)) (node (node (lf 14161207443) (lf 128657088397396) (lf 14161207443) (lf 14161207443)) (node (lf 9371810785588751483038) (lf 137998776516630) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202699612367) (lf 855785095008075808) (lf 140202699612367) (lf 140202699612367)) (lf 3277119)) (node (node (lf 2214846487) (lf 8633995063081749282874) (lf 2214846487) (lf 2214846487)) (node (lf 15503843527) (lf 137999850078246) (lf 15503843527) (lf 15503843527)) (node (lf 1876169) (lf 7305793463174249873470) (lf 1876169) (lf 1876169)) (lf 3285391)) (node (node (lf 125355869642884) (lf 9150611993433217990732) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695943) (lf 1130514570432561222) (lf 1695943) (lf 1695943)) (lf 2040053) (lf 9371900836136794882072))) (node (node (node (lf 1206988890464952324) (lf 139652607492186) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 136902151184537) (lf 1130496974353940492) (lf 136902151184537) (lf 136902151184537)) (node (lf 52232909905947) (lf 855760900920426508) (lf 52232909905947) (lf 52232909905947)) (lf 3195157)) (node (node (lf 116558434312324) (lf 7084387488397454164012) (lf 116558434312324) (lf 116558434312324)) (node (lf 4765294659) (lf 1103472079396962336) (lf 4765294659) (lf 4765294659)) (node (lf 123709958095008) (lf 909817290588504100) (lf 123709958095008) (lf 123709958095008)) (lf 3293511)) (node (node (lf 12819095703) (lf 8265042170506912530496) (lf 12819095703) (lf 12819095703)) (node (lf 13490495625) (lf 134701583810602) (lf 13490495625) (lf 13490495625)) (lf 109412288176132714901618730) (lf 3187075)) (node (node (lf 10994736881380318601250) (lf 9371981933915436531796) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1843345) (lf 5460866824533992112136) (lf 1843345) (lf 1843345)) (lf 2039929) (lf 2031736))) (node (node (node (lf 1302673) (lf 102266124582956) (lf 1302673) (lf 1302673)) (node (lf 105015911276715) (lf 1130496974890811412) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224362949183415074970) (lf 882786896731209748) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244321)) (node (node (lf 48929945329673) (lf 9150503889449974857772) (lf 48929945329673) (lf 48929945329673)) (node (lf 46734412161093) (lf 1130494776941264932) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 101166478655530) (lf 1876069) (lf 1876069)) (lf 3277145)) (node (node (lf 123708011454609) (lf 9150503904843137646664) (lf 123708011454609) (lf 123708011454609)) (node (lf 981897982156300482) (lf 138003608223792) (lf 981897982156300482) (lf 981897982156300482)) (lf 69826438324303) (lf 1245208)) (node (node (lf 26941055131661) (lf 9150621011627589025888) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972369477) (lf 7231871349203642138632) (lf 48933972369477) (lf 48933972369477)) (lf 208915397443676) (lf 112162668904506))))) (node (node (node (node (node (lf 286739) (lf 126456320278586) (lf 286739) (lf 286739)) (node (lf 103915460059301) (lf 9150639029324633423974) (lf 103915460059301) (lf 103915460059301)) (node (lf 48933972254741) (lf 765686709349597192) (lf 48933972254741) (lf 48933972254741)) (lf 1810621)) (node (node (lf 1695919) (lf 125355869110316) (lf 1695919) (lf 1695919)) (node (lf 9224227824150619963546) (lf 1103486372243030036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241869901) (lf 720658409657204758) (lf 6241869901) (lf 6241869901)) (lf 3260711)) (node (node (lf 88520954929289) (lf 9150539918246993887276) (lf 88520954929289) (lf 88520954929289)) (node (lf 97926090784102505085681668) (lf 1103486373316771876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603340847750594628) (lf 882798991359115306) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3162463)) (node (node (lf 8265006124671624741008) (lf 9371900862525073948744) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1679437) (lf 138001461477438) (lf 1679437) (lf 1679437)) (lf 13503516619794991923246) (lf 116558433779736))) (node (node (node (lf 1409392645) (lf 119860189937736) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 1130494775062216712) (lf 7449468971) (lf 7449468971)) (node (lf 14966907031) (lf 74774173384712) (lf 14966907031) (lf 14966907031)) (lf 3227907)) (node (node (lf 1543675923) (lf 136352864600136) (lf 1543675923) (lf 1543675923)) (node (lf 96114251527134608856825886) (lf 1130496975025029142) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12913288357932668928030) (lf 855768597501820954) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3424565)) (node (node (lf 1270064576834289691) (lf 8043645209526441345082) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8412670170696942895236) (lf 134702523793446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007335) (lf 104465953390654) (lf 15504007335) (lf 15504007335)) (lf 3424615)) (node (node (lf 8338730055520019054755) (lf 8634031101774372962380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14832738445) (lf 138001460871230) (lf 14832738445) (lf 14832738445)) (lf 2056439) (lf 8264916047727113371672))) (node (node (node (lf 1122313) (lf 123159530176596) (lf 1122313) (lf 1122313)) (node (lf 102266595197074) (lf 137997836812296) (lf 102266595197074) (lf 102266595197074)) (node (lf 53332287234073) (lf 675616915825278988) (lf 53332287234073) (lf 53332287234073)) (lf 3195149)) (node (node (lf 5704425491) (lf 128657491050586) (lf 5704425491) (lf 5704425491)) (node (lf 175926223028272) (lf 137999044444186) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 882793493800976416) (lf 1843297) (lf 1843297)) (lf 3522881)) (node (node (lf 6375596059) (lf 9371900854828492554298) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964745) (lf 134702523826218) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030211084363) (lf 891820485741428804) (lf 61030211084363) (lf 61030211084363)) (lf 3391859)) (node (node (lf 127005338427555) (lf 8486484175180238897236) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893214409) (lf 138001997742150) (lf 13893214409) (lf 13893214409)) (lf 8121147495) (lf 1409068))) (node (node (node (lf 112711552835717) (lf 139653010145376) (lf 112711552835717) (lf 112711552835717)) (node (lf 136352328261784) (lf 1103490769752735756) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610379350227) (lf 675621313871790100) (lf 122610379350227) (lf 122610379350227)) (lf 3227927)) (node (node (lf 10671562903) (lf 9371810775139363586092) (lf 10671562903) (lf 10671562903)) (node (lf 13624713411) (lf 134702523744288) (lf 13624713411) (lf 13624713411)) (node (lf 6913024035) (lf 882806693175001126) (lf 6913024035) (lf 6913024035)) (lf 3244363)) (node (node (lf 53330676293657) (lf 8412670166292385923136) (lf 53330676293657) (lf 53330676293657)) (node (lf 58829979639883) (lf 138001460478000) (lf 58829979639883) (lf 58829979639883)) (lf 1126029114627145898) (lf 3441021)) (node (node (lf 129205167038635) (lf 9150593986731289870426) (lf 129205167038635) (lf 129205167038635)) (node (lf 12470404363979179180050) (lf 666607517547266056) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 136905708437688) (lf 112161729380396)))) (node (node (node (node (lf 1204357) (lf 109964048269376) (lf 1204357) (lf 1204357)) (node (lf 103365704237220) (lf 1130480481410842632) (lf 103365704237220) (lf 103365704237220)) (node (lf 12544200348022960848916) (lf 855785093397463048) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 69826438225983)) (node (node (lf 2214731789) (lf 139649520484396) (lf 2214731789) (lf 2214731789)) (node (lf 12685107373) (lf 1130511268542185492) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 82469278056470) (lf 15101305051) (lf 15101305051)) (lf 3195179)) (node (node (lf 101715631349909) (lf 8634058105779951190060) (lf 101715631349909) (lf 101715631349909)) (node (lf 117111478853827) (lf 1130512369127571492) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789637) (lf 104465953177648) (lf 15369789637) (lf 15369789637)) (lf 3318163)) (node (node (lf 2885984291) (lf 8634085142770878251080) (lf 2885984291) (lf 2885984291)) (node (lf 12249124504285601153092) (lf 138002266783818) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1007735) (lf 126454038577176))) (node (node (node (lf 4630683653) (lf 128656283091016) (lf 4630683653) (lf 4630683653)) (node (lf 11745452199) (lf 137997836484616) (lf 11745452199) (lf 11745452199)) (node (lf 122059885166742) (lf 6051198665889813790732) (lf 122059885166742) (lf 122059885166742)) (lf 3293443)) (node (node (lf 5570256915) (lf 125358016593996) (lf 5570256915) (lf 5570256915)) (node (lf 140200686117039) (lf 1103489670912180246) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101321423) (lf 909811793030365210) (lf 15101321423) (lf 15101321423)) (lf 3408183)) (node (node (lf 102265185853586) (lf 8633941019886220738618) (lf 102265185853586) (lf 102265185853586)) (node (lf 12027736546106405347394) (lf 1130507971215212582) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1892581) (lf 107764488454212) (lf 1892581) (lf 1892581)) (lf 3441003)) (node (node (lf 6778298373) (lf 9150566957436944203852) (lf 6778298373) (lf 6778298373)) (node (lf 5302214727) (lf 1130514570298343492) (lf 5302214727) (lf 5302214727)) (lf 2056419) (lf 8265042148516679974936))) (node (node (node (lf 1188989885655154697) (lf 136353669906516) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 20669825044) (lf 1103463281961631756) (lf 20669825044) (lf 20669825044)) (node (lf 12691900403601361141784) (lf 747674509863337996) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3162383)) (node (node (lf 117108257235091) (lf 128657893703776) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115691389089) (lf 1130512368456482842) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332555800609) (lf 828755800930730020) (lf 53332555800609) (lf 53332555800609)) (lf 3227973)) (node (node (lf 10805829787) (lf 9371927876426256826426) (lf 10805829787) (lf 10805829787)) (node (lf 13490512069) (lf 1130511270018580522) (lf 13490512069) (lf 13490512069)) (node (lf 61030076801099) (lf 111058057101386) (lf 61030076801099) (lf 61030076801099)) (lf 3375481)) (node (node (lf 15436464295) (lf 8486511196778003169364) (lf 15436464295) (lf 15436464295)) (node (lf 15101173961) (lf 134703731294282) (lf 15101173961) (lf 15101173961)) (lf 974951) (lf 1671244))) (node (node (node (lf 112161729937549) (lf 139653278580836) (lf 112161729937549) (lf 112161729937549)) (node (lf 1414197357364863002) (lf 134699570364428) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 122610245066955) (lf 738671708655091732) (lf 122610245066955) (lf 122610245066955)) (lf 3162395)) (node (node (lf 13745439023113) (lf 8633977040986658373676) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161600707) (lf 1130511269347491872) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 999900283486847014) (lf 15369789603) (lf 15369789603)) (lf 3490125)) (node (node (lf 10625756967207516225552) (lf 9150593972437638709312) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12175328519692063703115) (lf 138001997414448) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 7315693645) (lf 3359103)) (node (node (lf 837765199746654370) (lf 9371972930014716657754) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14295916691) (lf 693629115311538184) (lf 14295916691) (lf 14295916691)) (lf 1007707) (lf 125355869110316)))) (node (node (node (node (lf 1597587) (lf 123158187999296) (lf 1597587) (lf 1597587)) (node (lf 103365704188044) (lf 1130485978969063432) (lf 103365704188044) (lf 103365704188044)) (node (lf 1098999269653364884) (lf 101164197462024) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140204310257855)) (node (node (lf 3288604689) (lf 128655343566906) (lf 3288604689) (lf 3288604689)) (node (lf 4362592315) (lf 137998642118676) (lf 4362592315) (lf 4362592315)) (node (lf 15101305037) (lf 8191210135125922136086) (lf 15101305037) (lf 15101305037)) (lf 3326251)) (node (node (lf 828750302635278484) (lf 9150593961442522431532) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 125908377215173) (lf 90168208588836) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 107758045659184) (lf 1892455) (lf 1892455)) (lf 3490145)) (node (node (lf 11476967587) (lf 9150611991234194735176) (lf 11476967587) (lf 11476967587)) (node (lf 13758980293) (lf 16845832302) (lf 13758980293) (lf 13758980293)) (lf 1007699) (lf 109961363914776))) (node (node (node (lf 11074084997) (lf 119860458373196) (lf 11074084997) (lf 11074084997)) (node (lf 35737416605713) (lf 1130507969201946632) (lf 35737416605713) (lf 35737416605713)) (node (lf 1108007568218308758) (lf 828743704692031500) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3383707)) (node (node (lf 14161191059) (lf 123159530176596) (lf 14161191059) (lf 14161191059)) (node (lf 864796144299262110) (lf 134700241453078) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14967070927) (lf 747685504979615776) (lf 14967070927) (lf 14967070927)) (lf 3391803)) (node (node (lf 981886983952621714) (lf 8265042167208377647162) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 15503794375) (lf 1103492970520854566) (lf 15503794375) (lf 15503794375)) (node (lf 1892553) (lf 111063023337546) (lf 1892553) (lf 1892553)) (lf 3178861)) (node (node (lf 125355869642914) (lf 9150593979034708475980) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731143) (lf 1130525565414785092) (lf 7449731143) (lf 7449731143)) (lf 1859763) (lf 8265096191712208519192))) (node (node (node (lf 109961364447364) (lf 126458467762266) (lf 109961364447364) (lf 109961364447364)) (node (lf 170432221659174) (lf 1103472078054785036) (lf 170432221659174) (lf 170432221659174)) (node (lf 51133398278219) (lf 101164465717260) (lf 51133398278219) (lf 51133398278219)) (lf 3293455)) (node (node (lf 116558434312338) (lf 136355146301546) (lf 116558434312338) (lf 116558434312338)) (node (lf 106115624272032) (lf 1130525562596212762) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101321437) (lf 7305793448880598712356) (lf 15101321437) (lf 15101321437)) (lf 3211591)) (node (node (lf 10671579287) (lf 9371999934020294885434) (lf 10671579287) (lf 10671579287)) (node (lf 13490512009) (lf 93466743472170) (lf 13490512009) (lf 13490512009)) (lf 109412288176133265261609034) (lf 3473785)) (node (node (lf 10994520702001000833058) (lf 9150611997831264501844) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1679505) (lf 16442572888) (lf 1679505) (lf 1679505)) (lf 17114783975) (lf 1867876))) (node (node (node (lf 647199) (lf 136355146301546) (lf 647199) (lf 647199)) (node (lf 103916399648939) (lf 1130491477332590612) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675210) (lf 855785094202769428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293467)) (node (node (lf 48929945346057) (lf 8265060173910305767468) (lf 48929945346057) (lf 48929945346057)) (node (lf 8338874188302428700867) (lf 137999447425056) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442819) (lf 891803991590617126) (lf 15772442819) (lf 15772442819)) (lf 3490133)) (node (node (lf 106113677861009) (lf 9372062987713613070400) (lf 106113677861009) (lf 106113677861009)) (node (lf 129206375243971) (lf 8255111216) (lf 129206375243971) (lf 129206375243971)) (lf 69826438324327) (lf 3473791)) (node (node (lf 1053944579064422562) (lf 8486529217773582450784) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14698569923) (lf 7305649318299359805448) (lf 14698569923) (lf 14698569923)) (lf 2056411) (lf 139649520484396)))) (node (node (node (node (lf 872488965) (lf 136352327729216) (lf 872488965) (lf 872488965)) (node (lf 4228259887) (lf 1130491476527284232) (lf 4228259887) (lf 4228259887)) (node (lf 14967005383) (lf 882780299661443080) (lf 14967005383) (lf 14967005383)) (lf 140204511576254)) (node (node (lf 10805715081) (lf 112163608428616) (lf 10805715081) (lf 10805715081)) (node (lf 4228341807) (lf 1130491477466808342) (lf 4228341807) (lf 4228341807)) (node (lf 53332690034767) (lf 828753601236353050) (lf 53332690034767) (lf 53332690034767)) (lf 3260721)) (node (node (lf 1269787) (lf 9371999926323713490988) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 1103475378334548006) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 7382695984) (lf 61029808136231) (lf 61029808136231)) (lf 3424613)) (node (node (lf 12013854883) (lf 8043735291414593568844) (lf 12013854883) (lf 12013854883)) (node (lf 112713566560397) (lf 134702925807678) (lf 112713566560397) (lf 112713566560397)) (lf 2056437) (lf 126454038577176))) (node (node (node (lf 13221601413) (lf 128656551526476) (lf 13221601413) (lf 13221601413)) (node (lf 11215908654132681342992) (lf 1130512367248523272) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426865737) (lf 7453151215494289850380) (lf 66526426865737) (lf 66526426865737)) (lf 3260681)) (node (node (lf 12013756563) (lf 136353669906516) (lf 12013756563) (lf 12013756563)) (node (lf 1144019871287591070) (lf 1130491477735243802) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202699612319) (lf 882806692772347936) (lf 140202699612319) (lf 140202699612319)) (lf 3309887)) (node (node (lf 4228128799) (lf 8043735281518988918842) (lf 4228128799) (lf 4228128799)) (node (lf 1035941177416278210) (lf 1130525563401519142) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 2040009) (lf 882809986475393086) (lf 2040009) (lf 2040009)) (lf 3309935)) (node (node (lf 1368103) (lf 9150639015030982262860) (lf 1368103) (lf 1368103)) (node (lf 1827023) (lf 134703462678598) (lf 1827023) (lf 1827023)) (lf 2007269) (lf 9150566928849641881624))) (node (node (node (lf 1207006482650996740) (lf 125359358771296) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 12886417560) (lf 134699570036748) (lf 12886417560) (lf 12886417560)) (node (lf 52232909840411) (lf 999876089399148556) (lf 52232909840411) (lf 52232909840411)) (lf 3227925)) (node (node (lf 1237015) (lf 8043618180232095678508) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 1130493677161185312) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 999889283538681892) (lf 1859683) (lf 1859683)) (lf 3342663)) (node (node (lf 14966579351) (lf 9150485886046581620800) (lf 14966579351) (lf 14966579351)) (node (lf 1646729) (lf 138000118693930) (lf 1646729) (lf 1646729)) (lf 129207851638955) (lf 3219847)) (node (node (lf 102816082665643) (lf 9150639019429028773972) (lf 102816082665643) (lf 102816082665643)) (node (lf 1008919579920498832) (lf 630578720528236552) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 206716307161176) (lf 2080894))) (node (node (node (lf 1433745) (lf 109962706092076) (lf 1433745) (lf 1433745)) (node (lf 105015911211163) (lf 134700106907668) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956382669815962) (lf 7010456384819777716246) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277089)) (node (node (lf 48930482233353) (lf 8265096202707324796972) (lf 48930482233353) (lf 48930482233353)) (node (lf 55530505183301) (lf 1130496975964553252) (lf 55530505183301) (lf 55530505183301)) (node (lf 59930162520133) (lf 909828291207708714) (lf 59930162520133) (lf 59930162520133)) (lf 3342681)) (node (node (lf 864779649745617040) (lf 8265096218100487585864) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1053955576194228418) (lf 16442572848) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 69826438324271) (lf 102264782405656)) (node (node (lf 24741897609229) (lf 9150639026026098540640) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972369429) (lf 7305658325498614562824) (lf 48933972369429) (lf 48933972369429)) (lf 2056413) (lf 116560715481146))))))
set_option maxRecDepth 524288 in
private def p28576 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c431c86dd1d053a8e329807a9d4301ec32786530c4218a431c86d91d073a0c0264e9f8e9a1b6274ec6890e1e1b7274dc6a104793a6657c8e2117253a5e0c881c49d2b2dbc749c51f1d2138b62fb85f51c593a4617183349d1f17dc2fa83b3076e3a365b98dbd16dd39266de8bc49c8f17dc2f983b91afa2d6a15ec62d1c8e0af47244e8b8bf217cc0a982c09d1300dc6cb4e6f8c8e399e3af869a9c1f00d4028490f8776022215ece5f1c5e08cc2fc85f70bea17cc15e82b9058207241618085027205840ac8019031606541c2890f158e29845818b4516fa2dcc22f81ff0fd5243e7078e6f121e07ec0fe8a589c1f17dc52e8aff158a2d4c5ad82011c1d391e1198e011c8d392630085f90be6399c0a98e489d0b3a1403d4e878e9a199a742c6670e9a194a350c6310d413a0e002832e9d03088470b4e7f832a00f40da4e7d958a050c5534e7b8eba198a73cc03300d139de011809301e639d60248e1380f6384c31c4e479c8e39ce11981c89c8f18041198e47041e0044733807d00d139c639e8674921f089c2fb85f50766154c48781d90d1e1894328807b012e2afc22f8af89ccf08cc73348998bf217cc0ea88990aee2252737c22716e62c4c5798bcd03f6025c1dc8e169c8f17e42fa8e6e8c5b18042fc85f51c8e18b47188233041e39be0ce81f69cd70d341924e658a2e0cd272ec10b086538c63168e470c0217e42f98e310272083c71cc231058138c65c1862d1682391c0fc8601041e08c471c8e31012e2bec15e8b969c7308c472e83ad1c1602240b08bda9c6308742fc85f31c3518b67328e4703f217e42f9820916be2e0c10d862d027205840a98bdb15f6382c04b8e1b9c2e0b0c15c4df99c721a02316c62d15f617e42f98e31057118b63168a4d1cd603ac5c180971c36058c2fc85f30572392c161810b02d62af433c8df91cdb188433180e28c5b3994723820916be2e0c10d85f90be60ae4161862c9cd7399401e8e5d00a139a63ae86809ccf17e42f982c09ccb397c7234e638ebe19c2730c45f0249397e30085f90bea084c10b82311cb1397672386010bf217d403f809d0426396e10b8e59832e07da72bc75d0da9395603d86711ca71d7c3284e518cf205b2727c16b1c9b01ec70986789c9718042fc85f31c930b6415c4e479c8e2e0a15ec5f90be6054c16782bc9c8f38bc5af87c703f62c740fe8a75007a38140344e45815a390e03d86531c8318a433380e29beb05646fa4e3f807a01a2316c62d01d603e40798a9b157a38f605880e88c5b025c70d816b0cfe18b434f82409c77198c71cc75d0c7138de33d8e358ebe1972719c05306aa10b2718c2cf172d38be2fc85f5037938b61cd83809bf302940568df89c5718c43444e299b7a10da713c11300660142712c7730e5b1d943964e238d1201ec31886569c3317e42fb8e18837b08c40f941b7836e00440de4e218bf217cc70fc2cf057138762fc85f70265386e09c85f90bee04ec09e8adb157a386605c81369c2f08e470ac07b0d32384e3ae864e9c23131c0b74e0f88be1faa706c03b00d1382e2fb85f5076a0ec4704cbc71b7a2f42703ce01163938162fc85f31c0701f403f82c09c0306540e44dff832a072a6fec5c50c26356c2ef4dfb802600640da4d81807236026fccdf515b537de04c80548c6f1dbc31b87618ec217f26fac5f90bee04da6f9c32b086535762e28d5c9be316c42d382bb867e0f1421842b98576020c15c46b38b820c5424c84148c6b18d43594def84de1ad431b874f0bc137766ee86b49bdb17042f341a1833e06842dd4deb8b8e177a6f4c5c50d4d37566ea86b49bcf1d44352c7650d493786051818489ab17f426a8de10ec537960cc801a9bc7173430a46ad8ee21ab26f0c7650e251a9e2f586148c671a9c16486330d89377e3b78ddd8ee21a8a0cdc24b0bfa066c3534ddb892618223a4c7490b3537662f985d10c351c063b887009baf1c046eac7710e9d374e31986b104b137463aa86a69b9f08c40f74dcd845e07c26e5c4d10e2b1d4c3aa87149b93173414d82569b8f003c00b83229b8b08c40f84dc3832e081c0f74dc1855a0a126dfc427083e030a6c8c2ed1b2136f61e082ed070936ee0698015037136e611e86810eba1a62144c5f9051e0a226dbc5f9051136d62f98db3852218226d8c081010a06026d7c5db067d36b604f810d00a536ae36d86698e7a19a26d4c3c11b4f0cfc29285290b7536962868da38bfa1c7c0cdc7550ecd06660cc819b0b7510be2ed842f07820cfa6d0c3c30709367e04f8151020e05fa6cec5a90b6a10c26cdc4a109a9366604f8151020e0602383c09f022601420c4c75d0e0d060e0c4807d0305365e1af80549b2b16f42e885e69b2717cc2fa85f912ad36461e0837c886b10d42d5842e9b1f136c3044d8d89ae18226c5ca4308be29226c4c431085e176c6c34d7185ce35c26c3c3bd1b0b0d346c1c2e5067d36060508d7f86b601526bec15509b235ee1df84c49af30ef46bbc355067d35d60508d7386b6014a6b8c3971adf0eec1be4d6d8bfa0b1c3b187650d8535ae3b38d698c661a9c1244d678bfa1c046b2c7710ec1358e2f085091ac31d4438ec7650e39357e24b86089abb17843098d5b8e9e35663b8876e9aaf03040984d55888a17922f1c5c90bc50fbe1f683ef0035354e2f8829704d935460ce822f03a1) (q (ReplayFast.packedGroup 6 0x24c09c80830bea17e40b58ef30cfe0a7c135873d16421a7c0f981f904722c92779c0ad1e7539b62f985f905860ae47798e4f84a2393c5448acb015a03cc04981391e86012c73686389e8701f400e801f004a299479f8b989c9f0d047278b991e830d245d04e4f95122b2c05680f3012604e4042807d01c6198c3ae86450cf205b426383df070e0e947278a649e7f0e940354ef3858617e42f982b9165e0a5c14d8ef29e77048c72086729de717cc2fc880c9d1f3a3c5c14edf9c522d4a75ec0471d793b6e112821b16cd2a2676d815b15122cfc7838b5b1b26021404185f70bea072400c838517b6154c5e64edb9512020c2fb85f50bf23bcc76f8edb16413b7e5448ec102b22cbc76f8d930272089403d86530e9a1b6479d8f3d9672154c5a04f3b95123b0404285f70bea36f41c28b3505b60b9c196834516653b062fb85f51d813ce61168b5e9e6f0b141204f359e0e3ccc57f41d1810a020c2fb85f5173a36f41c28b9b00320b6c73281d09de7056c70c80830b4e16c477981ce9e67020c7004e078106381a558c085010617dc2fa8dbd070a2acc00c82db05ce074455885171e630d141974ebd81263af45724f2f8772382a76ecaf31b7a2bc2544ca89029e056470c8a9f155a024c1148f2b1c32053c54f8159155a0b140ad8abb1dba04e4786c07b0c9e1d7434c82409dbb17dc2fa83b1076a2ad46de8ab29513053c0ac82511dba2bac04980f3009218e43ae866315113b6e78681f6951305640a78aeb01e604e476d8a891e5b029c0714f2b96ce09445544f299d0e19ca793c975125d394e006807b1ca6188a792c65703ae1a5638786949e472b6c1358b5e8d9f1d343674f21832e084a78fc0b11da11b7e36086de9d4b3a9403d4f1d807a082478dc19703693c66328807a9dbf024c76f8ae09e2f2d141358b669e2b38440b54a479572291a789c08d00ba012c788ca930c913c3e13581d69e1b005409a4af795ee01ea785c299058d3c2630082169e0f17d42fc8efc9e0b19ec0b54f038ee61ade3b286b69e033a1c33e46938e7a1a4a326c6950e1e193277fc7530d893bf60ce822f03ed3bee3c880c910993be61a28acc9def178477ac5fd0ea21d943b14ef38a5610da778c5a70b6210b2777ce4d02dd2bde39e865495732ae454f80ff142d2ae607b80f5143d291e55c8af701e6291a776c71509a53bae2e285e08e071d943814def8b9237ba774c5a71dcf16c421847538eaa1d4a772c65700f5364e2fa87da8de71d943794975858625d414d8d92923f17d42fc8ee491cb17cc2fa85f911c2247c14c88e49dcb24bc4bac5f30bea0a5c15089749dc72e741d98ba69dc305641604d6b9ad617f276fc14f1c3938660ab8e189db717dc2fc8eda9dbb17dc2fc802115123b6e05981349db30a841374ed7813638323b7c7710ede37a232ec65d0ebe18ea76acac50aa62b426c5cd8b1435128e09084a315ad3b061da83b11d813b4e04c8e789da305740744eb99d722a7409d8a9e9d5314b46de8ea89c3f076403d8e530d1d1a363ae868c94b3387c52c8a5c9d9f02640284ecd81423b2e1af80589d930edc1d983ad14d21a2453683551bef00cc6fb4ec78bee17d45a98dbd16a11886110807b0c9e188434c85f90be60ae416182409d8b17dc2fa838114d20e1c727c01f00bd389e3a686849c4302540488a0e9c3f08040fe8afe94ef17e42f9815d1c420ae470282c10586021c1188a77012e024475e8a550066042c0284a7794ee2b8c70f80e9001e02c40288a7d145603e43be4e1f81d6042c0828a2b14fa05ac75a8e118cfa2a4e3a6863c94ef17dc2fa8a7701d2003c00b80b100a20e1470886210c7219e47628e1f1c9e2a4a70fce271c3d3b162fa8af31c9f154c3ed4e2781f203ec5234e1f9d6a05ac50f4a7781d6042c0828e110c4218e433c816b143e3ad453b4e11844217d42f9864f0d0201ec74b85790b0223626fac5f70bea290c6de8a3e8c5318b411082bd0bf217cc7618df50c52057470c8e2115860ae41608ae10586021c118813b1642384407480eb1c9d384670c8ac315c204ec76185f70bea17cc00b83851672154c42c807b08be193c59f8621098a19e47084629857a37d42fb85f3154a18a409e814b15c235f459f4df58116025c7138ae08c530af4552862d1d8608842fc85f300f6194c31486671bea387c5704df59bea03d459e4df59bea038a761c5f70bea0ecc1db8ec1967236f459a4e27812a02445138e2714b537d605280ad1be937761248ddd04dd1ad63b886b49d7f02540488e2d141d37d66fa8ac294d317dc2fa8dbd07020e6c5344ebd812e025450f4ebb8492379e6f385e09d6f0f3c0c346479d6e191a75cc13d02862afa75bce67047929660fd8a589b5b00d46d64eb580420122759cb390a3e2ef2758ce6f00c13abe3af86469c2b385411e4d658bee17d45618ad10a3e36f456746378b3617f46b287448c2b18dc30a4eab8c6e37a270dceab084e2d6c2fc85f3028e3abc70d4eab8116025c04a809115c628ac7558a5c9d5f109c5ad845f028e07e4312807b011602540488a2b1cf22972312c6510ca6189431486710d0a071400381249d5b1d7c3474eab820e00cc1aa80529d532ce45218e97012a36e2753c13b00f6017c752c64f0eba1912741c091040208f2716c3bb1c591a261d983b7177918c634086890c42) (ReplayFast.packedGroup 6 0x18042f985f50bf22ac4473807b14a6194c55f8ae305aa1d341358933125e1b642a98a5a91cf0ecc4734a5382aa18f414f82bd1e0e39b44728ab1027201ec327875d0d3229f43078b5b1e66294c58d4a7d95120a7c78382bd1cda04e403d86550e7a1af40a888e5054e29f4553826b153929f614f8f07057a39b409c807b0caa1cf435e88e5054e193c3ae86990c7218f4558860115de3cd47998023041e08e40248a5901de3b5c53e4aef8272364c0ea8e8095630a7c783813915f62d7c0aa8bdb1c1601ec327875d0d32381c529c1fb0471239614f8f07057a39b431e8a89027202142fb85f511ca294c56d8afb1e4605440aa8abd17b602b4705807b0ca2194c3af874d0ce21b64094845f17a236f41c28bc705b60b9c19683451775294e544829f0c7a0af47838e6d11ca04e404285f70bea25d4529855311ce01ec329874d0db2296c5588ad11b7a0e145678adf85b60b9c77c832c94b7239c04285f70bea183c2bb8a5b02aa2bcc6de838515e20b6c173832f068a2bba52dc0850bee17d45e68dbd070a2f1416d82e714b5239e2fb85f515aa0ee44734ab184d618f414f813900f61944329875f0e9a19c436c8adf02a22ac4056812295bf3c1c30085f30bf23ccc56f820f15ff07ec4714ab1853e2ac455a425584aa18da529c1390bee169c2fa85b115c62b14723815102aa01ec5ad86550e7a1c347628ede91cf0edc0aa8e4891cb04e40e8ce4b15d62b2c5d181511c462ab403d80ad0ca21d7c3388e610272388c03d86530e9a1b640e8463d82c60a7c78380830c0238fc15e82d51cda18f4700820e8d131a245e383af17a118f6544829f1e0e04e431e80f301fe239c5ac88e515fe07ec5294aff83fa2392473cba302be2ab231ec29f1e0e18f457f48e58be617e416288dd11ca385c473857d15b518f601180490c7a1d3434e823d1e6e07ec5a54aff853e3c1c54481391e1a057c7538aa316122b0457f826b1de53a9e14f80831d4d3c360418ea7163539fe327807a94a70a7c529815f1e662c6a529c0f314a639fc55148dd858a09ac46e4e3f9e5e0a7c783813901060af47368e3e9d4f06540e5852f036d38fe7838e011c7d39b676d821f169538fe03d8e150c9e1d7434c8f37169607ec5844e238bee17d41d883b5173a36f45cd429f9c46057414f85798af208ac1168b2e8af32d041148ba6853f39b4711815102ba0a7c09c80830bea17e42bc8afb174e2f6c705807b0c9e1d7431c8e3f16be07dc0cb8b1d1c9e03fc5ec4e3f95122b6c09c8e0b00f619443af8671010a17dc2fa826b0246049c000845f17a20e041c38ea70c5338b453a45799cda388c0ae829f151217dc2fa8579167e2e8c56b862916b609ac71f83b3076e39267248bcc9c7f18a45ad8191027202142fb85f500f61944329875f0e9a1a3c36c81dd0aa62f346de8385178a0b6c173851f14b73cc45db46298272021404185f70bea17e40fb80190316065c1c28b1b179a008c1d9868100f6145c28f864f178a1d7471f45799cda388c0a8815d027218042fb85f307720b542bc8f0d00f6194c3a686d914b618a45708b2f16722c943078f3e92db0b144b64f3f858a117c4b64629877204e403d864f0eba1a64300815d02a20b547a4860f1e7e18a4579845f1c513d2604185f50bf22d2c5b381f31e8f07e411e4f3f8c1e18a41628f3f1c5118a61dc85f70be625b43148f3f88be2dca786ce2302ba05441dc8a8902723c322bcce2302ba05441dc8a89027215e4786cac315962afc56382c50c5138fe31c8e3e9d8b183c22f84a89d8317dc2f98b4b16a6183c22f89f094b7021404185f70bea17e41b0838500320b6c17381f7169e2c847608ec68af30ee4736813900f6194c3a686850ca21d7c37286710c9e1d743228e2302ba02142fb85f50af20e041c2838705ce38b452d8edd1d89296e5998a5b004a017a76ec51f1d2d3b0628f8f308af30ee409c8ec1173a117c2a985789d8317dc2f485f30bea17e4307826b129e255c22f845d08aa15442a48b3904a7094c31b4e8b8aa62532736ce2302a23af2711c29f1dd11a0671181c48af30dc40048124853f0a7c0af8161155a055454f8579058a2aa22bcc29f02be2a947368161155a08a40aa8681038a2aa455681390c020b5448f8abd0af218a2736c0830bea17e40c5819103ee2a9a340c29f02be05845568aa502aa2a7c04982290d021d7434c82411e552b562fb85f507660edc76e462984560254786429f853e18a456a8e4b82aa05845754e3f867e0d0402647478eca1d1c2cd462984a218a256ac0df1dd118a614f80df1512020c2fb85a70bea16c45618ae11d1605545978b3f15aa18a4714c5f70be617e414b829b129d2b5614f8ae102aa2cfc76080831d162cbc09c85f50bf22b5459081f303f22c9404a821f1c2d2bf62fb85f30bf225b4150892695ab020c14f8ae11d162cbc1128155167e3b04592813900fa025470b81f903fa07ec52d8e3f15f918a622f8e2916710a7e14f8e6d15aa058c59286291c952b56079809315aa19f43a6863d0cce012407981390002038a56ac0f301262b54331875d0c721a64024801d003e009479f821d04813cfe03e8a611e7e2daa56ac139012603cc0b8816115123d1c56b84cd15a93d1e09c8f45815a038a727c02300910a7e727829f165d3d0e549869c853f2a245618e6d01e6))) (q (q (ReplayFast.packedGroup 6 0x51412983690c522c3c5de8427156a2f2c05680f71e752c3e12981d106d217dc2f98193075a131413585f50bf20d8c1b383d512792556162892e8c530cac344436983a208940a2825300f61944329875f0e9a19c4347866706d218a44aa8bbd084e2ad405680e301ee2f2a314c36903a208940a2807b0ca61d3433382530c5202b407180f717b118a65e3842715790da60e88225028a01ec329874d0db219443af868f0ce209ac1b48955154618a41964aa3868e2f2a314c6710c5125561358225028a154c5d746298012048a1b4cbd103a208940a2807b0ca61d3436c86510ebe1a3c338836912a907460a282530bee17d42fc8aa306c236f41e18381070a0e1c00c82e703a22c3c0fa81f90c5229f45b78bab004a29a47588ef28c5317d42fb8dbd076e2eec3148657004a3c440304b0f86c23b1c1db8b5e83a317dc1e185f5070a0b9c16d8dbd052a0744783857900f6193c329875d0e9a18e436c865716662c3c59a4b33865a0cd41a2851f166507462fb83c30bea0e1416d83611d8e3ba436c874d0ca6074403d4aa384a6388c55183b70d122a242138f07156209447614aa39c4608b40a2825300f6194c3a686d90cce2a8c7838b531e622d665a88427154e02b407180f716b13cc678382e31dd30cb41a38b589547388c1298e991dd2094c0a2822d00f6194c3a6866715462a9659a8427154a02b407180f716792a8e116807b0c9e1d7434c82950bea17e458784271e562a8c6f8cf4703e92a8e329874d0d0a193c3ae86390032062c0cb81c50a2e09446f88aa30682255a587c64f0eba1a6431c81930bea17e45b78ef303f207d400a8197161e09447278ab31e1b03ac0744ef3845a08f2774c22d028a01ec329874d0d0a1b641958ee916723acc0e28ef180160cd2774c07b0ca61d3436c82e3174e0cb41a38b3c974f0b8c03d86530e9a1b645d34e99845a051403d86530e9a1b645a98b211d262d4421384a29c47094c5af8bd11e0e2d047118e990d11388e5af8f0716820a542bc814500f6194c3a686d91c463b565e38e99884e094455e4e2385c62556196834717b1225e10f82291649128e1288aa684a717dc2fa8253094636f45e289551c462c6c5d1889702763a6244bcbdb112e089c1db81910a3e1a0258dce23028a2c6a711c08d1c452c6e5ed82270bea17dc6de8bc5076e01ec327875d0c8a2df471683bb14a629ca4aac25317b617d42fb84a31b7a2f141db8b5b1e0e2cfc115851f12aa3b545d1814516352556129895496372c6c2fa85f71b7a3a845e24b1b8bea17dc6de8bc5068a35c45db44a384a6128c4aac09516f9236628f89548947094c5ed8bcd07662c6c5d18ed516b6154c2514897857a2cfa251c25317b6047c2f985f50bf22df446c86210946225a76ac1930be617e471c4b1b84a62f6c1d98145045a01ec328875f0ce21a3c58d8f0716b6154c1358baf83ba001c0914b1b84a62f6c1d98145045a01ec328875f0d1e2cfc58d8b5b0aa609ac0c881dc9637094c59f8bdb0766051422d846116362df25d3c51f06692c6e11685e90bea17e470a81f903ea062c0cb86811636147428c82030c6d294e0fe8a5304a9255e011804c84a7094c2fa85f71b7a3bc235ec62d174d195e5e38bbb004a0d140264255803e0182129c45f1e5e051c5e88253173a3be4779425388be195c5a98253043201fc5e8845508ba3cbc0a381930bd217cc2fa85f904d6183c4ab85490aa22dcc04a807b0caa1cf435e870d054e0b0c1628af3171e09545778109030e131c25346579e5e051c129821908be2dcc04a807b0c9e1d7431c8f0717a208c45ce860f0cae145c7598d87175e009402683491795195e03d86570e1e1cfc2c5425388be2f4422a845d1e5e051c0c98ee916a6089c7868ed5173a3be403d86510ebe1a3c15e82529dab3b540444f0d877a3bc2774c45f1dd23be604a8b729de718845b94253832617cc2fc825305822e72129cb390322089c2f4826b03ae07742b6855104a53ba622f8bd11e5e051c0c985f30bea17e478381f7167200540cb822b162601ec011864f0eba18e402480eb01d20b04577825117393b7e04a808d14c138fe71f807a9dab2dcc5a982950c0217e4051809d15e60b5475eca6d042623760fe88dc9d4f18042fa85f903e607dc04481971c8d3a06004832c9cc307ec3e34e4b87ae0222723c09d042d38fe3298a930099064e0c9815502a23ba2711ce2d14e5064e75e81929c172af45d380ad04d604a2704caad156a381e1b4829e8cb3196403d4aef9576117c55a4ab1957a0ecc55a4a899d8e0ecc5af4a7d8bee17d47044a5b8c1e12a2529c3870701239e07980e291cb02c406d463d9b263b5456d429f8aa60dc20edc5f70be6183c22f885c83a3089479c4193853e07440c982bd16cd064e0e88e8f053e3c1c0e88b45044a2a24563826b027217dc2f485f30bea17e403d86510ebe19c434786e50c7a2dbc6de8b7306d22e0c2a98957129a07740ed836d0c1a116c23081930ae618da1b4c22504d60024005812906d2077231eca8903a22b1c14f8f07168a09ac09c808501062e0c31e8ae511ca2df40af8aa901e63bca472cf07168a09ac2fb85f30bea17e4307894f08be2dcc1c28019039118f619585a70b6205440aa843683a318f4544829f1e0e04e415e8e6d03a2239414f8f07057a39b431e8a890272) (ReplayFast.packedGroup 6 0x25403c8edf1c5a3be431689f117562dba03cc1210012025404985f70be62c3c5b38b8316fa183c46540098242064c00483ad00f2094c31682bd1d1e0edc551865715111a1616289268ccf07f446f46259c522bf2129c009024218042fb85f30bea3cbc7478253076e0ecc3128d7d148e0b5456a8dbd173a0b1457e46258bee17d472442538c0217dc2f986bd17b635f416a8afb058a2272004c12104a6002431682bd1742189432bc0470bee16bc2d385f30bea17e444888cb118e15dc0ea85531d522312312c009057a2e8431682530242047c0c985f70b5e169c2f985f50cae2a8c59088cb118e15dc462852d06563b1c70d8e7d0c4a01ea32bc1930be600242fc80870581002612981210bee17d453b86571e0e39b403d86510ebe19c434786e50cce002434286bd173636f45ce8553053e0dbc005838703b207e40fe8a65129702740374685963639b453b85f70bea17e4135894d0252001c05480ad03ae07e40fe81fb14d21a147048b8d0aa62ae42138bbc8013199c53b82530cae3c1c736807b0ca21d7c372864f0eba191409085f70bea002435e8aad173a38b41dd8a5314c900263338a7704a6195c7838e6d00f6194c3a686d90ca21d7c3478671024217dc2f985f50bf209ac4a6894f0252002400380a903ae07e40fe81fb0d0a15dc19a4685953629d458e804100d1199e53b82530cae3c1c736807b0caa1cf438686530e9a199c5a5868516be04845ac8a5b15711a1632b8f0716962d7c53b82531cda01ec32a873d0e1a19443af86e5024218042fb85f31c522bf416a8d7d14b62ac232bca7704a604842fb85f50af201ec32786510ca61d743af874d0c721a64338868f0dca1a1432b894b12da2e6c59786bd1b7a2e7474b829f0a2e0b7c6c38b9892db04840e98b1b0af229dc2fb85f50bf209ac4a68129000e075c0fe8a691e7a29dc090826b0252000405285f90bee17cc4a781931d2e012459e80eb01d2382a4a5c65714ee15e403d864f0eba18e4129894b17362cbc5a5896d1b0e2e640128f41009925b62fa85f90a2e2f024a5c65714ee15e403d86550e7a1c34329874d0cce04844a58b41154a2eca4a5c65714ee15e403d864f0eba1a6412981210bee17cc4b6894b0a2e29f44658b3d8bee17d42fc8577129a0a641204a7d84a601ec327875d0c7229f45e38baf1b0e01345dd834917b125b632b82530242064c30085f70be608d45af8ec716360d8474c8ab90c1e022405182d512da2b8a4a5c07b0c9e1d7434c85f50bf21a040c58e2903ea07e411c465794ee15e403d86530e9a1a14328875f0d1e19c4327875d0c72094c1958b3d0cae09ac5978edd0d79195e2d385af0a5a04842fb85f30bea17e44a6894f0252252c00380a90aee075c54d865703f207f40218a7500d302740344b3d8af229dc12985f50bf22cf45978b4b0d7a147c5e0c681031607d40fc8e149767296c59f4b3d824229dc2bc807b0c9e1d7434c82531c52090253bc14502762cf453b42538242064c2fb85f504a62e0c4f88b6f17662eae1de8aa3168a154c4634aa384623a9a4f8c2bd164a2e0c2fb85af0b4e0cac28f852d1189094e0908b67028a2e0c116807b0ca219543af873d0ce21a3c372870d04a62dbc5d989f11e0e381c5a249f196ce2e0c0a28121164a2eac52d8b7c84a72d9c0a28b83045a01ec329874d0db204844f88f07168a094c1a38b7893e32e0c4f883bf15452ece2fb85f51d192ebe03d86510ebe1b94090801d000a007c1b58baf14ea0e1c0fc8070975f04847148e169757109c79549f18656169c2d7852d0bee17cc5b38b2517062df4307851f13e1094e76d807b0ca61d3436c86510ebe19c40e981211e2e094a5d0c579175e38c2599c04d0dab18e43ae86d506592c6e1df8b1b16662e845c68ab897430ef45cd4b8d8bee17cc2fc826b0c1e253a599c3bd178d2c6e1de8b50957317dc2fa85f9178a2d6c5ed8dbd04d63a2c5e64ab182422f6c5ad8b1b179a2ab6171829e94ef05140a38ba2948f17dc1d685f30326131409085f50d120e046b883cf17562f041a48826912b03fc0b646638dae18863af86e484a73a0409441d180f6193c3ae8639009a000c340412184a62ccc09082bd1559048609085f704a617cc0c98bb3098a131c08f80470bea17e455c81d1175e35f444a8dbd084e3ae4523862115aa2ac405688e70cc60ae43ae82c30cf205c2310c07b0ca61d343338621161e2aa405688e6912b169c2d88b3515e22dbc219813b14ee2e320e8c12103a217dc2fa8b9b112a36f47714ab983a21af2556c25303a22ecc2fb85f30326131409084c7008e2e6c5d08b3d084e35f455c813b155a02b447386630eba394244ac5790242094c0e88b9b084e2ab45d080ad028603dc721412184a6074409086bd057a0edc5b38ba1167a08841a3813b01fe01ec32786530eba1d3431c86d900960014196412186562ecc0e882530bee16bc2d385f30bf21af429683b715462ebc36c874d0ca601ec09d81211afa2b8428f8894967b17dc2f98d7d15d52a8e1db832b167a0b6c1718bcb1d662a8c1994bcb8bee17d41c24b3d876e0cb419a83470a3e2cf25d9c3bf04a52ebe110822b1649074612981d11667024c04a8b0f8bee17cc6be8ae483a307442fb8253078617cc0c984c50bea17dc1e1862987aa0e021b4c347068a2eca0e8c1d104d6)) (q (ReplayFast.packedGroup 6 0xd9c70b46719e562c9232bc60105aa19c432b867995c2094454f4657858a247c32b86790aa60944590467984a22d020edc60105aa076c55243638bee17d42fc8927125e117c2a98bda82df180416a8897028a00242fb85f302de290c5b98bd115e60b1404b83630ca62f3433c805b077e1314491867f0e7a1954764807a8cf32dcc57980970bee17cc2fa88e1010e208440e84c50afa131c777465397a217cc307882086c72dcc57982c50012290c30082d5046a2d4c11b826b013222741b1416f8c020b54004868511c6076c0b78653143e00cc04c8ae9118a002450f80330b4e16c453484328ca7225c0a280090bee17cc16280970ca62d045138ec3077e131472689228ca7025c16281450bee17cc49e83b300f6193c3ae86790ca60efc49184c48ca7051404b83b300f6194c3a686d90012094450b84271d2628fa49ec097058a051400485f70be629341df84c5124619fc39e865500f60ebc76a4923898e0264019817101d601ac1e7805282df225c0a285f70be6238404384c5098e05bc5708afb15aa2954048807b04a2194c54f874d084e1b647498af082df051416280970bee17d40b741db8c020b544918afb03b62be2491c5f70bd217cc2fa82c51246153e40a88210a9e2072491c5f715462f6a471c60105aa225c0048a2f164a2b947478b8314e62df44718033013223142d385b108660024517803314d22d8a471c14514c2023c03d86530e9a1b641288aa9084e3a52470c6010bea17e472d81f28d0b180416a82350ce21a1444888e101322272470c6850c020b5444b85f70be60efc26284c7154d224600485f50bf229345158a1f0aa609ac4aa46718bea17e44f88f171e4d128e2518667127d128e2518b208b3f14dc02a43638bee17e449385f3126617fc5e684a109ba24a211bcb5316e618042fc8ebc80f300cc49f826b014617dc2f98d7d112e051430085f908be01e43af865106c601ec2cf8671046e2e4c54d829b041e238a338c26b014617dc2f98d7d0bea17e449783651122248c0838eb700a5167e05185f70be635f430085a70b620b4c0898e3286c717dc2f98d7d17aa17fc2cf85f50bf216c41d7836706c62f1449e8355074a36b45db841b1532101c4a140798ce21a3c53e80788ccf09ac44b81450c0217dc2fa85f90426199c54e81fd0122237c470845f06ce2cfc03d81911e49199e00485f70bf2362c3338a0e927f09ac05185f70be635f400486010bf216c45178b7d08be2a240898a9b041e2c0c46f81ff14c200cc0368ed700a635d43598a8116d62de4203893e8e0f00cc3834aa7954e09ac2f985f90c1a2032553c1450bee17d45a28a5d15c60244162816f82de207440a867f06ce2bda46ec65500f51a1630082d50d0a23740198aa708be22445348b92954f180416a8624954b2df4539c45f0c4929a60858ece91bb18042fc8213154a09ac5348aa708be2be446e8a72954f17dc2fc892711be0b140fe8a5494d317dc2fc8a6916f92a962fb8b4515c62d6c1628aa388be2052342c0090bee17e45158a2f143e362c1358684953b180410985f70bf22984539845f11be29645448a9b806e1c1a544c60105a6189253ec1f91cf129a622f880094a705442184a478aa63c9a4b6c009144e094450b425384a62d6a46cc011118b0d5c02a489d877e022244ccea500c1224622f8aef04a22cfa306c29b0ff1153e230845b0c1a153c2a386368d1300242fb85af0b4e17d42fc8a27146e290c526826b0aa625346c584270a5a236451f436996a62d7c1d986530caa1d3439e86d90e1a0da43448b5a86d32d4c5af83b306d22b12129cb5f0b5e169c5a8852d04a63b02372c10300a11a262138b5105c6094c19a43699d8a2d2a0c9c0331d9d01e60eb8007032204a459c845f167d002600482bd00f1002644880790012064c2f985f906d238e45624369801217d42fb83691b7a0d8403c8d930b5e169c316852d1aca22644448e2d1cbd0da644883688cc31cf4330436980f2064c2f985f91c721b9203cc00900f2224456540798012064c2fb85f30bea1a246de83691e0e22744b6813f00f20f0c26288c51c32136455f496d8bea17dc6de80090326169c2fc85b112da29a4567496d8bea17dc6de81930b4e17e42d88a4714a600244b64a47801238644b6cac715b602541db807b0ca61d3436c83bb15be2f2a1b4c5f50bee1a246de800912da01cc03b807907862f2c46282db05ce38645668acf06d20094599496d8bea17dc3448dbd0012291c5678b351c3225b2523c6890bea17dc6de81930b4e17e42d88a4714d33864529c137002e0e141e18436948f225c1b0800915b62b1c5618d65076e02541dd8bcb05ce2b341a281d08d13291c2bc86891122002456d86e5158e2b445678ac30766294c0a48079084e2a72529c095001201ec327875d0c721a6452982511539294e04a85f50bf2294c00a8df094a700245298e4f00922b0400e8025032e006c1728acc94a7064c78646898d12291e78388910dc9195e32b8abc93e32dcc5a2855317051a262bc889106561a2400485f70be62b6c5688ac313e204fc03c8d7d157d27c60048ac7012a2e9a4b6c251156523162d385b10865227676d8e6d168922460c98e1c8dcb002431e46578aa62a9a129cb5f0a3e2c82090ce570c7101e60a4814d1576386456b4009832617dc2fa81210012) (ReplayFast.packedGroup 6 0xba42dd48e38bb212c430c48e1821a383a44bc0a307bd191e048864700b91dc6058876d820a034a3b5ce9d065d18562f586148ed304f473b442f885e10c23b3c2ed1b511d9610f8f368ec70ee452d475f8bd63aaa3aec5eb1ab91d560208dba8e9b04f447347498be237723a2c5f11db11d0e2f58dfc8e8317ac6f1473f8bf237022aec5ed0ab9156e2f6855a8ab317b42ac45578bda155a231c5ef08c518462f5861084db17c413644658bde1192137c5f104dd184e2f586128e7b1d543a447278eaa1c9a370c7550dc11ac63aa86b08e3f1d5438f473b8eca1d12376c7650dd9189e3a686268cbf1d3432f47198eba39fa371c75d0e751b263ae86e28d8f1b2436346bb8d921aea355c6c90d551c5e38c87168def1c6437b46ef8e321bba398c7430e611ca63a187288e431d0c39046f18ee21bc2395c7710e551c963b887248d831b043a047118d821c4237fc6c10dfd1b4e36086d28e1f1c3c39f43e78e7a0f9a386c73d0e191bf639e86fc8cff1cf433f46238ebe188a366c75f0d9917f63b685fc8e971dac2fe47458ec617f239cc7690bf91cde3b385fc8b371d2c2cd46f18e8a166a2bac7370ae918be39c857487cf1bc41f3400d8c5e0032315c62b0019189e313800c8c47188c00646578126195a329c13b0ca522462ea8dec910701146bf45638bea158a30fc5f30c3d186e2f9861a850b17e414246198be6186230ec5f30c39105e2e0841688f317dc23c447b8bee11ea23ec5f708f911de2fb84768a2b16fc28a441d8b82107220cc5c1083110562e084148837170420d45658bea15922b3c5f50acd15862fa85608bcf16f42f3428b8bf20a2a143c5f9050d0a0e2fc828288ff17dc23f4009801237d2383c1051e3d1bae0508e888dcb002452646d98012292235fc00914851af60048a3a8d270024517468f801228aa344c009144d1a160048a228cf3002450f46758012284a338c009141d19be0048a1a8ccf054408480e88caf3c54024465582a2040471e46538152048a328c0951d69193e148820e8c7b087c04b82c504711896733868e8bd300ec069459f8d2619d22a7c70f0d7d14e636086ea88b700d437243698eba19ba1b3c091040200a402e42379c32169c2d8823680f301e41b3815b0b4e386477343679c3a01e21b1c009146508de70e815b086101e603c8f070c7a0d8c5c3836300f208dc5b38009146e027c7838b4b173a18042ff811315360144584820f006600e40fd8a6506ce2e621b1c45b046e0da429c854f06c62e5a2a7c09f02263b2a29cc23706d2027c03c860105a6044c02c80510022098c29c81cc86d308dc03c8f07001217dc2f98a4d1afa0da222dc23700f23c1c5a480091456027c5a98b450c0217fc0898a9b00a2083c019803914ba29645a7836787560e2c3f3436386c62e3a129c151011108de03c8f07001218042fa8237146e2e745b38b4b0d7a154c050825300aa00dc019820f14b21fca129c00906be28da11bc60105aa01e478380090be617d42fc825314862dcc5798b53046e0b141358033013224cc4978bd10aee167c496425380f2180416a845b04a609ac1b384a38142365a22dc60105aa3c1c5a28b5f15c60b142fb85e90be617d42a743678bfe17dc2fa85f9006600e41d5880110120d943fe42539e0e00244488a2e80f701ec32a873d0e1a129203cc07906ce18f4564800904a6286a1b3c07915a22b2c44b8ac7157e04fc04b8adb076601ec327875d0d323cda03cc5f70be601e45ce83671afa2e8c22f845b170d118601c8d7488b7002451b8a9b04a62d9c58486010bee2d2c10781fb11050d9e03c8b9d15d604ec7718b6715d6025c597821d00f619443af868f0d7a002451b80a106ce116c5a54367843a002451b81910aa607640fc81fd06cd116e05086010bea17e41af8e8900aa0044019821703e90d9e73c8a6482df00dc02a40798bee17cc0b78d7d00f10d8e2fa85f904d6291a0edc46108b618da03cc16f001201e45218bd1179a183c0ed8253171d076e0048a4303b62a6c5c7407980f205bc004836314e629245c98253813e17d42fc81131536094c028436380f20d9c2518b5b04d6154c4ba8362894701e45394369801228ac6c58b8d14910d9e5398bda80f305bc44b81450012180416182d300f2290c5b98bcd15363cbc58983670e0e29b20edcb1316e618042f985f916a6083c1358afe80f31804169816f00f20da40ed87070012362c524860f0bee17cc46541db8766076c44b81450c0217d42fc88e100fe128c0898a9b042e07d40088050894700246c58a491c4201ec32a873d0e1a296a1b4c1db0586225c0a28009149a2f6c0898a9b1e5e0da40c98a7486d32c741b3c0910402385a0edc0090bea17e4517809f02262a6c0ed8253802200cc78481f483b700240288a2e80f3180416980790c020b4c0b7807d02a2128c4b68a9b041e39e203cc16f03b60d9c1d9836900f21c1c4b6407982de0ecc1b4809b046a17dc2fa85f90112094c344826b0aa601e44a64253877a094a1b4c16f03b6225c0a284a30cce2974048836900f50d9e00486010bee17e45268b5f1e462f6c54d845f041e2c740fd88de83b724fc5a2416f8c020b540b781db16722dcc57982c50ca62f340af82511569076e0b780830c020b542fa85f903b6057c32b81f30cf207e43128897028a19c41628097123e)))) (q (q (ReplayFast.packedGroup 6 0x7546a94c138b5a10da608cc1118260d246954c11868e0d0c6084f15812a087438c8e430c7200040244f098c120b4426e4e0783221a02286c571035a093c703850c9d2f088c74b476f8ede3baa605c34318153c1e1f48b669cc33984347440d890a1032782c49915393c063a886a504953be62ef86f10e9d3bce27185690a113bbe2da85a908653ba624c8b3c9dcf30b409e8c289dc7007c73a4ee18b7e182276fc0f318cd37a614c8de89dbb0b8c1b54e458286391251fc05f147e033276dc00b00062b4276cce0704913b5e7a1823c9dab0fa42194beb982a03d45f54ecf81da2faa632cecf01e603e46324ecf98d603bc6424ec985361d041638ec78d8e1dea762c2ad1d870a3416a4ec19de21a0275ec025068a3c4a75cc21d0d0118c631881c49d6f0a3c1424eb585ba0d0c1964eb3831a3ac611581c49d5700cc04c80529d5314ac6ff4ea781520492752c22101223a8a238c471026d3a7615684b9026d3a6e0d081c88c9b0db42c3870f0dd1192e13581fd0c96048c00080070c99192e33b8e710d2a192c787800300b93a6622f81288c9b086c3264e9588e63642561c49306e62b0a749c143015a03b44f84e8f8322071434586c10b0d3a3618f80410a293a2e58485e49d131ce439885569d031e3406488489cff1d4438e85069cfb17e414686089cf3175c30c4e518ade394273bc03500ad39b61808e6789c6141a6f1c5931bc5396e1f88477065210da728c2ff0a0d39360a98baa9c9313ac71cc1e10ac538ce24184a108c538c614d82c880e300fc0384d2f9a5e305c1a28d329c532fec673834519d1388e6708ceb0aa633c2710c4451bd538762eb861a98a308046284e1b8ea217822cdc59b1c331bdc2054e178dee166a705c24b0d561d6c2ef4e098a12381e39086a89bfb125459e4df585421d726f8c7511bdb1a941244de7887a10361f1840c9bc710346eec24b0df31aac37c4dd3803e01226e0c7390e42141a6c9c2591b2617826d4c5c91b5136ee6e987749b5309642ef8d938c6a1d6a6c5c4b109b935fe1f8847c9aeb17246b2cde70495358600f804b1e2209526aec73d0ee9353e14882d896b32d642054d4d8baa179a036c03f00d9228645c88a905fe228268cc1a3034a16ea68bc3af05c60cd433183709a2b0ecc7494ca98a3e0cca64bc4931625320e0ac827f025d31fe2e5861297b705540444bd9832e07ba3b7c76f0e9d2f566b085e097a3138c2854bcd84ca2f1e2ea8bbc978b0b8c1d7834715920cb25e0cc4101ee30a25dec25f0bcd2eee22f836a8c9b07f43264bb780820362326c05d0c9a075a5d9c55306d9283e0178a0e975f154c2c44bab846202225d3c5631b792e8e203844c8cbb0d24203865d00952e8605380ad1855197632e80cc973b0b7c311863a97371b0c1644b998c763abc02e4b97808a144c0dc4b93852201941094625843608e431281d6971f086c0c781fb03b12e3604380810396004402a432987820ca25c3c15904fe08c415b4b8384fe373a5becdd10d892de61508b738bc6356c3534b6f89c214223bcc7170ef12dae24a860896cf125420a40dd816604ba06bc0dd001e035a5b1c2f908152d7e11882be96b70fac20a432985da0cfa190c32100260ca25acc6f70e952d4e250848309a52d4624883eb082d2d3e379871d0a0e16642054b4b87d6106a5a4c4eb168b0de42b04b4187d2106259fc29b04b1156e39c87310ab52cf61f4841696730c6c28a46b98d7237441254b3589d61582599c49306f211da597c6f70eb2177a592c5c50bbd2c863a885de963b13bc276801a96370fac23b4b1387e211e2587c28f0c112ba62428ae896133bfc1644b0384ea182257fc1e70ac52bf625c861c95f7065c0f84af98bbe2bde3a9872e95e73bd42ef4af1877e2bbe1ee808895d7138c2ad4ae987c61192572c23104fe3b82571ce9f1d452b8600781b495bf124c23e4adb807e01aa56bc04103712b5656b814315a92b5e56b8c7f029632a256bc149028a05346414a69814629a256ac147028a325a568c32f02420132567c15501462272566c4f10ac12b2e048838b00560182564c12100952b1e5638d1906923452563c345068e345a562c03300d52b0e25b8ac187e211da55fc157017204ba55ec4711aad2aee2ec861a94930174524816c95730b1409f8656956b0fc424784ab08ed2ace08e80e8956302cc556c14f025d2aa674d866a954f13ec2dd4aa5810605fa177c2f105de16ea551c70d094d2a7e1de833e953b0fa420a4a9b82ba022254cc5d909621872544c04b15033c4402f4a7d82be03a253ac2271d4529ce04383de94db114c0944a6989b20612532c161056d29861358145024529767318f0494b70aac0444a5987d21aca52ac2dd065929360b6805f14933abc33d4a4785d20c9a521c4eb0acd28fe32f86489477353c1dc8d4c946f0a4c6c748e7812e009c4734a338932105a473c1fd11cd28be73d893c94570ef41ef4a27841a1822511c09d074e01aa50fc0190649286e78080e2942f00cc04c8d9694271c647284a0f880e03324f8c0e31e520492330c6610c5525d624c860892db06640dd4955927e0ae24a1c2cf04bd24fe2ec8618927b050c7a24933804e0172497c2e5069e0c9a496c66901c5249e0508050924709a416182b6923f0b9419348e780ba19340ec42eb8bfa1b1c16442e985d6) (q (ReplayFast.packedGroup 6 0x11ac2df83bb06fe0bd42ec8faa80b711d41c9853b00b616fc7a881d30a5e21341b0839113523d144ed439186c20e447a2884a87230d844d589a1134a157429e872f12f21d4c710405b95ee21dc23a839315ee16fc7a8828f107e218c21d88790b8a177c3a886a50dda0d8429e8863105e0bf41c8805b042e3d660d4824895ef0e4c2df8f5108ea2bdc297836103a63e940e983610a5e3d6257bc1d306c214bc29e8af710813e967a288729eb315ac2f68f4510ea21842e28fbe95ef210c41c883d15ee208a7a8c48f161d1cfe1fc812d08f10e4e39f8393109a074c1b08f848e7f0e4c1478f510e7e074c23a83611f0a20fc18288790bd63d621c9c86b051e078c23a883b0ad617b41b0874b0dde0eec1c9837f00b63f4a39fc5f9055a3e9430e846d0b5a1cfa7fbc3bb06fd3e6e1f88f9a9eb315bc3a586ef072a016c10b81a91b493d4623a8ff11ea20fc47ac4ff58ade39fa7a8c3f103be11d47f8842d086a16b42ce8f511d6e11b45874f458ad63d127f9c48f161e168c2ce842c9fe30bb41e0837e9eff3ddc30e4c139efe05640ae8c131b6d3dfe14182870b5a3dfa513c3e31c350e8614785f9041e084c1e483a1144e0e142d2801705120a0c0ac81309fd73fac0d8820e9fdf17b427185691fdb368c284447588ea0a3c1cd82129fd7006c03382129d1317b427185691d113fa62748fe78bb616ea7f2c499072e0eec20a83ed07d60e12587c5f9161d3f8e32a84349fc317cc7f04fd989320fa47ec471589320c6c20a44d389a61c542ef4fdf9fbe10527f0c5d90b753f7e173801b0166105a7eec2911f412ac655884dc9fb70fac24c8fd9872e10527ebc2971d153f5614d8e8a9fa73e9c10b4fd1810a03a27e7c0e708693f36050805495ef2bdc2ae4fcb818a092a7e4c3d3011138ce064824a93ef27dc21f853713152bae2b48aea9057173414d861288eb11d4719882a9f37176c2164ebf8bb614b270dc5ed09ca171c3a38e1a9057074c1b08ebf0fb63e144248ebf1f961f6c1b081d31f0a21541f1886f1f3621a429b8535105621b421f8b250ea21c0c7d883d510bd3cbe14c8eeb1baa09b2232c7610ab61c042324ebf8b7e0e1c0fc853d1f9201fc0418087043208c40998385002e004c17a82e701b6015428a8209040e0e64304866f0cea1b6434986711d7e3cbc53b802711313f267e481f69f973f240fb82310c3d3f2600c8fc787920e124c7c43b087e263a7e2c0e500353f0e1f18f9b8bda13942e58f9a9f83055c05c81309f7f10ec5794fbd9be217927ddc5eb1aa93ee62e28f759eea1cba7dbcd671f613ed62ea842c9f6703243ca4f4589ca156a719c3c91e891c1642c83e31c661c143a98eeb10ed3ec61f18e329baf0f8c71985c51bad3ebe00d82451f5b0fd42dd4fab8bf216ec7d4c27d0c393d1623a81e3051e17e41cd82171f5216fc7a24fa9870a3e9e00981b89baf375c2f04fa58c3a16743044fa3851e077c1e48385002e3e8c1cc85f91b6616941eb8a5b1d6d3e8e13f8131029e0b527d0c5bd0c1111d6249847516253e6e7cd855d89ca15dc2ae4f9f832e1452780cf010bc51dde39887770c253e760d985149f371cf43974f99829e02227cbc045042d355639d87511dd5156e2f6855a95ef2bdc6aa4f95887210ec4184997887210ec4cb4f938b8a358a7c8c5d50b753e260dc821688eb3e2455f847506ea0f442174f8f810604ba7c6c5d10c393e2e05980da9bdf0a5c6f74f8986e60f5c7c3c1df025602227c2c5ed0ad2138c2ad4f838bd617145794f819dea17927bfc157086d3df61308b908c9b0ecc326464b843e192a5bcc5cd16f129260478a489567057c5594def8be237ba44ac0931129239e10d88e69ecf15a47b34f1f81523ca2787c0291e3d379e2428de69d33051c74c4e6d8ad239b2654c3b7195108961128f0e8ecb025c3b2429f87660a7a3b1c14d0ec53c4e00f8f129b37120c6cd4f5782b63d5a7a3c15b1e8d2f462b48bd09ef70a6c3a04f79813a01aa534c15514d1095604682548e7f0a3439f447182b611c2139c23104e52af60ad8abc944700ec51146318a3e18c2232c59908c93dde2d682829eeb1d4c2f04f73802a003c0dc4f71832a07327b7c0950c6137e66fc80489db70b74198463d83f618f2318cedb0c613db62ec83f1097210b27b5c4b916253da602080da9ecb12147b24f67860a2f427b2c48d106d2e663c38783087e1e4a44fc3050602227a562c01f173111c606084708133026456240d5806a02c408180d49ec71f9c3f783050fd13d861f584789ebf056c06e4f5d89ea006a7adc2c1057e0a346db4dcd833a37325ccc08d1732012274ec15904fe08c405c82b715ca04dc1f88e9d1eb317642164f57878611cc2624ed181723b427aac7c7035a1f5a7a9c01301a53d460ae82be9e9f079c1074d73807235ca7a6cdb302fd3d2e2b785069cff171c2708e7f0bc10e4624583909d63147c7584f49890a0f8c2054eb9831a3ae27a3c47302613d161cc860884e709cc6e14f3f827a3cfa7a0c1b50a29286e0b6813d014e286a79fc0971c853cf609e8f2c9e77052c0714f39872e35c45a883229e6f0f7c6fe83229e6b0e9c3044f33814e3902798c09302d93cae013808f00bd3ca601380cc9e4f197c3394a3f804e023c51f4f258b6a106a791c5db086d3c7e10080609e2f1294388866c9a57) (ReplayFast.packedGroup 6 0x184233bc05b0cee369433b828f00b636f41b0847507020e0c04382f30a5e14f4380873d0ad63e0c21f898d18263f0a39ec3e31c3626ca380c9ad0deb15ac7dd467780b6122421d84750ced162e0ff85ed00b627a423a853d0b1627044ce89f5140215ac17e843907c62d622c5c05b13d211d41c182e705ea14540d485ed0dea162c4dc46f588ea016c21d867787060bd4173851503523ef22c5c56b1ad50ff67c986f5081507fe6b1805b06c2162c0ff84850bda0ff43f185690ec21c047d8886487fb0f8c24285ed0b8a375c1fe856909c618da1fec5ed122615b43b08f830e563ddc4fb41ff83fe17ec24489e712160ff44f141ff90b617b42e286770ad2138c0ff87371f060ffc39e4677921a278c2b6843b1f05162e1b0891110f60f8c4f485ed04d221bc2b48e891f0a07fc39b8761044e031c3a9870108c62ba41dc8147024619dc38789190b1524464f485ed13de24442b48f63835a35aa6b1c05b0776358c1c04ed9890a12244294d639ac611d46d2c48510a5358e24484749827074c60949e9890a12244f44b038e023ec2314c3bb0c5127b657b83bb07091f8e2f689fb123627b4101c56d1f6d07fe2f68d6280b707fc101805a8e6315c40d684e10e3d080e24982028a17173c37842038bf2187c30c85ab0b3a2c0c23c405b83fe016c101850b0a7a209442887e9109a15b429d884f0e620f54423473186c2171422285df0ea21cb47bb852f1095142e101805b06c2142c42887e9109a21242b681ad09c614d42848f671095142e101884d00b6080c3f4856d10a2212442783fd835a3d8a1cac9010722240a101c1ff07aa016c0ff83fd092616fc73e83610406205c40e88210fc612242f6856d0e721cc47bb852f1035080e1fe853b00b60ff429e8361072a080c2fd848910522194431843f0b8a177c3a8872d1eee14bc43042038a16080c4ddc43f087620a2285c5eb06c221dc3fa856d0e721cc47bb852f10e5080e2e285df0eb61b1c3a886a50bd62bcc285829b0492080c163450b8b8a177c3ad86c70e9e1ab46ac87510d4a1fcc3f6829b1db23f521cac7f710ce21ec43c84890bda15b4297839487fb07fc1ea83fd00b6142c435886310f21fcc43b84890bd606b42b88da5060214fc417450b87fa016c1b089bb06c2142c0d68bd1091221944338f9b89c615a429a850910c23d9e38d8f418e563dda285c5690bda1fdc3f684891d121ce42bb87211cda142a4ddc5ed10be21b443787ef091215b439c873113753b66415825904960b1c0b38e098afe15f40538f3e87fb07fc02d83fd07aa21ac43188790fe6122421d85eb0ae23e025e8c1ad1fdd142e3f285370fe10ff60ff805b07aa142c27185ed1c1210ec43387ed0b8a06b412486a90d461c8437883fd17a138262b485ed1f02122443387ed0b8a06b42ef87510e3a1a945e88409049d142e2f6885f10de1fbc244850a9ac715a40cd474b8b720a2a285c5c50ada3efa0ffc05b03fe39e43a5850b106a1fa4426884b109215ac0d684e50e3f3824124450b80b607fc73c871f107e1fcc43888fb10d60c140d684e11db2142a38fce790e3e23e47b38f411ac621027b3cd6310d93d062468f408e3f23e47cd8f67091a1c7c2e3883c9ecf23e42f687371e8237447b387e69f3717b441d8869091a13942e787370c6e2bcc6e883ff04953e4e3908e669ac7174430c49198b8e17820ffc05b0e96016c0ff89190fd221240d68851109a17ec7f88f631ac6213a7b1c4e31f2524663a5848d108620fc7f889191082358e1dd837f1aab0bcc7da4919891a20ec2e2871f891a1f9c0d684e30bf6358a0ffc05b03fe21442f5884d0fd215b41b087390e623ddc425871f0a5e212238fc84d0ada17ac39b871f09c606b428441ff80b607fc41f88790fe615cc2f5891910d614ec6aa8876923315cc48c4da58e6e1c7c28584e10a6a21c20ffc05b03fe1d2e57b8ff6872b21d443385c71f7d07fe02d8ff106c20e543a585ed07261ce439883611b4a07fc437886d13773ddc4dd4da58bda0e4c39c873106c221044218f770a6a20f23a5c3930fce1fbc7b18da4872b1d2c1ca4f8782f613727b3c83b1cff06b4124474b8bda0e4c39c87310e9607fc4378f771f3621a23a5c5ed07261cdc38f85fd0d5620ec0d68f871f02101c5e8439587261fbc7b18e7f1f361fc20ffc3050ad61d2c39b8f850dde1c7c1ca81ff1ecd3e1e0d6824e91f315a447c4af78032004c57b4f7789ca15dc2ab4f41860a369627185ed0e6e1c7c7a549bb8a6a21a248cc5eb035a0c146d248fb923215c42b788fa923324642b989ba91f315b42b588f895ef0bd41738f408e7f145429e832280b7016c240873f161e167430c473f95ee0dd402d84810e7e17e41478fa10bf63ddc7d28851109e21342e28feb1f0e21227d2c4810bf612242fc828f1f420f54431886510ce3fac2e2885f1f0f083c27181a91ac53dde02d8af709020f5c1b98f8716253d4671088350916211a710c48d091220e257bc28f1c422bda7a2c03d00d538867f8805b06c2074c710884d106a122c4238f510b7e21242718aeb0e5e1c7c72883d91049388624684891fe620e202dc28f08ea016c57b4de39bc6382a609cc13085a0afc7bb4af7841e084c376c03d1ef115762bb882a88d715ac2b489b0872715ac2b4883a872315dc744405b88ea0e4c2df805b161e))) (q (q (ReplayFast.packedGroup 6 0x245c21c890692df021419f4969877e0f7a3d7c7af0f5a11244bf47af888610ec3d74931854224c23d8c9910f622cbc4e94951885204524a2c951128a10e449c495f9402264c4ea495d982a2b1462b47bb8f76257c4b4843912dd1eee3dd843f08762572500c99d13c210e45004993887e10ec4c94e89848e0ba2492c2a1124938de35887749c4b02d405b85ba85ef0fcc17b4e19817610ca52dc2a914b51e8e70c843f08861e8a70cc8eb08961e926f3c43314fa10b24b3c1ad12cd371603f807d057d334e6678cd50aa6334a577c3cd15dd155e27185569b4b0a6c16349c99d8e184a4d7c9af090a121c4d449af939212344d74d678566186a4eecae913b9358e20b80c5033513ce2ed85bb09e63d725b9c5c516e524762b885691239355621d84891f0131fe2608618982717bc7c04bd58b923be237cc6f9081d2f460d6888e96fb3dec5afcddf04911dde3bb84e30ab12d6e5be824a878f0f1c7e4438f86ca0e3a1fec43907f923ee2e88bbc91f323e447d40d980760362597c44713092c0e04283de95f30fcc7f04ae987860e024fec0c91bba379a4fbcdb716be0a124fac5eb0bda28223abc3c306fd1ca63ab87290a4127ce2f68f80934f17244d349ed887e0bf44d3cb2f1e9124166e585de91eb23d42b9856b120923d64d3856d11e927160088019064526d62c98b58922b17b44e248f7922a15ac2b688f6922b26d42b98914932326443d849e9887610fc22187ae93cf36f42164991887a11044c849d593aa11144c3495b8caa36223ddc965088a256a3d8c7c10f6210e43dd49e5848a0a0a4f1c3e91fc109161218245003527766de83811fa210da4eccfc7075503360668e3702d9273e173837e9397171470549bf8b7e17e412184ef0b7523f64df856b0ada23f24dfc91d0ae626fa4e3c3e11f96106a0dac199036927162f585ef13e5270e17383829383181c20a49b98ae23d8a4dbc86b0ae21fca4d9c49116b526b64d68487090626da4d6c9e7091626ba4cfc499082922360d6888c920336dc6e2828480b7016c4808700931b120c3e94963902a120c40b49138b6e0a0a488c49107d610545a882e7121b010c19249098b8a171c43a405b9202016a3f7c5690ada1fba02dc05b07d6124423c83bb06fe00640098fde92033f6402d4395872a092a39ec29b0bc63f543a784cb1ab21d02395c85f091620ea38dc0c516a119de40b852d891620421cac0c5082d07fe433848b1085016e0ff805b10990bd614d8d6c80b70bd429d852d12120bd40ff805b0a6a0eec38d85ed06c221441ea8475072a15b43b0872b1eee212a296c90905ea16f44868b0e874315dc7bb8e2518fd0e462b5856913450bd602d839105ea1c041d08af71f8d119633b81f085eb0e440ff805b12120e841ea82f51392275c48389d309062f4217ac05b07420f54382828d0bda07fc6de836107760f5c1cc83851cfa006417a85a50b3a244c1548283050a074c6e6811f0a5a240439e856d08ca120c4ea89cd1222273a489c28d011207c4155828287433e8c1d0490980b61c02481c1ad1171240648089091222240a39ec9c5139624444e34391927e0e4223ac91310890e4602d862900b607fc1c8896306c214bc39e89c913c2274c4ed8483094211d4308856d120d1cf64c681ff00b60d844cf85fb135a120c39e89ce935b17ec2e289c3138e18447bb84c915f1267e02d847513d926362f681ff00b6272c4ea848308ea24242b6852f13ba171c77b496386c20e0c17a82e70a5e14f428a86290352258c4e489e113a626a44ed84a10ad618424b1c96312cf37c477549638bda272c4ea89ab13ba261c241856b0b8e1114579439180b618a41c849118b8a15a47ba8f76872307fc02d8391122225ac4b489650b8a07fc02d8963090615a42f68ef6922315a42f68911139227844e984a109061d846ac8f7a9223211448889138906211a488c569121717b43f1c5c91ded1bd62b48bd51ccd0e4602d81ff072227144ec89d712ce273425084830dea171414d86148deb15b423a890087230d8437a8569072227244f089d30942120c308891113b50e462b483910fc6242c488c5690bda1ce439085371142399a485c487090626823f1c99f1386242c4e543918ad20e443f189dd134a273c485c48b1f751f8e2b485ed0b8e17843a8872d0e763ddc24189d48723267c4e189cb138e122c1c846f5938a27644eb89cd1346120c37a46119eee389430843fd86020ff2391ce190e451c6e30f82b3056a392a382c2ad0c3d07fe49f81fe8a13072429641ff80b618a4284853b00b607fc1b0871b10f217ac382886310b21fcc4358fb10ae2359a38dc05b0a1216f46de8b0f121a35541c145098a12016c314467789de3e7a284c05b03fe0d8428486768e0b121424489e48cef07fc43c45098e0a218a101c4390602102a0ffc1ff00b619dc29d862906c2080c3f184e30ad23d547cd850909121c6c581890a8fc727a43f142038bda217c43788550fde1224101467783fe16f402d8677161d2436240847483ff016c31481fe92171fac5e888548fc721bc5e887f68b17011419341ff80b607fc2c589ec8e7b3ee47bb458b83fe16fc02d858b1cfa19de1dd848108ea0e022c5c1ff0bda016c1b0858b0cee1cf44f3848508ea26dc2b5852f0ec23d044fe473d80b6122423a870187760e02308c5770b96) (ReplayFast.packedGroup 6 0x2e226f0c35d02a2378471ac35d211a03ac2638e5d0212041c51880211c6a101c1a4844d0dfa18fc025809516c13aee2e48eba9cbb0d742ce85a309b210c21cfc39f15b538d65c483590b7e17041ea832086bb4234062835d023a39743019043087e3ca426e88e31c6a127414a876f07b220ca794cf290fa9410e2de87dc9e5316f421d87dc9c6b18142de8e349cbb41e484680c506ba04542de811d04c2037c2e485e10ea21d3c35286ad04b20a54124902b1207240c2e08880920716fc2e089029c6b0b541304a57a086012a1aed08d14ae101c2ce85a31c6a0d5c1ae8e5d171138d620385bf0c0a37dc5738d81211e2c2a56ec5bd1f2a219421f882894af0d7c8488a56954337dc2df81a9211d295e84680eb15ba1bac582810b1542029c79e86651c6a0d7c6fb8f2914ad2b9e2df80370372065c0db860521251bee72b86fa95bb16fc2ce85a315ce2b7408581b7006e06e40cb84330c0a0d5c849cdf7042542460d485bf0c0a37dc847c2171ea942362de877d01f642341318ae6a11b4234765c09f1d9542363be80fd146216f4131508b8b3a168c1a9842c8243048454450898ae21c7a843c21d038942167578f2a9bf3145c83d852b007e01145ca8b2714c62c14759808d1bf1420e1d28adaa1030524796507f82ea2d3625984dc940f16842b185bd169a2cc45d68ba91772154c28f8a0696131724584502994a616742d190290111251649a894493f716f42e085bf11e206b44cbc9d7132e27ea4c5c43f20fd26064c58997130141fe22289cca0fb00e448f507b8b7e170448f4a538b3a168c0aa8a52a0f316f42e0884ea0ef03244275011805e40427a3c0b31e8d41d67fc8d5285e70bcc2378384a0e70ab4169507195be2d3e7af84768e3f06b438f4b21969e2c82739c1a11ce5287e0088a1ea0b7416c59e461d8bb2130c30e506f87862b327e2c15b1f8941b61f88f84a0d7124c23b41bd8c02083c0de5069812a086c46e5067a08a393a832c5c10bee418e2488608a0c3009c047805d0ae63caa066c0a7027a033282fc60704251db61f48b3d0eda10524d3c43b134d41766fe849520b7010c20a5059854209b282bc1e7050e0a0c2db80bf1e8e159a82ac4f10ac536e610080911b71414e34e823c8c630edc3184ec79d8e38c2828c0a309b9413e1a182dd209b06441db876a91a72234469469f8cfe1a7a5f5cbeb01fe03cc649504b802a034a824c01f00b91db605880430ed9411e68c8dcea08b3d0c11c4ca18a4e16ea337c1a1194108de11b866ea08718fc37e844ca083007c02549cf8776273a81ec00f207940fe0ad812e8377011400d8313037518960c781fb0c4940f600b83249d13006400b8e88a07700a402f4d7b82be35ea81cc19d045e072281bcae3065e002c340503586f22b7a819c4911ed51c7e75d85910e3d3b5e04a8ed7009906ee02281ba9abb357435350318bb2186425c891787860df23d3c5b90b5a10c23d2d0310f4e10ec3d2443d920e245c21e87a8a063112422188fea05f0eec2b0502d87ea10ca815c29105a9279e6d089e69edf08747b74dbb8b9a36ec3a05029959e0ef42165027829e028c487502585be00c4315502383420732810c52b1b09407e01080a9012604947e8804aa03b052c796501b876a3ad280cc0a1202f058444e5015845e0222544c3af05c60cb20f9c0a9027604920f7c34907162a220d2c1f303de06942b04895899a050444a501381723d1a32ec0210cb90b361668608a0230b741a18407060d403e04e83bb073601ac009837ca01b13ac2b15001a0021b0a7b0c4911ec1402e04a804ca01313c457f500784c2349a802c29704dd400e1db818d0ed5400635b826e9fff047c3a24eed888a3bb46f54ffd8be21bc27fdc29704ad3fe60e9820e9fe72bfc0f389129e7b03b479e45578ad2155a76cc5f31dc111d676c84749ccf15a47334f4f851e3d3a787c0911e1d24ce047893298cb123c632494f8bd6253a720c0f11c811dae28f876b1d613fbe343863f0092000c0e2477989a21de43534b5b890e1cda584cb090bc1274615882af0111263e5ad8f40930712ac4c78983088a27427f5c4a10e813f6601c80569943329c650825119013f4e2d585ad0185192e048864a9fa3398c31d440f87c6103a7e4c49d09b93f1e1dd83de9ebb053c09b49779eba25da7dbc38100f11cfe277873e9d9f042421a4c6589562c4a5f2cc6517e23b3c5f24fad8d263edc338494f8bde17c44a74cfd86260fb420d4ccf8bb63eb2628ccfd18a2333a680cd011a2207f462b4fc582c20a12342c29904dd06f63498079037a1a127e1caf706fd2c0e03e8b029f6f38bc3e381fd0d1d3ed60cb81f49f63055c05c80e894e701fc5394fab82b204da570c01515c124de1738d6e926b24d449b843f128124d621d89349f4b0e0c27682e70a291cfe00880190e7d3b7e7d28c6d1dbe2f9a7d2cfa317da03e46434fa381da03bc5f94f9f9f8a04527cdc20f05aa398611881f6837b17d40de8e609f272f2c03c4f8585e60df2456c573115918ce319824888bb1adc3a3845d04dd3dd665182c519393d9e1e2833e9ec7173459f4f5d852e25627a0c29905913be63ab847c965f02b479f4931853624c2500c0a7027a390a4eac2e5003524d622289349327058421a49919182232e7a488ca91d723b421d88ea92ff242457948f191e2)) (q (ReplayFast.packedGroup 6 0xe1c61e8e6b18751d8e1c2837f092611e21e3c427187907c605c8c2b219630c40288c4503e2022c04483bd077e0eec61e8c43187e117c68a89830ec507c662280b9185605148658c311f9e07c486688dd1d461c3474f80e5078e30f44a68ca918760d047ec8e72878f02e4615801700a2109c621876308a6117c61f8a9f078e36420f8c5db0a2e311405c8c2b028a0a548658c31017a02ec7e7801514a2293c2dd84f103e230cc70390cd817602e41dc83b7188636fc61e41f183ee3adc0f84ca1949e29442ed8ca09f9f3f3c10c90cb802a0722864c6190b52158285dc09301fe012a833cc41186a36040508ead187a30ec16e8343186e2ebc34d8c2d012e419c614813d13fe2b8c1964eada1763d9c75690c78a5630c2756c427188a08ae34d8c2d185204f41154ba18d363ab461642299b0a30ea028c22917ba1a6c6168051186230d410e809704522f741af807d17423cde075805897433cdc62190ad17413cde79b815f18513cde0b08f3718712e861148bdd06be04e446e8669218e2e8461450c780fa27a2833c10b00b12e860288c3120ce2e840ac82511871419e09c80e2845308a461c815302ba05646168c291742419c862c6690e99419e1148c3902c2310c0a98c2d012642b409c906711b942b61dc8c44a0cf01447e7cc31043a30d2114cc351e6e30a40a88c2d0126057c6218051186208a409c8765188a42b434c4f3780a23ace1288c3094db025461a492d9a3207da46cc1f7070a09a45364769812e0254616869b17b9067e1108240833b02547274051833a01445ee419d925a067c0ce8151185a024c0ae8c390106012432086a1039240e40ca8c33185e18f461a419f8106008c713419d985231143b48083039230b40a98c39029e30ac0cf819d11b230ca028c083039240e40cf8c3300a205840ad8c3918562366145826b0f91014604181c900fa004402888d91f9d3ab607a8c409b2f025c61a49ff876e31124c9c15d1325260e38686da925b31045e080ff02a230b23b4d0391866089c04181c9032a30bc00881cf00fa365c5ee8769076e14ac61e4923988a0edc1dc83b3187a310c61f8c4120aa0cdc7f88dbd1dd212ac25c853512be15f44c1887f933627fc21c89de8ed708440fd887e8dbb03ac07986b981d230a2341c21b03f6419c49181d6845708ac050876b0dba30f41de8683125a145c343d0bb1af11a0e34186871d5a19a40718251015a2e8461c816f02b22eac6178c330d7230d2496ceb302de30ba36ec76b014208ac28f83b70dba34544a68335187e30ec16d83bb072e00e479b46dd8db61b743348e2b01c6001e00381c48ed70d041aa835b187a30ec16e83b7129a1dac36d80071259424e1ab852b171a0cfa765c13f043e1c625d7c2211889236646c808106ae0064295833e8d373b2c0898c36853b07ec11e423f8aa6086c5c781fb0d2e3ab4360869b1e322ebc14e823e9c4f380461742f387860bca1a8c35121250cbe28f83b71d3e389c197800b1d61273e1cb89cea18711cc6de4dcf8a86161a139c21d0d023b9475c8e15031606443878c2f03f230cc2c382731706373c2a1827d120143060a68145188611cc61550bf9852109c62150bd84a230a2493c15d209a03a40078c41068e249c5ee504d986e3a760858e7397ba2b261a38c40800b00146168667021202e46158145128630e2002c13b028204fc6158c43187210842148a51149e00147398c30800b109c74e8c33187a3ec40858bdd18820d1c0758c45209a32a40028ac893d327a402c50bb8026128a4f4c10b186d253628f82dd076e0cd235cc18f03f6075c35c826e8f6f31fc04447b18bda25323d7c7b10f5e27a422584450f6d1e2e3c3878b08761e4a4b8c971052e254a495c29b054224aa5f8ccc317e203dc6424977926225da494c9310536249421d82a11251318e07b80fd01fe318a3d2c3f108610a261478288887b1e9421e50b9885616ea85bc0e7023125362f785f1129942d622d90a7a14e2e42859c013067d29e658a835d14f142c63328ead044942be1ae8b90a15b0ee438c4d61811a3582855c04301b542a601d80da83df00940f74f7d8b7a3df2133c5bd04ce2a0a853c35d1505429659d835d14f5428e1ae8a90a14329141ae8a10a13f16f41308a30a0f700fc83d4baf844e2eba144c28902b20a0a84ec4db112d05d60ba84dca13702741d38968a12f425c3be509989121f4284bc7d502ce1f2a84ac0bf025d25ae20383430f59251e4a3829712d5424e01c80549fcf0fa47f34dd58bc637546a94ec79d8e3dea848c3171539423e147821298a30754628447f87e211fa846c019002e091a792c49906363c9459c5079900612243ff503f802e0fdc56f903f08ed4116427848910c9410e2448848a00317cc3044f9d9002120c4014f2989d62bfa788c31f1f39397627781b1167138d625c893e93930a644e48f409bf30a648008f409bc316fc2e08b69125e2db245fcf1104a90d7645f835d0b3a168c56ec353086522fe45f8e350b822b7441248bf868216f471a85c115ba22fc481c445116d0d761ae908d01d604240838a31004237e41ae908d021238d4481840715ba0d645c44903a11a0d746f081770212041c518802101d616fc8148e5d036e240c5824e5d84320b0c0fc8b61012a41140254df9946216fc2de8341068e0d242a08b8b1bf2) (ReplayFast.packedGroup 6 0x21c3b480e317ba001411f81dd0c721a640278765186e30b43338bc083bb1da4028868d0d921b8c38c8ecb0b1205340a28c2d0c160a946218c2b09b213140ee8f5708a6002c14f8c3e847f31141db821186a630f2026c0e317ba1da41a080050a86154c61f89cf1876009402686390c821a843b28c37185a199c61481490e320edc61e83d11fe1071e03b822f1866311461a81c7187a14ac54f832905e230fc2b385531ee2084461941c780ee08bc61982331872311410c8c350ed20edc0e3823f187e273c17383971ae2150c8068325218201147728c2f0d2a2e3a11fc077045e30cc62281c7076e08cc61c8c350ed2149c11f8c2e8a4f06545cb41c781c62f7461d8345038e01dc1178c33186a3dc43b58c2e838f01dc62283b7045e30d43b480e317ba145c29381c70d3630fc36e8c3b004a0b741a28ad08dbb41544e7469b988a30cc0718bdd06c2154c2b388a5068a30ec5cb8211985e08440fd888a80ef01444878c3f0d3601dc61e469b80a20ef4044407780a201dc44e8c4280ef038c5ee8ac9075e30d43b480e317ba311411080771d4238fc28b80231bfe30ba03bc0e317ba0014028814d029630e4614807701d218e4075804e8d171b746164121824201322c6c055171a42ca251c2211d45038e61a84a3188a16341af80a11e6e0154009909301c5128e5d78769188a0d7c2c68c290d3630b40508f3720ce310c1dc813d187a128c008803915c630ec4a682dd18620cd428b81cc8b1b0d7c05089e88abf0d2462043c78c721a341e38c3900fe37fc61786410d42354461980a30c7a30b21e3c07f1bfe30bc0458051039635440c5868318650b3e3b4800500a22a4c027827381d603a45e0422b86a60ca454f82f10ac108a61a38349187a361c61d40e3845630c205ec4eb0a2901de3468233017a30cc2a98077187a3aa46178b8f186902f61d98d511cae145c2958e91187901de11982e31cae1a341d98553186a2e3c6178e651bfd001603b8c3d13fe311403b8c3d017a30c428f82291886038c139800518523f3c4c1813d159e30b2071c0bd186201dc61e80051852038c622851f04a230e41188c331d2e1a2c36f8d15129a30fc6b88c3a81c731140718c2b0452310c2398c3f08a602f46188077187a0014614851f04a2345c61c8553046230ca05ec0bd01c630ac06080bf194109ce028808b113908a61148c31000a01dc24e80e31856030400a8f23039908a661a8c450ed20014614814b00ee30f47e7851f130507c628f8c4481c7001408f8fd3205a01de0718bdd03e2145c0028c291f9e005c5288a4f078e30c41288c39186e01dc039814b027a050c0708c43185a30ac1e282cf017e03045c38c330322071473486390452013a03bc3c7186230d43b4807703e2145c0028c2904a230e41398c44878f14ac0f840e383e20cdc0718005002e003c7568055010236bc1fa843080ef0f1c03b8c38878f07c40028c2904a230c481c892280ef01dc5ee83ad03e2014405083859756248a071c005174230a203bc005178201d403b81f10a2e00146148fcf014a038c3348fef218d0cbe61c8bab186507c600b83bd070902f600a81cc800b311461a8005186202ec05e801519420732002c76903e200140438fcf002e0cbc62183b9078e2f742af8c3d0b1a145c6bb458d8d3630b43b48ee50d42381c61982310eca30e22afc7690a3e3ae43758c2e878f07c47e78ea31d3e3b9471583c7187a147c7788eb0878f07c47e78005010e02f405d801714a2293c0e882298682369a0e8c1d11c7e145c0128228865f43343b481f1000a3f3c77286a11c560f1c61c832f17ba1a6c3b28c2c865f07c47e78ea3084e30f4564832e878f08c461981911d620f1a0f8c005017230ac7e78073028e04ec0a28c43185a30e434d8233188a2f746188427187a2b24318400580a200140448a6d188a433405c8c2b0276157c4938c3f188a014400280890116432c6188fcf014a005c00a88dd1dca39c438781f11c0e1634619854311b1157e6548c3d000a005c2af41f1817230ac09d8005195230f400b860b03e2157e28b838586a60cfa0f8d0cb186202e46158fcf00a20014044808b11ba39c46548c3d124e30fc0f88c39017a02ec052801714a2293c7038c33058209a40948453070a157c85c4ca9988a014400280890116432c61880b918563f3c28f83b7014630b409d898395c63b02493cc4500a20014044808b03e230e48658c31017230ac7e783b3130630f428f8926930732a43058c45076601440028089011602e461580bb1f9e36fc6218147130532a662283b300a20014044808b03e230e405c8c2b01763f3c0528ca9187a36fc1608c4304d2051c72a8e98995331148658c310a3e01440028089011607c461c90cb186202e46158fcf075e249e493813b14db028c6164927924e40da4c1c45f11ba1c34254437186a6369a002c371000a30cc1d690cb186202e46158fcf077a0efc61e8c451886147c0a38e0686e30dc45368bdc86e31a6c6cb8c2c800b0dc40028c3686e30eb48658c311f9e3b943878c4506e20f041e18c3d0a3e373c00a805b03ed0dc605c8c2b1f9e0eb48658c3111ba39c40528015187e0dc40fb82691d320efc6214371987e31141d68fcf0cb214e4772870f0a862cd41b8845f18860f1461e851f0b0d0dc61d68017001e0dc41b782e305be))))) (q (q (q (ReplayFast.packedGroup 6 0xd345154ac99d4e3c9c78f4aa580823792536c08f02d929460888e76949f07f482449ff88e636820e7c233039d27a61728e6a939f122c182843b1641260e25c84911eda3fc458d49618df622424adc5d509723dac7c68ed11cb525363588256924f12f430c49238c7a085a46cc0d106321062452c3e90859228e4d989cf163522862208c7c8e9b37f41f4874d16cd227e270856f1b46394244ec5c116d5222e77f8f408f3b1db4219479985220b4a3b5c1ad16dd1da60468ee28a4313942bb85208ecb050409f8b728a53136465d44bf897e432227ac089097a4322211c54109ea1d942118ebe89eb13c427a81f6884714a4211833b1b4e346405d82468ecb046c0718799212e1e743cb82ff197d1d8e5708f688e9b256c26e4715a11a0bba0f6c4330162379a0d3c1ed034d1c3e15c8cbc8df70fa459e841500860c9400b82e5085a10cc0af810501d11b8e14690728dbb17c43a346b987e22cca026c6850152013234dc5eb0e761d7c7c186c3099a0b22264c76f0992132c745404d84da1a140268b8e8d33137c2b1468d8532171434586a716e61dec26786c71e811a0e6dd87730ef61a9435b86c70d06092a345c49d09962c4c08f8df88c2b173414d85eb0e7617f430a819b0d5e1b0c35d84a1167e1a0e7a08e930d09199e3bd86a68cbb12247df463d836e3c840dc463189161342312c0fb141d167e07c901e8b1303244094135825e04d40ad847680070ecc00145858b0a1624457459580fe2a922c4c8a10b0a0bf44514585913e22822afc84305362042293c3b5099a0cb437d844c80eb1b5c31d832d00ea012a253c1050e0e187407444a3852e0a844b0426b812e0b14135862488e30d4c51543c78762133425243858692225470890ba866702a432e433187622eea197c3c10652108c21385bb09e21d8a167c7370b2a141a152c29120c909ce5a78d7e847f00ec7bc422f8166053c09842298136085601d806a84230de42b241f184fe11c20eec03700ad07460f3828f042907262fa8608838f078404441c58c0e41fa0cfc0171ea506561e18bda81c72fac5f840e187d21c5203bc0971c29014682c874503b201362cf81248017079c2b34007816604c2002c0970945000e16f8bb2800300045d78c348003000c051800501c6000c0268c3f185a27fc61e800b18522f740288c31000218e473d8e6907b60ca428b80070e9901361d98c44800330b40288c31001630a40718bdd01e6000c00289ff187a022c024804d000230ec6c38517218a3fba028c00300fe389c0058c2901c62f740798c350006022c03f80511c9e18e4320868d0d4201dc619863d01c230e203bc6410d4218e43718c350006022c6a88517188a067c11e8765058607e461c8dc51b9a182c2a18584800b00140058c2901c62f7403b80eb01e630dc4a18c2c80ef071403b40e1831e1a0a03bc0e11862000c04580e317ba01dc73a40e18016038c5ee8bc1001630a4001819501c10716001800b1852065609e8a6c81c330d40058c2901c63c545ee4005801630a461c8eb301c62f740028077804630bc0ca800300fe0722002c00b185230e40a480e317ba000c045800500a209cc73a404d81c62f7401280030116038c5ee800500a20124051868a8017002c61e84230856310402686390006022c0718bdd000a294452780a3185a03fc0278e4f009208a4617801d06763792026cc41186a0134618821d01c62f74001808b01c2028c03b8c2d045219fc07f85171fdd03860718bdd186a0b3c33e80778312002c61e84271886310461a80e317ba000c04580a3185a03fc0a084cd02e20b0c1628c391b8a182c85684a6801730d40268c31043a01dc31c8e571cd203840f881c500160cc2070c0e31ce501de0718bdd0006022c002805101d203ac826804e809b001402880e9000601fc5288a4f009a30f4211842b1d3501360758003011601fc0718bdd009a18e47278e26809b03ac61a8003011601fc0718bdd1cae30dc74e8e01185e393c1e3851713fe0cca001c077187a038c5ee8c350ed2000c02685171b0e30ec01281c70dce2a4c0708048838f084403b8c3d077a013428b833f05b6077461f8c4500a2000c1178bab1866154c0e38005053e0db42298387145607446218147026230aa0e8c42709b23b9a026c1dd187e311403b8c3d077a0144001822f175630cc2a9804d1862071c61a821d1d1d000e03b8c3d077a071c61a804d186208743b4805103a2381c001832e83a330d40268c31043a1da40718bdd038e01dc61e83bd03a2145c1148c408007071c61a804d186208740718bdd0ed2001402886810006094473a8f0d185108be61c8149029a42fa108c0770421077603b8c3d03ba01dc61e8337009a014403b8c3d121e08bc11a8c3905da0ef4618800514a2293c6d782511852108c68c801b003a08bc61c8077187a071c61a8769009a30c410e82511852109c621814d01c62f7473a800500a23c32117c077187a0ef40718bdd186a01346188051175630cc1a983290a2e1b7474b8c3b1cd2009431c855f2015071e03b8c3d038e31141d98c3f03bb0d4c19441c780a20eb40268c31038e42f41c28c38838f01dc61e8427215a310a070c00500a203ac07086b880ef038c5ee8ac9186a0134618821d01c62f743b486311889013603b8c35038e0864622822f186608cc61c804d0682) (q (ReplayFast.packedGroup 6 0x1e747dd8291051e181c3cf8803102e37a478186848f3f1e7c5a887708f3f1a345a890788f3b0a3c3a28f5f0aea1e74433848916a221423cec28f0aea203414782910aea20842f8804d0ec21ad408f90048f370a3c139857510f60a3c3a28f5f023e09cc148804d16a217ac82287610d6a202c342881e8e8b0a3c55f87a48d171a2c30a46118b92177c3a886b70c22203480288208c231d1439e87f884e70a3c308857504e518462ea83f118ca12ac616427385220a3c02686110f92181c139879a86f7203c21c881684e717541f88a9d167a22441bd81c704e61bec1e083371b091e6e2f8879b1c421d842fe819b0d5a1ad436387cb0fbe114c3428f411d263d8a3cdc83510a2204c423848b0c291e5e3b8829920f11846147804d0a6a1842217c3f1085d1846303853f15862fc42ea83f1067e10b4219849d157e35fc81a83610fbe1f6430887da8ee3204c24488168e93265c2b4887e8e87024444c45fb8bba15022bac6070bf5157e4458b248a631734150860716e6177c24e875116261adc7ff41a38522207a0b4c7ff01921dfa026c1a3009a0a3c148860703f217ec15c85310e921fe43fe84fd0c0e17ec2298bf11586157c29d853d0ffe1d0c12581690a5e20242ba880d10060cfc1bc86c905363e546a08bdb1a851d0e35584b70eb625644af85e282d32034401880b05363e546d4874316e63f540a58f3d0afa15fc0b48e848e9314c414782910c0e17ec15c81a3009a1d243b882a11022157c29d853d0f2d10be21784768f2f09843dd8d268ee3181c2fd88208e9314c414782910c0e17ec15c81a308a60a5c3a4849d09561a0c29e853b12be401a341c2970d063dea3a4c3f1162611dc08f8abf0e9210c46ce843503520bb41e08daf069e14522afcbf1156a12ac1e7842e8a631e6c3b8855f03f21e7c29885690f3a181c1478b130f2e2012298c3f1051e181c0fc84b710121e5c29884788f3f1e6c3b8855f03f20fc4599879d893a108e7bd87730eea1dec35284228f371dc42af8291051e0fc440c87f90ad21e5c81a881c8f2f0a3c08f860717e20fc415087450d761dec3a0849d08ee0f4421747718c0e0a3c14885fb1042181c14785fb0ee215a443747718abe2b0c303828f17e217ec1f88771097621e481a811f157e425461b880d1bde21ea3b8c5fb07e22ccc43c45fb87e212e46178f6a8abf01342af8e351085157e148804d102207e425b8c310a6312747bd87750ef6108e35886c7084512de1f886070c0a18043518d590d5a3dec7b1849d01be11dc3d3843506a61d9a211c29b1ec63b241648dc904963cf404b821d1551068e0d18607051e3f6c1f890711dd1068e0d1804d051e181c1f8841516a203141398911069e071c6ba8840838f17543ce8890834701341f88607051e42441bd89b306260c6c71a8b3d04e610bc24e82911082210c2af876e80af015c5f2404d809a2d441f8828f0c0e09cc0e3804d070e42443028601082a0c7c2878313085e1d5c2118e250b76006c0d1900c885f0fc45898abf085d108e1478607070e01340e3909105220fc41398ab10bb6108c20a831306f617ec24e8757085212dc06881831cee038c3cd90970f421e5c776879e896f079480644238c0e0a3c1bd829104c10dee84883f10baa2a7459e8891063e0c4c13987710a6210bc7b38432809b071c29d81c7009a108c147837b0a7a12ac4a24423809a071c1bd853d05220a3c25c84ab12be1eec14c849d08a6108c14c82b904c21d0464887730ef61a9435b86c7049609bc7498f408847037c6dd437b87e20a3c3038b1308ee2afc21a843105da0f0429e8dae809b0a3c1488e350fba15ac7de837b0bca1d443a7875b0d4a1adc6ac86c70ffe114c125889b009a21421bdc7c90f9615ac2fd84531bc617943a8874f0eb61adc6ac86c70fbe013614c86851e1637a40a3804c840f0a645b941c7986a071c25c8291051e127406f856f03a236ec43741d1925625c20e3c56f0ad621ac0e38c35096e0fc430384231afe0a441bd866708660cfc82a820704160742333c5db0baa15020e3cc35096e12ec2b7856b10d6199c2d4856307b6071a333c3f115b9108e61a84b9095612742b7828f0522047c7ab88050ade15ac3338422986f181430085d50a7e369c219466790d6206456682990d0a21a435d85cb0ccd30d61c38c3187e2181c1478b1308ee2afc21a843105da3fc41e08daf051e2afc6ce84350c0e158c0f08c3118670f6c0444c3180fa053c26e8470985f1764616cabf08612ac663284ab1561108e2b7886e83a341540f08387067a2b346c881d1066e17d461680a307ba028410b86050a5614d44888387064209842114c2da0aa07841c3833d159a364419b8089145612ec632848f204e1372496c5ad0b4a16cc2dc892c826b04d423e4c2b85421d02068c0cf01a2006a536c13b14d91d3624a874c9147124445145218b9614822cfc13b0b3d129e05884a6870b00941c242038912080a614c5c11fcd2fc61ba903e97d70a3c82b41bd8bf206f25eec08f2075192e0a2864a97b70ebc76e4bc189ae426a5ddce5f1f592ece0469040975f03c480e4ba18bb231fa5c6c3e920b92e1e04e908288bb17c422e4b6f814e39023bbc5690eed0ff624483fc96d70abc55d4b4f81e23e8a59fc291042d2c862a1805a963706dc0dc819720bd2b8e04d8ada95a3) (ReplayFast.packedGroup 6 0x134056825504d63124636900f041608348548b87199632e46598cbb014a331c0c78023173a0672135c4c702d212cc25884af09b2048c056825501d604ec049826b0992311c49e8e870cfa05c4629828f05220b1415c8c5c899313640b480ad008e12c409184c7096612bc12a826b022a0f5411f42a39d0e24f2135c28f0522041415c800118f6082c1068c7318de09ac63a4255808e03ac026828f052203140548021022a109c15c82a30126095433e867b1526398c0258653069631746a08b87068a34fa1a5c29705422082151ccc9198a0514624900f041608345c3809d011208646658cb9196632ec66382df075e063c04a8e5284ab04ec79840ad84aa131c0b484d9024602b405484b101d60a3c148867d0cf63a1c731893d0546042c15c8bdf183a082c5308c0685472fb40888c4684ab131c0b484d9024602b40758255054604ec0b68097181a042c64742a397e6042c6434255818a048c26c816901d6131c06f8143022a0444624816d012e314a088c099079e37da056c0eb009a095449e8e870cd219f405682a302222f7c105820d180e063c5fc42a38002082c1068c73031e31ba056c2a304aa050c05680eb06960444636809702d90d2e5ef900f041a2e1c6128bf9204a307a151cc0d022231d2091c4d9034205a407584c7009a0a3c14881f90696048c09d8a6d149219f4013801f1d0e24f412ac255020a04445f6425598ce042c5f341238962136407582b9198a051412a8c6d0152009c264810b084e2fcc664808d1e2601741a286451d5e331c1b48d710246332c14b83af10420a8c78c44c989b203ac6438115127a1bac3328cb31d5e0d9c294425581d604140888c8717e624f433286691d5e18fc12a8bb3070e0d041c48cc707160d146658d9119910e266e390aa869703ac1a580eb03f20394661813b1492007401380db18f106860b480eb051e0a4430381f91bfa3c1c5c381a10eda040c4ae41a19e0e1d3426c8dfd1ebe238c26381a10222329478384c71bfa1d3447184d9034204445c38c571bfa04443a684d901d6131c1a5cc93127a3a1c33e8a6d198506865c383e90c0e1814300811b071206841a54299811a374a0d0c3e9084a0b9407582b901a2068414c8c4718ba09446274299853213245f68c87003e2922264c93d1d0e19f45368cc504a232da1c4c11b1ebe0fa43038389084a0b9415c86050c0219bc068438987d20d2e0e38260853305140a18c94840f41440bf84dc82d3013414782910c0e181430083890c160ae4147804d069612bc24e86010c0a181c1488389040e13240b483e916ce2e346fe80c501a6092c35186ab1ab21d6c5928f7b103e17540e385311c4905a606b852d02d2035c267829918f603e47668c1c8a5b3314636816905321622264c4d906971804302860705220a3c0268389040e414426e81631e9a05440a984350992035c0b4834b099f20544098589096d0d2e1958f410532263c3628c9501921b840778353069620920b4c7f902d20a6c63d43898712238c42e4389899e12c4257838910a20fa45b38b8d1bfa0314069824b016202d4355875b0a5a16ec76a85318a4a3612296c5c30baa177c43d44cfa0a213740bf815102a618741c4885109930fa46c48b6687133ecc25b42078f121dfc10388e30f29081e3c082070baa35341c4876d07d22a7459e81c7171a10c40cf834f01a60f1405a8da687130a642f78787090a12dc1c481631e820bac31986c30de63d24282853b0f190e263c383e3090a0a642f784dd093a133c37987030e7613247a484630f060e241e78784899f0a643b986a70b9614d43c744c98f0e0f8c24285ef0d6e1bcc381873b04da3d2423181d306020d842a6878d14863bea103c7810f26157c10381631f9112de6ee840c880b41dc3c9404d851e01346328abf09562ad41f88431086a176c1ec832884e72ac46fe404d85220a3c139804d07e2181c2678615080a17ac25b852d053613246b1452d896e1014148828f009a09cc26786150ff217ac1f886070a62358c222852c896f101414884cf102e2d4425b8fca880b0a3c2ba886705220a3c2ba88210c0e0a44147845307e201341398575080a170c26786150c220a5c4064611904220342f88d6303fe296441984451c1618447458e931b5118562ba887b10ca181c40f84530d061a2c40544cf880a176c2e1827305220a3c02687d50aea133c30386150d1a1e5c38d4615a08a207c30a880a8d1b17ac3468489087625fa346c7ff10261a3434d471b8bd624c4494897e899f219c43d84cf0be22032267c65d10a11016139828f0aea013420284cf10f615d4342c867101a21442f88d54899f0a44147804d04e6181c20286850aea2cf40628821051e219c40685f104960a5c2e4819b0d4a382c2678b9a8d0b15d443d44058d0a09cc14884050e36207a341c68310151c6e30383f1051e09cc23c849d1016114c341440585220134202871b0ee23e0c30383f10d0a11e424e804d04e60a4414784050e361dc4494875e8e371c6c39e84050522272c22287450a5b14b452c880e8e8b17ac026819a8e7b10141488816880b181c1478745080a122c244868d0ffe1ff452c87fb088a1cf2202c7450c0e0fc43428479093a1e6c6f482070ee61a9412580c5080a2d44423479b851e200a3a2c04d1f751a16147804d023e1d1424e8f5f0f36))) (q (q (ReplayFast.packedGroup 6 0x2032206cdf10bbd0dee2e0897485f70ab41468282840f178c6ad882a8407081c6ce41c7887e10ec47641c592be17ac6b541a3891a20920bac021012603e402440cb97b6198c54440c7923a246c2b68a02809b05d402687dc81230244721404d809a02b629f87cc809b118c075845503460dec02680ad0c021814303828f0846071c23a87c90fa21f6414b84390196173c25b86af0d861c4c7fd8259018e0b1c16481c31e7e127c26840cb86f610e422a83e30bde013405686010c0a181c1478423038e11d40fc86f30e7610347a482030196031c17d82fd0a76201443485cf0dba139c27281c488c711541bd86010c0a181c1478423038e1df44fe87d088ab01343e9437b815a1f520d1c04d0522205430086050c0e0a4414781750846068c40f81c71025068e056829108aa068c29f837a834705d40d1445582ea0a4440f8291009a02b421183e30bde258c40d85cf0a7e14ec407881909c20c042cd41c78baa0fa454e81c708aa3a241a78f66857714fc29d82ba88ab17541f48454857717541f48a9d038e22443b686fb06220aea22ac8910eda10c2211c5350fba05d60ba8d74865f3c3c7378e8285470b947b3429d853624ea04fc09f02dd09be6e585e484d7219c21d8850841713ac10580bc838b189c3174175815a0a3c0ba81c504d610ec401426b838a05d4026828f015a3e744018801134e17bc1f18fbd1f020be42828bd50352201426f8514838b181c1478175018a2cf43ff4175815a0a440ba80c50c0e071459e88170876204a0e2c0ad009a0a440ba89630be217240e2881507c63ef47c08bd50bbe06a428084df0ea220643798b630a290716303829102ea0712105cd710ac107160628b3d102505d62e4829702ea178c7458da90ea21d3c3ad8f3d0d6e1ab4363866b1aa6095c16386a10446025c14e8fbc82eb0a5c06280ad0522181c59e8b090b920a5c2ee80fb0f16364c0b180c501be098408b4169852e178c7458da90ea21d6c0768141014e3cf435b86c71d0e354c13782c70cfa086c74980971e7e127c0b640ad809a0a3c056816902ea071413582a3065e0a5c303842302c6082c26e4423852e2c22197c8e3018a37f415183d904190a8e0628dfd0c0e238c4a7887b080a03ac14b85cd05463d046fc89c91d8e1b0c36386b710b6354c22a845d03a617f42a2869910ed0a8e14b84c702c6137424e8ec91b76025c09e8a1a84d705a40e28297015a238c0ba8d7504961a8c3528d590d5a1ad43618d5304de21ec4c7882b1ef63d8c78583b9044e03d459741c5851e05a44718175101a202c14d81c5041712743b741c58c0e13740b18b0882eb05d4147829102462a643ef41759a9a1754148860704d61274105817506a610c41f981c484d705a40fc842284ab14bc4f44239871a3582112c0f517c1087e1648eff1dd50836428843f1065082e0ba843482f3035c5c680d282d30a440b4860702f237f406288e3103e092c355875b1dd62082103cf671ddd05e678383e90baa35340e3876d069e0b9421885351ecd05d626e810902a2081a0b4c291102602b41488169178e05d20b4c1690c0e1374302860102f217546a68109086a1e9c1a982ef038b14d454f41a19ee208d20bcc291015a05d61ec881f087e203a0b4c04d051e12c44a7849d052220843fc834b102a204c1f184850b9a1a9c6ae87730d6e1c0c82c816908c505c6151867c82d30d840e984df0aaa159c40e411f9b223e142194113808a144c497411186961832056c169051e01340e28133015a328c07584c70522048c653821f194a04447ba817914d2043c0848113196210d46ce8ad518d232045f7826b1e5a02546578e8707623a8a088c1f9043e03ac0888c9d021e04240898c6919022fbc3288e3b2101044609f8170815b05a430380ad09ba044408f81091a21047e08881690c0e02b40ba905101d6131c02684351b3a09ac68e8d1b023e323a088c0ad051e0a444aa81108247238c15c411f828e08e2088c1690c0e02b426e80eb098e013414881f90222403c105820d023e051409181a104aa089468682391919095666f8c890473117c1d88f1712790896075818f044a1a445498e87033a24f45f68113192506866858cdd1932063c858893c824704240838d35043e051460a8095034234e208fcd451a86340c0a3845f07621294385870d1d0e41a449e8c1d1b3e3252088c1690c0e02b40ba84dd20a203ac263804d022235140a3811f192a10d46ce893d04d619b46a1871108be0ec4252411f8212349a088ca9902d2181c05684dd009a0a3c14881110246047c69c845f0696200208fc1690246181c05684dd01d601340fc8255020e34d46b8811f182a34b475e8d30823f05a4056811f009a1814300842b047216dc1788d91079e0cba11cc60702ea414411c425582d2181c056817520a2013421a8d9d047309ac69a41238122087c0a281690c0e02b40ba84dd20a203ac263804d021210d46ce83bd024608e40d0825504d7243c71c8dbc84ab32641288cf88473326c1288cfa8247024410f8145202a2e9c09181a10c9634320d0c45f076201ea091cc9914763912088c21f01d6317c62b81090226311c5ef80951c8a0ee463040ad824602b462b816903421364056811104a905c604b82390d3e05c212ac11b023a039485440ad8246136425784b1096606840b480eb098e) (ReplayFast.packedGroup 6 0x1a1ffc3eb1df23d8219bc3ff0f220ffc3158443109a18ac224844b07fe218c4178f0705f2125452c8337212220fc4388ff510d50ffe315879b0f0a273c2e485e10ea21a9412586611d0217745cc87870a660ffc70d878e8cc317242f087510d4a092c3308eba8f0b1e6c2ee862b0f1617b44e5848109321f8c2b587848f3718ac40e89e91026110c2e485e10e9e1ab46b280f11ec61e6a409c443102527a640e89cf8b9217843ca8750903b18ac2248443108e18ac22485c90bda17843a886a5103a120424c87e30ad620e2330c02d0bc21d442f684e30dea06ac3a380ab05c2198450749cb8b9217843a886a5103b3f2c59e4677916216dc463462b8c5617242ef86770ea11e6e47188508cef1a943ca877d1c661f422afc1830abd18ae0c185dd04ca157e84b8cc28aaf19dc2f6855f1021140e1198aba86770cec2a044599d02092a22bc79b139910062e485df0ea21c7473385690d4a17b428141d78b92177c3a8871d1de6399c39685690d6e1a942f68af31cfe075c2b485e30e9e17b42e4840115e50f9e7b6832910c107fe0ff82071039075e01884e30bda092c0d58bd505c202ac006862b0d2a0f9c22b84590aae2bac802822703ad130626184c08807100c70d45038fc61204281471b8ad61f9a241c483106d140e7de82f90a061c6a0f7c08d03dd203e274880e8b1b10ec2c649b78bee376a4d3c08d149d19be147866e8aab09f42aa49a3843a36e24c7c5f91f5d25862ea896092ff0a447cd43c782820f1a199c0fd066525ee04b8eca91ff38bc82348f1814640a2475c5f11ad51ef60e388f087fb15a41fe478d90321e340b3885e8e4717943a886a50e3a17b427187231ccd071e47581c7088a23fa378c43f08961ef2200c4e30dea10043784979856a25d6159808890b32164243883e866f125419b497185663872103c577040d120e2418838901320244254963909a123441f495d82f604724acc21d1dad24fe261893e88d711ac4fc45b9825611f423d85b91f8911f6095847c902f0a4440b864e92ab016c23d4945826224ee15a861c926312d430f492d8f9e15ac3ed45db87e22c4c23b8abf1fe210d219bc5db066e0fa40f68b3c9257204c246881088ab11543e749299092123441d49218fde26da3cbc28d0f2d22de2f585ed10f120f641e87d08913122484c88b68e9b12ac3a6491d81ca203a489c4e507c62f52477c09b042523a648988e90ad623ba489c56d0ae625ea488c7611ab23dec14d84cd05d521fe103829b10fe2dca47cc09d04251d162e0874491db02745c3899f00d5226e0688b3c8b2f111442f45938b26102e2cb840a891312243ea488b902e083a43fc57f0bc61d6c363820707723f546d28869828201da3dcc44b087e1ee2430c4b9158120f624687ce85970b2c304482587ba0f3454d48219aa2158a3f2c7e50ae6208a40ec861091620f240dc7f10ae620f240bcf450425203e27682029013123441e47fd891e18223fdc117023600d47e647f980fa0204262441d8522248a20bc5c10b7617fc20b43cb879630ca1fcc03b042d0fde1fb83f906fe2ab423d43efa0b63f7a188c49907de105c20a831101a10fbe24c83ed07de034418e841c88c7083c23182128f4f16dc42247a191f21cea3cfc5c509061284482479d890a21523cdc48b0912268a394c28f1fe513ce1f984f28e171ca441341a38e16068c4bc479794b62792066c0ed01991e563528fcb1bf91be624283e30df2092a3c1c017155909ce24a82728f033fac5a9829502c640aa27fc2910391128e1f184fe853b0a742518920853b0a5c14e477f8c360abc15883d70f6d1dc6109819908c51a2e345861a8ca308c432844f58bb213d23b6c04d06f51d7e2ec8afc8d171a2c328474587d213ca39ec3ef082d1ca6243882282ff0204042817e8983130404441379f56187409b472385f21c6e4e38bd48e233a24192443782ba10da2a2cba10a890bee30d85ad05f51c36809843289eb079c3288618897f13dc57c41a586f208440d284bf03c20f5c27a41a586f208445a281a50b521a6a385c48d1045164e5ac859315e5163624683050b1a16442c987231e951c0e5d083d70a891a363708db507ae0f241cc89d10d1a158237dc5051f791b862ce85a10c3618642b1902f02c21ad61188e4a8d3f07dc34dc2310c351a66566854089ff1b7427f8f488d1708c42f981a50d16411a328c5650ca2158a284c4f1159a41bc6c8837d00321422346c5a90c351a2e2d5846f0c311a0e81a837904fe1592337c1e71226002a329c6530bd620ca331c5d90cc5194e71a86528cc712b430c46538bde209a328c4f7122d192e188899e8c670b74801462f84c60b5a30ac48f039118462488b4a8c1b114c09246078b7e363a2dbc5ef16b501ce039804a8b1b15bc4e745899812302c606457589c21ca22afc56b1f011556118892c8a9b0f24725454593a22aea298c03500a914b6821885e85b3181416c4529878241b2280c04d042d11be23783c31f0913e6147828289cf125420e441b87de106a267c0d108310c2e203802f061513262fb85bb07f20fdc00d44a5816e3da215dc5350575127e7b490ab0a290ea61d48ada88c700f40dc445589161f52211c191044607621abc1f31fa205d20f2c4f903ca158a1a5c28f03ce084a0e5c357212614ac00c858d00fe072a088c1110696)) (q (ReplayFast.packedGroup 6 0x22a2378c5730f8d157e71a8838834f177405780bd06260c7c3ca8261034e091437841a78bba02bc27580bd06261e54429874d0922098443181a71136157a431c5dd1099214e10580ae909b09843784795815e02f418990311669102e205873a8de30ae40888d26853b1e5414e41a78aba069a221c6f1130e110c3d94843872e2cd241ccd71166920be21f8f488f4315bc3f34479891e11e239fc7a1110d07d639f81f485d30ba440e48298dda417a412c3d90a811efe3df83650f69207e1e58540903b066455346518bb2194455d47fb88760592328c7fb0ca2186234fc5f31a321a7a409c2af1c39204603f823111160e9c109429795760abc15883ca85130a2414b48078bde17c446f4085810a04ba401cb6b17b11a6e34d87fb8ff6186a3fed00f0ac115962b1856509ee0df23fdca650c311f9e2b887e68d171a2c30c4167903e059c43247f1933625f41b289888fdf127435c47b79f6227dc0ae8284857f0a0c15f828302b236da3d4c3290ac11e9e14d89728f4712640e447a18ae620ea3cec3f31f211dd64ef89db0aee2782309c5cd0c2625343ba479b9302262c4cb4791876e0cb217fc2ff0f22275a3cac977087e251c14d89248f230bf418089bc85ff0bfc18089a88acf17dc3fe437786ee159a3c7c5f112a50bbe17784328f0b273417e89b08ecb0bfc18089a08e73144c2a0462b8c5610c2391cff120aa0ca238dcdbd1bce005c4f3438393ba005c1c144018802235a279c5f509e2333c279801a8d030ca459a46618bea13c461441bd9cc206f232ec7a3120e11043d4462b810a38f22edc017064d16664e1857f80f2397c7028f448afb13bc28a455da07240322a5c4990755152624a8db28a5b33b407b8c8a872b30441ca450797fe0d0c5fe44b980860c9a251c21d00910e661cc8fc6890f0abc3db4485890a3002024c09504823d0c024448599ea0d1467b445780fe020c0c0441b9f062302200c8b306ca23221cacd2d182a0d1469843378e721c8418085070b322d6214bc2971e490b3e245848710a50a5e18d849919fa276401e841b1cba01a212cc7d3090a1f42103c79d1091075e84487f2838f17843a887530e3a0b3a0b2c6f30945048e2f887e2815f1f6c3e58123066e03ac0eb80e1038e05941ea82070fd21fb42e485e10e9e1ab43a885ed0876197405787e0840f17242f087510d6e17b42b68d2b20f21f8a057c6b7052e40147eb813b015d059619b81230f96075c0e38395040e07e40758165009a0f542e485e10ea21adc200880282cb17242f6865d087617843a786ad0ea204445848165015e21fc40640af8d6e1724802854b04b202bc1f189f0840f01342978ed9092617242f087510d6e10044038a271001071e0eb81230f960cdc22b852d07aa038429e84b90a9215b40e382068a9317b42e4865d0ab912e607085c90bda14bc2a48ef70ada071c25c85ed0fe2244c3f544b9892612e2296c0e107aa1724075852d0bda152477b856d0fd1152624084750973218425c8b2088af048c0eb85f90b7e1f2c0268d5f072a152422b855d840e10fc2abc53d1051152609187cb03ae0e5421d8457040d087e02d83f120d5081e3ef8ebb0b9217843ad86c70e9e1ab46ac829b1b4a087c4158dc9040e1d9404b857f0afa0634340452d8b9217843ad86c70e9e1ab46ac87510d4a2144125829b1b4a087c4158e091ec50e5607087d083af1f2c0918337072a0f542e485ed01d607fc0eb87ef1ded0e5609183d5072a0cdc09187cb009a17242f087510d6e17b407581ff03ae3bdc2b488050803112c83a439582460f5419b81230f9607e407581ff03ae0e54200856908ae217c437843b10fd115e02685d9174224ec6b3808900ca085c225c1a91d75100607581ff03ae242a1cac5ed0fc615a442441d78a5a19840eb41ff8932272a091c123066e07fc2e48557080217843a787531ab2112c4e788e3072a3d942978456872b17b41ca87e2889717242f087510bda1e843ca844a88af176c4d5855d1349048e2e484010bc21d3c6ac833703fe17b42ee855704c2048c3158f6508ae1f8c47183d910860a6c415821f0a92151c380816319fe34943fd8231104918ae2e485e10ea622a42edc56b0f4d048e0918f06889703ac49486610895048e4e181228aaf123c55a84ab00b6176a200c401125617b42e4878f1ded10064e781fe872303146ba4123892a1704026889d161e048c03c41ff83fe17b41c88f510fc615ac41a843b10710e462e485e10ea21a942f683e907221f8c2b588390bda17242f087510d4a07fc1f483910fc615ac22284010a7a208a200c5ed0b9217843a886a507d20e441c987e283ff07fc2f685c908023d443c28af308ae15b43f344018bc61d4435285ed0b920fa41c88af3072b15b438d439189020e520ffc5c90bda07fc7a88af30ad61f3a0ffc5dd072209842ab85c9009a17b43c5852f03fe2bcc75d81a91f4a34d42a38d3a83ff120476c81fe8723155c2e483910bda3d441c98af287230e44200883a872317b42b584570fc60e4424087230e55115e2f6862a872317b41c887e303ae115a3c7c56b10211e2e02690648f0b23d477b454b8b9237542a586dc8c5715ac24687e28a6737dc10b444b88960f541c9444b83ae17242f68af307aa24a2003c28f000e0342224c28f000d0a2618d8610800f090c0f18db70512) (ReplayFast.packedGroup 6 0xc120b2c55f02ca019c27e80af03ce0a3c2c8416584d6253c2c684750bba157c18283d102d2257c2f28f810b9205943a841698f9a3bac3a886f3057e05a40d3c43f120505a677587590e2e1d4437984751f7601340d384d10de205a46ba41a79dd61d4437986a504921bec0d4855d034d0afe03385dd0f76205422a879f12c909ae03380af060a157c026858e83af1fbc7bd41a583ce0afa033c5c9034a019c27185ed0dea0be42f087510d4a0c1424c89c70e8d069603387d10b9215a42f687e31aca102437a406783ae0c140d280670b8212646da887900ce17040d28305093213fa033c1a50fb60c14346830504d6079c1a583771726019c1e4879684d70c141ea82910b1e253c23a85c90fc6075c2f0875104d60596406885102ca21720d2c1a5060a177427e83a70efe16ac2eb86b30a810e9e0eb85b6834b06940eb83890b6d06960eb858d09fa0694490871f0fe506960d284750b9242242f088070fc21fa43f587ed0ea21fec3f141a5860a0e9c0d28684874f13f44908571034a1fda0ebceeb0ea21c743378ef30352075c18286831dd61d4438e866f1de606a42b481d705220c14325872d0c9e2cfc1ea81d300ce2bac1b083d1074e1f3473684d306f616c447644d39dd61d3c6ac87510bd6198c14885c50bee18242d18477026a127400a86a712fe0a840b19079128224d426946838bf20a443278b3f03be01941e483a70c12296c2d2902b1f320a12337c64b0fb5075e3258eeb0ea21c7427e8f551de6075a005c379001619bc2da86828de3200422a87fe8cef26343ea466388ea1cea325c55f1dd61d4435b8ebb0352193c7a781d320b21f222c8c1e508c5163e4db85a1168916361ea83048abf13f47aa8eba82a71e646a7815308ae0f2a22ac301105d10ee00b8130860b112c0e3c4550876157c18281c68aaf17ac3c741c7838e037439587e30aae17bc0628b5110a9157e4e7843b8876115609180ae8877115418280dd038e24a442f884908763e047c185ef10de38d442a4455860a03740e3892908a915767fc8f2e88ab1f8c7dd85ef10de198c42a4305860a071c06e873f0b9201342f087510d6e41d47a78804860b048c06e81c710310a4e0268292838f1f3c0e3883d139e11520e3c56f038e155c17c8305018a1f4430887e30bde1f4a0e3c1c70b22163c6e045578336163c6b242d78c3e136416b44838b7a1e72167c2cf09050ffe24883fe89ef17043d1437789ee0dda1f6c3ed0c9515262f58910891b13a448e446b868a2ec21c9c1e717d63dfa0b9c5c113c5048e0b98123167e02742a24123872615240b980dd08d6123422a9089024621f22a4c0dd07261cac0b9846b091a048c449446b8bba0ab414685450dc6098c0bb82d48727238c0b9c7df0a92157c2ee864f167e05cc1318d4f0f3236c404d8e4c82e715240b984551f7505ce0b9856f0f9d05ce0b98eeb0ea21adc06e855f0c9e074c82c880482e7157c2a485c50bd63d3c1c985c11cfa12040b98ef70ad215bc45841738abe15243278f4f0726170473e8481054a077c77587590e2e1d3c6ac85c50bd63bdc06e846b115e15ac4f584a11fd6155c14a899502e640aa1c9c5c50bd63d441c98ef70ad216321c9cf510b8a17ac06e8ef7072621aa2a4c7cf0aba157c59f80991dd61d4c148856f0de217042a4889d054a1c0433b86bf06ca1f4a378c56f107a3eea328c5c10a91163646788b10b1a22f2318ca23083105ce0b983ca8a9317d42a4455f8aba157c2dbd089111d157e2ae89670f8d157606e87d68aaf111431845338eca1e12246c7a10e7d102e246843f05fa102a256c3e9099d102e20587510bbe163c4da440b8de6102a201c8f7088a23a21cec9c50af9082e2b98fba834f25247a4894081bb03743e881a7041624b405e86f1053b2e1c59f420b81ba082c7a8829d017a13ac29e8403073a1582201c9bb08050a7606e820b1ea20a744f987da853b10fc21d85568417037441e81a701ba0a7405e820b0a7a1d34201cf830fbd0a762e4852f01ba0a744b188090806359214ec29d1f06238c3ef429d887e14f43e640dd8a7a12b43e6844501ba069c152829d08aa14cc2ae8c131155157629985c90bc21d4c06e81a7054a16dc3e94533834e037459f82a5125a13ac3fe44ad853a1f521cece35126d037614e85c908aa037477b85ef0bda3594062839d16a220e4463439d817a184446340dd8b92069c14e84550b7e1f341ce892d088a02f45818839120a12445a8849d1cfa03747b0439d915a22121c4c2ad15750a762978dfd018a238c2af420b89d640bc1ee883913a212b430f41a7834e082c02680af017a16fc0e4839d16690a6645f82988417069c05780bd09d616fc2ee86510f2a082c2ae853d04c201347a782b903f227141c48dc7053a31dc1238cd119ca00b43f287a91a4614cc607834712b2343a3f2c4f3007200fc63b8c55181e03f4562420b834e013405785f50b7e418c10547958bba02bc0d386511e9e2132328ce35034e02bc80681e70ca202ba2c9c5d91c323f8220dc15b0111069e29780af017a210c05784eb0a7a1ea40d3841b10a63db441e85930e9b3eec10645938e9a10fc3f2441b90a62d44062841b0abf24246b2441b815e13ac29e87a91ed9069e05780bd05f2069c2af89090bbe1d4437986f1107a164c20d46f18de21f3a3a6c8810ae6)))) (q (q (q (ReplayFast.packedGroup 6 0x33b402a8bfb069200940148d4d0f5e017c6a78ce302020254645880f0096040c31c8a2f193d07de244819a82f314c45fd4129825200a4855416b976642a46254129825233a4014805f164e02dc05880b31b8e13446458c9f070e050c49e86651d0e19a4757867d19da203c21a8593086612742ea895f02f22fec6d68cb5074a312c5ee808f16fa05aa0bcc63f00be0d1c5d983a5189504a60218029164e2cac48f82e506460e1c0bc8c9f2156005405280b50162322c09484e9199d04a60a182e500be0ca419f8f670d0233ac04383ad19de24f422f86651cc61884094836f04d207dc71141798052010c7c541038166127a02ac01f0a6100a600f802900aa339c0818ceb05be05e4515896919de33a41fd805f19da0d0c2938fe3196905e602a810319d60d0467382df07f6017c54e8a23189600ac1c583070d961b4c72b864315122ecc674835517f5040e6768029003e0eec1ef805513663e146c884151446312c674834119ce017c1af8bfb19e22ecc1db86391cae3ad202ac3590052007c5688ce919da010c02f8b0314e6243c6758f79189603f402a8bfa8053007c5938b2b070e0fb40148ce9077a3c141d283150086104418d8c4b1b5e0dec026896d00aa03fe666805f17f6338c02ec201053100a67828ced00be0e941cb8c4b19d600a407f810308c100a61cb8ceb075e0e94625831502f233b41c3801f0f9a00a41a38d7317f500a665a8c8b027a023c02f801f019e046c4418ccd19c600a478782010c92191444c8e8712f6086c49e8ce500ba3382104c93d193d05e6676805f1e0a0e9418a8397189633ac6d680ff97f603f61a380fb85c60ebc36a8bb280bf007c075805f196a03ec5fd852d02a2060407d8bfb0a5a33b407e8c7101d602c40bc40fb86be03ac02c405f81d6007c02f8bfb01f6322c0768e0f18e103ee02f8bfb003e33b407d845b18e1016600f805880c3109c645405f81fe33b202ecc83193d007e6788ced0412339c671822101422fec04e8c4b003e028c65a808b069242ec31c805d19de0ee40a0871880bb022c050809d1896028c65a820919ce2fec00f8349217608dc31f867f0c763abc54980ff19c6020403f8b271656018464f813b03de269c02f805d02d63a946758ce1070e07e416283b708de2f646728ce904fa0bb41b840618c763abc31c820919ce338c11080a117f60274625801f014632d4045825312f61c64672813d191602e4030838b202633aa135c27f19c1018603081fd19063382129c09d1896028c65a82370c763abc0408b2716560edc1d98ce919d60bb474a838707a63cac1948daf18e2107c2928e25154908de129863a8413338c11080a117f60274625801f014632d40458b271656082467483b719da0d1c85d86390c76395c38c8eaf028204ec09e8cef193e322c11b80b90142028c55980b90852108419682db1549094e7578ce3046f0d9c6664209869a0b946c38ce3044202845fd809d1896007c0518cb519da03fc1048427191608dc1d98ceb072e35c42ed8453193e3a4c297890d18e108de09e808b1ce908260508bfb014632d467680ff19c608840458cef099a0ee40a08a1282ff0adc5d540c382fe16547cc8253018503be077829883232eec03c40098bfe17d42fc838703f2064477e826b0362144c1048e61075615e41b086eb00121af411b86930ce21b941db802b14ee1d0a135c6010b5e14541d282168323180410786010426144c2fb85f3070e07e40c88e2d0dd635f403c86bd046e1a3c35f86d9057a0b7c198862d0d121ba42a9826a832307e471686eb00f208dc34786930cf21afc09d80970dca0af42a983b303221a221fec3e307f9192e0e48fb70c11181e15a893085eb17ac17a45ed8126284a202ce8100ce10121a5c53d0a5e0d2c4748ef48bcb144c19045db88e6245a2dbc49312b515d62e38575123116c6008904a8b233354689820118b1163e033888c8b1b05845d542578b9a095c71b8740888715ac7bb4385912e427426c8f0907290d8e78384428697178477585c7133104462c683630a7604442c7826082230d2c3cc80af0b1a2aec29e852f06521e640fc85130dd61ca40888590869716342898abb0a5e14f4194853b069602041be838115ee07e41c287990dd61ca44bb85919a4233946918c0f1a1e009410e83451dad0e16131826102ee40aa1a5c58d06960d8e6fd8d6e8697163429d858f04c214f40b78363157614ec7a285130b7e0eec1ef8629069640347248dc312ee181c6c68d21181e34a465e83851a4d163e29e8701052240ac2fa83bb0c0e225a2c6cfa51ae202f22afc6eb1b02145204dc09b1e8906360c689a3210d157601f821689ff147c7b744ef943e2e5a15bc07f00fa0ada112cedf18c608945a780fb17d10896631822517c5138e6038d09068a341a269ccc719920d145f944d1801e176a0c9c193042d0ed60e78dd8844733a41da8cee832306441118e1e88eb13bc0d8851488d723bc445445583320e9a21fc5f709263f72211c5eb0bde27ba204ca33064a10621d3cd19041d0e4e30d861902c215320b2c5ab0b6a05921bbc46b177d0afe00c8fa6824706dc09141658d36158a033c067015e177427e855f02ca0afc147839320120ad4159881e857f0c1403380af02ca157c370816884d71a542114169809a2aec49f81c910220ada0b2c16503fe) (ReplayFast.packedGroup 6 0x19f401a402b99da00a4638805f00562fec046803919d20d1c5d98053193e0ccc06a803b19cd014e0158bfb00be33b401c8ce9068e2ecc31f86fd0c761b3431c8e5706c20674677802918e211cc6b88ce7080e0b7475a8edb089e0c2c1db857480730d84015819d19de055400f819507862fec676802905da00e464f84732186355c09881332026003c05f81eb02321e5c061403985da02340148c71066604a408d8ce6805733b40148c7100be2c9c01c82ed00a6339c20383551af2050c02c8c8b016e327c0158f1e816f36f42789027016e158c0f58f5c816f0bb41e08daf0652005400780c1017e10c427990c280a7007c1a84039805202dc6748ced06be00e4645802918e2058c02f8b2905ba0d0c0b881791d6a0edc678403999da00a4638805f003e041c029803919ce2d044b54179880e009c36b86db0d9a1bf4183844d09160e3426a4171975e36ac80d4059820e016203dc361033a00a4638802719da017c00f8b271656023c0a084cd149a05b41c3807b0cfa339c74f901b19d20d540b84143805231c46768b2b164e007c0b8839719ce101c17683c11b5e0ca40a181790f4906765fd808d009505e6677802918e233b467384071dd20f5429a852f0f5e1e6c033898513a60d242668bfb020e32d20a1c453005231c402f842708e6322c64f8143159105c617683c11b5e0ca47f88d9107be14a4278872318ca12ac24785bb050210ba0b5c01f164e0d4c1cd8d9107820f7c2b3804d1295015650b8c4a809733ac676802918e22fec010805f003e0eec0b5805507be0d0402586391cae0d6400f8ced19ce406c2388ce880ab00a4638802100be0e1c1cd83971896339c1a4805482d72fec03684c719da00a4638802100be339c1a4840714ad05160148c710042017c1dd83bd19d62f14674406d97f60514666805f003e0f546718cf1012a08840ce86410d423a0c11e8c4b03f201b20a2c3590052007c0228513079a0f540a28321143e1cf20a3cccd0402338a0a2c3a307be12541904129805231c4013805f176601541c38d910bb6114c06a8c9e824b007c1cf411b86820f041948029003e0e5c1ef852f1bfa0c8206ac02918e202a431c863b06d23abc092801f028e05146778ce50786393411b4047805231c4054805f19da011c5078bfb016f01ec673403599c600a463880a9027619cc092845319e2017c04b816d19da35c4673802918e202a402f8035141e133432d8cef1cae109c0948ce880f70b9c01c835b1e71011e0148c71006a024c44a833319de339c2138d7119d2114c1a3859e806b04ec0148c710152322c01a8bfb01262dbc199867319ce049401dc4531ae100d60b18029022e322c63880a900be11846738a0f005728bc32d4029841200a401a8f070056322c058820919ce33b406a8bfb069201ea01ac02b191608246738ced0052131c02f863f0dfa3c1c06a8bfb06921144104802b191600a478380b11ed20f540e3402b805633a45938b2b006a005c05a80b7077a0dc201ac20919ce33b400f803506820d240bc403581be0824014803b193e05ac0238bfb006a3c1c06d4047996a08246738ced0052131c02f80470196046c31f867f14da17a4625416b8076327c6768029098e017c00f893d0cda19a437f863f089a0fec03d88e117f501ee02f816a807705c4677814b0446082411789b301ae04345fd8453005633a400f83bd1f32036c10c8029098e00ec625808d00f60ee4678422399da037c0158ce90412339c01484c700be007c65a822317f6046c065863f0dfa11341fd80d682e3037c0158ce9041200a400f8abd16ce035c0b8811b044700d4462417189b200a2065c025217500ae014802b04123c1a015c02b07aa00a2015c0cb19d60ebc00f821518960824673838b00560b7467683430052131c02f8a550dae1b6c36686fd0612019c22840cb803e0854625832b0052131c02f80cb1916093c11184d9196a05c47a38c9e82e305c453640cb99da0824673834300be03545fd8bb30c72395c80d8cef2026032a127cced0412339c1a18029098e017c52a86db0cd21bf449e8451193e071c0598f688413093c6748ced1b022fec1a38d8117f62e1c625804300be2ecc31c863f1cf61bf412983fb01b602c405982091915094e6768029098e017c226424f80520f546c3804304a908e66c08bfa846f3384102c9a719c507be678822119c5032e64f8029098e017c1a48bb30c7e19fc5368655196901565d9808d150100a6014801f00aa0e6c10a405580aa032c1af8bfa82530edc75a40cb8196312a081cce319e2088474140cb8252339c02a835319d20b741a0805f176618e472b879119e100a667680cb0052312a065c01f0196116c0948bfb19ce33ac02f81ee81f708640444029807600a447280cb99d604a467380550682017c00f8c8b06a60d7c6768ce917f6009407d8a8918961b6c36f82150cd2190c1c3893d2176032c64f8103196907de1c3838b0132312a094c35900a9040e229822e80ab04a46738ced00aa2fec1a48103005235343cd8067114d040e06280291a9a33b459481f702061ef400f87631c1a33341028c4a820704a46738ced00aa2fec1a480291a9a1ebc02f81f902061eec11b8515091a42a411c8c4a846f33b40148d4d0f5e031459381a9049e1a8c3568f69094a02d42468fe11b92257a081c12919ce)) (q (ReplayFast.packedGroup 6 0x17dc3048ee100160dec2dc80331f4206a401d803d83be153201dc5a5051e127410984f900ca0a541ea83d10792296c4bc80af091200ec3a481c48077122405789f50076281450489e1133a15a419b403b96be1d0201ac033051e124c2fb847306e6182414785a51f8a3adc35a8db68067002c10f402f8b7e36ca016c83d04b212242558c968057125c7d0402983ba064a00fc9771979000e00183530059000e0178bfb003e339c001834919d9000e00f8ce7005e00b40018cb5005633ac0148c7100be33b45a084070f5a046421580330716312c1c385e7130a026c0e3403380be00a400f8b4118e2339c67684070f5a00bc08c80e5216e00ac675803319de0ec416f8bfb00420c1c36586c906d60cc42298131193d00ce00f8ce7005e2fec016802918e2017c213841f023233b420c840706921eb200fc02f005a007c019806d145500ce00f802d2106312c1de8003196a00a41c38033022603fc017cd81005d00ce7748dfd112d00be6768003196a00a4638805f19ce101c0178c8b020e36642738786805f33b4673802d06aa007c0b78ccd006600a463880a7005633ac16f802f007600d4006403b805633ac16f838b005231c4203802f007606ac186403b8da200d63508102805b00b46748003196a00ac675802918e2017c01a84c709b233b4677803b020e2fec07e834718962a245c386db19ce1bf45d1403b805633ac02f8fb1156a327c22f8788806b000c65a802d005633ac67482e3005231c402f801f1b322fec0108ced01fa0d1c6258a8900ea2e1c36d86cd19ce1bf48088407070e113c7a281c6805b00d4645802b19d633a401e86650c422f6c229802d19de117c64f8003196a053c0a5802918e2029c0158ceb075e017c0998ced02e2339c5c3804719c60244625402d99d200ac67582e3075e322c01a804b066a00f4332862106da13945ed866b0a9e2a241a0803b003e2ca46788e230af6146c2a3857702de333401681db193d00b60158ceb005231c405382e3005a188c0c58003196a05541d7862106da150c5ed845300a633940a48a6905860a9c134813280a709fc730403d805633ac6748c8b006a012c544834105c60ebc01d802918e2029c0018cb500be007c7968f3b127a420409c8cef193e33940b78ccd005a00f41b686e70c4e063c6708e4d15ca09fc25e8132807b00ac59385430079012e0148c71014e00ac67582e3075e017c59386d70db61884334836d1e7624f4840854319de327c672803d9c4607c4572827f0c2e1a7a01dcc8b19d200ac675802918e2017c5fd8021007a00ec544403d97f633a41a38cec806b00a46388c8b005633ac67483af00be0e1c01a8ce70716312c04c8bfb1c5200bc52a803b8db61b7c334864300e63cb201ac38719d2000c65a801f170e312c01a8bfb06b610d401cc4d912d100d60158ceb00be03f4676400383de00ac675803b19ce000c1d88141005231c4676803517f600f464f804b08a6014c7e0803880a700ac675803b19ce000c1d8814103de00d45fd802918e2101c16f805f06820d542938ce8809733b40158ceb000600ec67383b1028207bc01a8bfb05be0f1c384862103ee0daa01ec0a908be189479381f2807700a4638803b19163cf4334863f1b0205d45fd403b9b022fec01d8c9f02ae00f4676404799e208b4113826b19c900f6049802b19d6000c1d8814100be007c266814501f617b201dcbfb005231c40158ceb0006117c1ab4003805633ac00183b319e100e60148c7119da101c0b1802b19d6017c6458117014e3aac01d8c4a800733c40018ce5027e33b40148c71045a00e4673803d1896009c047804b008e08e2025c02918e200f4625808f00063394116813f19da33bc0258bfb068e3a8c6748b6f00c1012e01e8c4b005231c4047800319ca08b409f8f191d5e1bac0a38932808f384c85d403d80722e1c673403b871628fa01cc02b19d633b40018ce5027e08b401a8bfb005231c401c803b1896023c1c590851e3100ee1a08df6807333b40018ce5027e08b401a8bfb0072023c02a4039805633ac09f822d006a2fec16f802918e2101c0178ea30d9e07dc18340358692024c70980ca800733b467781630052007c0b083bf1756338401a8ce700062fec08e83490126032c5498cf114ea04ec09e8c9f191602e453e400399e200d46778161003e0efc5d5802b19d633842a98ce7005231c467186eb199a063c5c788e70d2e312c29c8003070e026201ac23919de058400f83bf17563384676802918e2017c0498035068e33a46788427044e28046454035805231c40108cef02c2007c1df8bab19c233b485d863b1d5e2e1c1028c4a806737dc625402b8056312c01a8033003e0e6c0354035806a33bc1b08038806b00ac625839b0056312c00f806f005231c401d8ce7005e0f0c01a8c9f015200ac6258ced003e07e40238013006600f41be875717f6333422985430692167c65a819504320784670818f03b21a4431382dd02d633a2023c02b1896007c035403b8056049462540358056312c1b0839b006a33bc04c803997f6012c04a8ce2806b11cc807402b99da00a4638805f004e00ac65a808f00f633bc1dd8035193e11cc6b88ce7080e404c64580a7019a28fc26383871eae176408f4035805632d40148c7119da02a409d80350cbe18940238ce70cf635c4731860c806b) (ReplayFast.packedGroup 6 0xfa40f640cb88c239dc5a040c7958e1622061c52b1ee1030600a831109a102fe1888098800b05041dc80048173111c2208846816f03243e840a981c61df201cc0a30071029e17683c117961d9a04fc5f70b31026e0118e7481270fcc177409186821972043c3e31c2e103a041c51307522cfa03dc28f034901d6026861b10220e4a039c5f30ed901be2758013063e3c4480680bd17b21584043837c80db0a3c0ef888a80d7423425f405f96720372023c499057500ee24a8960806b125c587402f87aa16fc0178567006a2ad402683cd1f8500be01a806d015e0f7402f803507aa01b406e802f11c6011c81581b1102e08c4730803b15dd011e42c88790fe6082c41f402f805e017c26e848111c601b4023852f07aa01ac41a884b108a01bc428406b87aa01b4023852f0a7a01ac37b87591dd621d41068dea80d701ac3e782fd1066209c416806f86ca3ee4221406b80de01cc0358837105e208a039c20d119501be416882f10ad01ae2b5806b0816209a035c36500d501b6023852f0a7614f41ea803510e626bc0368877108220c4427885b08020bf4035c4430e661bbc035406d91c614ec43d406b8ad60e3a023c05f005e011a030c7bf0f85011e24a84dc805f12c4030807509ae00d41ea802f0a76011c25880610b7e39f4297887307ba12cc257808910ee01ac40581d50fe901ae47e84e50ab21cbc39a8dd10e4e1aec405887b0492092c13685210352031414a81bf167a07d411a406187aa00d4023852f0962245429d802f00c201ac2898f0700e60f6429d806504c234ba035c02f008e0f5401a8ae90a5e14ec1ec806101ba01ac1308c171a6634dc69d83470fe101861ee83d500de0f6429d8ecd0d0e05bc2af8eef021603742c887f4808f0f7425784b307aa16fc26b8060805f0f5401a8ae90b7e0f7429783cd09ae011c73e8083005e01b406e8fb500f601d6259805f0b7e14f41ee83cd07aa00d457484d7010614bc017806501ba144c37580911cfa3ed403a409195c2135c24e829505963c1c3b1895d1566038c3b783950f65020e2df85af00f2157c0b08bbb00c2252a03dc4b513a201d60d08af080db14bc26b853b10e6017c01a8d8b00d9011e29d8035008d01960358dfb153d0186026864b1756222a02fc3d509b6017c29e809f006a01d40be8f4500f63b841688061006a01d429e805f013e05f47a2807b005e37ec7fb85bf1cfa3ed477082d10a2614bc03283cd067e2ad40bd838511d21c2c7dd88f306c6340203dc5f70e020642032c0750b7e39f429e805f15c22ab401a853b11fa37ec0be8f45013e144c29781a9079a01ec54f806503220e1438588eb127101d626c83dd079a017c29e809f0a2614bc29d803500ea020c6fd8a9f0122024c1308394812714f4329883100e60d2c451870a8123181c4ba861e810716fc041805f0a7a027c03a807b032228da03dc3cd006a3f0a03ac0830b7e2c3c03d807481071bb402f407b806a18a47fb878300c901d62df805f0a7a027c0c8804d1b1d01ce29e883103460d2a02fc53b00bd01ae54f8d8700d501b643b857710f501ae178851480d313b428a406589b613641e683d512aa0fdc23c40618be616fc16b84db0599017e1ea805981ba1f7201ac3d5006901562b98736806b00d4275902f166a01541be8f2915ed015627585bf0c2a319413d856280770aac761403589d614bc41088e30b7e00d414982b90c2a044459a403589d600d428a852f10420f341ee900d166a08ac01d811113262eaa01dc5f50b7e123c30a8c65005e370c5708f8e806b20e429d853d0b7e123c25582730c2a31946e38293155a04bc7c381590c5d002e2498035001606dc2df8e7d169200ea01ec5bf1fd100d60198b49006900ee29d8046806b00cc29d8493006616fc73e8046806717dc2498033042200ec1ba805b13fe00d473e803d00b60bcc023803500aa16b42e981cf0515015629a9022807b002c7aa803c80972f4446a403d807a124c2fb8033042200ec02d837513fe00d43048e7d05e6127400583d507a2153411a82710566199c2dd84df008e0aec2448921116e1d847f68d5910323dec4374047815e1f7201ec033042200ec25d805a807700cc249803d07ae020c095803b202e11ea01ec0330422002c249854d008e00f44b8828d1afe09d429a80af04c2234c6688cd30f4e21ea01ec033042217dc249800b1f42182401e82a904c202bc024c8d31609011e2fb84931afe011c2d282790c11011e249800b00660f442fb854d0cce35fc2a085bd1f4209d411a81cd204600441f58069148e0eaa01ec6090b4a0a0a01dc12b0e9611f201ac6050b4a36da019c03306f2016c01a837905e60e5c2498414806b00cc1bc805b097617dc01a828d04ee1814019837900b60bcc005837506c2074c2a681e907aa0f4424486670b76137c27d8535015e031c2ad8876806b17dc249803306f2002c01a860900b6169448081e91f8a153201ac47300b500ce24985f70066182413d8d7e8067002c24985a30b822b7c0968033075642ac7aa8a788067168c56f827f025a124c23b847d0b7a17040058ed321520f541e883c907ae01a42a69015003a0864019818503020b0c07590a100922c045ba858f0f3500ce30282d50b4216f42e085411d7e109c08a840504cd002e249828f006a16e4005803d041d002e01a8493051e))) (q (q (ReplayFast.packedGroup 6 0x22545bb40058282023c0ba863f0cfe05b431d8eaf1e56122c83086390312009c32b8a93077200143b4822d1ada17ac2f784a880d737ec57080d480c70efc20d40618be23ff42cd86370d461414124405b88ae2b3a02bc46900b5012e626851f18b500fe5d08e35157624fc2b284f502fd00f62e087af172100ee43b87f518a2202a016c2b1090d007e38a833e800f1704003802d02d21704003802d00d600ac00f804d174213dc832837d159a00ec037854080771704003802d00d6001c026854509ee41940f28ba106fa2cd40dc8e46805b001c02685c10f4617042ec85f307d2001c7a78199005a124481983ef10c100b627a80068057001c02684f71742419401581e70ac900ae00385c1001a05a2003c5d9009a0fa42e0800700561a7c2f9853b0ee2083a015c5d90c36001c29d802d00562d02016c04d003e17cc1bd84ef170e1402015c3e90be6001c2ec8e351b2a129c219802b089200b429d8ad6805b013410784ad0aaa0bc4241402b801a23ea003c3e90bb217cc0268007015e0dec01585c104c600ea015c06300ad001e0168061000e0c444c1803f0bb201341f4806d0056012c21884c3007a1302025c5d9009a039c072801b007a13040448339085900f615981df009500ae016803f00c2001c036803d0622260c0408381005601347c4402b800e01b4072801b0bb2013458e83130056084c0b984271f5100f6016803f00c2001c03683110bb217cc00f83e90b8210cc03982e5048a263c192803d040501ce1f4802d0bb20184003803f0be6170420a84cf20be024c13e861a80db01340098f970959018e2ec87051ace13040bb8ec4807f00b4030800700c6004c01f84ac80c700b4030800706223de2003c5d90be6007c1f48011002a00644df82430812001c3a2849107cd018601685d90be601341f485c108aa018c030831100da08fc5a0406d862202fc2ec85f30b823a2401f8ae301a23e7a031c5d907d2170434f4061809a084a02bc5d907d2170434f8db520be17cc026837b013217641f485c108d6222c10780630332118c02b80e5019e045202bc5c10036091c58e8af8805b098c016404b93ca10ec143402d8be60134016837b0bb20fa42e0803b8dc61a7c2358d4e805b238c2ec801f009a0fa41328183005a3ec4025807300764194059838300ae0182025c00f007701348328945026d00ce02083f8805b17041f4903311c61764026802d09324002016c02d030609941c184011981007e29b801f010e012c01d804d113a098c0a9401f809a00ec44e80870096099403c8319061e0c5c52c85c1003e060c3c68033015e21b2019c0331c6a13d40b440338066091403d807f00d900ce0e8870e803f296404380670f1601e418b804d0096099418c830f00760fa42e08183005a330c04f841318d600cc00f85d902d21c6c34f8061041e03c40cc82e9190a02ec00d4033805a060c4d6804d048a029c2ec84f500663f82053c2650f6e321407887b50f561f043e2856f0a91027e026803b0b82182200fc2b9003d021e025800d178d01e629e8b4100f2012c3aa406184ca060c0578061005a330203cc04d14b22d04025821701320854114807d1c7a02a45e6800d04c602a2025c3590a7a2a741f488d9009a18c4083403b94b201341f485f50b4e16bc2d985f70bfe105c54e89c300f2381401d8215042d00ee2fa809e806713ec40e83a6805b059c3c9402b89da0bda014ca83150a1822006c53b1a9a09743be803b014e3ba405b802d0a6a00cc45d88b904961aa43518721001a22042b8876a801b3ba46a688b9117613842ea825d0efa0b0c0fc804d087e22d42f7850b02060b841f281c1038614fc3e68029060619d4006802b0d4202e411d8c74806714d40168d4d04ba1df401d80a71dd202dc019843f0096230c25b89fd088223341e787cc80970c0405640338a7e35340db825d0efa16f43e6844106022a5c63784b71186124c2db80330596012c44982a118f500b66a6825d0076029c3be8ee9016e00b45478c7d010e110405640879dd222e42868881009a00ac05c80ac805b353412e877d0076029c77480b705f214d405a8fb1005a1f443eb87d90b9e138428687c7087e1f4c2f78086816b14d46a6825d0baa118417c877d0076029c77480b7044a02d421983f10fa21be43e940b585ca0d3c19f83d51b61029e2ea85bd033e035c2d880cd07d229644cf831d01c2032c56b80b50a4a029a01dcd4d04ba1df401d80c9088e02b2064c5350a7635342ea825d019214fc05a40c98baa14fc3be80c9016e0c842c28c7c819302d45a08017022e40f450f80e8816b0444066403b8a7602d43ea853f1a9a09743be803b01ae02dc41e88a911720c842c2856f151a066a05acd4d04ba1df41fd80c901ae14ec29f87cd06421614450401787d2379c00b8432814f16c419e83e901a602d4712898f0cc2029c0de8f928233157419341079636085a022c513008a10740db40178176005a074c0e913a9005e1fa8017001e041c5a0411787d22d0421982a3086104460cf80d7067e3d9c1f4862a81d3003c009896f01d1033606680d6820f105c28784088207173c35687250a16096c29183e101be37ca07fcf73176d0306060903c81fb12142838349068e33ca07dc0e31a9635241a28c2681c7038c6a383471841038e1a18349184503561bf8134819b) (ReplayFast.packedGroup 6 0x2adc5eb822107ae0e1c2df85bd17920b7c2a08005078a145c295864d1676154c1288b550b1a2e7a01cc7cd012a001401483c5093a167401c8af5084e2f5c55b822101e600f404184ab023e2f241d98e451e7e2b4c0528130807b16fc2de85c100ae0bfa014c7cd0b7e170401e802880af12241378532809b1f342df85c100530c84014403d8f9a00a42df85c109a20014301859d0b460f541cb803d086635ec0058134807b00141df859d009a3df2002c59d0b460014216402986ee0d241a38ba8800b024c02e908b0f9a00a405886030b7e170400284c707aa13741908057069216742d1843106ba00f45454057812a16742d18bd704420ee4218810912862e7c0a6860f15462372002c0930162422c0028029077a015c2df85bd0675015e3e6859d0b7a17042d1833f086214ac02b83490f5e0d740828a8a80af16f45d88b3b004a098c13080eb0586128a002c09300ba422c05885bf0c0a170419083a505ca0e1c25c858b00ae29e40548a6f152a0cbc002821911e22bd2049d08b0f9a02c42df86050b822dd41a380ad16da0c84172811316020f5402b80a880bb2f4c5bd908b0f9a02c42df85c106920d1c5da8bc306420e94089838707aa29c402e8b18807b170408280d68053422c3e680290162180c2df85bd0b822e4426e8349068e00f45c48b8b00860472014c0b1016a00a45b085bf0b822e4405987cd06920d1c5c48b8b0642044c1c383d501262c1402ec0b900b902ce0a880a307b2061c08090a6805302cc01483d905b2028c30282d302ba0602059c5bf0b7a17043e68029007a0f5419080b7172100a63018605016642bc01440bb840203ba05bc349171102c62ce85a3086202dc5228091945a18142de85c106ba284405880d9176e283410b8a21040210f404883d90f9902de5188105214102d62ce85a3086102ce082810105b102b6516834916d1000653d818d000102a63e685c1034e27ea053c35d14fd02360468b7e813f28e451e8a210c662892046cb6916da2c043198b22810f02540468a5e8063021c51c8031144102662df85c1125d024e5c483a514c5021e0128023161501262df85bd036e0122042c97700ce0742041c60314a62d32021c043123d02065128a3d0a3e292a00dc73b0bfa1dcc00d40718bfa1aac39d87730d5e172c27086371056092c14d8f6305d60bd405585830b0203b479f403b80e200ec03387d680f312243f14071805a02ba035cf59038d01662d48afe8077002403c402d80b200ec01640598e060162034c7c70ada1f6a02cc02d005e00b406e8e350712200c806852f0a7a1ec416780dd03521f8c201840d0b8e206a016c2970059015e2c58118805b17ec02b8e1d055a39e440985d71c6a071c28481231cb20a4447c802c80af17ec2eb877e809b186c1eb89d0808b12441f58dfb15c201ac04283fe80130024225853b0fb9002602280090b7e013479a850080a737dc28040458a76016201dc05700760024034403b80ae06a4043853b005e14f43ea8045007640ac3e6808102c61f4c6cd8ded0e2500ee2df82910c1200ec29e8087005e014c0f38b351c060e62029c03b0462011404382950b7e0a4430480570352014c29d802f0a7a1f5472c82ab0a9a126c5a080c50f9a01c4040c8db088a3ef2038c24d0d461aac6ac875b1fd63bac464405780a600bc02282910b7e2cfc28a85b50b5e182479a8a230832126a029c513053900ee148864f04261bb414882130b7e00ea022c53d0b7e0a442fb86091bb602042df82910bee18240498811052a00bc15284891bb6021c297853b1606014c6a7808300e2155402b827f03c61f54131847f093a40645e08b3f008a06a40d985110992170c4a88425018a026404f87791065027e4af86a71bbe093204cc099088a10e43ba80e281331de4482887a810716fc14885f70c12024c40880871e520b02029c2910bee16fc6ed802f01261824051803901060e6423a8b3500a611fa049c53d052217dc2df8ddb20561e64017808f9606028c01c8a2b1d9e0602043ce350a8a001c01785bf1b6a0f5c24d40819052193a038ce611cb20e72034c5f50bee1c042bf403b80123cd200dc82b1ef60ee414d86c70d5618d416382c90492372404b81411d71005e26184370c39003e040800f062601a2007c5d907d214bc29e80810a762e84007833f002e07b4068857d137e104c1498ed8802f14f45d0852f067e020403c80e1001e02bc1f485d90be616fc1308b41022e0c7c038801701ca006c68c89bf007502061f485d90be616fc0cc8ae1010206ec5a0400f801e143c18b852f0a761ce402f87dc81030104040400f80f22dac232800f055a0bea007c00f0a7616fc2ec854507d20f5c02c80818be606d2007c53b16d601e423280110026003c2a284ad07ae098c4a5851101ba00ea007c011001e01ee123817280f32cd457b900d157624fc81882310a9901ce6568cab068a2fba037c48f09563e1a02ac05500db15342f985bd1bb208c40268f35042501564718054803f2e842f9861d1276007c4c94055800e17cc026849b1f41009e0068bbc800b03e40a0808f02ea18fc33f816d004e001431d8eaf1e56122c44a8ac51a3e08046b48054804f0014013806d15722e02036c5ef06ae00140ba863f0cfe225456281f900da08040fe8b1716ae065c56c8b83174901b60ba863f0cfe)) (q (ReplayFast.packedGroup 6 0x2642007c0031692000c00580dd0bca000c06e80091bf6006400180dd001600242ee87cd005e069c00780011e3600dc229852f0d0200bc3e68395011e2c0c539826304c22cd41dd84d301122f6407582c3011609a473e846d00e604ec52e8126801f4034001400b8006002c00784eb00be005400d8e8d1e36158a00dc5131bf6184400ccd6f16690056001800f09d6017c2898f04801f000c0058019001e0c6c1448e0d1fca152a007c0af0006002c007802f0f9a037400a82cf003611142018fbb10cd006e001800b001e14bc48480dd0352103200cc0af0006002c007852f005e01fc03e83d700ca028c06e8ae10a262bec00a87f9114a04c405785ab0b5a3d6c4e082d4802b00042488e7d0089002e004800380061f34005802100ce1ee42f187510d4a1162005c01900160e445a8400b80321f34005806f034d002e00c8067003a00b400a800b100a2de44374015893a006400a801d00361ae4490401b805a019c005855707aa01e200cc7cd005a019c0108023034e006c10387d30bba108c00a8f81124200641b0869880470f5400e4021803a0f5400e84990f9a2cf40338597018a3c0200ec123002b0054182401b80ce217a00ac7cd002a07fc033885f034e00b4033886f164a1d6438b874f1ab20a4400d87810fa5006e00089b6802b019c016886f0036019c4358eeb0ea21d3c6ac830500021adc2e28291002a159c40287d31bea30ac15090590aa2117200dc0010522019c01687cd0ca207242b384970fa621bc2e2884913da20ea00cc86f1bae212200bc5eb00e2006a00ac001006900163f3883a8007019c40c803b00ce21bc001829b015e17242f0875d0ede1d6c36382c704420ee42a18e310282025c2c386c10cb1000e2ee8517104a019c14d85c9015e17843b787510e9e1a946ac885f094221540eb806a800300041af80030002294400a8a790c0a2a8400040038f9a005c000800317160d0c6c08b888007000405080190f9a00141de8b890dd62d8458280010396000c2df85a10b3a18142de85c10b4642d48538aab0862043412882d9170a05845d58563041e2d1c05781fb12360c044834019800239dc853401780020d7c37580010b7e18146fb82171eaa2c5200acae70001001600085bf0b8241f2000c005002e058400085bf0c0a16f41df83db07a22eac00a82611116048c3ee401594622d842ce80330b4600042198017002a0d0401e8b950086000a00bc0170b7a00a400b8b65002a2cb410e8a35012a00041a085bf0b820b0c120869d1526402c4ab804f00422c1c07580ff150d005e55d85a5002e181414280330b3a16f42d1803905aa0b4c13181090865005e0028017006616742d1870c802f0004026801700620054012800500660d041ed83d100c6086400c894b03f23b5c0464019806600041a08087004604845b68b0d0092299a00bc001002e009400a83410b7e181478e81b70c7a07e400e804100322564852404d86b20002011c01500020d045b88b37162229ac10e80230093080476b4025802e00041ac80010066005452083411472009404f8a4a804b00cc51e8a2d0b7e181478e81b7141a18f40fc8acb071601043248a110d9e40445224019814e2dd200bc00502b6000401980150a6e0d042de835907b6018c11a801700760abc503909f04c200940248b61000607e44ac401780020f6400283bf002a00cc1a0859d0b4613142198453002e00f400c8b4316ba2c7c021c3b709fd00660008359002a00645d68bcf1792413c59b403d80662efc851870717150066000835906820b8c54486d70dbe1884321829f16fe2ee4012900a802f00540198a3d148228a452580810aa6345a00ac015000200cc2ce85a3002e140c1e5401580020f441ec83db000a0efc01986030b4216742d286050b4610cc0af8d7b202a02242b18233050614dc0e6801500323fdc09a40398b7e16f4042403386a60002014c261170900060028001084e00a2000c00100720f54026402980521f3401c83490b7e170400083d506422abc00284d915da04f40568bb9044203dc04a83c50b3a12ac08f8bad07663c5404d8b3101862c2a000c59d005217042de85a3000a1f3401c834700ae10cc1ae85bf0f360d24000832108e22a2c04e850d0f7a00cc01e400180521f3401c859d0b82168c002834700ae10cc1df835d0692010c5458a7f074a360c08990210a2e000453c404380521f3401c8005068e015c1a4859d0b8216f42d1843306ba16fc3cd87cd01721ebc28687bd0066378404c8aaf17722e24110810f007a2bb41cd80431759015e1ae85c10b7a1ebc2138a91020a2e2a01cc02900722854048835d142204145184039945a00a406f8a4b044200141df859d0072136404184ab07aa287408f809701ea29041d98f3f1c8a02940988a18807300a41ae8a11145a1f3406f80391472292c1108a31141616fc2de85c109121ebc05c879b034e043c17f8a1d13721ef4019803d07362904021c0db0766029479f403d8b7e181449140338c0a00ca01cc0290b7e16742e085a306ba10cc0218a108053291400285bf0b8200a401c8b7517620c8483d82e5084e0e1c53784b90b162adc54a80bb162900e65ba8029000a16fc3028039070e0f54213803d06520e6c28b852b14de2cec0c68b15036e18f40fc804105320894075805a807b00140148039084e) (ReplayFast.packedGroup 5 0x1187d900221f5c28b84fd0002000c6f680050019000e001877310560032000c0010fbd000e2c085830b9617ac00584e1001e000c006829b000e00247b1400f8e62002e00887d68013037c005849d00121b0c3a383e1086100261648009058d002e7638ec9001304f403b40078c6a1ac43bd86c50d4e0b2443482c6800b004c14d81af035a06ac0d48f55001603ac0028ec91ef6095c6dd8ec70ee6070c09e80970d4a092c7999052800b004c00580eb09c20a6c2e68007058e0b240028141012e15a42bb83a1002e1ddc1d884cb0436284a003c49d0b9a17ac36186c50e8e1ac41f08f6301be000c21840058fb60a6c2e6860b1e9e003c3e480051056184c4e487730386050435286b70dba117402880ab0495001611081e50c8e0734002822b0012001c5c3804a80071754001400d801a1f2a007c00d0571002e006825e801314fc00140078016001c60d80091a81001e003800f1839002e69f8c19001634f2009cd4d0005004629d8002801f0d143e6400b868e1f32004c3490f99001e1a187cc800b0d7c3758052800338d400080030a76001c01188e30fa617bc33b888913722342000c0030a76001c7aa800115760ad4001853b000e14fc15987cd0fa617bc471854d059e1f5c270889f000a3fb2003c00700120004008838900ea00fa004c0590001001e2ec8001000e186c15a806d0005001e000801111c6001c24d875f0002004447180070936249c15a8d67011200441478009004617cc04e8619211e085c233827d057e0062000c0030ba2009c001853f0f9a002c0068e350fa6174429d80230be635341da80010c32006c01080150866042c009832105260e8c00740138a7606dc47184890ba2008c07e80c71bb203ec009801f11022224443887d110a0f8c28c851d0872018200ac0030a7614fc3e6800d001638d43e988e302ca1f443ed87d707fa1f52005c00d1c6a000c2e8853b004617cc29f802b11220fa45de8619008e00540058b41094e10cc00dc01b1ecd002e2f980c1003a287c005807a801b003400140238a6a000e3ee80670fae14f400140219eda015200fc01f0042008c0fd8cd7068e3362011cd05068e138a010c01f06920d1427181fb19b5007e010801f03f6301c1a18c0480432fd40fd8c02803f2fdc1a18bf88003000400f401d80021c4200dc0010e290066000881c802b00043454013800223fa008c001161d003e00086088017004400984fa8007000c3e6802f0016003c00481a7091200ec45b80691f01003e001800f017a002c0d487cd005e069c7de400f8f9a000c017800b034e17242ef87510de60be400787d31e92211c3e9803b0f3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28576 : (runProg 6 (evenMask 217) (s28576,get4 s28576 0) p28576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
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
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h64 h78 h84 h90 h91 h104 h107 h108 h116 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4049 u14 14) u20 20) u78 78) u84 84)
  have u67 := (R (R (R (R Z4050 u14 14) u20 20) u78 78) u84 84)
  have u5 := (R (R (R (R Z4051 u14 14) u20 20) u78 78) u84 84)
  have u69 := (R (R (R (R Z4052 u14 14) u20 20) u78 78) u84 84)
  have u26 := (R (R (R (R (R Z4905 u14 14) u20 20) u78 78) u84 84) u90 90)
  have u27 := (R (R (R (R (R Z4906 u14 14) u20 20) u78 78) u84 84) u91 91)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s28576 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4971 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,Z5852,Z1088,Z1088⟩,⟨Z2141,(R Z6814 u108 108),Z2141,Z2141⟩,(R u126 Z3199 126)⟩,⟨⟨(R u71 Z322 71),(R (R Z5063 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1490,(R Z6128 u88 88),Z1490,Z1490⟩,⟨Z2348,(R Z7184 u108 108),Z2348,Z2348⟩,Z3498⟩,⟨⟨Z573,Z5271,Z573,Z573⟩,⟨Z1726,(R Z6358 u88 88),Z1726,Z1726⟩,⟨Z2567,(R (R Z7648 u28 28) u108 108),Z2567,Z2567⟩,Z3733⟩,⟨⟨(R Z806 u78 78),Z5666,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1921 u69 69),(R (R Z6531 u88 88) u119 119),(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2842,(R (R Z4738 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4990 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1139 7),Z5974,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2228 107),(R Z6862 u119 119),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3318⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5128 u20 20) u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u27 Z1566 27),Z6178,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2404,(R Z7328 u108 108),Z2404,Z2404⟩,Z3550⟩,⟨⟨Z615,Z5509,Z615,Z615⟩,⟨Z1759,Z6404,Z1759,Z1759⟩,⟨(R Z2635 u52 52),(R Z7733 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3780⟩,⟨⟨(R u65 Z853 65),Z5710,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1959,(R Z6588 u108 108),Z1959,Z1959⟩,(R u121 Z2951 121),(R (R Z4766 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5010 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z6006,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2257,(R Z6897 u108 108),Z2257,Z2257⟩,Z3357⟩,⟨⟨(R u65 Z431 65),(R (R Z5156 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1605 u91 91),Z6240,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u107 Z2444 107),(R Z7447 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3613⟩,⟨⟨(R u7 Z714 7),Z5544,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1818,(R Z6448 u119 119),Z1818,Z1818⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7778 u108 108),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3825⟩,⟨⟨(R u27 Z932 27),Z5752,(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R u71 Z2016 71),(R Z6640 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z2997 121) 126),Z4887⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5037 u14 14) u78 78),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6060 u88 88),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2313,(R (R Z7033 u108 108) u119 119),Z2313,Z2313⟩,Z3417⟩,⟨⟨(R u27 Z499 27),Z5231,(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R u1 Z1668 1),Z6300,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2509 57),(R Z7568 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3654⟩,⟨⟨(R u71 Z751 71),Z5597,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,(R (R Z6494 u28 28) u88 88),Z1871,Z1871⟩,(R (R Z2766 u118 118) u119 119),Z3873⟩,⟨⟨Z1053,Z5788,Z1053,Z1053⟩,⟨Z2083,Z6731,Z2083,Z2083⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4923 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4975 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,Z5871,Z1108,Z1108⟩,⟨Z2154,(R Z6831 u88 88),Z2154,Z2154⟩,(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5068 u20 20) u84 84),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1498,Z6136,Z1498,Z1498⟩,⟨(R u62 Z2360 62),(R Z7211 u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3505⟩,⟨⟨Z578,Z5276,Z578,Z578⟩,⟨Z1735,Z6368,Z1735,Z1735⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z7669 u108 108),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3752⟩,⟨⟨(R Z810 u78 78),Z5685,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1930,(R Z6538 u28 28),Z1930,Z1930⟩,(R Z2849 u56 56),(R (R Z4743 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4995 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),Z5982,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2234 107),Z6884,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3322⟩,⟨⟨(R u1 Z392 1),(R (R Z5138 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1581,(R Z6192 u88 88),Z1581,Z1581⟩,⟨(R Z2427 u43 43),Z7367,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3568⟩,⟨⟨(R Z625 u5 5),Z5514,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1764,(R Z6411 u28 28),Z1764,Z1764⟩,⟨(R u116 Z2647 116),(R Z7738 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3789⟩,⟨⟨Z864,Z5715,Z864,Z864⟩,⟨Z1968,Z6602,Z1968,Z1968⟩,(R u121 Z2955 121),Z4782⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z5015 u14 14) u78 78),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z6020,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2261,(R Z6942 u108 108),Z2261,Z2261⟩,Z3375⟩,⟨⟨(R u26 Z456 26),(R (R Z5170 u20 20) u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6256 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2455,(R Z7470 u108 108),Z2455,Z2455⟩,Z3620⟩,⟨⟨(R u7 Z722 7),Z5559,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1833,(R Z6456 u28 28),Z1833,Z1833⟩,⟨Z2723,(R (R Z7814 u108 108) u119 119),Z2723,Z2723⟩,Z3837⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z5766,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z6658 u108 108),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,(R u57 (R u27 Z3022 27) 57),(R (R (R (R Z4907 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),(R (R Z5042 u14 14) u78 78),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨Z1447,Z6076,Z1447,Z1447⟩,⟨Z2323,(R Z7064 u108 108),Z2323,Z2323⟩,Z3427⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z5247,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R u65 Z1694 65),(R Z6312 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),(R Z7590 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3668⟩,⟨⟨Z778,Z5615,Z778,Z778⟩,⟨Z1888,(R Z6502 u88 88),Z1888,Z1888⟩,(R u62 Z2777 62),Z3877⟩,⟨⟨Z1060,Z5822,Z1060,Z1060⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6749,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3124,(R (R Z4927 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4980 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5958,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2171,(R Z6840 u28 28),Z2171,Z2171⟩,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z337 7),(R (R Z5107 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1541 126),Z6142,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2380 126),(R Z7248 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3521⟩,⟨⟨Z586,Z5291,Z586,Z586⟩,⟨Z1743,Z6378,Z1743,Z1743⟩,⟨(R u116 Z2590 116),(R (R (R Z7693 u28 28) u88 88) u108 108),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3757⟩,⟨⟨(R u1 Z823 1),Z5691,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1946 u40 40),(R (R Z6554 u28 28) u108 108),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u57 Z2939 57),(R (R Z4747 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5000 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1169 71),(R Z5990 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6888,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3326⟩,⟨⟨(R u65 Z415 65),(R (R Z5144 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1589,Z6204,Z1589,Z1589⟩,⟨(R u107 Z2433 107),(R Z7392 u108 108),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3575⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z5519,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R (R Z1789 u3 3) u43 43),Z6418,(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨(R u116 Z2694 116),(R (R Z7750 u28 28) u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3806⟩,⟨⟨Z897,Z5732,Z897,Z897⟩,⟨(R u7 Z1992 7),(R Z6614 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2959 121),Z4847⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z5020 u14 14) u78 78),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u27 Z1358 27),Z6032,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2267 u43 43),(R Z6972 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3384⟩,⟨⟨Z481,(R (R Z5178 u20 20) u84 84),Z481,Z481⟩,⟨Z1644,Z6272,Z1644,Z1644⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7522 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3639⟩,⟨⟨(R u71 Z736 71),Z5570,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1848,Z6468,Z1848,Z1848⟩,Z2732,Z3859⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z5770,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z6672 u119 119),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,(R u121 Z3045 121),(R (R (R (R Z4911 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z5047 u14 14) u78 78),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1474,Z6090,Z1474,Z1474⟩,⟨Z2334,(R Z7097 u28 28),Z2334,Z2334⟩,Z3443⟩,⟨⟨Z550,Z5256,Z550,Z550⟩,⟨(R u65 Z1701 65),Z6324,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),(R (R Z7596 u28 28) u119 119),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3703⟩,⟨⟨Z783,Z5642,Z783,Z783⟩,⟨(R Z1897 u5 5),(R Z6510 u88 88),(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R u62 Z2790 62),Z3881⟩,⟨⟨(R Z1072 u69 69),Z5831,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6783 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4932 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4985 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,Z5966,Z1129,Z1129⟩,⟨(R Z2186 u108 108),Z6848,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R Z3258 u119 119) u128 128)⟩,⟨⟨(R u71 Z361 71),(R (R Z5114 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1557,Z6160,Z1557,Z1557⟩,⟨(R u126 Z2391 126),(R Z7279 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3545⟩,⟨⟨(R Z596 u108 108),Z5299,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1753,Z6390,Z1753,Z1753⟩,⟨Z2626,(R (R Z7714 u88 88) u108 108),Z2626,Z2626⟩,Z3763⟩,⟨⟨(R u65 Z845 65),Z5701,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1952 104),Z6572,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u57 Z2945 57),(R (R Z4757 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5005 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1203 u20 20),Z5998,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2253,Z6892,Z2253,Z2253⟩,Z3351⟩,⟨⟨(R u65 Z424 65),(R (R Z5151 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1601 u91 91),(R Z6220 u108 108),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u107 Z2439 107),(R Z7430 u108 108),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3593⟩,⟨⟨Z705,Z5530,Z705,Z705⟩,⟨(R u107 Z1802 107),Z6428,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u116 Z2700 116),(R (R Z7763 u28 28) u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3813⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5737,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R Z6626 u119 119),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2963 121),Z4862⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R Z5032 u14 14) u78 78),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),Z6048,(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨Z2302,(R (R Z7000 u28 28) u119 119),Z2302,Z2302⟩,Z3390⟩,⟨⟨(R Z490 u90 90),(R (R Z5189 u20 20) u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1658 u88 88) u128 128),(R Z6291 u119 119),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R u104 Z2489 104),(R Z7542 u108 108),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3645⟩,⟨⟨(R u71 Z745 71),Z5586,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z6480 u108 108),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,Z2741,Z3863⟩,⟨⟨(R Z1046 u5 5),Z5778,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z6700 u108 108) u119 119),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,(R u121 (R u107 Z3056 107) 121),(R (R (R (R Z4916 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5053 u14 14) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1479,Z6114,Z1479,Z1479⟩,⟨Z2344,(R (R Z7133 u28 28) u108 108),Z2344,Z2344⟩,Z3469⟩,⟨⟨Z557,Z5262,Z557,Z557⟩,⟨Z1712,Z6340,Z1712,Z1712⟩,⟨(R u121 Z2551 121),(R Z7619 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3715⟩,⟨⟨Z802,Z5653,Z802,Z802⟩,⟨Z1905,(R (R Z6520 u88 88) u108 108),Z1905,Z1905⟩,Z2837,Z3885⟩,⟨⟨Z1076,Z5839,Z1076,Z1076⟩,⟨(R u121 Z2128 121),(R Z6802 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4966 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4972 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1089,Z5858,Z1089,Z1089⟩,⟨Z2143,Z6821,Z2143,Z2143⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z330 71),(R (R Z5065 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1495,(R Z6130 u28 28),Z1495,Z1495⟩,⟨(R u62 Z2351 62),Z7185,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3500⟩,⟨⟨Z574,Z5272,Z574,Z574⟩,⟨Z1728,(R Z6360 u88 88),Z1728,Z1728⟩,⟨Z2570,(R Z7656 u108 108),Z2570,Z2570⟩,Z3735⟩,⟨⟨(R Z807 u78 78),Z5668,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1922 u69 69),(R (R Z6532 u88 88) u119 119),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2843,(R (R Z4739 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4991 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1141 7),Z5976,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2230 107),(R Z6868 u119 119),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3319⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5132 u20 20) u84 84),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1568,Z6180,Z1568,Z1568⟩,⟨Z2417,(R (R Z7349 u88 88) u108 108),Z2417,Z2417⟩,Z3563⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z5510,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,⟨Z1760,(R Z6406 u88 88),Z1760,Z1760⟩,⟨(R Z2637 u52 52),(R Z7734 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3782⟩,⟨⟨(R u65 Z854 65),Z5711,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1961 104),Z6592,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u121 Z2952 121),Z4772⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5011 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1279 121),Z6008,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2258,Z6898,Z2258,Z2258⟩,Z3359⟩,⟨⟨Z436,(R (R Z5166 u20 20) u84 84),Z436,Z436⟩,⟨Z1606,Z6244,Z1606,Z1606⟩,⟨(R u107 Z2446 107),(R (R Z7449 u28 28) u108 108),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3615⟩,⟨⟨(R u7 Z716 7),Z5547,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,(R Z6450 u88 88),Z1820,Z1820⟩,⟨Z2719,(R Z7783 u108 108),Z2719,Z2719⟩,Z3830⟩,⟨⟨(R u27 Z935 27),Z5761,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u71 Z2018 71),Z6642,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3018,Z4899⟩⟩,⟨⟨⟨Z285,(R (R Z5038 u14 14) u78 78),Z285,Z285⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z6062 u28 28),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2316,Z7038,Z2316,Z2316⟩,Z3422⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z5234,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R u1 Z1672 1),Z6304,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),(R (R Z7578 u28 28) u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3661⟩,⟨⟨Z758,Z5609,Z758,Z758⟩,⟨Z1873,(R (R Z6496 u28 28) u88 88),Z1873,Z1873⟩,(R (R Z2767 u118 118) u119 119),Z3874⟩,⟨⟨Z1054,Z5817,Z1054,Z1054⟩,⟨(R u57 Z2089 57),Z6733,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4924 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4977 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1110,Z5875,Z1110,Z1110⟩,⟨(R Z2157 u58 58),(R Z6832 u88 88),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3211⟩,⟨⟨Z334,(R (R Z5069 u20 20) u84 84),Z334,Z334⟩,⟨Z1499,Z6138,Z1499,Z1499⟩,⟨(R u62 Z2362 62),(R Z7217 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3506⟩,⟨⟨Z580,Z5285,Z580,Z580⟩,⟨Z1736,Z6370,Z1736,Z1736⟩,⟨(R Z2585 u58 58),(R Z7674 u108 108),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3753⟩,⟨⟨Z811,Z5687,Z811,Z811⟩,⟨Z1931,(R Z6542 u28 28),Z1931,Z1931⟩,(R Z2850 u56 56),(R (R Z4744 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4996 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1148 7),Z5984,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2235 107),Z6885,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3323⟩,⟨⟨(R u1 Z396 1),(R (R Z5140 u20 20) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1582,(R Z6194 u28 28),Z1582,Z1582⟩,⟨(R u107 Z2428 107),(R Z7373 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3570⟩,⟨⟨Z641,Z5515,Z641,Z641⟩,⟨Z1765,(R Z6412 u28 28),Z1765,Z1765⟩,⟨(R u116 Z2649 116),(R Z7741 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3801⟩,⟨⟨(R u26 Z873 26),Z5716,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1975 u118 118),Z6604,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z2956 121),Z4836⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z5016 u14 14) u78 78),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z6026 u119 119),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2262,(R Z6961 u28 28),Z2262,Z2262⟩,Z3376⟩,⟨⟨(R u26 Z460 26),(R (R Z5171 u20 20) u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1633,Z6260,Z1633,Z1633⟩,⟨Z2458,(R Z7475 u108 108),Z2458,Z2458⟩,Z3632⟩,⟨⟨(R u7 Z723 7),Z5561,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1843 u40 40) u52 52),Z6460,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2726,(R (R Z7829 u108 108) u119 119),Z2726,Z2726⟩,Z3840⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5767,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z6660 u108 108),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,(R u57 Z3029 57),(R (R (R (R Z4908 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),(R (R Z5043 u14 14) u78 78),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨Z1461,Z6078,Z1461,Z1461⟩,⟨Z2326,(R Z7072 u28 28),Z2326,Z2326⟩,Z3428⟩,⟨⟨Z546,Z5248,Z546,Z546⟩,⟨(R u65 Z1695 65),Z6316,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),(R Z7591 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3670⟩,⟨⟨(R Z779 u14 14),Z5616,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1893 u5 5),(R Z6504 u88 88),(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R u62 Z2780 62),Z3878⟩,⟨⟨Z1064,Z5824,Z1064,Z1064⟩,⟨(R u121 Z2115 121),(R Z6754 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4929 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4981 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5960,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2180,(R Z6841 u28 28),Z2180,Z2180⟩,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z339 7),(R (R Z5109 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1547 u78 78) u90 90),Z6148,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u126 Z2382 126),(R (R Z7253 u28 28) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3522⟩,⟨⟨Z589,Z5292,Z589,Z589⟩,⟨Z1746,Z6380,Z1746,Z1746⟩,⟨(R u116 Z2602 116),(R (R (R Z7696 u28 28) u88 88) u119 119),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3759⟩,⟨⟨(R u1 Z830 1),Z5692,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1948 u40 40),(R Z6560 u28 28),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u57 Z2940 57),(R (R Z4749 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5001 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1172 71),(R Z5992 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6889,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3333⟩,⟨⟨(R u65 Z418 65),(R (R Z5146 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1594,Z6208,Z1594,Z1594⟩,⟨(R u107 Z2434 107),(R Z7407 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3579⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z5520,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R (R Z1790 u3 3) u43 43),Z6420,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨(R u116 Z2695 116),(R (R Z7753 u28 28) u119 119),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3808⟩,⟨⟨Z909,Z5733,Z909,Z909⟩,⟨(R u7 Z1993 7),(R Z6616 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2960 121),Z4848⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z5029 u14 14) u78 78),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u27 Z1359 27),Z6036,(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨Z2295,(R (R Z6988 u88 88) u108 108),Z2295,Z2295⟩,Z3385⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5181 u20 20) u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6278 u108 108),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2477 u64 64),(R Z7525 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3641⟩,⟨⟨(R u71 Z739 71),Z5576,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z6472,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,Z2735,Z3860⟩,⟨⟨Z1023,Z5772,Z1023,Z1023⟩,⟨(R u104 Z2069 104),(R Z6690 u108 108),(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R u121 Z3046 121),(R (R (R (R Z4913 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5049 u14 14) u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1475,Z6092,Z1475,Z1475⟩,⟨Z2336,(R Z7114 u108 108),Z2336,Z2336⟩,Z3445⟩,⟨⟨Z551,Z5257,Z551,Z551⟩,⟨(R u65 Z1703 65),Z6328,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z7605,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩,⟨⟨Z790,Z5648,Z790,Z790⟩,⟨Z1899,(R Z6512 u88 88),Z1899,Z1899⟩,(R u62 Z2792 62),Z3882⟩,⟨⟨(R Z1073 u69 69),Z5834,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6789 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4933 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4986 u14 14) u78 78),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1132 7),Z5968,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,Z6849,Z2187,Z2187⟩,(R (R Z3259 u119 119) u128 128)⟩,⟨⟨(R u71 Z362 71),(R (R Z5117 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u27 Z1560 27),(R Z6168 u119 119),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2396 u78 78),(R Z7287 u108 108),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3546⟩,⟨⟨(R Z597 u108 108),Z5301,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1755,Z6392,Z1755,Z1755⟩,⟨Z2630,(R (R Z7719 u88 88) u108 108),Z2630,Z2630⟩,Z3775⟩,⟨⟨(R u65 Z847 65),Z5703,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1954 104),Z6576,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R Z4761 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5006 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1204 u20 20) u56 56),Z6000,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z2254,Z6893,Z2254,Z2254⟩,Z3352⟩,⟨⟨(R u65 Z427 65),(R (R Z5152 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1602 u91 91),Z6224,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u107 Z2440 107),(R (R Z7440 u88 88) u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3596⟩,⟨⟨(R u7 Z707 7),Z5531,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u107 Z1805 107),(R Z6434 u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R (R Z7765 u28 28) u108 108) u119 119),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3818⟩,⟨⟨(R Z915 u90 90),Z5739,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6628 u119 119),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u121 Z2964 121),Z4866⟩⟩,⟨⟨⟨Z247,(R (R Z5034 u14 14) u78 78),Z247,Z247⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),Z6052,(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨Z2304,Z7002,Z2304,Z2304⟩,Z3412⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5192 u20 20) u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1659,(R Z6292 u119 119),Z1659,Z1659⟩,⟨(R u104 Z2495 104),(R Z7548 u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3647⟩,⟨⟨(R u71 Z746 71),Z5588,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 Z1857 104),Z6484,(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2744,Z3864⟩,⟨⟨(R Z1047 u5 5),Z5781,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z6708 u119 119),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,(R u121 (R u107 Z3058 107) 121),(R (R (R (R Z4917 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5056 u14 14) u78 78),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1481,Z6118,Z1481,Z1481⟩,⟨Z2345,(R Z7141 u108 108),Z2345,Z2345⟩,Z3470⟩,⟨⟨Z559,Z5264,Z559,Z559⟩,⟨Z1714,(R Z6348 u119 119),Z1714,Z1714⟩,⟨Z2556,(R Z7627 u108 108),Z2556,Z2556⟩,Z3725⟩,⟨⟨Z803,Z5659,Z803,Z803⟩,⟨Z1914,(R Z6522 u88 88),Z1914,Z1914⟩,Z2838,Z3886⟩,⟨⟨Z1077,Z5841,Z1077,Z1077⟩,⟨Z2136,(R Z6808 u28 28),Z2136,Z2136⟩,(R u62 Z3191 62),(R (R Z4967 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4973 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1095,Z5862,Z1095,Z1095⟩,⟨Z2149,Z6822,Z2149,Z2149⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z331 71),(R (R Z5066 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1496,(R Z6132 u28 28),Z1496,Z1496⟩,⟨(R u62 Z2354 62),(R Z7192 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3501⟩,⟨⟨Z575,Z5273,Z575,Z575⟩,⟨Z1729,(R Z6362 u28 28),Z1729,Z1729⟩,⟨Z2579,Z7660,Z2579,Z2579⟩,Z3737⟩,⟨⟨(R Z808 u78 78),Z5670,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1923 u69 69),(R Z6534 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R Z2847 u56 56),(R (R Z4740 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4992 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1143 7),Z5978,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2232 107),(R Z6870 u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3320⟩,⟨⟨Z387,(R (R Z5134 u20 20) u84 84),Z387,Z387⟩,⟨Z1569,Z6184,Z1569,Z1569⟩,⟨(R Z2423 u43 43),(R (R Z7358 u28 28) u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3564⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z5511,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,⟨Z1761,(R Z6408 u88 88),Z1761,Z1761⟩,⟨(R u116 Z2642 116),(R Z7735 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3784⟩,⟨⟨(R u65 Z856 65),Z5712,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1963 104),(R Z6599 u119 119),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u121 Z2953 121),Z4774⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5013 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1280 121),(R Z6014 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2259,(R Z6900 u119 119),Z2259,Z2259⟩,Z3372⟩,⟨⟨Z440,(R (R Z5167 u20 20) u84 84),Z440,Z440⟩,⟨Z1614,Z6248,Z1614,Z1614⟩,⟨Z2451,(R Z7457 u108 108),Z2451,Z2451⟩,Z3616⟩,⟨⟨(R u7 Z719 7),Z5549,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,(R Z6452 u88 88),Z1822,Z1822⟩,⟨Z2720,(R Z7791 u108 108),Z2720,Z2720⟩,Z3833⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z5762,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u71 Z2021 71),Z6644,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3019 57),Z4903⟩⟩,⟨⟨⟨Z289,(R (R Z5040 u14 14) u78 78),Z289,Z289⟩,⟨(R (R Z1445 u84 84) u91 91),Z6068,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2320,(R Z7043 u28 28),Z2320,Z2320⟩,Z3424⟩,⟨⟨(R u107 Z523 107),Z5243,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u65 Z1689 65),(R Z6308 u88 88),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),(R Z7588 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩,⟨⟨Z768,Z5610,Z768,Z768⟩,⟨Z1879,(R Z6498 u88 88),Z1879,Z1879⟩,(R (R Z2769 u118 118) u119 119),Z3875⟩,⟨⟨Z1056,Z5819,Z1056,Z1056⟩,⟨(R u57 Z2102 57),(R Z6738 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z4925 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4978 u14 14) u78 78),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1119,Z5954,Z1119,Z1119⟩,⟨(R Z2159 u58 58),(R (R Z6835 u88 88) u108 108),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3229⟩,⟨⟨(R u7 Z335 7),(R (R Z5071 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1530 126),Z6139,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2365 62),(R Z7234 u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3517⟩,⟨⟨Z583,Z5286,Z583,Z583⟩,⟨Z1737,Z6374,Z1737,Z1737⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z7682 u108 108),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3754⟩,⟨⟨(R u1 Z814 1),Z5688,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1943,(R Z6544 u28 28),Z1943,Z1943⟩,Z2851,(R (R Z4745 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4997 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1149 7),(R Z5986 u88 88),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6886,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3324⟩,⟨⟨(R u1 Z398 1),(R (R Z5141 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1583,Z6200,Z1583,Z1583⟩,⟨Z2430,(R Z7379 u108 108),Z2430,Z2430⟩,Z3572⟩,⟨⟨Z644,Z5516,Z644,Z644⟩,⟨(R (R Z1787 u3 3) u43 43),Z6414,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R Z2665 u119 119),(R (R Z7744 u28 28) u108 108),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3803⟩,⟨⟨(R u26 Z882 26),Z5725,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1977,Z6606,Z1977,Z1977⟩,(R u121 Z2957 121),Z4839⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5017 u14 14) u78 78),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z6028 u119 119),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R Z2264 u43 43),Z6962,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3378⟩,⟨⟨(R Z462 u14 14),(R (R Z5172 u20 20) u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1635,Z6264,Z1635,Z1635⟩,⟨Z2461,(R Z7491 u28 28),Z2461,Z2461⟩,Z3633⟩,⟨⟨(R u7 Z725 7),Z5562,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 Z1845 104),Z6462,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2729,(R Z7837 u108 108),Z2729,Z2729⟩,Z3854⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z5768,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6664,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,(R u57 (R u27 Z3031 27) 57),(R (R (R (R Z4909 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5045 u14 14) u78 78),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1469 u25 25) u30 30),Z6080,(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨Z2330,(R Z7078 u108 108),Z2330,Z2330⟩,Z3430⟩,⟨⟨Z547,Z5251,Z547,Z547⟩,⟨(R u65 Z1698 65),Z6318,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3672⟩,⟨⟨(R Z780 u14 14),Z5631,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1894 u5 5),(R Z6506 u88 88),(R Z1894 u5 5),(R Z1894 u5 5)⟩,(R u62 Z2781 62),Z3879⟩,⟨⟨Z1067,Z5826,Z1067,Z1067⟩,⟨(R u121 Z2117 121),(R Z6760 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4930 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4983 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1127 u118 118),Z5962,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2183 u108 108),(R (R Z6844 u28 28) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z340 7),(R (R Z5110 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1553,(R Z6154 u108 108),Z1553,Z1553⟩,⟨(R u126 Z2386 126),(R Z7261 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3524⟩,⟨⟨(R Z594 u108 108),Z5294,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1749,(R Z6386 u108 108),Z1749,Z1749⟩,⟨(R Z2611 u118 118),(R Z7705 u88 88),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3760⟩,⟨⟨(R u65 Z840 65),Z5694,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1949,(R (R Z6566 u28 28) u119 119),Z1949,Z1949⟩,(R u57 Z2942 57),(R (R Z4750 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5002 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1177 u88 88) u119 119),Z5994,(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6890 u88 88),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3339⟩,⟨⟨(R u65 Z421 65),(R (R Z5149 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1595,Z6212,Z1595,Z1595⟩,⟨Z2437,(R Z7413 u28 28),Z2437,Z2437⟩,Z3589⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z5522,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R (R Z1791 u3 3) u43 43),Z6424,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z7755 u28 28) u108 108),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3809⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5734,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),Z6618,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2961 121),Z4857⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5030 u14 14) u78 78),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u27 Z1360 27),Z6044,(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨Z2299,(R Z6992 u28 28),Z2299,Z2299⟩,Z3386⟩,⟨⟨(R Z488 u78 78),(R (R Z5182 u20 20) u84 84),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z6280 u108 108),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R (R Z2478 u40 40) u64 64),(R (R Z7530 u28 28) u119 119),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3642⟩,⟨⟨(R u71 Z740 71),Z5577,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u104 Z1851 104),(R Z6478 u108 108),(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2738,Z3861⟩,⟨⟨Z1032,Z5773,Z1032,Z1032⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z6692 u108 108),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,(R u121 (R u107 Z3047 107) 121),(R (R (R (R Z4914 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5050 u14 14) u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1476,(R Z6100 u119 119),Z1476,Z1476⟩,⟨Z2339,(R (R Z7124 u88 88) u108 108),Z2339,Z2339⟩,Z3446⟩,⟨⟨Z553,Z5258,Z553,Z553⟩,⟨(R u65 Z1704 65),(R Z6334 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),(R Z7608 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3712⟩,⟨⟨Z791,Z5649,Z791,Z791⟩,⟨Z1902,(R (R Z6518 u88 88) u108 108),Z1902,Z1902⟩,(R Z2795 u56 56),Z3883⟩,⟨⟨(R Z1074 u69 69),Z5837,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6798,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4935 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4987 u14 14) u78 78),Z35,Z35⟩,⟨(R u7 Z1135 7),Z5970,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2188 u108 108),(R Z6852 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5119 u20 20) u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1563,Z6172,Z1563,Z1563⟩,⟨Z2401,(R Z7303 u108 108),Z2401,Z2401⟩,Z3547⟩,⟨⟨(R Z598 u108 108),Z5308,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1756,(R Z6400 u119 119),Z1756,Z1756⟩,⟨Z2631,(R (R Z7727 u88 88) u108 108),Z2631,Z2631⟩,Z3776⟩,⟨⟨(R u65 Z849 65),Z5707,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1955,Z6580,Z1955,Z1955⟩,(R u121 Z2949 121),(R (R Z4762 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5007 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6002,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2255,Z6894,Z2255,Z2255⟩,Z3353⟩,⟨⟨(R u65 Z428 65),(R (R Z5153 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1603,(R Z6232 u119 119),Z1603,Z1603⟩,⟨Z2441,(R Z7444 u28 28),Z2441,Z2441⟩,Z3610⟩,⟨⟨(R u7 Z710 7),Z5538,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u107 Z1808 107),(R Z6436 u108 108),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7769,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3823⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5741,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6632,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u126 (R u121 Z2992 121) 126),Z4867⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),(R (R Z5035 u14 14) u78 78),(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,⟨Z1439,Z6056,Z1439,Z1439⟩,⟨Z2308,(R Z7005 u108 108),Z2308,Z2308⟩,Z3413⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z5222,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u1 Z1663 1),Z6294,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z7553 u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3649⟩,⟨⟨(R u71 Z748 71),Z5591,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 Z1860 116),(R Z6490 u119 119),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2745,Z3866⟩,⟨⟨(R Z1049 u5 5),Z5782,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6713,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,Z3071,(R (R (R (R Z4919 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5059 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1484,Z6124,Z1484,Z1484⟩,⟨Z2346,(R Z7148 u108 108),Z2346,Z2346⟩,Z3471⟩,⟨⟨Z561,Z5266,Z561,Z561⟩,⟨Z1723,Z6352,Z1723,Z1723⟩,⟨Z2560,(R (R Z7633 u28 28) u88 88),Z2560,Z2560⟩,Z3729⟩,⟨⟨Z804,Z5661,Z804,Z804⟩,⟨(R Z1919 u69 69),(R Z6524 u88 88),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2839,(R (R (R (R Z4733 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z1079,Z5845,Z1079,Z1079⟩,⟨Z2138,Z6810,Z2138,Z2138⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z4968 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4974 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1107,Z5864,Z1107,Z1107⟩,⟨Z2151,(R Z6825 u108 108),Z2151,Z2151⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z332 71),(R (R Z5067 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1497,Z6134,Z1497,Z1497⟩,⟨(R u62 Z2356 62),(R Z7198 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3503⟩,⟨⟨Z577,Z5275,Z577,Z577⟩,⟨Z1734,Z6366,Z1734,Z1734⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z7663 u108 108),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3750⟩,⟨⟨Z809,Z5671,Z809,Z809⟩,⟨Z1924,(R Z6536 u28 28),Z1924,Z1924⟩,(R Z2848 u56 56),(R (R Z4741 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4994 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),Z5980,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2233 107),(R (R Z6880 u108 108) u119 119),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3321⟩,⟨⟨(R u1 Z389 1),(R (R Z5136 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1577,Z6188,Z1577,Z1577⟩,⟨(R Z2426 u43 43),(R Z7366 u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3566⟩,⟨⟨(R (R Z623 u5 5) u14 14),Z5513,(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,⟨Z1762,(R Z6410 u28 28),Z1762,Z1762⟩,⟨(R u116 Z2643 116),(R (R Z7737 u28 28) u108 108),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3787⟩,⟨⟨Z859,Z5713,Z859,Z859⟩,⟨(R u104 Z1965 104),(R Z6600 u119 119),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u121 Z2954 121),Z4777⟩⟩,⟨⟨⟨Z141,(R (R Z5014 u14 14) u78 78),Z141,Z141⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z6016 u108 108),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2260,(R Z6913 u108 108),Z2260,Z2260⟩,Z3373⟩,⟨⟨(R u26 Z450 26),(R (R Z5168 u20 20) u84 84),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6252 u88 88),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z7464 u108 108),Z2454,Z2454⟩,Z3619⟩,⟨⟨(R u7 Z720 7),Z5550,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1827,(R Z6454 u28 28),Z1827,Z1827⟩,⟨Z2722,(R Z7802 u119 119),Z2722,Z2722⟩,Z3835⟩,⟨⟨Z956,Z5763,Z956,Z956⟩,⟨(R u104 Z2057 104),(R Z6652 u119 119),(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u57 Z3020 57),(R (R (R (R Z4904 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨Z292,(R (R Z5041 u14 14) u78 78),Z292,Z292⟩,⟨(R (R Z1446 u84 84) u90 90),Z6074,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2322,(R Z7049 u108 108),Z2322,Z2322⟩,Z3425⟩,⟨⟨(R u107 Z526 107),Z5246,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u65 Z1692 65),(R Z6310 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2522 57),(R Z7589 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3665⟩,⟨⟨Z777,Z5611,Z777,Z777⟩,⟨Z1885,(R Z6500 u88 88),Z1885,Z1885⟩,(R Z2771 u119 119),Z3876⟩,⟨⟨Z1058,Z5821,Z1058,Z1058⟩,⟨(R Z2105 u43 43),(R Z6744 u108 108),(R Z2105 u43 43),(R Z2105 u43 43)⟩,(R (R Z3120 u108 108) u128 128),(R (R Z4926 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4979 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5956,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2161 u58 58),(R Z6839 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3231⟩,⟨⟨(R u7 Z336 7),(R (R Z5072 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 Z1535 126),Z6140,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2377 126),(R (R Z7244 u88 88) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3519⟩,⟨⟨Z584,Z5288,Z584,Z584⟩,⟨Z1740,Z6376,Z1740,Z1740⟩,⟨(R u116 Z2589 116),(R (R Z7688 u28 28) u88 88),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3756⟩,⟨⟨(R u1 Z817 1),Z5689,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1945 u40 40),(R Z6548 u28 28),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u57 Z2938 57),(R (R Z4746 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4998 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1167 71),(R Z5988 u88 88),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6887,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3325⟩,⟨⟨(R u1 Z405 1),(R (R Z5142 u20 20) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1588,Z6202,Z1588,Z1588⟩,⟨(R u107 Z2432 107),(R Z7384 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3574⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z5517,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨(R Z1788 u3 3),Z6416,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z7747 u28 28) u119 119),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3805⟩,⟨⟨(R u26 Z884 26),Z5730,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u7 Z1990 7),Z6608,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2958 121),Z4842⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R (R Z5019 u14 14) u78 78),(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6030,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2266 u43 43),(R Z6967 u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3382⟩,⟨⟨Z470,(R (R Z5174 u20 20) u84 84),Z470,Z470⟩,⟨Z1638,Z6268,Z1638,Z1638⟩,⟨Z2467,(R Z7502 u28 28),Z2467,Z2467⟩,Z3635⟩,⟨⟨(R u71 Z733 71),Z5565,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u116 Z1847 116),Z6464,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2731,(R (R Z7839 u108 108) u119 119),Z2731,Z2731⟩,Z3858⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z5769,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u104 Z2067 104),(R Z6670 u119 119),(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u57 (R u27 Z3033 27) 57),(R (R (R (R Z4910 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),(R (R Z5046 u14 14) u78 78),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R (R Z1470 u25 25) u30 30),(R Z6086 u108 108),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨Z2332,(R Z7091 u108 108),Z2332,Z2332⟩,Z3441⟩,⟨⟨Z548,Z5254,Z548,Z548⟩,⟨(R u65 Z1700 65),Z6320,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),(R Z7594 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3677⟩,⟨⟨(R Z782 u14 14),Z5636,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1895 u5 5),(R Z6508 u88 88),(R Z1895 u5 5),(R Z1895 u5 5)⟩,(R u62 Z2789 62),Z3880⟩,⟨⟨(R Z1070 u69 69),Z5827,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u121 Z2119 121),(R Z6775 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4931 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4984 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5964,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R Z2185 u108 108),(R (R Z6847 u28 28) u119 119),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3256⟩,⟨⟨(R u7 Z342 7),(R (R Z5111 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u27 Z1554 27),(R Z6156 u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u126 Z2388 126),Z7262,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3525⟩,⟨⟨(R Z595 u108 108),Z5296,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1752,(R Z6387 u108 108),Z1752,Z1752⟩,⟨Z2613,(R (R Z7708 u88 88) u108 108),Z2613,Z2613⟩,Z3762⟩,⟨⟨(R u65 Z843 65),Z5696,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1951 104),(R (R Z6568 u28 28) u119 119),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u57 Z2943 57),(R (R Z4756 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5004 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1196,Z5996,Z1196,Z1196⟩,⟨(R u107 Z2241 107),(R Z6891 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3341⟩,⟨⟨(R u65 Z422 65),(R (R Z5150 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1600 u91 91),(R Z6218 u108 108),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u107 Z2438 107),(R Z7419 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3591⟩,⟨⟨(R Z651 u69 69),Z5525,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u107 Z1799 107),Z6426,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z7758 u28 28) u119 119),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3810⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5736,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z6620,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2962 121),Z4861⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z5031 u14 14) u78 78),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),Z6046,(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨Z2300,(R (R Z6997 u28 28) u108 108),Z2300,Z2300⟩,Z3388⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5188 u20 20) u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R Z1657 u88 88) u128 128),Z6284,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u104 Z2482 104),Z7539,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3644⟩,⟨⟨(R u71 Z742 71),Z5583,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 Z1854 116),(R Z6479 u108 108),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2740,Z3862⟩,⟨⟨(R Z1044 u5 5),Z5777,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R (R Z6698 u108 108) u119 119),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,(R u121 Z3055 121),(R (R (R (R Z4915 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5052 u14 14) u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1478,Z6112,Z1478,Z1478⟩,⟨Z2342,(R Z7128 u28 28),Z2342,Z2342⟩,Z3447⟩,⟨⟨Z555,Z5261,Z555,Z555⟩,⟨Z1706,(R Z6336 u108 108),Z1706,Z1706⟩,⟨(R u121 Z2550 121),(R Z7614 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3713⟩,⟨⟨Z801,Z5652,Z801,Z801⟩,⟨Z1903,(R (R Z6519 u88 88) u108 108),Z1903,Z1903⟩,Z2836,Z3884⟩,⟨⟨(R Z1075 u69 69),Z5838,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u121 Z2126 121),Z6799,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4936 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4989 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1137 7),Z5972,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2226 107),(R Z6859 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z3261 u119 119) u128 128)⟩,⟨⟨(R u71 Z365 71),(R (R Z5127 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u27 Z1564 27),Z6176,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2403,(R Z7322 u28 28),Z2403,Z2403⟩,Z3548⟩,⟨⟨Z599,Z5309,Z599,Z599⟩,⟨Z1758,Z6402,Z1758,Z1758⟩,⟨Z2632,(R (R (R Z7729 u88 88) u108 108) u119 119),Z2632,Z2632⟩,Z3778⟩,⟨⟨(R u65 Z851 65),Z5709,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1957,(R Z6586 u108 108),Z1957,Z1957⟩,(R u121 Z2950 121),(R (R Z4763 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5008 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1206 u56 56),Z6004,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2256,Z6895,Z2256,Z2256⟩,Z3355⟩,⟨⟨(R u65 Z430 65),(R (R Z5155 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1604 u91 91),Z6236,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2443,(R Z7445 u28 28),Z2443,Z2443⟩,Z3611⟩,⟨⟨(R u7 Z713 7),Z5543,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1814 u67 67),Z6440,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7772 u108 108),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3824⟩,⟨⟨Z917,Z5748,Z917,Z917⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6638 u108 108),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u126 (R u121 Z2996 121) 126),Z4881⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R (R Z5036 u14 14) u78 78),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z6058 u88 88),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2310,(R Z7031 u108 108),Z2310,Z2310⟩,Z3415⟩,⟨⟨Z493,Z5227,Z493,Z493⟩,⟨(R u1 Z1666 1),Z6296,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,(R Z7561 u108 108),Z2507,Z2507⟩,Z3651⟩,⟨⟨(R u71 Z749 71),Z5596,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R Z6492 u119 119),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,Z2764,Z3868⟩,⟨⟨Z1051,Z5784,Z1051,Z1051⟩,⟨(R u104 Z2078 104),(R Z6727 u108 108),(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R (R Z4920 u14 14) u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5061 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1487,(R Z6126 u88 88),Z1487,Z1487⟩,⟨Z2347,Z7179,Z2347,Z2347⟩,Z3472⟩,⟨⟨Z564,Z5270,Z564,Z564⟩,⟨Z1724,Z6356,Z1724,Z1724⟩,⟨Z2566,(R Z7646 u28 28),Z2566,Z2566⟩,Z3732⟩,⟨⟨(R Z805 u78 78),Z5665,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1920 u69 69),(R (R Z6530 u88 88) u119 119),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2840,(R (R Z4737 u14 14) u78 78)⟩,⟨⟨Z1082,Z5848,Z1082,Z1082⟩,⟨Z2140,Z6811,Z2140,Z2140⟩,(R u126 Z3198 126),(R (R Z4969 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28576 ok28576)
