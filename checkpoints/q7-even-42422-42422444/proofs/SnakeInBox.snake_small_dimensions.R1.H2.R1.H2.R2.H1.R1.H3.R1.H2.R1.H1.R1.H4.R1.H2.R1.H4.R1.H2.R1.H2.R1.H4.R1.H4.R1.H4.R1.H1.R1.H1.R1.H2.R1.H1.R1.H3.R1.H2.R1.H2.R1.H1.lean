import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s39446 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195163) (lf 8560172043696106668064) (lf 90117)) (node (lf 1335331) (lf 8412553052910864777244) (lf 1335331) (lf 1335331)) (node (lf 118210990497987) (lf 8412580088802280210486) (lf 118210990497987) (lf 118210990497987)) (node (lf 15638241507) (lf 8855473106447699329120) (lf 15638241507) (lf 15638241507))) (node (node (lf 112710479093893) (lf 3539285) (lf 107763951239216) (lf 112710479093893)) (node (lf 4228259887) (lf 100059182366760) (lf 4228259887) (lf 4228259887)) (node (lf 112713566560397) (lf 8412634134196832010298) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388489) (lf 130854232694894) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1745045) (lf 109960223064104) (lf 127556905664586) (lf 1745045)) (node (lf 135801968320663) (lf 1035944469373550632) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 8486529200181396406336) (lf 135804250415303) (lf 135804250415303)) (node (lf 1076488969238724782) (lf 6125039685380314759180) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 51129505521691) (lf 1117010364392734806) (lf 51129505521691) (lf 51129505521691)) (node (lf 141300197695649) (lf 12885426220) (lf 141300197695649) (lf 141300197695649)) (node (lf 1843421) (lf 8634085144969901506636) (lf 1843421) (lf 1843421)) (node (lf 1153058410315186360) (lf 93468555034646) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1597575) (lf 3309863) (lf 855785095410728998) (lf 1597575)) (node (lf 30239724216359) (lf 7527172387765978988572) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 8412634131997808754742) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608643239) (lf 136354743648356) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1433759) (lf 3359083) (lf 891817192172601406) (lf 1433759)) (node (lf 16040583343) (lf 918834384642424872) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 117660227125306) (lf 7449862223) (lf 7449862223)) (node (lf 130307900137643) (lf 6124994647185017716744) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 118208171532435) (lf 116557292929068) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711688377) (lf 15033172008) (lf 16711688377) (lf 16711688377)) (node (lf 48934106603593) (lf 8633995070778330677320) (lf 48934106603593) (lf 48934106603593)) (node (lf 1085498367919587504) (lf 12349177868) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 720662262378037388) (lf 15704342539) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624729795) (lf 1080976068271767596) (lf 13624729795) (lf 13624729795)) (node (lf 15101321375) (lf 136353133035596) (lf 15101321375) (lf 15101321375)) (node (lf 17181802716) (lf 7305766419586253045782) (lf 17181802716) (lf 17181802716)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 111061815083046) (lf 13221601413)) (node (lf 57727112241161) (lf 9150503880653881835548) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 9150548930943806783542) (lf 128106595131529) (lf 128106595131529)) (node (lf 8781695141208057757862) (lf 101164466003980) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11879587985) (lf 3375481) (lf 1044946176573243466) (lf 11879587985)) (node (lf 3959873587) (lf 1116994970222805032) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 7822320312737077985344) (lf 14430134419) (lf 14430134419)) (node (lf 7584194637) (lf 8781415865796572561416) (lf 7584194637) (lf 7584194637))) (node (node (lf 14563942549) (lf 963872583899070522) (lf 14563942549) (lf 14563942549)) (node (lf 4362575931) (lf 837769590141796396) (lf 4362575931) (lf 4362575931)) (node (lf 14564384969) (lf 117661166649416) (lf 14564384969) (lf 14564384969)) (node (lf 1859795) (lf 7010483405318030360596) (lf 1859795) (lf 1859795))) (node (node (lf 10805829787) (lf 1080949679992406044) (lf 10805829787) (lf 10805829787)) (node (lf 125907571876035) (lf 14362001452) (lf 125907571876035) (lf 125907571876035)) (node (lf 1153045214564942040) (lf 9150611997831264501844) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3350935) (lf 7969714100451206758426) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205152082650513412) (lf 3162439) (lf 127554758180906) (lf 9740205152082650513412)) (node (lf 128655344099490) (lf 8412724189696705167388) (lf 128655344099490) (lf 128655344099490)) (node (lf 13893198019) (lf 7379562422871689527354) (lf 13893198019) (lf 13893198019)) (node (lf 62129454227529) (lf 101166881923120) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 130854635290686) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 1053952271081603112) (lf 34638307581975) (lf 34638307581975)) (node (lf 990910679573217428) (lf 7896161332227578953792) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13503521126143666995246) (lf 108860778528776) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10404098780955983101962) (lf 1035940073541779532) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 864796144299327662) (lf 1026922976333217836) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14967005387) (lf 128656283091016) (lf 14967005387) (lf 14967005387)) (node (lf 16712130743) (lf 8560262109091584475156) (lf 16712130743) (lf 16712130743))) (node (node (lf 106113677910173) (lf 10469343260) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412634141899923931268) (lf 15704342572) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789603) (lf 8634103164865969160278) (lf 15369789603) (lf 15369789603)) (node (lf 3162383) (lf 7305658338692754096160) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155659) (lf 3391773) (lf 127554087092256) (lf 155659)) (node (lf 1466531) (lf 102265050841116) (lf 1466531) (lf 1466531)) (node (lf 127008023060679) (lf 7527172402059630149686) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 128657893703776) (lf 15906676933) (lf 15906676933))) (node (node (lf 112160656195725) (lf 3408225) (lf 8191246178216592326704) (lf 112160656195725)) (node (lf 4228243495) (lf 112155286667304) (lf 4228243495) (lf 4228243495)) (node (lf 1062970472097464516) (lf 9150503897146556252218) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1080992019110461640) (lf 13288562758) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14295408773) (lf 123154362794024) (lf 130856380121176) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 14227767336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631447) (lf 125357211287616) (lf 122609976631447) (lf 122609976631447)) (node (lf 13577312605488510992432) (lf 7969714092754625363980) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 51129505521685) (lf 1117015861950873696) (lf 51129505521685) (lf 51129505521685)) (node (lf 1153027620231119008) (lf 1026930672914726956) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101305045) (lf 8634103159368411021388) (lf 15101305045) (lf 15101305045)) (node (lf 1007723) (lf 7305703369191469744150) (lf 1007723) (lf 1007723)))) (node (node (node (lf 873787397950718084) (lf 3457321) (lf 972878685722574886) (lf 873787397950718084)) (node (lf 88859811084653856798556166) (lf 8412616103305648078876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745221) (lf 112162400469046) (lf 57730333745221) (lf 57730333745221)) (node (lf 135805324288199) (lf 131956831289446) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187857) (lf 3211631) (lf 999903583229689918) (lf 1187857)) (node (lf 62125695672361) (lf 1026920777309929512) (lf 62125695672361) (lf 62125695672361)) (node (lf 14966972615) (lf 9150593969139103825978) (lf 14966972615) (lf 14966972615)) (node (lf 129207851638955) (lf 6125012661583527231496) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10805764245) (lf 360455) (lf 10805764245) (lf 10805764245)) (node (lf 94905178124558541550665754) (lf 1117018059967332392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882121) (lf 7896161336625625464904) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007735) (lf 8191210129628363997196) (lf 1007735) (lf 1007735))) (node (node (lf 990879889489035404) (lf 16643981323) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15235375299) (lf 1008922871206674476) (lf 15235375299) (lf 15235375299)) (node (lf 14967038111) (lf 8855401042256591503444) (lf 14967038111) (lf 14967038111)) (node (lf 17248952545) (lf 107762206408726) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1105927) (lf 3440955) (lf 8560262118987189125158) (lf 1105927)) (node (lf 1333122667527872520) (lf 8412670146501176623132) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 1044945627757707400) (lf 8855446061760190873654) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1908841) (lf 9396248588) (lf 1908841) (lf 1908841))) (node (node (lf 1812111379) (lf 3473785) (lf 15973417070) (lf 1812111379)) (node (lf 1466515) (lf 963875879145439272) (lf 1466515) (lf 1466515)) (node (lf 51132995625029) (lf 8486403099391829803072) (lf 51132995625029) (lf 51132995625029)) (node (lf 7315497005) (lf 855785093397463048) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416458889) (lf 954868679756480519) (lf 12416458889) (lf 12416458889)) (node (lf 4362575901) (lf 954863182198259756) (lf 4362575901) (lf 4362575901)) (node (lf 15101272277) (lf 123158724870216) (lf 15101272277) (lf 15101272277)) (node (lf 991349) (lf 93468420816916) (lf 991349) (lf 991349))) (node (node (lf 10671579287) (lf 837755296490553372) (lf 10671579287) (lf 10671579287)) (node (lf 117111747322053) (lf 1080987063388209196) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564909216) (lf 126458065109076) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3547567) (lf 828759098794573850) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900799099506311300) (lf 3293511) (lf 882806693846089776) (lf 900799099506311300)) (node (lf 33538124898317) (lf 9150593952646429409308) (lf 33538124898317) (lf 33538124898317)) (node (lf 1053955576194228418) (lf 8265006138411358617658) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 57731139051561) (lf 909823890007081008) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1243039678052057092) (lf 126452897726475) (lf 8560181070686570725444) (lf 1243039678052057092)) (node (lf 11437512780695877238806) (lf 954875276826345512) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1761367) (lf 8634031095177303195712) (lf 1761367) (lf 1761367)) (node (lf 132507192090855) (lf 127552476479496) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10671595675) (lf 13691314252) (lf 10671595675) (lf 10671595675)) (node (lf 860289795624386718) (lf 1116994970222805036) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122060556353738) (lf 8265096220299510841420) (lf 122060556353738) (lf 122060556353738)) (node (lf 1117028512710705334) (lf 7010456384819777716246) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 123708011454623) (lf 7822239228152575868956) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 7084387493895012302902) (lf 1630279) (lf 1630279)) (node (lf 15772442819) (lf 8855473100950141190230) (lf 15772442819) (lf 15772442819)) (node (lf 3326223) (lf 8560036935707285307424) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548883) (lf 3178785) (lf 8560054953404329705510) (lf 548883)) (node (lf 15235080355) (lf 7896071240443822080028) (lf 15235080355) (lf 15235080355)) (node (lf 7896134315035445444742) (lf 8412616117599299239990) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61029942616103) (lf 8855473108646722584676) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81605370723245044590002182) (lf 3375461) (lf 118759067680816) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 125351036813352) (lf 11879702695) (lf 11879702695)) (node (lf 8707854107422429315212) (lf 8412670162993851039802) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1925227) (lf 6124949611188743929864) (lf 1925227) (lf 1925227))) (node (node (lf 10256777044239291965446) (lf 131950455947304) (lf 8781695132953935151192) (lf 10256777044239291965446)) (node (lf 1515703) (lf 1080981565829988392) (lf 1515703) (lf 1515703)) (node (lf 9076798002144061571270) (lf 8855491103254022799424) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507192107185) (lf 8560036924712169029644) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85837127663781805736280076) (lf 15301927012) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4765294659) (lf 1117002666804314156) (lf 4765294659) (lf 4765294659)) (node (lf 14832803997) (lf 8634112166567665778764) (lf 14832803997) (lf 14832803997)) (node (lf 1007677) (lf 8560081966206000955414) (lf 1007677) (lf 1007677)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 104464745218086) (lf 1409392645)) (node (lf 127005875364007) (lf 109961632350236) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502125765) (lf 8486457137089800208438) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407143526567) (lf 136355146301546) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731785) (lf 3408241) (lf 972885284000301124) (lf 2214731785)) (node (lf 132504104607919) (lf 1116992771199516712) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728595) (lf 125356808634426) (lf 1728595) (lf 1728595)) (node (lf 1062978719843958954) (lf 828750301493461000) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10805764233) (lf 963870384875814966) (lf 10805764233) (lf 10805764233)) (node (lf 105015911276715) (lf 1117019159478976552) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769417) (lf 8855392028460266979400) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007715) (lf 127552744914956) (lf 1007715) (lf 1007715))) (node (node (lf 4228128799) (lf 864776894657396764) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 1080980466318344236) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332555800609) (lf 8486511196778003169364) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162371) (lf 122055857782806) (lf 3162371) (lf 3162371)))) (node (node (node (lf 581639) (lf 3375425) (lf 1044936280029069354) (lf 581639)) (node (lf 90068884478223274941366282) (lf 9150539909450900865052) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 8855464076158700388406) (lf 1663051) (lf 1663051)) (node (lf 57731273498665) (lf 792714906532446228) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403094675) (lf 3219847) (lf 1071984267011932264) (lf 10403094675)) (node (lf 12550824099) (lf 1053947873035026472) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400632900) (lf 7822338327135587500096) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175177957) (lf 972878683709308936) (lf 16175177957) (lf 16175177957))) (node (node (lf 828750302433935496) (lf 12886007872) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 96111964126363120197550110) (lf 1116992771199516716) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101272265) (lf 9150611991234194735176) (lf 15101272265) (lf 15101272265)) (node (lf 8121147495) (lf 12349243412) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966579351) (lf 954848888547016732) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853765) (lf 1080989262411497516) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181475939) (lf 9150666041026793046100) (lf 7181475939) (lf 7181475939)) (node (lf 3227913) (lf 1044936278955327514) (lf 3227913) (lf 3227913)))) (node (node (node (lf 614411) (lf 3391821) (lf 972878686393663536) (lf 614411)) (node (lf 11068532865974057410602) (lf 125354795368476) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 51132458639373) (lf 8855301948771138011194) (lf 51132458639373) (lf 51132458639373)) (node (lf 66527500509225) (lf 999895882554654768) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14295408787) (lf 963856091224653852) (lf 8560262135479863541828) (lf 14295408787)) (node (lf 135802505339063) (lf 1035940071326973992) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232641372183) (lf 8855401031261475225664) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192058031) (lf 7010429357724455305228) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 102815008776339) (lf 1035944471588290644) (lf 102815008776339) (lf 102815008776339)) (node (lf 1441187619047702576) (lf 954868679756480556) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 122059885199514) (lf 9150539935839179931724) (lf 122059885199514) (lf 122059885199514)) (node (lf 1693419988264583256) (lf 828750302432985110) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 106113677893777) (lf 8486322014807327686684) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630151028807) (lf 8412553067204515938358) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731139264581) (lf 128657222615126) (lf 57731139264581) (lf 57731139264581)) (node (lf 3277077) (lf 855785095008075808) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 7969786164642314584102) (lf 1335429)) (node (lf 1876101) (lf 8633941003393546321948) (lf 1876101) (lf 1876101)) (node (lf 8486466157489704943750) (lf 109963377180726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 9150639028225121796196) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695889) (lf 3506533) (lf 8560262124484747264048) (lf 1695889)) (node (lf 12819226795) (lf 136347495268392) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 116560715481146) (lf 6375989323) (lf 6375989323)) (node (lf 109412288176133265261609002) (lf 8559919828922833928200) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 14429642899) (lf 105557411594247) (lf 14429642899) (lf 14429642899)) (node (lf 16711622839) (lf 1035951066443415592) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061472918) (lf 131954281152576) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507057856689) (lf 96766418878476) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88521223397517) (lf 15436144742) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 1008918473160097836) (lf 13356277955) (lf 13356277955)) (node (lf 53332690001951) (lf 9150639015030982262860) (lf 53332690001951) (lf 53332690001951)) (node (lf 14020074998952721350716) (lf 12349259798) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 1122437) (lf 3457325) (lf 107763280150566) (lf 1122437)) (node (lf 1035927981531652230) (lf 8412634117704157593628) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125705) (lf 116560447045686) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407143297191) (lf 720652914447876108) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715085) (lf 3359091) (lf 999907981276201030) (lf 10805715085)) (node (lf 131953275027600) (lf 954865381221548072) (lf 131953275027600) (lf 131953275027600)) (node (lf 14295916739) (lf 8855491099955487916090) (lf 14295916739) (lf 14295916739)) (node (lf 7315742821) (lf 91268592222216) (lf 7315742821) (lf 7315742821))) (node (node (lf 14563860617) (lf 1116992772206690358) (lf 14563860617) (lf 14563860617)) (node (lf 104466155454634) (lf 15704342568) (lf 104466155454634) (lf 104466155454634)) (node (lf 123709622509769) (lf 8412679177889687191624) (lf 123709622509769) (lf 123709622509769)) (node (lf 111830139851395718072385586) (lf 7010456383720266088468) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6375596059) (lf 963856087935942684) (lf 6375596059) (lf 6375596059)) (node (lf 46734412128261) (lf 1026938369496236076) (lf 46734412128261) (lf 46734412128261)) (node (lf 123710025212121) (lf 123159530176596) (lf 123710025212121) (lf 123710025212121)) (node (lf 3252619) (lf 6125039693076896153626) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 3506497) (lf 8781505956480817807402) (lf 1630343)) (node (lf 129205167022243) (lf 8634040082585348653084) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206509478091) (lf 8855491097756464660534) (lf 129206509478091) (lf 129206509478091)) (node (lf 66527500755017) (lf 792724802137096230) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 12013723795) (lf 3441021) (lf 8560181067388035842110) (lf 12013723795)) (node (lf 1515669) (lf 918844280247222312) (lf 1515669) (lf 1515669)) (node (lf 119311307530437) (lf 8633995066380284166208) (lf 119311307530437) (lf 119311307530437)) (node (lf 1957999) (lf 104462731952136) (lf 1957999) (lf 1957999))) (node (node (lf 972878685320429704) (lf 1117002667811340360) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115691372719) (lf 918836583665713196) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967087259) (lf 9150620998433449492552) (lf 14967087259) (lf 14967087259)) (node (lf 7986798647) (lf 108861583835156) (lf 7986798647) (lf 7986798647))) (node (node (lf 10625612834976808796176) (lf 1035913683047645212) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125907840311429) (lf 1080990361923141676) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913024035) (lf 8634085150467459645526) (lf 6913024035) (lf 6913024035)) (node (lf 3195149) (lf 107762474844186) (lf 3195149) (lf 3195149)))) (node (node (node (lf 81000833945388945089052676) (lf 3391829) (lf 104465416306736) (lf 81000833945388945089052676)) (node (lf 11068532865974057410572) (lf 9150638988642703196188) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 100344827939107644646129676) (lf 8412616119798322495546) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905372803303) (lf 1507445) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1286293) (lf 1116978478555529244) (lf 127556637229126) (lf 1286293)) (node (lf 100617327796375) (lf 13690830888) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 8634085138372831739968) (lf 119311441748119) (lf 119311441748119)) (node (lf 1080995317913796782) (lf 6272586616372495335436) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 837756402579759250) (lf 14227767307) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115691323553) (lf 1035933474257109036) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510321693) (lf 8634040108973627719756) (lf 6510321693) (lf 6510321693)) (node (lf 136905775325369) (lf 6494001593950499291158) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15100813457) (lf 7084387479601361141788) (lf 15100813457) (lf 15100813457)) (node (lf 98531217785703672605851654) (lf 7527136373262611120182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134604257418583777378) (lf 8634103170363527299168) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3277079) (lf 1044936279357980704) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 108862389141536) (lf 155653)) (node (lf 2886000675) (lf 8633913981795782049820) (lf 2886000675) (lf 2886000675)) (node (lf 127007083520195) (lf 8486367065097252634678) (lf 127007083520195) (lf 127007083520195)) (node (lf 15369789637) (lf 126458870415456) (lf 15369789637) (lf 15369789637))) (node (node (lf 85771571798148) (lf 3359063) (lf 8560172052492199690288) (lf 85771571798148)) (node (lf 7449485359) (lf 102258474057768) (lf 7449485359) (lf 7449485359)) (node (lf 121509793849485) (lf 8486421110491804434490) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835899593) (lf 12751691838) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10537312389) (lf 112159246352424) (lf 130855440597066) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 1053958868151468072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 8634103152771341254720) (lf 119311441649815) (lf 119311441649815)) (node (lf 1974385) (lf 828750301761896460) (lf 1974385) (lf 1974385))) (node (node (lf 15944730714125) (lf 14362402902) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197630113) (lf 918844280247222316) (lf 141300197630113) (lf 141300197630113)) (node (lf 1810645) (lf 8855446073854818779212) (lf 1810645) (lf 1810645)) (node (lf 1153058410315055288) (lf 8560054944608236683286) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 1335443) (lf 3326247) (lf 891813892429758502) (lf 1335443)) (node (lf 56628540153895) (lf 7822320292945868685340) (lf 56628540153895) (lf 56628540153895)) (node (lf 57730333745223) (lf 8486421108292781178934) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805726957799) (lf 8855491124144743727206) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695903) (lf 3391851) (lf 909831590682116158) (lf 1695903)) (node (lf 1450033) (lf 954863182198259752) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 8412724206189379584058) (lf 13893198023) (lf 13893198023)) (node (lf 131407411962059) (lf 828744803935240200) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 118209782145171) (lf 128649974349835) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 1035953265466703912) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 8855355999663247949896) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153054011731837104) (lf 972878683977744396) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 990879889489084564) (lf 16107233392) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161600707) (lf 1117004865827602476) (lf 14161600707) (lf 14161600707)) (node (lf 123710025162959) (lf 8265105231896812109908) (lf 123710025162959) (lf 123710025162959)) (node (lf 17249018097) (lf 104463671476246) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1220741) (lf 3522871) (lf 122056931524646) (lf 1220741)) (node (lf 57727649128457) (lf 112160655638556) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668906121) (lf 117659958689846) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076843046387410583718) (lf 855760903269236748) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 792721505079361672) (lf 3408249) (lf 14497022040) (lf 792721505079361672)) (node (lf 1499315) (lf 12482723880) (lf 1499315) (lf 1499315)) (node (lf 1728707) (lf 7896107289032050409536) (lf 1728707) (lf 1728707)) (node (lf 7584194605) (lf 828759097586614280) (lf 7584194605) (lf 7584194605))) (node (node (lf 12416360585) (lf 1080966172666970123) (lf 12416360585) (lf 12416360585)) (node (lf 4094124077) (lf 864791188308672556) (lf 4094124077) (lf 4094124077)) (node (lf 16711885015) (lf 8412724213885960978504) (lf 16711885015) (lf 16711885015)) (node (lf 1859763) (lf 87970862596116) (lf 1859763) (lf 1859763))) (node (node (lf 10805829783) (lf 1116978477548240924) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289283) (lf 1026943867054456876) (lf 117111747289283) (lf 117111747289283)) (node (lf 1013431976714764448) (lf 125358553464916) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3449251) (lf 91269800181786) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205152083120300038) (lf 3211591) (lf 130853293113386) (lf 9740205152083120300038)) (node (lf 1053944579064422562) (lf 8486511165991677591580) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129206509461699) (lf 7527136375461634375738) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129454227497) (lf 855780694075883568) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1220629) (lf 9060024331) (lf 8560262132181328658494) (lf 1220629)) (node (lf 65424633159703) (lf 1080973869248479272) (lf 65424633159703) (lf 65424633159703)) (node (lf 972894631594852500) (lf 8265096213702441074752) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13503521126143666798638) (lf 111059801817096) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10404224882845061103626) (lf 1053954470104891403) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 864796144299327646) (lf 1035930175722176556) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14967005339) (lf 9150666034429723279432) (lf 14967005339) (lf 14967005339)) (node (lf 16577781975) (lf 5903651740395191353366) (lf 16577781975) (lf 16577781975))) (node (node (lf 123705863954589) (lf 7084369465202851627036) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670170696942895236) (lf 1117024657037197356) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772475619) (lf 8855464093750886432854) (lf 15772475619) (lf 15772475619)) (node (lf 3211535) (lf 7453232291282698944544) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286731) (lf 3440925) (lf 130852622024736) (lf 286731)) (node (lf 1859747) (lf 7379562406379015110684) (lf 1859747) (lf 1859747)) (node (lf 118211393151171) (lf 7822320307239519846454) (lf 118211393151171) (lf 118211393151171)) (node (lf 1062977070778040516) (lf 131956428636256) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 112160656171140) (lf 3440993) (lf 8560181059691454447664) (lf 112160656171140)) (node (lf 7449468967) (lf 116553870049320) (lf 7449468967) (lf 7449468967)) (node (lf 990904631520952460) (lf 112162668904506) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1117020816129425608) (lf 13556998218) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1237015) (lf 125353386082344) (lf 127558247841886) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1008923970718318632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 8634112159970596012096) (lf 118211661586583) (lf 118211661586583)) (node (lf 1657386792662171696) (lf 6494001588452941152268) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 33537319477261) (lf 15033491552) (lf 33537319477261) (lf 33537319477261)) (node (lf 1153027620231053472) (lf 1035937872303685676) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15101305037) (lf 8855464088253328293964) (lf 15101305037) (lf 15101305037)) (node (lf 1007675) (lf 96767089967126) (lf 1007675) (lf 1007675)))) (node (node (node (lf 872488965) (lf 3522857) (lf 999900283486847014) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 8633977032190565351452) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 7896161326730020814902) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805324288167) (lf 136354877866086) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1140957193) (lf 3244399) (lf 1044939579503476798) (lf 1140957193)) (node (lf 62126769446957) (lf 1035927976698888232) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714439) (lf 123157785346106) (lf 16040714439) (lf 16040714439)) (node (lf 1071986469458690250) (lf 828747002958528520) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10134659209) (lf 360459) (lf 10134659209) (lf 10134659209)) (node (lf 94905178124558541550600218) (lf 15301640232) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287332425) (lf 8265096218100487585864) (lf 53332287332425) (lf 53332287332425)) (node (lf 974947) (lf 8560145011103226118156) (lf 974947) (lf 974947))) (node (node (lf 1302559) (lf 85764860084252) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 1026937269984591916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1008928926440472734) (lf 9150548947436481200212) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 17248952513) (lf 108861718052886) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 73735) (lf 3522875) (lf 828759099868315690) (lf 73735)) (node (lf 1400875) (lf 8486457122796149047324) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 9150593966940080570422) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129454243941) (lf 972854493581082636) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812127763) (lf 3506553) (lf 1044953873154637912) (lf 1812127763)) (node (lf 12550856883) (lf 1008911876090232872) (lf 12550856883) (lf 12550856883)) (node (lf 46734814781461) (lf 8633977051981774651456) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177963) (lf 891813890416492552) (lf 16175177963) (lf 16175177963))) (node (node (lf 14563942537) (lf 954868679756480523) (lf 14563942537) (lf 14563942537)) (node (lf 4094009373) (lf 1008906378532012076) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 8486529204579442917448) (lf 14564368585) (lf 14564368585)) (node (lf 958565) (lf 828759098391920660) (lf 958565) (lf 958565))) (node (node (lf 12819095707) (lf 864776894657429532) (lf 12819095707) (lf 12819095707)) (node (lf 125907840344261) (lf 1117015860944044076) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214430691488) (lf 8855491114249139077204) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3383707) (lf 855785094605422618) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106507) (lf 3342663) (lf 891813893100847152) (lf 106507)) (node (lf 33538393350157) (lf 123155772080156) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 8412580091001303466042) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 11812118576) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1243039678521843716) (lf 131950455947275) (lf 118760409858116) (lf 1243039678521843716)) (node (lf 105015777091763) (lf 963882476215304232) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775721031) (lf 8855392024062220468288) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507192090831) (lf 130851011411976) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 102814874558611) (lf 13690830859) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581121) (lf 12482723884) (lf 1581121) (lf 1581121)) (node (lf 122060556353690) (lf 8412670172889455689804) (lf 122060556353690) (lf 122060556353690)) (node (lf 2039929) (lf 8191048005539336503318) (lf 2039929) (lf 2039929))) (node (node (lf 10805813393) (lf 7896026204447548293148) (lf 10805813393) (lf 10805813393)) (node (lf 47833655337027) (lf 7379535399074901999670) (lf 47833655337027) (lf 47833655337027)) (node (lf 15772442787) (lf 126458199326806) (lf 15772442787) (lf 15772442787)) (node (lf 3178773) (lf 93469226123296) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211553) (lf 828759099599880230) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 8265006121918684200988) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 8633977046484216512566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 9150621013826612281444) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187975) (lf 3391845) (lf 122057602613296) (lf 1187975)) (node (lf 12819243183) (lf 126450682658856) (lf 12819243183) (lf 12819243183)) (node (lf 1062970472097415308) (lf 8634031091878768312378) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 59930565173291) (lf 6493884492663606050824) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 84023517546408279781031942) (lf 136348502523944) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622839) (lf 1117010363385823272) (lf 16711622839) (lf 16711622839)) (node (lf 8191327264458147414166) (lf 9150639008433912496192) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303419363561) (lf 828755799320117260) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 85837127663780156267462668) (lf 15301640203) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5033746499) (lf 13422362668) (lf 5033746499) (lf 5033746499)) (node (lf 14832738461) (lf 8855473095452583051340) (lf 14832738461) (lf 14832738461)) (node (lf 893021) (lf 855785094336987158) (lf 893021) (lf 893021)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 7969849215037097885734) (lf 4630683653)) (node (lf 819750800901554310) (lf 7822338307344378200092) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128106595147973) (lf 8634031089679745056822) (lf 128106595147973) (lf 128106595147973)) (node (lf 127008828350631) (lf 136355548954736) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473609) (lf 3441009) (lf 1071964475802632260) (lf 3288473609)) (node (lf 132504104607889) (lf 12214255656) (lf 132504104607889) (lf 132504104607889)) (node (lf 5839167571) (lf 8855473085556978401338) (lf 5839167571) (lf 5839167571)) (node (lf 1071985919098699946) (lf 87970057289736) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12416458903) (lf 1008906378532012043) (lf 12416458903) (lf 12416458903)) (node (lf 105015911276699) (lf 15435874344) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622509781) (lf 9150539933640156676168) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007699) (lf 8560262104693537964044) (lf 1007699) (lf 1007699))) (node (node (lf 6375612447) (lf 900805692213231644) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 1117009263874179116) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457348696) (lf 8634085149367948017748) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195139) (lf 127553416003606) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122439) (lf 3408193) (lf 1071957877793341482) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 116558702215196) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12175202411205714526218) (lf 125356540198966) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66528037642343) (lf 792716006044074006) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013707411) (lf 3375485) (lf 107764890763326) (lf 12013707411)) (node (lf 12550824083) (lf 1080969471201902632) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632852) (lf 8265060184905422045248) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175177933) (lf 999900281473581064) (lf 16175177933) (lf 16175177933))) (node (node (lf 972865490509791368) (lf 12885426187) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115691405495) (lf 12214255660) (lf 106115691405495) (lf 106115691405495)) (node (lf 16711950553) (lf 125357748158536) (lf 16711950553) (lf 16711950553)) (node (lf 8121147479) (lf 104463537258516) (lf 8121147479) (lf 8121147479))) (node (node (lf 14966841503) (lf 963856087935975452) (lf 14966841503) (lf 14966841503)) (node (lf 125907571875973) (lf 1117018059967332396) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778806339) (lf 131955623329876) (lf 6778806339) (lf 6778806339)) (node (lf 3260681) (lf 1071957876719599642) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1155085) (lf 3457357) (lf 999900284157935664) (lf 1155085)) (node (lf 11068532859376786292748) (lf 8855473069064303984668) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 59928551661581) (lf 9150449853951027707962) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404901) (lf 1044931878828441648) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10537312403) (lf 1008892087498440732) (lf 111063962566726) (lf 10537312403)) (node (lf 135802102669463) (lf 1053954470104891432) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511405016791359471638) (lf 117660629778496) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 131407411994831) (lf 7969660049559096819724) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10671579283) (lf 1053958868151468043) (lf 10671579283) (lf 10671579283)) (node (lf 1441187619047702560) (lf 963875879145439276) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1810525) (lf 116561923440716) (lf 1810525) (lf 1810525)) (node (lf 1693419988130267224) (lf 7010483406417541988374) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 123705863938193) (lf 8855256896282189807644) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687899719) (lf 8855274924974350483510) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930162520133) (lf 131955757547606) (lf 59930162520133) (lf 59930162520133)) (node (lf 3162391) (lf 891813892027105312) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 8191147093527231856678) (lf 1597573)) (node (lf 15302148228) (lf 8855301932278463594524) (lf 15302148228) (lf 15302148228)) (node (lf 1646665) (lf 7822338321638029361206) (lf 1646665) (lf 1646665)) (node (lf 108203214755541699262988326) (lf 128658162139236) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1302663) (lf 3539301) (lf 8781623053369664536624) (lf 1302663)) (node (lf 16040452267) (lf 360488) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 8265105217603160948794) (lf 7449731147) (lf 7449731147)) (node (lf 109412288167125515646877738) (lf 81372987424776) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 12282224791) (lf 105557411594251) (lf 12282224791) (lf 12282224791)) (node (lf 1581241) (lf 1053965465221333032) (lf 1581241) (lf 1581241)) (node (lf 9076798001593970114710) (lf 136352327729216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419314353) (lf 8560081960708442816524) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 86322065875085) (lf 15435874315) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 1026932871938015276) (lf 13624713411) (lf 13624713411)) (node (lf 1576312102153994270) (lf 128656551526476) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 2105581) (lf 972878684648833046) (lf 2105581) (lf 2105581)))) (node (node (node (lf 13221568645) (lf 3506477) (lf 108862791794726) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 8486421093999130017820) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147913) (lf 8265105215404137693238) (lf 128106595147913) (lf 128106595147913)) (node (lf 135805189808295) (lf 747674512212148236) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456909) (lf 3391859) (lf 1044943977549987910) (lf 11879456909)) (node (lf 1080969475564880016) (lf 963872580610506792) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14295916691) (lf 128655343566906) (lf 14295916691) (lf 14295916691)) (node (lf 7315742797) (lf 8560036922513145774088) (lf 7315742797) (lf 7315742797))) (node (node (lf 14564139159) (lf 12214919222) (lf 14564139159) (lf 14564139159)) (node (lf 104466155454618) (lf 1117024657037197352) (lf 104466155454618) (lf 104466155454618)) (node (lf 136904298930391) (lf 8634040106774604464200) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023651) (lf 7969687075554907602964) (lf 2023651) (lf 2023651))) (node (node (lf 4228112407) (lf 1008892084880736284) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 1053959967663112236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345490649) (lf 8486529211176512684116) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260675) (lf 828750302701420570) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1122313) (lf 3522881) (lf 107763548586026) (lf 1122313)) (node (lf 102266259726498) (lf 8855401011470265925660) (lf 102266259726498) (lf 102266259726498)) (node (lf 13758980291) (lf 128655075131446) (lf 13758980291) (lf 13758980291)) (node (lf 66527500754985) (lf 11141079078) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14161207443) (lf 3473789) (lf 118760007204926) (lf 14161207443)) (node (lf 12349489300) (lf 954873077803057192) (lf 12349489300) (lf 12349489300)) (node (lf 121510599237829) (lf 8855355995265201438784) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129856929895) (lf 8191210127429340741640) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 972878685320413320) (lf 13422878792) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691372703) (lf 954865381221548076) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832787659) (lf 126457259802696) (lf 14832787659) (lf 14832787659)) (node (lf 7986667575) (lf 118757188632596) (lf 7986667575) (lf 7986667575))) (node (node (lf 10625756950164884652048) (lf 1053928081825562652) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377182341) (lf 15435874348) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504023779) (lf 8855446079352376918102) (lf 15504023779) (lf 15504023779)) (node (lf 3244301) (lf 108861986488346) (lf 3244301) (lf 3244301)))) (node (node (node (lf 86321394720901) (lf 3424597) (lf 7969849220534656024624) (lf 86321394720901)) (node (lf 1433647) (lf 128653330300956) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601103884) (lf 109963645616186) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 132506789404873) (lf 1507451) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14295474325) (lf 10470088732) (lf 130855172161606) (lf 14295474325)) (node (lf 105015642742935) (lf 963886874261880872) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881991) (lf 8855446067257749012544) (lf 122610110881991) (lf 122610110881991)) (node (lf 8855513644349823500462) (lf 828747003226963980) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1286173) (lf 1008923973335646294) (lf 1286173) (lf 1286173)) (node (lf 141300197744801) (lf 1053947873035026476) (lf 141300197744801) (lf 141300197744801)) (node (lf 6241820749) (lf 8855401037858544992332) (lf 6241820749) (lf 6241820749)) (node (lf 141303956185305) (lf 828753600967917590) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 15101075617) (lf 7379535384781250838556) (lf 15101075617) (lf 15101075617)) (node (lf 98531217821735768226848774) (lf 7822284278442500816950) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13134604255219359170628) (lf 8855464099248444571744) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3293463) (lf 1071957877122252832) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 8560181050895361425440) (lf 286725)) (node (lf 1368227) (lf 8855274910680699322396) (lf 1368227) (lf 1368227)) (node (lf 118211393167559) (lf 8855301946572114755638) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906709733) (lf 8855491120846208843872) (lf 15906709733) (lf 15906709733))) (node (node (lf 918820095555379332) (lf 3244383) (lf 8781532981377116962864) (lf 918820095555379332)) (node (lf 3154468903) (lf 105557411594280) (lf 3154468903) (lf 3154468903)) (node (lf 121509793800333) (lf 8633995063081749282874) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803273) (lf 13154295876) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 117108525670533) (lf 116557292929064) (lf 122060286967896) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 1080980466318344232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 8855464081656258527296) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129856913457) (lf 7010483400919983849484) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143888187405) (lf 14362001419) (lf 18143888187405) (lf 18143888187405)) (node (lf 869299194036617376) (lf 954873077803057196) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1810637) (lf 9150593979034708475980) (lf 1810637) (lf 1810637)) (node (lf 1121531562716496056) (lf 828759098526138390) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1597587) (lf 3408169) (lf 909828290939273254) (lf 1597587)) (node (lf 30239724199971) (lf 7896107269240841109532) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933166964745) (lf 8855355989767643299894) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407277777095) (lf 128658296356966) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695919) (lf 3441003) (lf 12752191550) (lf 1695919)) (node (lf 26941189365801) (lf 963870381587218472) (lf 26941189365801) (lf 26941189365801)) (node (lf 14966972619) (lf 8634085135074296856634) (lf 14966972619) (lf 14966972619)) (node (lf 131407411962027) (lf 82472499068936) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 118209782210711) (lf 131950455947308) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576050203) (lf 1053967664244621352) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348809) (lf 9150503904843137646664) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153054011731804336) (lf 1044936278015803404) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 990879889489084556) (lf 16107044875) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235342531) (lf 13690830892) (lf 15235342531) (lf 15235342531)) (node (lf 123710025162911) (lf 8412679184486756958292) (lf 123710025162911) (lf 123710025162911)) (node (lf 17249018081) (lf 8191210135125922136086) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 127554489745446) (lf 13221666949)) (node (lf 1333122667527872550) (lf 7896161312436369653788) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 1044953874296258756) (lf 8412724203990356328502) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9076870068535266164902) (lf 882782501033508876) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1204243) (lf 3424633) (lf 14899675230) (lf 1204243)) (node (lf 1532083) (lf 918839882200645672) (lf 1532083) (lf 1532083)) (node (lf 1728659) (lf 8265042170506912530496) (lf 1728659) (lf 1728659)) (node (lf 7315693645) (lf 7010555456314998652936) (lf 7315693645) (lf 7315693645))) (node (node (lf 14563844233) (lf 12482723851) (lf 14563844233) (lf 14563844233)) (node (lf 4094124061) (lf 900819985864507436) (lf 4094124061) (lf 4094124061)) (node (lf 123709622493385) (lf 8634085142770878251080) (lf 123709622493385) (lf 123709622493385)) (node (lf 1728691) (lf 7969714097152671875092) (lf 1728691) (lf 1728691))) (node (node (lf 12819112095) (lf 10469310492) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311491) (lf 1035951066443415596) (lf 125907840311491) (lf 125907840311491)) (node (lf 9445746397716005191840) (lf 8634112170965712289876) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3482023) (lf 828755800259641370) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9731907717) (lf 3227975) (lf 8560262121186212380714) (lf 9731907717)) (node (lf 26941055131661) (lf 8634085118581622439964) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772278987) (lf 7822284280641524072506) (lf 15772278987) (lf 15772278987)) (node (lf 66527500738633) (lf 855780694478536752) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1243008891726479364) (lf 105562176487435) (lf 108864805060676) (lf 1243008891726479364)) (node (lf 11437512784544503578662) (lf 1117002666804314152) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 990909030104334484) (lf 8412670166292385923136) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13503521126143398363182) (lf 118756383326216) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 87421711769747) (lf 1080976068271767563) (lf 87421711769747) (lf 87421711769747)) (node (lf 864796144299262110) (lf 1053944574500093996) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14966939803) (lf 131954818023496) (lf 14966939803) (lf 14966939803)) (node (lf 16577781943) (lf 6125012669280108625942) (lf 16577781943) (lf 16577781943))) (node (node (lf 12953329823) (lf 7379517370382741323804) (lf 12953329823) (lf 12953329823)) (node (lf 8412670172895966150788) (lf 16107044908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007363) (lf 125358687682646) (lf 15504007363) (lf 15504007363)) (node (lf 3244303) (lf 91270202834976) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548875) (lf 3473693) (lf 8560262115688654241824) (lf 548875)) (node (lf 11476983971) (lf 7527136358968959959068) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 7896107283534492270646) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 136354475212896) (lf 1892455) (lf 1892455))) (node (node (lf 139275) (lf 3490145) (lf 8781541988576371720240) (lf 139275)) (node (lf 7449600047) (lf 117653515894824) (lf 7449600047) (lf 7449600047)) (node (lf 1062962225558880396) (lf 7896161328929044070458) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1117024664621465800) (lf 14496522328) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10256632915856606773254) (lf 125351036780555) (lf 130856782774366) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 1035945568885194792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 8855473088855513284672) (lf 135804653068487) (lf 135804653068487)) (node (lf 1657386792527921200) (lf 828753600296828940) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 51129505521677) (lf 15033171979) (lf 51129505521677) (lf 51129505521677)) (node (lf 1153027619828400288) (lf 1053952271081603116) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101304989) (lf 9150611993433217990732) (lf 15101304989) (lf 15101304989)) (node (lf 1007725) (lf 7969786155846221561878) (lf 1007725) (lf 1007725)))) (node (node (node (lf 1409359877) (lf 3195179) (lf 1044936279760633894) (lf 1409359877)) (node (lf 100617059360931) (lf 8855337961075482624028) (lf 100617059360931) (lf 100617059360931)) (node (lf 57729259970569) (lf 8265096208204882935862) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608413863) (lf 9150666053121420951658) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214731789) (lf 3285391) (lf 1071961177267748926) (lf 2214731789)) (node (lf 35737416572945) (lf 1053942375476805672) (lf 35737416572945) (lf 35737416572945)) (node (lf 16040845519) (lf 8634103149472806371386) (lf 16040845519) (lf 16040845519)) (node (lf 1071986469458690218) (lf 84671522357256) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 12416376981) (lf 918834384642424843) (lf 12416376981) (lf 12416376981)) (node (lf 94905178115550791936065562) (lf 1053968763756265512) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769429) (lf 8412670170690432434248) (lf 66526963769429) (lf 66526963769429)) (node (lf 974931) (lf 107761535320076) (lf 974931) (lf 974931))) (node (node (lf 2214846491) (lf 819740897712603164) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 1035944469373550636) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 117661971955796) (lf 1843297) (lf 1843297)) (node (lf 17248821441) (lf 111060741341206) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 188423) (lf 3309887) (lf 12349423658) (lf 188423)) (node (lf 58827831877675) (lf 8634031075386093895708) (lf 58827831877675) (lf 58827831877675)) (node (lf 1044953874296258696) (lf 123157516910646) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66527500755045) (lf 1044912087619141644) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5570256915) (lf 3539321) (lf 1071975470918910040) (lf 5570256915)) (node (lf 12282388643) (lf 1026926274868150312) (lf 12282388643) (lf 12282388643)) (node (lf 51133264076869) (lf 9150485886046581620800) (lf 51133264076869) (lf 51133264076869)) (node (lf 15906726117) (lf 909828288926007304) (lf 15906726117) (lf 15906726117))) (node (node (lf 14564139169) (lf 963875882433953856) (lf 14564139169) (lf 14564139169)) (node (lf 1564735) (lf 1026920777309929516) (lf 1564735) (lf 1564735)) (node (lf 16711885013) (lf 8634103157169387765832) (lf 16711885013) (lf 16711885013)) (node (lf 958549) (lf 96766955749396) (lf 958549) (lf 958549))) (node (node (lf 14966579355) (lf 900805692213264412) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342661) (lf 15033172012) (lf 112713432342661) (lf 112713432342661)) (node (lf 1859683) (lf 9150639019429028773972) (lf 1859683) (lf 1859683)) (node (lf 3178761) (lf 882806692369694746) (lf 3178761) (lf 3178761)))) (node (node (node (lf 221195) (lf 3162443) (lf 909828291610361904) (lf 221195)) (node (lf 59926672416781) (lf 8634103132980131954716) (lf 59926672416781) (lf 59926672416781)) (node (lf 42336231399437) (lf 8486367067296275890234) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642281) (lf 11812167728) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10537312403) (lf 819740903148535836) (lf 127556503011396) (lf 10537312403)) (node (lf 101717107957927) (lf 1008918473160097832) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232775720983) (lf 116561118134336) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507192090799) (lf 8560262102494514708488) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10537361555) (lf 963886877550231636) (lf 10537361555) (lf 10537361555)) (node (lf 35738356162593) (lf 900825483422728236) (lf 35738356162593) (lf 35738356162593)) (node (lf 122060556288154) (lf 8634031101774372962380) (lf 122060556288154) (lf 122060556288154)) (node (lf 13872496543863466164312) (lf 8559982887014198624278) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12953329821) (lf 8264961085922410414108) (lf 12953329821) (lf 12953329821)) (node (lf 56629748359235) (lf 7822257256844736544822) (lf 56629748359235) (lf 56629748359235)) (node (lf 1876069) (lf 8855491115348650704982) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 828759099197227040) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3244321) (lf 7010555472807673069606) (lf 1106053)) (node (lf 15235113123) (lf 8412580074508629049372) (lf 15235113123) (lf 15235113123)) (node (lf 8486466154191170060422) (lf 8855337975369133785142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61029808136231) (lf 126459138850916) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302673) (lf 3424613) (lf 127555160834096) (lf 1302673)) (node (lf 16040468655) (lf 128649974349864) (lf 16040468655) (lf 16040468655)) (node (lf 1695823) (lf 8855392020763685584954) (lf 1695823) (lf 1695823)) (node (lf 61030076604459) (lf 828739306377019400) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10671546515) (lf 1105960) (lf 10671546515) (lf 10671546515)) (node (lf 12953526455) (lf 14362001448) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571222) (lf 128655746220096) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507192074417) (lf 7453250294686092181516) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 85837127663781805736230924) (lf 1053968765702455398) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5570617411) (lf 954875276826345516) (lf 5570617411) (lf 5570617411)) (node (lf 1826911) (lf 126457528238156) (lf 1826911) (lf 1826911)) (node (lf 892989) (lf 882806692101259286) (lf 892989) (lf 892989)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 8191210143922015158310) (lf 9463472261)) (node (lf 1035923583015338118) (lf 7896125283639350624284) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 8855392018564662329398) (lf 110514274869385) (lf 110514274869385)) (node (lf 135805726941383) (lf 675616918174089228) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288604689) (lf 3457393) (lf 13289062470) (lf 3288604689)) (node (lf 105564995960976) (lf 864793387331960872) (lf 105564995960976) (lf 105564995960976)) (node (lf 14430150867) (lf 9150620990736868098106) (lf 14430150867) (lf 14430150867)) (node (lf 1941613) (lf 828753600028393480) (lf 1941613) (lf 1941613))) (node (node (lf 14563942551) (lf 1026920777309929483) (lf 14563942551) (lf 14563942551)) (node (lf 105015911211163) (lf 1080992560946429992) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441764553) (lf 116561655005256) (lf 119311441764553) (lf 119311441764553)) (node (lf 811091) (lf 82473304375316) (lf 811091) (lf 811091))) (node (node (lf 2080595991) (lf 918820090991149084) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 14227767340) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600517664) (lf 8855446078252865290324) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3219847) (lf 130851950936086) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1237127) (lf 3440961) (lf 104465013653546) (lf 1237127)) (node (lf 102816082649251) (lf 8265105201110486532124) (lf 102816082649251) (lf 102816082649251)) (node (lf 12175328513094792527882) (lf 8855473083357955145782) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129454243913) (lf 747685507328426016) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14161191059) (lf 3391869) (lf 108864402407486) (lf 14161191059)) (node (lf 1515699) (lf 1116998268757737512) (lf 1515699) (lf 1515699)) (node (lf 102762974726246480931749908) (lf 8412634137495366893632) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 15906676941) (lf 1044936277747367944) (lf 15906676941) (lf 15906676941))) (node (node (lf 972878685320429716) (lf 963880280480464968) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115691405487) (lf 864793387331960876) (lf 106115691405487) (lf 106115691405487)) (node (lf 16711885001) (lf 8634112164368642523208) (lf 16711885001) (lf 16711885001)) (node (lf 8121147447) (lf 8560145015501272629268) (lf 8121147447) (lf 8121147447))) (node (node (lf 1318945) (lf 1008892084880769052) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 15301640236) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778806307) (lf 136353669906516) (lf 6778806307) (lf 6778806307)) (node (lf 3293449) (lf 8191210137324945391642) (lf 3293449) (lf 3293449)))) (node (node (node (lf 42334217805837) (lf 3490125) (lf 1044936280431722544) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 126454307012636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124504285601153092) (lf 105565599039546) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 136904835916005) (lf 1071953476190060592) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 117108525670547) (lf 1026906486007955484) (lf 118760544075846) (lf 117108525670547)) (node (lf 105015642841255) (lf 1080976068271767592) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610110882003) (lf 8412724209487914467392) (lf 122610110882003) (lf 122610110882003)) (node (lf 131407411994799) (lf 828744804203675660) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12550660251) (lf 1117009264881107028) (lf 12550660251) (lf 12550660251)) (node (lf 1441187618913386528) (lf 1008911876090232876) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510321749) (lf 8265105227498765598796) (lf 6510321749) (lf 6510321749)) (node (lf 141303956300009) (lf 87970996813846) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 123708011454621) (lf 9150404801462079504412) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687883331) (lf 102266795671606) (lf 56630687883331) (lf 56630687883331)) (node (lf 59930430971973) (lf 136353804124246) (lf 59930430971973) (lf 59930430971973)) (node (lf 3211543) (lf 12349341728) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 8560081975002093977638) (lf 1204359)) (node (lf 1368103) (lf 9150449837458353291292) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 7896125297933001785398) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777123) (lf 9150666049822886068324) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433735) (lf 3359079) (lf 8781695110963702595632) (lf 1433735)) (node (lf 12819226791) (lf 837769590141796392) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 8855401027962940342330) (lf 6375989319) (lf 6375989319)) (node (lf 109412288176132714901618730) (lf 5682272789415183171592) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 14429708439) (lf 109960223064108) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 1080987063388209192) (lf 16711688377) (lf 16711688377)) (node (lf 1777753) (lf 7822338331533634011208) (lf 1777753) (lf 1777753)) (node (lf 1153054011731837160) (lf 855785093665898508) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 121506572230797) (lf 1080992560946429963) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161584323) (lf 1035940071326973996) (lf 14161584323) (lf 14161584323)) (node (lf 15101321431) (lf 9150666036628746534988) (lf 15101321431) (lf 15101321431)) (node (lf 2105565) (lf 999900282413105174) (lf 2105565) (lf 2105565)))) (node (node (node (lf 10000375941) (lf 3522861) (lf 7969885243834116915238) (lf 10000375941)) (node (lf 26940786663433) (lf 8633995046589074866204) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906181) (lf 8412679167994082541622) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266394310) (lf 792710508083281932) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10805715081) (lf 3506547) (lf 1071965575314260038) (lf 10805715081)) (node (lf 1080969475564880016) (lf 1053944574500093992) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1761491) (lf 131953878499386) (lf 1761491) (lf 1761491)) (node (lf 7315742765) (lf 828755799051681800) (lf 7315742765) (lf 7315742765))) (node (node (lf 10805747849) (lf 12214255627) (lf 10805747849) (lf 10805747849)) (node (lf 104466155389082) (lf 16107044904) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101272279) (lf 8855401035659521736776) (lf 15101272279) (lf 15101272279)) (node (lf 2023635) (lf 6125039689778361270292) (lf 2023635) (lf 2023635))) (node (node (lf 6375596055) (lf 1035913683047612444) (lf 6375596055) (lf 6375596055)) (node (lf 112713432342723) (lf 1080981565829988396) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025179297) (lf 8634103163766457532500) (lf 123710025179297) (lf 123710025179297)) (node (lf 3285391) (lf 7010483408616565243930) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740061023700435124228) (lf 3547567) (lf 108863060230186) (lf 9740061023700435124228)) (node (lf 128654538793122) (lf 9150548916650155622428) (lf 128654538793122) (lf 128654538793122)) (node (lf 129206375243971) (lf 131953610063926) (lf 129206375243971) (lf 129206375243971)) (node (lf 57731273269289) (lf 1044926381270302758) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 12013756563) (lf 3506557) (lf 122058542137406) (lf 12013756563)) (node (lf 1499191) (lf 1026930672914726952) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 9150503900445091135552) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856929871) (lf 8560145008904202862600) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1269787) (lf 13422362635) (lf 1269787) (lf 1269787)) (node (lf 105015911309487) (lf 963872580610506796) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832787611) (lf 8855491107652069310536) (lf 14832787611) (lf 14832787611)) (node (lf 16712130791) (lf 127553281785876) (lf 16712130791) (lf 16712130791))) (node (node (lf 10625756967207516225552) (lf 1080949679992438812) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670172896167502018) (lf 1080992560946429996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772459235) (lf 9150593984532266614870) (lf 15772459235) (lf 15772459235)) (node (lf 3260685) (lf 118757591285786) (lf 3260685) (lf 3260685)))) (node (node (node (lf 112709673787525) (lf 3473749) (lf 8191210149419573297200) (lf 112709673787525)) (node (lf 3288719403) (lf 131951865233436) (lf 3288719403) (lf 3288719403)) (node (lf 121509793849541) (lf 7822338323837052616762) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835915977) (lf 127555697811560) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1220741) (lf 10469212171) (lf 8560262136579375169606) (lf 1220741)) (node (lf 135802505322663) (lf 1008922871206674472) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653084887) (lf 9150593972437638709312) (lf 135804653084887) (lf 135804653084887)) (node (lf 1080995317913600174) (lf 7010456379322219577356) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 18143888236565) (lf 1035945571099918422) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 1080969471201902636) (lf 106115288670369) (lf 106115288670369)) (node (lf 6241820701) (lf 117661435084876) (lf 6241820701) (lf 6241820701)) (node (lf 136904835801273) (lf 91269531746326) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 123708011454609) (lf 7822257242551085383708) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768159698950) (lf 7896071254737473241142) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134604257418382426180) (lf 125359358771296) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3326231) (lf 104464342564896) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 548869) (lf 3293467) (lf 118757993938976) (lf 548869)) (node (lf 1400995) (lf 9150422815860589019164) (lf 1400995) (lf 1400995)) (node (lf 127007486189767) (lf 105565330604086) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241477) (lf 9150639026026098540640) (lf 15638241477) (lf 15638241477))) (node (node (lf 112159850864772) (lf 3318163) (lf 108863462883376) (lf 112159850864772)) (node (lf 4228243499) (lf 109955994976296) (lf 4228243499) (lf 4228243499)) (node (lf 130305886822541) (lf 8855355991966666555450) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117024664621465828) (lf 13154345028) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14295474325) (lf 117656804573224) (lf 127557845188696) (lf 14295474325)) (node (lf 9076653869361651925142) (lf 1117009263874179112) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976631495) (lf 9150611986836148224064) (lf 122609976631495) (lf 122609976631495)) (node (lf 1657386792662171752) (lf 87970325725196) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 33537319477269) (lf 1080987063388209163) (lf 33537319477269) (lf 33537319477269)) (node (lf 1153027620231119024) (lf 1008916274136809516) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1810589) (lf 123158993305676) (lf 1810589) (lf 1810589)) (node (lf 1153058409375531192) (lf 7010555464011580047382) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 1597603) (lf 3424553) (lf 12349390886) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 8265042150715703230492) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259986953) (lf 9150503894947532996662) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407277777063) (lf 9150666050922397696102) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 927837191354318982) (lf 3506539) (lf 972881985465417790) (lf 927837191354318982)) (node (lf 35737416605737) (lf 1008906378532012072) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040714443) (lf 8855446063959214129210) (lf 16040714443) (lf 16040714443)) (node (lf 131407411765419) (lf 5903651732698609958920) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7896026205551422750854) (lf 131948911886347) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 94905178124558541550665770) (lf 1080989262411497512) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526963769431) (lf 112163608428616) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153054011597586608) (lf 1071957875780075532) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 990878240020267148) (lf 16644104312) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161633475) (lf 963886874261880876) (lf 14161633475) (lf 14161633475)) (node (lf 14967038159) (lf 8634040113371674230868) (lf 14967038159) (lf 14967038159)) (node (lf 17249018049) (lf 8560145016600784257046) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1613957) (lf 3391803) (lf 130853024677926) (lf 1613957)) (node (lf 1333122667058085896) (lf 8265096193911231774748) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 972888033719779464) (lf 8486511180285328752694) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9076870067985174806694) (lf 891789700288266252) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1543675923) (lf 3449251) (lf 15570763880) (lf 1543675923)) (node (lf 1466531) (lf 954868679756480552) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 8412616123096857378880) (lf 1744981) (lf 1744981)) (node (lf 7315693613) (lf 96766150443016) (lf 7315693613) (lf 7315693613))) (node (node (lf 14564139157) (lf 900825487650652224) (lf 14564139157) (lf 14564139157)) (node (lf 4362575917) (lf 918834384642424876) (lf 4362575917) (lf 4362575917)) (node (lf 136904298930389) (lf 9150593976835685220424) (lf 136904298930389) (lf 136904298930389)) (node (lf 135255098540210) (lf 8560036929110215540756) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14966595743) (lf 819740897712635932) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182403) (lf 1053965465221333036) (lf 125908377182403) (lf 125908377182403)) (node (lf 1153045214564941984) (lf 8855473099850629562452) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3514795) (lf 8560054946807259938842) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13490069641) (lf 3260743) (lf 855785096081817648) (lf 13490069641)) (node (lf 59926672416811) (lf 8855446047466539712540) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772246211) (lf 7896071256936496496698) (lf 15772246211) (lf 15772246211)) (node (lf 66527500738601) (lf 891809491497566256) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10182981046450943836164) (lf 117656804573195) (lf 7969885260326791331908) (lf 10182981046450943836164)) (node (lf 11437512784544503578646) (lf 13422362664) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990910679573102740) (lf 8486457142587358347328) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 13503516619794991923246) (lf 122054918258696) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 102815008792731) (lf 1117004866834595916) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144030826654) (lf 1080966172666970156) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14161633435) (lf 136352864600136) (lf 14161633435) (lf 14161633435)) (node (lf 16577650871) (lf 828747003898052630) (lf 16577650871) (lf 16577650871))) (node (node (lf 15100813471) (lf 7527091322972686172188) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172896167501956) (lf 16643981356) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007331) (lf 8634112172065223917654) (lf 15504007331) (lf 15504007331)) (node (lf 3260687) (lf 8191102054232423186464) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286739) (lf 3490077) (lf 828755801064947750) (lf 286739)) (node (lf 12013854883) (lf 7822284264148849655836) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 8265042165009354391606) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029942616135) (lf 8634112179761805312100) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647215) (lf 3514795) (lf 111062486171696) (lf 647215)) (node (lf 11879702699) (lf 123151745122344) (lf 11879702699) (lf 11879702699)) (node (lf 1062970472097464460) (lf 8265096210403906191418) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1117024664621449416) (lf 14899175518) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 10256777031044682629126) (lf 126452897726504) (lf 130857453863016) (lf 10256777031044682629126)) (node (lf 12953526455) (lf 1053959967663112232) (lf 12953526455) (lf 12953526455)) (node (lf 135804653068439) (lf 126456722931776) (lf 135804653068439) (lf 135804653068439)) (node (lf 132507192107241) (lf 91268860657676) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85837127663781805736280084) (lf 1035953267681312868) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1597507) (lf 1080973869248479276) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 125358016593996) (lf 14832804045) (lf 14832804045)) (node (lf 1007709) (lf 8191147084731138834454) (lf 1007709) (lf 1007709)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 1071957877524906022) (lf 4630585349)) (node (lf 127005875298467) (lf 9150485866255372320796) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745161) (lf 8412670160794827784246) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407143526599) (lf 131957099724906) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473613) (lf 3342703) (lf 13154844740) (lf 3288473613)) (node (lf 62126769446953) (lf 1080963973643681832) (lf 62126769446953) (lf 62126769446953)) (node (lf 1071978770998051014) (lf 8855464078357723643962) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1071986469458493610) (lf 6125039683181291503624) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14563860629) (lf 954863185621057590) (lf 14563860629) (lf 14563860629)) (node (lf 94905178124557991190806554) (lf 1080990361923141672) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526426865737) (lf 8634031099575349706824) (lf 66526426865737) (lf 66526426865737)) (node (lf 974899) (lf 108861046964236) (lf 974899) (lf 974899))) (node (node (lf 2214846487) (lf 837755296490520604) (lf 2214846487) (lf 2214846487)) (node (lf 42336097181763) (lf 1053958868151468076) (lf 42336097181763) (lf 42336097181763)) (node (lf 53332690018337) (lf 8412724220483030745172) (lf 53332690018337) (lf 53332690018337)) (node (lf 1157561459784024256) (lf 118757322850326) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 319495) (lf 3350935) (lf 972878685991010346) (lf 319495)) (node (lf 90067113590792198824411146) (lf 8855392004271011168284) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044953874296242312) (lf 8634103147273783115830) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 57731273498697) (lf 1071933685383413772) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10134659219) (lf 3187075) (lf 1071978769453793374) (lf 10134659219)) (node (lf 12282388627) (lf 1035933474257109032) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 109964048269376) (lf 48933972254741) (lf 48933972254741)) (node (lf 15906726093) (lf 12349145096) (lf 15906726093) (lf 15906726093))) (node (node (lf 14564139145) (lf 1116998269764829248) (lf 14564139145) (lf 14564139145)) (node (lf 35738356244535) (lf 1080963973643681836) (lf 35738356244535) (lf 35738356244535)) (node (lf 136904298930377) (lf 8855464086054305038408) (lf 136904298930377) (lf 136904298930377)) (node (lf 2023543) (lf 8781442893991406600212) (lf 2023543) (lf 2023543))) (node (node (lf 12819095703) (lf 918820090991181852) (lf 12819095703) (lf 12819095703)) (node (lf 125908377215173) (lf 1053967664244621356) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913040483) (lf 128657088397396) (lf 6913040483) (lf 6913040483)) (node (lf 3211529) (lf 12349292570) (lf 3211529) (lf 3211529)))) (node (node (node (lf 352267) (lf 3195211) (lf 12349472816) (lf 352267)) (node (lf 11068316686594672508940) (lf 8855464061865049227292) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 59928551710733) (lf 8633941019886220738618) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129453998121) (lf 972874284790382640) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1220755) (lf 954848891969896476) (lf 130855037943876) (lf 1220755)) (node (lf 105015777091751) (lf 1026932871938015272) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 8265105220901695832128) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192058063) (lf 828743704692031500) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12550643867) (lf 1008922873824018516) (lf 12550643867) (lf 12550643867)) (node (lf 35738221944865) (lf 918839882200645676) (lf 35738221944865) (lf 35738221944865)) (node (lf 120960373571738) (lf 8855392030659290234956) (lf 120960373571738) (lf 120960373571738)) (node (lf 1693419988264583272) (lf 6125039690877872898070) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 15100813469) (lf 8412535038512355262492) (lf 15100813469) (lf 15100813469)) (node (lf 47834058006599) (lf 8264979114614571089974) (lf 47834058006599) (lf 47834058006599)) (node (lf 59930430972003) (lf 9150639020528540401750) (lf 59930430972003) (lf 59930430972003)) (node (lf 3227925) (lf 96767761055776) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204357) (lf 3277089) (lf 96768163708966) (lf 1204357)) (node (lf 1876131) (lf 8486367050803601473564) (lf 1876131) (lf 1876131)) (node (lf 8486466157489772093574) (lf 9150485880549023481910) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798918) (lf 8855491123045232099428) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1433745) (lf 3457381) (lf 130853695766576) (lf 1433745)) (node (lf 11745452199) (lf 131948911886376) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 9150539925943575281722) (lf 5302214727) (lf 5302214727)) (node (lf 109412288176133265261609034) (lf 76974940848136) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 12282159251) (lf 327691) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184567) (lf 1026943867054456872) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076770979996205891734) (lf 9150666030031676768320) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303419363505) (lf 828759097855049740) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88521223397525) (lf 1117019160485757030) (lf 88521223397525) (lf 88521223397525)) (node (lf 6644359235) (lf 963882476215304236) (lf 6644359235) (lf 6644359235)) (node (lf 53332690001999) (lf 8855491109851092566092) (lf 53332690001999) (lf 53332690001999)) (node (lf 761917) (lf 891813891356016662) (lf 761917) (lf 761917)))) (node (node (node (lf 10000343173) (lf 3440941) (lf 8560145025396877279270) (lf 10000343173)) (node (lf 1035927981061849222) (lf 8265060165114212745244) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906183) (lf 9150539923744552026166) (lf 128107668906183) (lf 128107668906183)) (node (lf 135805726941351) (lf 693631316683603980) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9731940489) (lf 3482023) (lf 972886383511928902) (lf 9731940489)) (node (lf 131954281685166) (lf 918836583665713192) (lf 131954281685166) (lf 131954281685166)) (node (lf 1745107) (lf 126456320278586) (lf 1745107) (lf 1745107)) (node (lf 7584194667) (lf 7010510420318724866056) (lf 7584194667) (lf 7584194667))) (node (node (lf 12416376969) (lf 1080963973643681803) (lf 12416376969) (lf 12416376969)) (node (lf 102816351084699) (lf 1117021358502264872) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384981) (lf 8265105225299742343240) (lf 14564384981) (lf 14564384981)) (node (lf 811059) (lf 828747003763834900) (lf 811059) (lf 811059))) (node (node (lf 4228112411) (lf 954848888546983964) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 1008923970718318636) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401323098144) (lf 9150593983432754987092) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3227907) (lf 8560262110191096102934) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1368199) (lf 3473729) (lf 8191210146121038413866) (lf 1368199)) (node (lf 129205167055019) (lf 8412679153700431380508) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893214411) (lf 126456051843126) (lf 13893214411) (lf 13893214411)) (node (lf 62129454243881) (lf 10738425888) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10403111059) (lf 3416479) (lf 7969885257028256448574) (lf 10403111059)) (node (lf 1466517) (lf 12885426216) (lf 1466517) (lf 1466517)) (node (lf 102762974726248130400518164) (lf 8486421113790339317824) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1080994218402152652) (lf 1071957875511640072) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 972878684649324680) (lf 1008916276754251848) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115691405471) (lf 900822184887795756) (lf 106115691405471) (lf 106115691405471)) (node (lf 9150593986187843240136) (lf 8855473093253559795784) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 7986798679) (lf 107762072190996) (lf 7986798679) (lf 7986798679))) (node (node (lf 53330676293661) (lf 1026906483658686492) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289221) (lf 1053968763756265516) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181492323) (lf 8412724221582542372950) (lf 7181492323) (lf 7181492323)) (node (lf 3178765) (lf 8560145018799807512602) (lf 3178765) (lf 3178765)))) (node (node (node (lf 80999653353768227677749252) (lf 3539277) (lf 1071957878195994672) (lf 80999653353768227677749252)) (node (lf 11068532865973856059404) (lf 8855491083462813499420) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12249124504285601153036) (lf 7822320309438543102010) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 128108608659657) (lf 107764488560708) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14295408787) (lf 1080949679992307723) (lf 122059079008326) (lf 14295408787)) (node (lf 105015642841239) (lf 1117004865827602472) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441748167) (lf 8486511185782886891584) (lf 119311441748167) (lf 119311441748167)) (node (lf 1080995317913796814) (lf 82472767504396) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12550627475) (lf 14228185172) (lf 12550627475) (lf 12550627475)) (node (lf 106115691389105) (lf 1026926274868150316) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321741) (lf 8412679180088710447180) (lf 6510321741) (lf 6510321741)) (node (lf 136905775456473) (lf 8560009908611962896406) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12953329809) (lf 100066027552796) (lf 12953329809) (lf 12953329809)) (node (lf 98530627489893313900199942) (lf 7379562420672666271798) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280644) (lf 8486529217773582450784) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227927) (lf 972878685319921696) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 8781442903887011250214) (lf 1335431)) (node (lf 30239321546787) (lf 105563585773596) (lf 30239321546787) (lf 30239321546787)) (node (lf 57729259987013) (lf 8265060179407863906358) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608643271) (lf 131956697071716) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695879) (lf 3457383) (lf 882809992917844030) (lf 1695879)) (node (lf 16040452263) (lf 864791188308672552) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 9150548933142830039098) (lf 7449731143) (lf 7449731143)) (node (lf 131407546245323) (lf 5903633718300100444168) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14429905047) (lf 112155286667275) (lf 14429905047) (lf 14429905047)) (node (lf 2039993) (lf 1117015860944044072) (lf 2039993) (lf 2039993)) (node (lf 53332287348821) (lf 8265060189303468556360) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445818464107210014896) (lf 882806691430170636) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 88521223348365) (lf 15704580202) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 1053954470104891436) (lf 15235326147) (lf 15235326147)) (node (lf 15101321423) (lf 131955086458956) (lf 15101321423) (lf 15101321423)) (node (lf 1941725) (lf 1071957876451164182) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1155205) (lf 3359031) (lf 8560181054193896308774) (lf 1155205)) (node (lf 57727649128487) (lf 8855355975473992138780) (lf 57727649128487) (lf 57727649128487)) (node (lf 119310502109321) (lf 8855401025763917086774) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266394278) (lf 792710508485935116) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456905) (lf 3252619) (lf 13557497930) (lf 11879456905)) (node (lf 131954281685136) (lf 1080966172666970152) (lf 131954281685136) (lf 131954281685136)) (node (lf 14430134467) (lf 136351925076026) (lf 14430134467) (lf 14430134467)) (node (lf 7584194661) (lf 93467615510536) (lf 7584194661) (lf 7584194661))) (node (node (lf 12416458901) (lf 954865384644313146) (lf 12416458901) (lf 12416458901)) (node (lf 102816283967642) (lf 16643981352) (lf 102816283967642) (lf 102816283967642)) (node (lf 136903762043081) (lf 9150548940839411433544) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023603) (lf 828750302298767380) (lf 2023603) (lf 2023603))) (node (node (lf 6375858207) (lf 1053928081825529884) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853827) (lf 1117010363385823276) (lf 117111478853827) (lf 117111478853827)) (node (lf 141302345490593) (lf 8855464092651374805076) (lf 141302345490593) (lf 141302345490593)) (node (lf 3318163) (lf 87971265249306) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 3195205) (lf 8560199070791429079082) (lf 9740205138888510980100)) (node (lf 128655344124075) (lf 117658213859356) (lf 128655344124075) (lf 128655344124075)) (node (lf 15772262603) (lf 136351656640566) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642341) (lf 101166881873968) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14161240211) (lf 3539325) (lf 127556100358206) (lf 14161240211)) (node (lf 30239992635415) (lf 1035937872303685672) (lf 30239992635415) (lf 30239992635415)) (node (lf 990910679573217476) (lf 112163071557696) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 62129856929839) (lf 107761266884616) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 85231410240267290920763402) (lf 954875280248963148) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7084410014100092207262) (lf 1008908577555300396) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832722075) (lf 9150639012831959007304) (lf 14832722075) (lf 14832722075)) (node (lf 16712130775) (lf 130851816718356) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805829789) (lf 1116978477548273692) (lf 10805829789) (lf 10805829789)) (node (lf 7822338331541218279556) (lf 1117021358502264876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789635) (lf 123159664394326) (lf 15369789635) (lf 15369789635)) (node (lf 3293453) (lf 828753601639006240) (lf 3293453) (lf 3293453)))) (node (node (node (lf 112710479126669) (lf 3490133) (lf 8560145030894435418160) (lf 112710479126669)) (node (lf 3288719399) (lf 136349911810076) (lf 3288719399) (lf 3288719399)) (node (lf 130305886871749) (lf 8265060181606887161914) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803301) (lf 127555697860712) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14295408773) (lf 9060057128) (lf 122059347443786) (lf 14295408773)) (node (lf 135802505322647) (lf 1026937269984591912) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610110881943) (lf 123158187999296) (lf 122610110881943) (lf 122610110881943)) (node (lf 1080995317645164718) (lf 7969687071156861091852) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 18143888236557) (lf 1080981567373705302) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695665) (lf 1116998268757737516) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241755165) (lf 8412724216084984234060) (lf 6241755165) (lf 6241755165)) (node (lf 1153058410315186392) (lf 8560036930209727168534) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 8265006124671624773776) (lf 8264979100320919928860) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 113812943986883) (lf 8265006136212335362102) (lf 113812943986883) (lf 113812943986883)) (node (lf 13134604257418583777348) (lf 8634112177562782056544) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3162395) (lf 107762877497376) (lf 3162395) (lf 3162395)))))))
set_option maxRecDepth 524288 in
private def p39446 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x81410d52938812145a948c29b0e014a3e029803900d14a3609b830ca51715442e55289817e029a3f8c8ad0fe1498636d8b3c90df21843e6486590ba216c1ba48639002218a3f3d26103b91f9643188d110dd1f8614780a6812302443f3810e800f02443f087e5119e22fc3e6886500be001c1fb528780ae0a440535285840e0982941c6db14e920be3e8882ea503012c087527f864a31d290fc2a905562b5a903c7e1012122ee08384e49043235c45d87388fbf1f7c4104227816208f413f82268fab0c44183422780961f544438821044e003c00292068fab012c3ea87fb243d4836048920d03b949f63fb8802a42f004c04892170f6520ce4438832a4f70a54380486b909e21aa3f1c7e3012149e614a871ca4ef1fb40725275a4b20dd2939d23b03b149c63e887daa4df032c086424f864a093a8fbc05723ed49b61498364a4d701bc1275269848a499e41488c8a4cb0d1c1538374a4c70a4415a484791ae211a930c7f71029497e41987df910e1f7a92ec0bb056948c605d9230a4b707ec2e55259918a215292bc291046549563b792538f32230c46b88d4905322dc41452518a3604d4288524f870e04fc1c5524d825a492e09483888f8f1f1c43f51f7852247da924d1950b6921461578370908b21144708850918b231c462524781c60b6a43cc8d710f1491607c82da8f970dc43e58844a487072c1b452418c9a44ea91fc38d033f02e40cf47ed8fda23443e747e9816e1fa291ec09523f5207645f881ca47720543e8c8bf0fa148ce027823d246548e602680910fce044a91bc8e1108948d60518368a46700b402e47d991a21f6289fc7390f3244fc45c5231807e020a917c81b105b2344416522d83ea0e32911c04f244548ae02080868fd300d404147c190d602443e087e8a4531f94048522781220fe43f29225917e2192911c203045148861c984f107f9487e02e800302190bbe14e805705de47da901c7e701211ef63de80908fef22fc3fb47e78fee22fc3f247bd8f7a1f9a0cfc19f23f51fce46787f28f6b01343da51fd80ba201604891fd0f991fe645688048f7b1ef43fc810c9033480c40c521d836a043290dc13d05b548664678818900323444004263840e098a430c8cf10c1485e46887e2a42b0de41b252139022076a908c0b5241f0764048920da3fa2042905c36905260e32904c09505691ed606580910fc61ed44008160903f1fe4456881ea40f043402e92058fe6480e46787cca4030764072881323ff23443f647bf8f7e2082451c8d711451ee63ed87b90fde03928fec8cf0fc147ee01e8082a3f3015c14e91f7840a08ca8fac3130f0122d602b829d040a08d23e2c70906c71f1445a436186c602841b051f381460d928ccc767062a047c1668306908714c433591988f930f242c784de84231f24421420f841e08443a351f18cfa1dfa3e3c7c7119521464288372a3df047c18451ed8ea219643b651eb83d606a28d8d1b110891f0e46287c310aa0dc28f4c2c305b5479e0e991cf06c947963b083130f05478e3b087a7062e1e0a8d7c7a3235d47863cb8372a3bf047c28b51dda2d600a23e5c7cb10a1476e1578bd0a3b3081c01f821aa3af03e48e551d5896a47028e9c37305ce4746428883f91c220fa8e7c0a50b5547360e98366a3970b148e4c31f05b5471e1a481d706e5471607d81a2a38712d429b91c18b2203ec27051bf897a14dc2c1810109c146f6162810105b51dc63a48770a37716143d051b98ebe150c8dbc7a7236b0c743c1487b918e21ea8d9c043043546c647088c0a35f19e43bf51ad81820ad2441c8e1110546ae19d833d05a209728d4c2b30562029a387c70f0f41469e2c9807f03e606928d2c215053609728d1c29904b546863cc88d90f8622542fc519f852e09728cec6cf2337161422f8488a3331db48cbc5b3232b2314463888aa327182c3cf84dea3231d3429084b309a1463e00b802507bd46361048207067d462e19d833f2313081c8c3c29904b946168038423200546068c08ee4a3071e943c351819dd2108c770517f8f4a1ea4347517d80b2104c3b18410a2f7219c8bcc8ad0ff145de02c84a322eb104c8b9c61f0c521d1a8b8c09f005145be3a585ff22db1e6444a88c711b145ae104820b0e8d144e3b1851300b2128c209516980b2128c208516780b21dfc3ae875f0831459625680a6a2c7162c24751618e761d0428a515f8f4e1e1a8aec75d0f09456e1ce839f05ae1d1a8acc58b0925455e049809b03fd45562a78786a2a70af48a8c0a103fd453e34786890eba1d1a8a6c053017e01a28a5c0c106fa0af28a4c2950dfd146628c873d0a25451e25f84c1228545163cc837111aa235c42951438432085c01451418b261e8289fc8e111a5097e14d825ea27b083412d513b8e921dbc2fc91399186224e46b8892a26f09c489ac799107222dc46d51338b161e82898c7a5063244be2a98782a25b1d0439e86430c7a0a7c1194ddba25a36d42918ddaa25b149c2968da8a2571d243aa8770a25333ac1a38bb0a24f0d241a58b7ca24b286c1a389dca24712e425d8028a2431af459a511f8d860aac386511d8f160b041a78341064d446e106829704754466360857708e9331688c85270a52331288cccc30a6233ba88bd117181a14c461d51178a4e14a4607511585561b0c1385113844609123b6c7490ed9) (q (ReplayFast.packedGroup 6 0x1b2c3d05381895a1bfa9bfc3a108254df644a88a4a6f71b4439343e78f461e821eec3dd00360f9a9bcc8bd06c61c329bbc04109024dd61cd83dea6e721fc46c53718f4a1e829b7c583096e13829b6c45f25f14c5635c9314a6d721e444985f70e6a13429b4c3ad23394d9e25b84e4a6cb1a04305536382de069a9b0c87111114d7e08f87670a354d763b38306a6b70f3c9acc4b509c54d5e1e784e6a6ab1ea42e553538e82182c023839d07bd4d4625a84e0a69f1d9c08f8306a69b1774355534b8b0a117c2b453498b0e4d029a3c8890b654d161d684dea6871d9c08f85370a294d060b7856aa67f0f3c8c9533d90f6134a99dc29906c94ce63d587a0a66f22244458879118a134c3968770a66b1b0423b5333820a1392998c5e10bbe00a298ec5792639228645088d2a4b312dc2b441f3a4b20dca0f1c1f303c6029a997c8c522554cb6155827490ef21dc41e8276a6571a7c3d05329828e068a993c7990e521dc2992d2530ed94c8e1628338a643081c12e531f80e201ac23b531580e201bc98a531d80da01ac98dc3492633075c0c85317918a1dc298ac5d10d35490e3d687a0901b0a6419a9242845321cc406400ba452002c11453138172029a963c5850add3f561cc843108213e960ec92c700ed3dae7b581b51f493dae7b58f69037a3f527b5c1bb036e06fc7b54fa5837206dc7d25311837e06f47c3507da0fa06ec7c7530f815602cc78c435185020db41a8530d8bc61aaa985c58d03514c26017842107f221be437805ea60f169c25e8568a60b072406b8178a607178c37e45c98aa2170e2e4879d0b854c0606e82c502f14bfe8af918303fd13e609392f702b613e42b4527386da06c493952fd83760b84086482f816608f41428203105d4bee30383e107ca10f42c184e0a5f312f42c0859d0ad14bde09384ff02b5065e06881c1032e05e297ac21b058e0b6a95fc6cd257d4bce0bc80df0ad1110e01c844300d14bc60e985aaa54717ac95150f3a1fe1274879462f8c5e18d43a352ef8b221e82976c593010d20661d283a30e8d0186213861300c2206411452eb91c20f7a1bfc37f0f414ba614980c106f20ad2973c2b90f560e22972c4a9083110ce2198412a5c701540e780a6a5c31c6c3d052df8d9e1ac28e8d1d106e1484e3f99212a5bb177430552db852a0ad296cc2950e2a0ae296bc325036e057a96ac36506ce0b2c19f52d386ae029a968c6d3228145960e99164a59f14d425a87c8a59b0e441fb52cb8dd6029a964c0cf024d4b1e3ec8812a58b23841f152c38af61e62960c4ad255145961509164a57f177435852bd8d961ac291dd23b03b54aee2548410a5731ffc0b052b78c021d1a955d2ab01c9004e8bc8012a56b025c04a8364a5670c3c1b452b187320f7a957c02707c14ab68b5821aa5571fcc3f552a985421bfa93ec10f24fa0582953c7f100254a5e1cc8418905f0994015882e91af142c46b528189560e64209522185420d92903c6cf0f4145de8b685fca2eb181c1f151538fd603923dcc7b900ed449e1cc83e2905f0944417805ca24b1e6442d8372a22b162c0ff48e1873e0e743a348df807e121c04348dd85420d9a46dc7a30f0d0c2e43a88d886070c0c39f830a8f6b06e43da48d780b245d2289c5130a2923561d09176849f01bc12748d189324882467c6492301231e0609152917f06bc94b48b7835e4a02113c1af044d0176025805c80c3012c030405f8096017a031c04b00c51a763c4869c8d371e2434d46998f121a6234bc7890d2d17ee3a585fa8bfb1d2c2fe415f80da057a128c06f04a10586036816082c701b40b143f980a20fe203bc06b00ed0fde02883f687fb01441fe43fb80a20fea115c04f045508a6027822882270134089410f809a043a088c04d02210436026810c88a701c4229407980d601e226bc74d09ad13563a684d489a71d34269425380de094a22ac07108a91dbe3a4876e864f1e2c193432f8f160cba196c78b06590cae3c5832a86531e2c19447738e921dca268c74d09a122be8939124915b0d1c88a45ff8e9617fa2fbc74b0bed17e63a585f89083231c4204827918e209a44ac8c71129223e46b88d490e3235c438483591ae20d2404c8d710111ede45f87b68fdf22fc3f7486d919e481a3d8c8cf0f612176467886c90b7217442d484b90ba212a41ec85d107920ae42e882a911b223c446487f911e21fa43ac88f10e9203e447880e913f22dc44f4873916e21ca44bc8b7112d1eee47087ba91432384450489d91c22272427c84f115d205e45688168f6723443d9485f91a2217a3ccc8df0f31236646e879891ab23543cc48d391a61e6245ec8db0f3122e646c87988e7322f439c47bb91721ce2009c7bb00251ede3db80128f671ecc00947b18f62004a939c0b1009649ca90ec0cb009a487292bc05724ad08ce02b82328477015c11d423780ae08da11ac057046908e602b823888270164209412780aa049a034c05300d1105602c8414882f016420b441180b210428d7c75d235d45a61d09168a29b00e48a6511b80ae446a952c6d50f4149ce939805ca54717a401452a18f5e1e8241cc8b7107148ce0599232a53f1eb4899477f8ebe1dfa937c1b7009e0b84937529d8c0e0f8220cc0590831221e2d584bd0add2136443884ca5371e741c3529982560b6a3ffc8cf0ffd4a5e063810ca52b) (ReplayFast.packedGroup 6 0x10942139106a4470a149114395872a0b64a4954cf8b160f7aa66c09d01260af2a5fcee308da3a5a952c021002a0f8c36a83dea473008400a83e3254a0f7a8bcc147296d3a6e02c805720750e5e87a842f21f10e5602c8f5910ce109c7ae94bf10cd0b8e30a828b245248941fe8011072e0e5491c82e305be1db43dd88c090cf014c74d400990ce48948bc92290012043aa65c41f1dbd53262e886b90bf1531e3a0873b0a2d253e47c81d7129d1c3e389870ea98b014c0a38ecea987027404987190571191602c8f588c83191439d8640a983163c9a854bf802a007c2108f57297b181c10d49039226240c3b98577232d52ee0d78fb8a3fb00ac8fe54b980b252de85a94b5884242baa59d175218d52c602c90b4a95f13a42ab54ad88be1aaa901c2e10512480aa55c021002a1b4c36883e09177164445d5175804200548ba54a98b061e82a53c6d30d9611a2473c0910a6e239aa52c5750b69528e0ea815090bf1b4430543bb805e017c1dd885f0f9d528636385fea93f027c04d85aa92ff06bc436497d92fe19e44be497192e2241218bc761062e5112a4ec4b309a1526e3b08313291152661578374a6130e449845497813e026c02c8055292a16aa4b8c971044624ba981c31f2606525c862497d92fa24c41118906a92f027c04d805900aa16ac3af9495897a145aa49c0531d9d42e685c8615219d4c0e981877d013e026c2a194918b564312981c31f2606026c04f85430b561554a499490a607027c04e805900ae1d743c086430c8a1e8c981549392b626641f98982a923016485c548f8b0e52360b781a2a917161c3d0548980ae01541618308a90f016402b94858bb6190a1a8c1b106a1474e0da81b723a5497e2c381a890670e4420e83f6900f006c01080272246138a3eec4ab0825093e31687e482bf026404b8700801f083c1194005864a0994002815f0006003c92f4005900e1fe441987dd049e001403b548381064504043548180de01b475f83351d59497e13e925ea8ff0ea43a34725850a08aa390c7210f361c92a3ec19b271d51ee2c28457260d51e60da80cb02fa49f2a3bc0b700d151d60f98772a8e7129c35183a908d151c602a805303f6054aa37c8c3112617daa36c7510ed951ae25a94698ece1d1aa30c6c528c1518e2e885f69e6f047c3b38f3728c5519e2c685c6a8cb0c448f45463897a15a49bf851aa8c30ecc33285f6a8bf1afc2ba852b0cc20ed49b544cb8e6a132c2fe54578696515aa2ec45f092150fe2ed943ea8b721d444c54598c16011c9ba54578d9201d4a2ac8bd10e611ea34bc6db0bae1a5aa29c3c107a600a2a28c6c7068e0a9c13c544f8a924dbaa26c0410115512e2aa8688a04b403c8128695205d5126111902ca88f1d74a22c7a70f01510e7c2901305c2419aa20c7490a6215e4a1052078b161eb4903543f8cee182a82dc24d20b550f607184d2a8771d743c054398e8a0b6a9e2d3c50b6914ee29d9408a86f15242e5543583f60e32a19c1fb07111ce639c943190fe1342a17c57b284150b643f87389e7f1b443d04f378a821452777cf3f1e6e05fc777542ba66e16d2a14c54509bd509e3aa913aa84b1d8c94954238b1214cc9a85421a62e22e2a0ec7492839507e2e885f8a83b494ca0dc66d0edd505e25b856ea49b18743a347c58f8a22f2450c8bd112e17da34cc24d11421a6210ac78b068608527a0c79d24993bf63c582149de33bc477e4f058eaa505a778cef11e82060c78254198f5a496a77ecefd1f79505e1738771282b08444665413a29a0e32a08c2030f61503e43f88cb225550360f68388a8171f1c26954098ebe1e0aa03c36311794cf699e88b8a80b4dcc26854038e921db44618f399126223c39885f89dfb3ce40c28efc9de305f40bf8ef09e13060c7845401852e083411a525781824ffc10292570eca0a4415a837905860b6c0948306a7ff0a443f253fd95fe2ba41d98ada842b1af412688d3246e0c9a109c213042a1d1a9fdc747042a0cfa3f2c205046911563f284548b7b16f42d54433873210ca9fcc0c106fa0ad29fbc58527214fd60e5833502f14fce06093f1838a029a9f7c0c127db071c05353eb8956105a9f4c28f27cf081c12d53cb838a4f2a9f2c6bf27494f8e2e8913aa7c344e43b753df868e0dca9eec4bf0a1a0e943a353cd80aa4f329a0c4bd26814f6e2e885fca7b3011c96253d78e924f56895834724a54f4e1a382ab22894f4638493cf86c62322437c86f07ed1fb607287ed00bd4f3602c8518a4bf099403b925f24d54f2e149835ea7930a4c15a53c785260d9a9e2c88d11b14f0e14c80a6a7831b3c35653bf8856133c02f87ed01cd02460268090a77b011c01453bb8bca4ee63b28746a76f026404b86fc8c1f127c30783f8a76b029404c8235003201a20e4c1c901ae049a9d9c4a9082d4dfe251937ea40706bc9018110a763072c19a829906bd4ebe19a91a2845315fc1a5807508f608a40c953ad869a092c19c53ab86ca0ccc96a42bf8176021a15bc2bf012e0ada9d4c35305960ce29d3c29306d1460e2a99182a74b173c2fc53a38966147c26953a1913a22429cfc31f07114e7618f9244a7371e9c3d053998b121e829cbc58909bd4e563b0867f27271e8c3c05391897a15aa9c7c0d102f14e364048888a71712dc3e4538985320d9a9c3c4b709bd4e162a3936ea707))) (q (ReplayFast.packedGroup 6 0x1c54775849f05c61854381877d29960534a5c80c70722530c372867309060ddc278864522f60ff21bbc00b129a14740298ee70b720ddc484890b12060ed42c789048907014c00a806b00e23a5c7718483057d0dde1ca82bb00920dda372c2bb00160e543eb894d05c60534a5c805300921854474890f1dbe0dde1458615093e0e4401994f511561b92171c05700a63ae210fc09d01260ae202ec90701cd002e15d842708420e54016894d0fae0534063841b013e026c02b881305c60ddc05888f30016411481c821f00ba530c80b8eff200614dc3f587f30c8a16ac821421f8842015c81c802d018e106c3e687cf0fe621748ff88b7222a0fac1f7846b0902114c820400b8092002c21084270126087c87688df29ca4252005c1af0162031c919823d04fe1f343e887f3243222dc1f983ef0015087e0d780b10842031c024821f29864204919823d04fe1f343e888e324521fcc1f788b6843f02c420d802d018e024c0248021002a400c46f86070fd61fc4a6683e10fe61f4c240805d2466423c038821e91e7106c2108427005a031c02b88f31e5a3c3c79890030fe21f4ca6192331e3123ce213842100ae23cc82294e1207123ce0c2806b016200b4063804911e60174955821f835e02c401680c7117e22dc110821f07d60fbc90b4907898e155a479c185005a031c93b43778842109c7ff94e120110b8e1ca82bb0fae253440984270842053420d82e31ffe402426d917485c70aec213894d072a031c20d82e309b612141bb8645116e4c0ca574377804200541ef846b005a1fd43ec94ef22ea3cc2171c5850ae6161c4a687d70576108421390ed0efa3a147438057207206bc058851d072a024c0248015010a3cb4035818511e623e43b988cb111a16cc24e84f12406000c17190d321020ddc87748138b0215242d6841b0842109c0a6890706363eac40994c321d9204e20d8427013a008400a83df08d6530c8048813030a49747984813835e02c4016809d03b6204c92e87d929de3cc27d5d09522ea4202483c549084e108420d89071dff015c11e904522ea40e2483c0b30a92109c210802d018e106c02e87cd0fe6191448390ed221625fe9528efe920f02cc016805d0f9e47fc3e6853d08420534063841b00ae012480188e3120e40e47ff83ef04fe25fa77fc5bb0f4125f60c2817d1dfd253615d894d084a108487590e9072a038c20d936f22e9253615d839501c6014c74d841d09de3b7c4a68fab12f614c44be4fab8836008400a94ab1f5525f6a5887d6929b0aec74d841d00a63b7c02b8eb921d20e5427787d701c6106c04e94cf296e52f43d285cb29b651c418c894d12fa241c38182af22963b1aa6dd42322e952f6a67805301c6016402a898102a61464a1185bf247152de15d8e9b072a13bc071852f29d152c618f8980a957016402a85192982165498194e70a5614bc4c44e9b80a63b9242cc3750b6e223442c47d780a63a6c76747b7806201ac06381af29de02b43ed87d70fee1edc4368225021912160108015090a53e274dc2bb084e016400a801f296e52f4863486780aa055a322c1bd09e2043a15dc2bb2961165e07181568577165ca6e80590576421c4338645072a3a6ca6e51158126008400a808507be05eca7d4e9b80b23a6c1cb4faba6de0f7a74dcfab018e00b420d8e9b24661f3c8ff9003a2ea131c0744fab80b201547d54867829a165a322c59729ba01640a6900286fb0aac1a383748577219c1be841b013a016432282bb1e5f439421690f88577027404994ab0575219e02c8f2f10ce053420d80590042005494e9003a1ea10ac8724f2f86fa205ca66805910cf05341cb48178136024c2c991148b2f165c02c90028b2f016402a8f2f102e165c0d78faa8b2f53741ca80b1005a106c02c805700aa40ec7d59087018e48cc11e827f0f9a219c3f985ad116e536c87a88e30b2d53ee26380e6902f0e54071805500a6054404e809306360ad22cbc1af018e02c401680490f9a1f3c3e987f310da47fc40b88b701ce076c27484c70b5a165c98185569e5f0e540498059002a05ec0c280831e5d53e626d83dea9ef161424754f58fee031c45f821f0f6d49c69389232a9df0614a7754f38126005404147b380de080c3d954f1806253be0568078a9db1d9c18654eb8332054aa74c51d00b201549b7896d0a3216542ce930329cf25bc2988974a99f008400a8589299d537602980591dc1536e27685250a524c0c4c454b980a63acaa59c05900a63b84a658ee88c8b1c648a543958c8a0e5291dc05900ae1d8c3214f5780aa014c7524867a4760172322cf5710ce536c32251798bb6182a87ec8c90ee5219e43394b89eaf108443390fd00b245e47ab4867a96643f40a38866a987530ca664867a9ba219c21394e11eb953361bf92e1299953961bf94e3813a024c15a54e1802a007ca5e54df829a06a2a6ec05929ba3d621bbc3770e2a5332a6ed4b329b7051c87e54d9849a4472a6bc7c70ee552ce87e94b309ba3d42a59c053083652c47678427296553563a98770a303075c2db50fda1fa0b648c054d3813a026c3d68366800702cc11e827f10da02443e6800300b9524e278823d120d460602c88671eb210947ad50fd80b2524c85a8425218543a602c805329a24602873d0fd21ce10bc87450fd885610b487e50f18842109c21290f0a9a3) (q (ReplayFast.packedGroup 6 0x455634083cb0891452e1ec8492a27b0c5418151158d7e1e62885c2af26f143c6461876ca1d30a6c39050e78a4a369a869c1d70b6e4e340c74d3f8a5614b428f8d3ea183149ca10400585020012847c57f28ad420602392faa0fb074497b406184820182003c033000d114e058845285d71274175427f8c9a09fa79bc4bd1e6d410e32d944884531b2411444f38ea613ca820c4272995405e87890e6837306e40b150098b0a5172801c29327e516f60e385bc9f834c4483e4fad8d824c7a7d5c7a90e4d3ea6369872691a301444684fa58b1250a2742c5871d093d5e05d83509e5b00c4a774f198d724f6a34bc6b70d2d3c3e32593e49e13074c46e4eff8aea4e8a77bc58726813bae3d291549dcf1b349a6453b8f4a14ea771c0f928c93afe01a94769d5b1a948d24ea5852e44f24bec97d010e006400d825d014a11a2742c16f0ad925fe0b7856b0e8a0cfa4bec09701320974013846892f712b44b7c29b014d25362a285c0921f23143b7490b83ea519a484c2050465241e89a8274920b0b2c18249038a6a137a479c545096e4e5a475c5410a3121be32886c7274903a61488238800f133c0744001800e0004006886e91d3081411b48e7919651b2472c7430c85238e38693cf0ee5237e3a28308919f0b1419d48bfa592056a392c2030e4922de86090d10d2a4142455c8ab116e1b0435f8d88916f22ac70b86c51b2d22ae35b86bb0d72362a436cbaf0d86372a279c523096613ca42ec97d1e123f02426c58909c11d5e3ab87531c5520ce06085c28fa319843e848138ece1d9420a48119ab61b6c6b047fb8eca176c31e47e38fc6194c3368ade8fc72b9432b8d58872f0e5c46747d99dd20e5ea6883968faf1f446a8866d15b91f46337866b16511f061db83b515b11ef64e789d7076e27423dbc20704351ece25b856a8df307349c746f78e8e2384372c5e7005118762ba852d280513d63d5872289b70cfc1b444878c4a1f72242c20d233d114e0da921324390ff63d1831f0f010fbe36785e908ba1aaa1f5c1cf06cd0e5637b80a50df10dde148823486a3010404142eb80da014427581b90f8220ca15dc6c50bed09fe3a885cf28de1dba0ecc1d912de149c4b641d98a5a148c4bd40e78126005497680828017015415d800b01ce3d5c2128fae81cf002c3eb80e700aa05347ba40e780aa002c3eb82bb072a015c0ec802d084e09fc23582eb01ce3df47d98ef7298653bc9388f8a81cf163c20d805501ce45d47d942eb84fe106c175848501cd0bae235842700aa015c0738f7d1f66121c24094cd1f5a3e2c24b839324661f3442e845284ff106c213805500420054073929d1f6508962c981a883b3014c00580551d49039e02a8f5708423ea2047c58f09c9012635f8706801725341ca87d70576002c0ec82eb009101763e1877280930534063841b00ae014c0248021002a09fc03580311dc63ae47598497072606bc0c280ad011e11ac1ef84c70a921534073805d0fd61fcc3d88225117d023e018806b018e06bc056808f29dd09fe20d814d018e015c0298ee31d723acc74b8497072606bc242827f1d8e0d4408787fd10d60ff430994c31dd10d4602984e909e23b9ca4f84850a9225fa13fc41b090a06bc0298ee3092e01c402b8eb9018e012405a827f05c61ef427484f105ba0b847738ed9293e1524a69923885d70764005894d0fae05341ca80c70576038c20d809300ae014c010801505d60f7c26384db1d723acc0d783771d8e0d4413f80b51d2e02140d185651dce127427888e686ef0bac00a841b03b200841f0809f08d225341ef86cd09b6002c3eb809d00a60dfc1bb925d1d2d0dde00a841b03b20084175894d07be131c00587d7029a0aec1ca805306a300c40638eb3035e061407387eb0fe61ffc32281611dce159475642eb929a076400587d7029a0e5406382bb00ae014c024846b09020bac1bb8eb91d6606bc0c280ad29e2023e3ed87d90fee0d44087808f07d61eda1bbc00b00a63a5a175c05300d63a5a171c1af016a02420ecc2bb00160b8c02983771d8e09fc4a687d7029a52e405a81af072a031c02482eb07de13d437281d902f60614a798e9689eb014c037806d11ca3afc75687ab062a20341c543ef85c609fc05a809d0136014c1b5836d1db20fbca40836487df014c76f8033072206bc17180c700920d448ff87b31d7e187407243518fea0fbc3f142eb8576002c02983771d8e25343eb839509ea0b8c13f814d297202d40d780c70136014c00e82eb25fa0b843fd87f7109a20541a881d9064605ec0be81791d590bae0298edf00660e44a59814d29720b8c76c831b035e031c029804911ca1b940ee81d90b5a18741758ebf0f661f8a27ac05300160ddc15d8ec7296625343eb814d2972027c04e836b06da13d424f849d092e3bac76c8ee71dc60bac2dd85b926561bf227ac05300160ddc15d8ec7129a1f5c1ca814d29720db4171827f016a52cc3be81af018e106c02980491dbe3b641c8803309ea1b943f187b31d7e18740ed85ad00b91876029801d02f605f49fa8eac89eb23ac15788e280bb031c048886d09d21fac02e42eb80a6027c04e809b093e12747758ee727022374311861d05d616ac27a87468dcb205440887f710da0fbe1f7810e86ef0ddc10f4483815a3e921bbc05300163b7c15d805300160e543eb894d2966) (ReplayFast.packedGroup 6 0xd34b05c24b264558261578b6cac0f214c9325605868e223ab01c2c52c030c6c92255ff85521c22afec4bf0e8d57ee33682a911c557e61a688ce8f8b0aac3e255f7862647a2afacccf068e2e4a190c32122bd57ce18c8784a7130cfc9c4833aabe30abc38455ef85561c22994c14d265157b62bd8d82abd71b6c70155e585565792af4c2050c85579e1478338abcb0aa456555e3872a41daaf0c7891c61577e2528468abbb0ec48c855db8f12223aaecc5db29b556260ae9588a6cb1b449b255d18ec65742aebc29f04655756204844cab4b081cad255d3862a4d3aa6dc40929b54f6e3a993daaba3102432155cf8a560ec4268847510e621f28cbd1970ee15736ae686c90d762ebaae6cd6d0d7a2e52ae5c1a3034e02e404354ed823e53b2ae4cb930cb22f6aae3c019004e0f7aae2c72d28094ee62ed93b8ab87570c35d86bd1731570e6c086c9178d239e43f88e690db21b435b86bd1761452e2c986d50102452aae0cdb90a6234d2adfc2a904e156f6625852b182d4a7615383709b5730b42978c0e9a7f115c2444d37894a16aa694cd371a7e34a46d54da38aea4a726a3d5ad067134de6d18d371a8d368e6d18db70a5234aa69bc5230a5e34daaddc4110c81351e6a385211bb936ae6d585251a6556e63aa875118ad56de3a49420ab6b1e6c30555b3838a068aad8c0bb057156bead6833aa1bb43742d78ffcab5b0b441698028ab5707ac0d480b702a556a63aa875317f9569e052809905714c9e4669326ab4b0a3c12e4ead86723ab43a355a387aa0e6c23455a186421e1aaced59d0d76567e35e8ba4ab3b2f843648d9aab03560435e86b717c9365e6cb86bb0d7a1adc5d05583ab061af435b8be2ab37566c35d86bd1745566e5ef86c91b31566633a8784ab2f1af435b8b4eab2b164407d854b09cd564e1a983151209564635b86bd1791563e321863f2b1b12ac20851ab8142074c8d553e58daa4f92ac5c8ad1072215c1b8558983aa068aac3c55522b95616447885306e911de03a8476ab0738b43618bdeab0338bc3618be0aafb1d148c54d97aafa365c3648bdcaaff15e42bb8a3caafb1b043618b9eaaf755ec32f866b1a9955ee70b86651ab955deabb86c30d7e2f3aabcc75518b555de70b86c717b955d644d85f8aae729b436389daa1a715e486955718eca179c3a3556f890a0ce2ab3c7410e7a559aab6c58f010255ae1eb8492a30f0cfc8c3833aaad30b2ca355567845e191a992c7492649108e214842321c955969248770aac70eb42725561875a54eaaafc667138944e689c876caabb160c25b84df26de0e6c02283e0a63301d498c4cfd99fa15e450e555b8da2176c339860aaab3337c03a8b80aaaf1d8c3a355558d721af44eb55298d7254a2aa9c2cb06ba0ce2aa8c54b09c1552eaa585770af228e2aa7d54f19a615fc509554f8aee15e4506554d8afe26eaaa5cd7f0afe2982aa4d5491b0e15fc53555498aee15e452155478b0612dcaa2c0472a87010c2725541854e4512a9fc6bb0d7235aaa9ec2cb0ec21d1a3e1c7c30edd54ee35c93e128c554e6363888eaa6f0ed4a9ad463286350c444c513f8466191a2f8c5f1227d54ce29583b509a154c644a8854aa5f0edc9b5552d8f461a143c3552b8a5a3112a94c6bd16ed549e3af8746aa4b129c38e55238b161702a90c6852a3f15543c344d789ae2262a8ec57513d9227644e88c0a483173c3a89240a4f349e4393527ba4f61c9aa8dc2cb2a331d94184477f8a861dfaa8bc5670e8d50163a69404aa2b02ec39055138ece047c28a55118cf21e02a87c76308121442a86c67b0e39516e3ac874b0c9a495223cc47928b617f2a6ec75129b9542e01f808aaa1307ec2e2497f8b0e25faa3fc3a728fd541e33986410e421fec8fb55058a4614b46eb55038d7253eaa80c07508f153fe1518726a9fb0b2c1a9833a9b13362436386c5173d36265e786c91b1153ee35e86bb173535a689a8276946f01d446c887508f128ce51b8d69146615dc5234d698af215fc6b44a378af615d42be8a36a9f329442bf8d70a9eb33442bf8a0ea9e7075c892546d8c9a51b2a78c6bb0d72363226bc87f09ad53be3a98cf2a9d319ec32054e783ae49d2a72c4a70e45538626281770ad55376326876ea6e74dcc26b54db8ec618f2a69c2cb277553461d084a308d129562918a54a99f148c6ec54cd8f12174435c91a0a9970a8439154c382521462a5ec75d0c8d52e63388659164552de3b18646a967028c1b351958b6a46543b654b18cbe19846af53338b1e0f5c99954af869e45d2a55c00b12b525660058958928f002c4a350c18ea64302a4fc1cb06c9520625f8028a4eb49d43b854778cce2ce2a38c1df014d519e3b18510a69b1e242eb875110424d32a2ec4d528af21fc44c544987520e6c3055429898200a29fac65b16094fce335876ca7cb0f2ca1f53db8a4650829d1c65f0e114e0625386fca69b230c3b75341911e230c3b9531f8cea176c98f419583ae06528bcc67522f14cae3af853f0a214c7e3ae863ca62307949cf4d298a4e14c469452fb80520b4c3ecc4c10e8d0e5e1cb87d8a5ef4dac46152a58f52171a94ec52d09ad22fe45f8158a4ef1ae49f152718b6e46543b952398db6372290cc3b52321485e323863f0cfa1042909c0470925480e295851f1a7546961e68492a33f075c8bac1f32255)))) (q (q (ReplayFast.packedGroup 6 0x24c10b96e4ab47450cb859700a0ff53ac33980412e6216441ea83c709ba13649158093013202ec39086e92b46572cb8d802304121bdc83f971eae671d9481b8746ae6353ac2ed86730aae1d8cb9880bb056a1bc4148863eae6353ac2ab87630bb619cc91d8041042e3b8c39086f10466190c1cc84f72e5f5c2c3a354eb8da2181ca75972b8f525c46393927924b95c0607982daa9d75c4402086070c06085cb9593772e1e4afcb808ebf2e5e02ec15a8087013a02941e2970b0052104c07983972e5a34a4260811929d60382b97d7110082181c30182172e564ddcb8792bf2e023afc390815f010e0f143ee83972b825cb669a95f51ac2356c5738d491ace15d43c486bd0ea2196c992572b808216441ea83c7020e48acae580932e3705b401457018082085c2ab970101760ad4043809d0b260f14b8580292e364912b80c0410c0e4ddc30182172e1e4afc36887210e4e057c3ce8087078a4ddc02094ab00525c04b835729869e32eab93c6c904f15c966ad865b15cd5c8e1cc970aa7ab1d24ace8cbb17ea32ac3c496f727a95c865598ac3069e2b5ab87c6d104c25c3c773571f896e5b52b8ec30901b61d1ab8cd5e11bea38c425986bd28095c4e718824d197d5c460208ebf2e2602ec04382b50b260f1404e80a508265c64b85914301e60b6cb88971b82da4ca2b8cc0412e2602ec04386d10e364502b8bc7670fb15c4e02086d10c0e1c9c3ce971326ee0e6c240922b0126041c8a1816d2b955c5635882072e1d5c4e30386d10e4e1ea43ce872100823afc48e82170c065c3c0af808707aa0f148a187dd2e025c1c2ab9711872e2e4aae4d5c917cd5c3e35886ed04b55c360798028ae0305b4b80570b858e0b24014570996d62f345f38b812b3a1e2c1a096f728431d24adc9420a06f0b3481b534d8e924d32b83c4bd2da941fe25b9702a06f0b3c0144edda0fe3b7411e90369203002c4805705853e08d2b81c5870ade05a42d584ad0e415c06256888701421c02001c04f0005515671895e11baa515465f56ff8aee16dab7ec65b1671059601480a703be05940d156fb8d76334ab7cc3412649515635d874d06825152b7bc5750aee35cab7ac34f068245d2b79c9770a3e260a816ced520ea08f481656f182ca0682b73c76709820b3c3a356e58b22448c01480f509c15706b7396e52b815b46b688caaaddf359c1d88dd4addb333c66f83b119d947be3b391eeadd7047c18156e98e8a0c129afd35f0aad56f6ade8c36adcf359c6ea852b1c195b96297852d1a915b8e853907106da3fda000c05100015b8661c8c99223a33b2069c0d301aa1d1ab6fc59129be1382b6ec1eb00d15b6e0e385aaa8e307aca3856d9838a0d92b64d6c92026090476156d78fc62b8c6ab865b1ac55b562c38568ada70c6418256d198f6322cb638c98ad9f269c48a865b13315b363be90ae9cd739ac9bc45a5898a15aa092c5a5024a146ab65c7530ea237aab64c23f04863ad2a17c7490a4650bab63c3b10a5643aa969c35525a55b162c69242ad871ea4b4cc58d2d315b0600a802100a601641f28446ad7f07bc2e456bd83aa172aa46c58d03de03e4a4656bb998214a467056b98ec618fab5bc0f9034601a4b5ac1c902a55ace9909322ad631d5462e56af8392068a48ec00b12395ab60b7856ead57025c04a8366ad530e6420a56a78cca199c32f8ae2ad4b07bc2e156a3ab721db2b30c67b0a725982b50c7650c7d5a7e3c48dcead3b199c569568f876e5a3ab4dc55126a95a660f785caa357059c8d556978aa2113ab4ad63704f15a4e3d4858d0f4147c63ae91f0ad230ed43309534a3e31e942a791f0ad1f0ed4692568d8b221382b45c52d1b855a263a98de4ad0f3424b42c34717a95a0e35e8bd49b4b149c6d250c18e9243029d6d3ad06e15a063d591a9071959fe28e912aacfb1d8c3a386e58bca1b92b3dc5231bbd59e6ab88028acef05bc19d5675890a1902b39c667164159c61e184e4acdf011c1f0966d804e086a37bc7630ded599e2e886b92ccd43f687e85f8974f149c2968ba6ac9f1ae4b2754278d7217443339426acd7199c58a56698a6a4d42b33c667227559963338a9aa2a71ec48a9566386ce0a8414e8640acc31024222565f8da6124ab2ec83510a5596e25f85e52aad596625f93baacaf1b1c35c8bdeacab1eac96847c38cbe0aac3e150fd912e43f2b26d64d0ee5594e3268667163149ce11e9272aca31b1c35c8baeac9f1db4b26c8c3283f224ca0f556f876e0ed468f482b913620ac8894905859655bc482564b862619f48ae4225820602041125649912a3c3aaf5d5eb1c15461e1699186ac7b164cb1e5647876a35caa88c7a30ec20c4ca88564580864a52b20c2af2c81590e29f8784ac83198c3845577aaee1adcb1fc6bd0d722f42b1ec6d307cd4fee9fd9186ac771e248b69462ac7309dcb1bc83d113558d61558906ac3b0aac88f961d06e158ce1119044ac630abc5ee562f8bae1d6436d962d84461862b15c133034554de08381a8a82f16440b79416a6c34d8423a55038a5654da6c4d5031b1158a640c8418a99b1d2ca665627a8ae17fab12c3b72a69588e14f800eac4302642d5561f82de0b148c5561d86c6215ab0dc34d264558661538799228a20f4b0bc34d2c1609c2b0ac2a72225584e25f9142ac2319b415788e2ac1f0aac1548ac6ac1b) (q (ReplayFast.packedGroup 6 0x346c5f38b3f054e359c7068587004238ac32e891d061536165f382a7068e587caf08e31197e1af48a2834f1dc6317a48ec6d109260a9c1e283d92e16537c3039099256645342098396861737542ba874d17ce346c1a38d670da2368448e86c906161e842288db72bc25c644478d852e0d36deba38ee70e2642523ecc7630fb136162ca93468e37177436886730dd25c543568ea52e5911d623a8db70aee35c223ac5750af63612185c5752b9e11d4399830a8def161c01086d124c6416c10c821729565b4407c848f0da2416c9a980210b0e1c6c9318219247652acb0f81a903aa3bb43a182c30c161c8479986f10ded3cceae4970925c21dca776c0210b0e1c6c931905b043206a4b6e961f24761b44a6f918f2ab6182cae485df1e663bb4b5b90171725463e01085870e36498c82d821929be1b449a98217247652acb68961f0c06463c3a394e32e061d8c4a395c91e665c22b7cc15f0e415b46368975328b2177cba8505ba4c6587c91d858700421b4432486730ee6416c30384912b3a5b4416b82c303525c240ea92e0ada348eca5580210c921dcc465888d29be03e43688607092218040d396d101be158ca71d14309865b52970c8cb111a4b84a71505ba47619243b9867324c6587c2c380210da208643038601042e4a14b7c82d7058606a4249905b03aa4b84b8456f9a9be124c324877311962234b0f959d2ea20e9c07c96d1adee19240d481d529c61d1cb68874f0f165be2b7bd6f71b7215ec6c3575188d25d448b852638bba161c01086d12956498cbab860b0432085cb8a975120195d5ea5585870da21e8401087132ead498ea5585870da21774010906504325d643058217201a498c0145759843200842c3906529561b443d085dd0e261ab4773825908ce00a28f5c0f923d55d5eba8971f22855d560e9833aa9bf03e4a6f9244a0cb05ac07981a69e6742647998265250a4192ba7c57516115d2681b9468956f2adc2bd8ab8a5c3233442d88cb111a49949708b20addb15d42db54e399fe4b86b7b85b68e37161c91d80210da25d2495994e325c21e8438d848f2dda1c5caad9507231e0e648a156eda412123c9a9961f25665d3c2ef96d50b2a16acb7695b92e121dc446588cd111a216c07c81a903aa5d5467f926516415d56b7b85b4ae9f538c10c8217290e450a970c6d125c25d3cba9d7530bbe0f143055753a2865d46079816d034d5d3e23485df28b14b8636892e0ae5b1904b5c9168ab935724b96974d8ce2196459945a582da1692a34c4bd28d156eeb5c95baa567029495957498b0e48ec01086d10bba5d1cba591ad056a024c247845d034a5d240d4574b851e0a54356574981a2450aba3c5dd0da21e8438d87172e8b51647735743851e096aba0c0470c155bbe1538248a41302849045613868e520e1a08b6aa7934ad49e452db82be4b6a959c099056948ee3d586d1291543ce16282daa01b0e6c01440e7818e043a010d00d004207b401f87ab0da21e843d5859301ce021c04b8095013202ecb4092b307154036b018020923b5bbc6d04901893243ca010c0211202164408384e5097212eca55914292031b44010900d2d262474ae089009b5736ac298923a928f251cb76491d8da2182c2ee961e920340340b7900d058a233c48081c51dc64e22480c6d1201a587c46782191202256448e4947ae2e584a480c6d1201a587c467834d0c9208643b988cd10b6240448ec91d0e26251ca41491d842e086448e8087128f3b8cb55491d8b260fbcb8681a29203247448089472e7f0d1c94e573d9da241c411e9028a01b1b44b49900cae7703e40ab5737823e47bc9ae962b853a08d29eacd370add4036ae0900d27aa0084aad8587007e5cdc8a1970b01e605b4262962b05b51c061508700ae7312a4209500d80421b442ee860b007e5c5422f8087012e17742c386d1042e1e8412d87130d59089e8068eed21323edc1139048ae6f2474005972cac5758ac0705713ae262f9ab9accbf069e317ab98c51d0a3234a2b95c74926815c562ee86d12e2a3b9a9eac0212ab61b442ef860b0c92161c3d087132e3e5154ae093d4addb0b0ca3453d5804e09849ea905b9a2a2e04b76905b18e9515622d8488a7ab01cc771970927aa38346d096f72dde51529eac3472b724f543c5959d0ee64c9446196f7106a2f34704824d04ed5c7e2338ee6ae231af459c57018b26117424456b78fba1c82a43c587098a05b4a4394ebabbe15baa43c5872daa15ac234816d22e151ae30a930882cb1cfca4395ac804305941e383d500421b44b4980412c3e48ac2ee8093012a0264ad6859102de12dc2b5938928d616aa9bbc6e91dcd05969bb80210da2587c2ee8ee70dd61bb435882c50c0e5c443ce92452c3e096402082d929d60f7c03f94ab02c953ae9bb9263873a5ab291dcc0b181e14b460b507f8d922be2010c6d129d619ccb95804120fe5c0401046f78e7e0b0cb85800f0732190a010d4ab20fe0104a75802107be164c37b85db042e01fc33991432e1603cc91d873d2b1e5adc9318720ad6f164c37886ef02c948ee07982db27725adc0cc813301c11bde2ed867324761d8c8a1970b0fb100869bb907f29d6010475f8021004a0e641e2839d2a0e48ac377809501721bdc2d596d48def1d8c28b86f70a220b5416b82c320f95c6e1a1834718e95c061ea83c72456) (ReplayFast.packedGroup 6 0x160bf80048373234443181b8b07312f42b858378daa182a4ffc7890d7615fc44749fdb06e27fc2ba89fcb06f15e42be8c8eb06b009426192c730675f242b4583199c615e4507582fa2724e1ac16c5790aea2922c15c02902ee56bac14c3370e8d609e3c486b72b6d609687980433015608e1a58579111d60862e0981f8f3e1c72c0ec3b7270d4e8e35f93a2ac6f1b1c13c96370bf9606e15086acb03314e42ce85c0b02f07ec2ab581582de53f2073c1bb01cd604e2e788a0ac771ae4b1d41f38eaa07cac08c1d913015d46ba8871cb01f1bc438f56b99d7e054a186c765061952deb5c94b708121a3ac06c5e30d59602e12c821aac5b1d64b1657bfaf7e03a438f539586264e52c04c3370ac63ab2c03c90f109160163c583412289600e8b494bcb0030a7400757ffa58e1be42b4506586864192b66d6cd21d54dae9b590f0affb1d1c323820f2ff94abe00c92aeaffb0a7417a8232aff700f404557f9868e0dc2bfbc58f07aa137ab8cd71900515d462569750afeb117c7425755839a5d52bbcc2232ef13a7e0da81ad1d3d5fce25b97c0afe312d48efc76723bd3cb60c28031015a01dc3648f2cadcb15242734035806a5b929a1c4b526855fa6a1185890a66011426f5517aa2e0cfa7ddc75528351c6e2f1871a9df75fa47dd8efaafdf034406a856aafdb16442724903896a240abf5c6e926195fa60c28efaadd31cf4b744fc780de01b47e3576589de5d92bf3c75904465dbabf2d11d069e1f2a7a2c58f09cd3cee3a6857d111d3bce7798f3b02fe3d1277dcf0302fa3bea7ddc1831f752c8e59197e516522cec3258b30a79f4f3c3864b23afce5fa4593865316455fa6326865f165d5f9e32d86670cda3842bf2d7e51c3a195c70957e58ca2198c71357e38cd23872bf0c23d1e215f7e16c838cafbb0a8437e57db86360562becc0cb021d5f5e33389c08427084c12d52f383960cd497957d58426468abe9c76b0d1d0a06140920c9ed306c47b457d18726125c1fc57cf8056017abe6c6c30d7e2e22be5c7550ea63032a1bc589286d1f9e00b87e686530b0419457c9839a05e277cc06f00da3be23f3c02507c104360d787e702195f1e81182e1214143763d285ca9377437486d429793da26ec1118a62841b083414b82329b7737dc6dd852d1c255f1625183a108315f0e94a978d85860c3c02182da85d312842d942e58d9a5e32009c2e905ca013400957c188be4b1abdfc29f04715ef696993230fc20e1abddc11f02b15ee6a4e97b78f8e5352b21c75f2c855ed6b8597b5005125362c487a912995ed607782daaa3f0c7c3d1951ea7270c4c9c957b38bca1034321495586220b0c4aa9736a807197c35f874b28061cac39491a0af6304042a584e287531d042b5856f0752577a172c2e505d206ec08757af8b0e0f9abd6c10726dd5eae07c95aaaf53178c31f54e5a9ca1bac35557a7869a087418257a588ce15a2bd1c4c10a2d5e8618791e8af3f0d14447438b8f560e2a9a0c7490afe0d249a0579d808e4032b9bc3112e6d5e6e30a861121755e663608af2af2f38643628d98af2b095cb0f5793838205e290ac1c524295e461078236af1f125c1c983f6a77f00b49df437b86f61e82bc6c5dd0d591ece2c187b2af1740a417090a68f7f1efc115578982de5e1e3a2833aaf0b15dc44757838ece260abc0d0ad0c2a4282bbfc6a708d144f602b805522795df62bb85b2aaa3164407d9550aef7152c9b7577985820b92bbbc42121d95dd61e79364a2db45b415d52498a6249248f655658aea14b4ab253cfa79e1dbabb9c57d26495dc635a93a4a817502c3b6576f85820d3c172576d918621e4a4e576b8eca5222bb4c6d12ecf0f3ca1f498989d207644ba851f13115ab631c9704a6231e9c98849018b2a240238dc6cb0e35518e2c396ac92171eb448553878d72518a804c6cf20113eb62bb8faca0b7160482d45a58b0e16928e9c583270d44c63b091308f6b06b48e9448d80da1ed2004c04d0011122e246879f09155d960d780e6aec700e48ee55398e9654e2bb0c4090a82113279cc74b1e7147160ae91c4aebf224c2ff575d855e4512aeec57b2bb95d6e0809752aeb301141ef5757824e0b2416d57538a9221320f9c1f30edd5d4614a93eeae8f075c2bc85b4a4f749ec38e5735ae6a38b43608d98ae6b1adc35d8d9cae3340dcb8b5709869e0dc2b81c73d0e7e0382b72c0b7010d5b762ef83c70c155b466fa8d670a423752b61c1a103920542b5dc7670a2d57f63a1873b060d573e31b8746ab931b442ee94592e2956f60e98364ab475b640a854e38eca190a6d5cdab2b79537e35d93478aee4302970d7351a35498e0e281a0a47700a40b595aea31f1d9cafe49598432568a4abc8cf038a4e224aac20523dd0c2e16193ba80430c2c28e85870da2463c08393512d2600844ac800b12ae149c4aa518f86161474b6195c106154196126827099875aec291852f1985416e2ce9390a02f01a40a94f3381f6513a776c3f31be90c2e18586d12d250c2ea558021061536de3c58789197500862c381071b6e361401081a907b6085cad1814d2dc936de6c284e50976450a6c2c3c70972139248ec6c90d7a321238dc6e90d591bde36486bd19b10c2e91d858700421bdc4ac8d1b1baa383459f874d0aea3614185955b0dd21c6c10c82171dce4194806430ba476))) (q (ReplayFast.packedGroup 6 0x47f2cafc7630a2d657635c86c716f5656e18897b532b303f48f45957a7621aca89ac34b00ea15fc89a8278b2ab161c0b795cab2a71d2c3a68d2cb2a312f43a3594f8bba0084ca6c3cb26c9652e35886ab05361bfaba8d7510e4d651625b94230a66167497c839b0a2604a42e1562f8cae58baa16c4b3285a3bfa107c30706120a74107594385260ae404a93a684770a7411d5941841a4c8c19f829d03960d9a809d941328a650c5da8a9b063e652c809867d1725404e5ed87030a3a50243d382b712aa2d4c11188e92025652e28f8bc0a69f0d4c165934eb29303e40ad5945976a6514ca148218f160b0441059458a3e2f04ca29947855e2a6aca2d1b91701650e2d69866b28314ac5da593fb16a1d04be0593d8a865022c57d8af0c7d64ee29394d4b273359cc9bcd490a4e35021c5d1a9071564d695192bcb267198432f8d66b2630b0c3a3592f8f564e0ac96c4b30ea6502ac95c7170e221e82bffc4b708be5ffc27258b38bba62d48048207007e62ca9cfc7a7273d64a64fc89cb068227224fcc347068627e2b91c34b06922dd29fec34b068a2da29b9c0592e452bbe3a693728f831f049fe8aeeb24f206420853fda7fa1f041d88adcb24b011496247c18f824ff2c91c0b90111648622f94ad233a53dc3a1991f80824b12bcfc78b2f3d647618d90f2b237073c14e835eb2330d3c66740eb899e03aac8bc1a5007a068ac8ac043007e069ac89c8b90e6217daa40c0d52901168e2d185c2a5234a443808338acf30b0c1859678b223206420a590f95ce199c6a9590d868e09e415582a71679642e26284c3228564263d49382a527150494953618aee4d842db54ad8d9e52b289cd8c30cca44e2c83c02704b6098414d83eeb20b14b499259038bd662d2c80c023002e086ab4ad6950bf163fe3c583452b6d63f636987a9226563ee336941b055e49a2c7cc5550ec21e12965c6ed259563de1db82bab1eb0f5c04758f38e6244eac78c2c306224d3a4a3c2c3128d63be08f853d31ce08bcc7784bf081a145ac77c31131d663a2c76c5e5081a18f2c75c0430072055ac74c02901de5192c73c2c3062247bab8bc2ed045e5c5c9de4fd1a15641441928fd0b1cb1024a4258e38586176c4a3525785860c3c1c3838924ae0c12c70c1f90b914fb625293ecb1bf1e6c1c358dd8e7a1d1418358dbae0a1ab2c6cc4b52fed4d4629b9350946f0d2c3648a369ad30d2c36480750afe35a2c6bc3c91e8963561e784e30e824d92c69c6d905c96346366825928a64b72c67d04905c23edac66c6671615632e29198beb1931cf408397ed318f0eb42ff58bf89660edc2bd84d0b17b1cf43b18ddf317a1d94626874f0ee2233442d80f9317e2f3467f8b21068e499494e81d5069e523c6554d37a69234dca3158c58da6117cbf54d37aeaa34dac61c6650bfd63061a39538b17f1cfcb005673ace637f2c5ec51d0a4647046dc40f3802e03ccae558bba0120f0cc5cc029316f17ac12c98b588be4b7ac59c083012e467412e58b18f3a1e6c24458af8e861cec18253f185424fc2c56c0bb007e021c918859324ba4ce415c5229816a48a2c55c79d0351498e0e59262b1530a448fb97a10569629e2c28492b14b010480658a3872a1bfc25386b0b1431164c4fc6cf2619627604b8232b137149c2968ce0b1330e642085897851e0ae2c4ad3ff23ee19ccbe15261a4c22ce2107c20f04695ea614f87e4a76b01a49da97a8a4530a0c91458938f52607ac48c4c501c1623e06e80df22f562364008162ab9f11a42c2856aa2f718cc31d87468227044c8bd978eaacf18c4ae75205859a559cab843f9893e18541fc43f78162017a004c00907ed018e9028062afcb0d04bf2588b8c5a08d21fdc7fd10d60feac44c4ab0831621e0e78126b10b20643198029098a1d1a2dec4fb0b79620e03380c291a3074c35388d0b10310ec31693b508254a260299288a77b23849de587f895a1bf2c3ec09701321bfac3dc28f05694936311924cb0f343ac2108ee4b0ef1b1c3628ba49dfb0d0c1608efcb0eb14b45e14efb8a5a2d22777cefb1ddd61ce6878cb7069e315ac38cc531a120d3c65845018a0213dc3a3586f970261b65a9834f16d561ae8958c52b0d333b467f852d1a35619e5f38bcd0a5a2ed2c32ca9b0cb62f6abf0c5930911183e1c8860eaf53006c20956c9808e0f923fcc1b50ff2058208ac11501c121661a4857910b13c6e0ba88ce9e171ba4bd440118122002400883f69d330cfc0e5833883cf079c2e14e939d323c2c749823f1d213c2e12082431e153a6678d97e11d3140b6b64902cb0c71d1c19886b0b0c303740bc585f987232641a78cecb0bb3284621834f19e5616e3648276b0b31b2cba586ed0e3d27ee6678349068227eac2bc78b18f561560c69450a3eb1d848fa49cd868e0d244e65853817e00ee01d8068b0a351641ee5557896a555ac27c58d03de5a6ac26c7492289612e3cf8726a85f1d4ca1753998966148c26951b1a25646c488e4ef38f524e6242ec85d1de561262a2935492070f3c48158478b1215149ab58458a8a2132a60c53702025302c21c6d32a19610618f9642b07f16043d0583d8e7e1d0c31e53d38d864f4aac2c07508f53cbe32484271e5d4e4e2bc83450f16075cac2508d8ec24e4a80fd01f0c264232472c73f11c960ee18f878691a316ac431c5810add) (q (ReplayFast.packedGroup 6 0x62b205bd0f31ea2025c04a80bb017202dc8378ff51d9e00b411b817b23d20b6c3a2873f001e409c9398369214908de05c8ff51ea202dc767802d017641bc05490f3046e3e649828fcf019205f40d680e524021fc41b5836d0fa6429491998ed204d08de05c8ff51ea202dc767802d017641bc0548095012e06bc7a880c721e647a416d93011f9e05f4900836b06da0d7c85241999d9e05ec02f87ed01623fd2019c0e323d23afc05b81990886431c02980c7087e10e485790b5006603943f588610fe6183c32290c9218a459485292fd330a409a0ccc17b0fd104d61de945481d71fa428e810b0b2d02ce8798f5123d20b6cce8814b218604c47cc80c7009a02f494782c9041206647e7806d01d5001e0368033000e1fac3ff87b10166080c81340eb80a600e4014838f043600d4a2993e5320e42bc11b904d0066001c8138203254d017e767805f1ea200b416d82c9041247a40bd805500b607240cc813509d23c8486199cd2f9e1f343e7886123fe03ac857979d008e4dccce990be80bf3d44767802d23d205ec8798f99018e017c0f680e51f9e1fac3f887f30ffe1f4c059902724de48cc85293cb20dd02ce8fc820d214a4b5c826405f9ea200b40bd80c701ca1fc43e987ef0fb61fac02582db0e7e1d148f490f303323c8403580ab2f9e01e4ce799d520de42bc9f491f7075e4134a08902680b743cc02a8f511f9e0324036802d00960b6c164820902f603943f5805b015202ac0598f2120de00fcc5493e90052409c826838f2821016e7a8802d02f63f3c06480e50fe21f4c8f4805b05b60b2402f99cd218667548578421216a140c09381352d8602540d1803f25d96756104804726e6086c85a8607084e431ace6c42b339a011c85747ed9d9e3d447cc80c70fd9674ebc790b4b3a30b6c16490f333a2674c7a88f2104121d0c39f874524be00e4029817b0436514c0f69365339e0adc83759d19e4243cc7a8817b05b61d1439f99d133a73e64098925eb3a3453483799cf818e02bc01880e50fd61fbc3f987db00ee09948268ea52faa409c97e90a4b39b109421590b526e642ba06ac74705b603549de59cb954e2ac42968aa2b3931ea42c58727091e02ec1a859c7868e1b1c153969489af15ec1db84d731ed671639f87430c7d0d4624783510911670ece18d8d0d922f4ace1c6c70d8a2e8ab2bd65717a61af470c589f88be627ace0d9270c8d66f62a598d6afd31d2c35f979ea3a30d3c8e897e6ac771d2cb1d4845869e2114cd15343896a14dc26f97e9337a4d0acdfc3cb25b966f61cc9738b37702f494759b98a82054acdbc7510cb61dbacdacdcb0d7635baaafca6b0a5a294aa99d55f14e1535e33294d72a6558b62eb962cb367284c2968a0eb3630d3c0f954cb86ca0a4ca6559a98ece66a2cd7c6f5261966b611896eab35726c43368a1ab353145cc6ed8dd053a237accfd99f143d4e5e25a9396a9e715e4a7959a78aee15fc53359a59c662cfc1578d1ab3470d3c19459a194a615e46dc599f869e27dabecc4bd2fb160c6c18857d0aea284a63fcdd30aea382a63ecc7d0a5a31faccecd6d0d6e35babecd7d90ad1646e2ce9522ac7f58fc717500f85120a1c80757d9897a4e449828512903f1cfc28b432786520c9cbec881f244563e606c98868df31be4bc985c2b06760cc2b740ff8eaa310a078c0f101fe00a2af7c6c32bdd54be362952ea5271d8c94955338aea54cac1ac45b3069419635e9064a9cb1b2ca7254878046521a98dc579263546d63d391b486330c64c7c58ed85f6646abf8c76331d95fae01c92948b7b12a42de56718b1e59c2be7c0ab2f9d5fa629b97f0a42b0a4c90a57b38ec65eca9adc53526b549662c19258a5bb1b3496e57638d965faa77cc06b1df15c7625a97e8adbf014cbb153db8e9a4f6a39cc74d0e710b3e167971cad231ae4b48561d868e5872b12c6b92c49540e2ba9502a64f1d2499344778af211daafdc6c92bf554d635c9534a1a70d248695319868e4c6223cc6c508f1485e3ae9216a90f005ca43557181f65b7aa2ac58528a904963b38124a517162c94553358aee4cd269fc5851a7d0b361669570a9731994a5c496f8d561ac4255896ea3bb010c8ee57d9836a5f62240c041073612041f0599b83964f0a307c41f0c1d237e39e88deb0f31bbc2039506a1cb4394c3c8425083a3b7a872d0f521ca10ac77059998e761d0cc8859978b16665636a83cb0911548e3d49522b3274bfc45f596b8b9e1934291996aa6d715dc1db852d26d566460809350a8c3224c3a4857728c21b14398888eb31f152c9ab527186de49c297bd2f70ee521660eb8858b31b515cc7b48d391a648dc194598b8eb25de2cc4c7ab05661b443408726b30f1d7498f9485330b0a7c484596bb2d65272cc1c7530a5a15d48cb59818cfa511aaa8c4b72aa165fea008338b2fb21bca989264b2f7008434559798d821c1acbbc5db290a18f414f987ea67b1d3499e5975a262049acb9c7ad0b1a172acb8c3bf09bd47062a491c0a7a34f443b7552f8af654ba8dac75d236965be2e7962cb2db0d2c36188b8aebb0d24bae596ba8ae17dacb4c3ad2ab540fe32e8223207d659e256927aab0f19f4ac355bf896e551c956511b8d8656fa11dc23b22360ce2cb2c3dd07c601048b15963a0a63c9c1329076b2c338ac71986db1c6147f6035804b0156) (ReplayFast.packedGroup 6 0x18cc201970b0ffd1f3e10281b1087205140a787ce888706c41028443087205140a787b10f9f0b6ca3295d730791ec610283772e0a1c82221c1b10016081401c8053088a5ab439093ff23ee100cc7441b180ce081422187b111d208d405080a5036216b47968f350e7e1d9c2d587cf1d3a3ec27a1c0f109c53cd679682050f6258ac47487d585861f52796c7b11e0f23a4140c12b28c906c63d888e928ca08143d897052c5650041bb8169027a04ac0a18f971ee201447538fb51f163e047d1849f016a01bc0d882809d4f3e4c1b68f849d3f13ac7cb4e9d9f5e16bc7ba4e7b8692533273cc2c30ffd05260a4995a95a7081401c862b058618844fcc0530ffd218616b87ff8e8e1ee626287b88fe74a4c25f94288f9b07bc2c681a28f73130c01447b1807219dc94a430b8a5a2c120a4c3a70615039e201988f0051002e22080e70072081402987b10f720ddc474962b2e0a1c8418c8b230782514c81b87cd029204f400583068fe30814b15940126451f3610280530882039c3dc88e906325c141bb87211646514c3d880ef0f991fbe32d8ad28f9b10fc3e647ed8a4614b458547b980a6110421a87b90fd618c43b2820528ca0b5c18880d48fd71d94102863d0bca656a3dcc7b92fd51f6e18d83848f9f052490d47b9886a0814220805304660a7c30194530c7a1ec4077800b8882002cb8147b1888210d4102812b0f610fee8ae831911d1002e20d800b0f723cd421a8f59087e3d6c277820528ca08348fb823323f23d247a6827b053e3d4c0378f5f0376127c00880b51e8605247a84091893e0fec088400b81221ee43e7831100151f3e03398a92fd60f2c01a87b9087e08348fc87cf0292002a3e7d3231fd63c1c0aa8fef1ffa099418d986e81231ee4073843f086a106c102805303aa5fac301860907960f3ca2980c501be019c3e681553152083411991f911d2661c18d932304f60a7c306995f0e421ab404887cf1b2e61bc6db836d0fb61c146f98d1719b631c46758343285d1f6e7da9063221243ec063806f09de0b8c24e8497221a159488147cf9f16424484390972eca13bc3e747d39a0a5a7468b40919f4641e486a90e120aa436c0d780b5093e01bc27780908f7310d410287b1826e1ee2073c0e70f623eca3dcd1e905b608cc474829f30791ec609b90c681cf191421f8435083608143dc87b1046647e4474829f01ce40140a490ba81cf18347ae910721be443c27780e70f9f127c1fd47cd862205523dcc1af0c8a10fc21a82051eba441c87c80c709de1ec410691f70466418484a827b053e01bc05a8091093e443a3d8c64528c90436065810c8c8b050c863460f8b96071c2e045978bba66bcca545118aee553227cc1f901850ebe3c58cbe871f080c142825086bf424c2789086836b0d7c0d681b51edd0d7ea5d8f64821f3a7c75381af1d39018e031810e86670ccc0da81af03763ef2199c333035a06dc7b943339ed23d8a11bc6832c8508262c085c683b7669c51f85791b0507063a49254833b129cbbf419982ee62420b4c43b310218b401393b5012e08d2098c1cb06666182075d99f1411039694d838d03ee4fc2064d89d00d102e60b985a9272102de2bf857b144502be25e851480bf53e42be857b1481016e2f484670d6500ce01c92f4806344243829090800f0d84ad6938880033d4400090f300164c147e780c900aa47a416d8209059200cc837923127d247dc790904d204e00c40c18203009e016c0038ecf00be0e3c0148047215e0e4485a8077024e140c9df90c280ef028404a81cf03864b9c904405f819201b48a940079ea2002c00090f3260a3f3c06491e905b600cc83792311e42060c8fb902727d2413402782c904121cfc3a2805500724534b6f813925ea0e3c8619453000e42ba02dc0ad01563b3c0988ff480670b6c005805b214a1cfc3a28f51000243cc9828fcf019200ccbea8f21209a00c40c180af04ca1ee202dcf51000243cc00593051f9e03240db80331e4200c40c180e525721faa005c0331ea23c84018800b1f32031c00090f300b641bc06098a9204e485485292fd0fea47fc07281831f9e070402f405b9ea23c840188f9921e6016c1038ea527ce468c81380a1214a0b8403b8fcf0306031c955921c80ef000402fd30105b5016e7908f5100160004879904d00b6060c7e7979301ba0b6a02dc265015e3d440188f99018e1ee2019c001007e02dc041400b9ea23e647fa800121e647a416d87450e7e002c79080eb218600cc0a8400b835e031c73c8e7b0062061405680e5240206643f7836b0fb6205403b80791e5a076c4fc8577339e4512000c05f24be002c7cc800100be3d4401981548017017c92f805f05b60b2400087450e7e47a4b6f87431d7e04e400581a30b2600d2005c1c9080214442b283ab077a00d2000c2db0592082402f8ff523d205ec7a88ecf005a02c405c90a50362002c0cc8f9900b6161c0d4803f016e5c2c0ce907d218a056c0e48503216a12742748ff51d9e02c40b484f92f3a118485780a7084209ec00041998362031c07292010fd60db43f9906f25fa47dc813400b9ea23b3c01680550016066205cc05f24be02e4059d0f323d20d8202fc0b300bd02e605b80b923d20b6c879803f03da0e343cd879d0346072c1b4809d2e1600fc97a8087078a116cbf040b9807e0a4c97a80870daa))))) (q (q (q (ReplayFast.packedGroup 6 0x23d64a881d7129e23d47aec6c526d53d4e02c8053089a1a04b604ad38a465edc3fec57d0ff925b618f81d88be317c4a0249418d8a173c8b6493f80b201542a096ba8f8f0d04cd141d98f8e2544569894113163d747b6896d03b21d4cc9d88cb111a3da449f88ef03ae3d4cba3493f80aa014c7af898b12da64ec466885b03aa050477190f3125e3ddc49f4f699282026c049805500a618c47b481589edb2504a55809b012615047b286311ed303e40ff4f5da956026c049805500a6152c318815901f607fa4a0c7c712ee52ac2a8894095a71f1ca558ad312ea384e2a58941820218c23e3cad30f8e269a476c8791dfd1f1e3e3898b12a252ac02b805500a61544318815901c603e40ea8f5d1ed2148ca6a89411f3640a446182e110f2384c4764f69a956015402c8f6911d6260a7b4c59d13053d8e324844c9ebb014c02a94ab0f8e262c2a8815903aa18c4071895100ae0c0ca44834d2f06250629194d51186233443c885b23c24e623e3c9512956015402985750a5a25040ea81d71eca05447b180e30f8d25064a0852d0b5a52ac7b68ee329121d3cab28f5380b2455c7f980551ee213c47b949418a5a16b44a894ab1eba3da47b687d112623d4c3b888cd10b63dcc07c90f312823dde1a08f75869e0dca7b9c95100b2015c02a805322ae23c47b88ff31fbe3ac41a4949324e93db6296857500b201542a088eb0c621654071942a9ed33d744a894ab03aa075c7b18f6580aa014c2a081589ec7015402988f11ebf03e40a84f5d8a5a15d402a805329aa12cc461887909a6038ca5185750a5a53547adc8cb1eb322342db4f538fa255927a8d78b1f353cd616296768f8f53543e393989cf3041ca1c97ec9c2715f49cc4ad3a9362b4ca554ba78eba1e0a569c09d15a61a1404982bd12a2026c02b805506ce268c49d8915055e510a569d4ab2c86026c049805500a61554b9d999290d75f1c7d048678d72507a430c6b70db61c1a400d4ad0e824d2a3fec52329391fd6080944e8fe31624c2447ef8e8a1ee43f5c259067d1f5e98295930391084e3a3833704251f463a9875512611f3e1a1834513bd1ec60fb838c8c9f193c3d88e130cd235623d8c65d0ca23542327cae51652193c59847059dd25ddc87c46dda29a48540a846458e861cfc3a286432c4660f2319c68f0c8518c602988668c5704049b744a1808e4bd220fc6ab0d620a6c10943fb814a0da21bbc31b02020002199c3cb306d0c9636e870685f31644273427b8a96635211ac34f2ef25054cdb41b1974e2edc2918ba882d31a548364163aaf63864a588e2c8287155c089cd292195044641e906481b30364b5387d71a9e19c459340d981b2358cbf18b3a81b31f443eb866315c9032625e9168801b128424d90fe801700e4102800b00d2032404b87e5001a1d9402982c31032656a046c41f21e9004696e980a801b002c01c8069001a025c3f28631040a0044064404d85f21ffa008c76500a639e2006c053007208140058069012e1f9406487eb0c421d9473c400b80a600e43198005001609ec11a87e4801700143198039040a014c0b1800502d20364026863302863cd409e800b083608141bb88e92e0a0b74864906f216a12840de84f10012044404680b50ffa1fdc803886b03610026008800d0011013600281690c66050c79a813d01b2002c1028053009a044c19283332e0a4322199c41b040a189c88490fb2016425c877814909de06bc05a83912206125c0044325800a18cc01c820500a6058c4744235840a058e315862110c1044e00293ff15a647da026c6330072001402682d70c4218ac02982050ffd013679a8633028623a406c810b000a05a410282353352637405280a105ba58aca008377027a002c20d8039022652442e18565066641bc0268fdd1fb63f647df84ef093e0e4405a8008809b013403680cb243a1fd43fe87f7100221ac0b18325093e06c49149006864b417419290d48363013424f84ef259a48a47ff41138286042cafe813d05ba106c02983ab00520314068833310c616ac0d890f7022643fa002c63301f21fa431981431ea223a406c810b040a08d4005962b2bfa03bc05087f101f205e416b97371e6a1114be2813d2e0a500435987b1066604041bb83fb0c8a0014382906e8c8b19143194005a0ee3fec05a90ad1e4e414c0028fd28e0b65841c28df30e0a1f3c3f785232dc51ec63d88f51807218cc102800b01de3cd40298029080611127a6cb3d17ca3d261538d189e6b05143194f2d8a4637a228bc7670a2e531c3a289f88c6718cc7964f158e961d346e040ff8ea603fa783c06f00d601c478a4ea7855e0aac4d54e9da24613926f9cdf319e60abc58a405187220142319c0530072081400586330002053c16a84450c7662124fcd18f2e3118ce000820500720b54310862b13f1110e27784ed211106c60d884ef09da43da0d8d0f509e2441206cc2050072014c0d88443025604dc78382db01b20b0c11997b501420a7cbf88126888706c410284430c660ddc4749401046a58acb8287f10632028479a813d02863b8c9c78f9f070a3a9c7d38f831eda3a7493f4ea7870a3a9c3e78f849d4f3a9c7b84f358c663cb6a3288e89d3b3ddc7d3836d1f211fbe6e393f51ba11f3e3828d0d0fde345a319c00b03621f3c319844480a3014424f92268c67081402980390c76) (q (ReplayFast.packedGroup 6 0x354c2ee8931127615a43a3846528b2188c954493b802a642a49cc78f0f22500a489c78f0f1235843c887a10d9a500c6a94103802a05bc489934902061fba498c58508be62d4979856c925f196cb0a44558aca233a1c9c78907265f4424b8454924b34ccb478d509243096448ac0150f725e94014491382de5fd4c8a95ca91ff3a14a4586a112fd23be00a83e12f8205dcc5c48ed8f1a1cc4a36864d28dd239e00a92a2903f092cc6947d18d9e46ea318c3b71d0d16d6365872288df496c6a44383802a040cb8641838f521c72029c22f2d4100560c18015063a014a02cc4212071014e00a80530aaa52aa029c015124a262c0c183830f4e457c8da86310c561924071805308de25dc4cc89911dfe173c26b887d12d2225cbb891ba80a7005402c80530d06181c872895a88df060c00a91b913050e0e00a851d0706262c9818595279a18acb7943838306005418e851d12250e0639487332815087e259933c813b0c6c3d6943281371b5494f4015802a2452049c7ab26f5021685b90290c2a433202bc745103d01563d6922c803b160479f4015a95625844c581830636384c00a851d003a5e84a44976b01c6269cbc1897713325b3c4738efe803b00542a0851d03060c6c70989611316269c00e90f301c6260c49d912b118623b44bb401d8136060c18d8015134e147400e85730f3a25844c5809d06d20e240ea846f127500564d3896103060c6c709821f131224fc02c805511d600744c5852d03060c6c4a888ef0126015c00a94970ec616144b8808512be3c3403a8920843f060c18d805300aa0564709801d00b2015c10f913d06f240b42c284470c0e5b0210fc183063618c4071805300aa05640ea8e13003a25844c5821f12ea0e044c08eff10f222242c296ff12cd0e060c1831b1c26087c4ba89390c62038c029805502b2075400e857312c2262c02c88eb0b2a16d4444887909a612c494989970446395210fc183063618c4071805300aa05640ea8e13003a15cc4b0898b00b2087c47585950b6a222c462912b266e24ba10fc7d103aa060c02c805700aa014cb9e90b720523b447cd83790482429c8ca82e109e224c204fc4b3104100764c78e130039007e3d58f3e803b25844d1821f0136267c0c1809f00b2015c029801d002a007c47f8383070216ac816821b0c0e111c0a090f305b605e43a2856a91ff060c18d821f00ae014c00a801f0f4223fc8168605043523fe04e80931e7a050447f82b8843f060c18d8e9b12da3c0411e906f03061eac10f496d830602740498015003e25b2780c057204d25b61c6896d05713a6e74d818300a60c6c7808eb09d37268c4b08e9b133e027c04d801d0282053487982db02f21d142d5856a9e7b060c04e8093002a0e0c15c8f3f25e93a6e4b089a31d3626264c498109e0307540c1805500a63c0418d81509e030754a62818300aa014cbed49a380b201544d188ea927f060c02b8055062a237c49f4e5580ae40a24d1c9610b2a262c0c185410636525c7b2874f03aa269cab28976933f060c18d8950932b4e0cb0f496192c2263e18d818292db3cfc10d49618aa2244a4a8c18300aa014c0f68f5e929f01d413c49258aa6244e0c1805500a607ec0ac4911912a202a47fc6d31ea523ee2c0990891f3160c9b348f590b65cfa478c15d0f8d0d7e36d95ee83b3194c3a8835e83070764188818286bf1adc36d93d0830752ac0ec82d92ef625dc0c180f903b223c41af82a3098e024c02c8053002a007c10d91550d021b4447a808731561c9a47ac14d1ea523c64a8835f11e22444153892491e3254415582af11fd16ce35f87990e6217f21afc96d1276060c4d381d900b20154029875506be07540a681ef131615d429695650ee2165446188eb10f2111c1d6949d13050d7e07c805500a6054c2a8854113061d544c58575013a024c15a851d0ee2232c446898b06be16ca40bc4bd2525060e49d8183102e23c447d805300b223d428e89510eaa0d2447c837510aa23147b1876e91f314740ec805500a6075447c48f592a20d243aa809d0126015c02a912b24ea23340eb885b13160dc42a882bd20320b847c6435f80b201542ca835f1f1523c60c1891512a20abc4d1481792da269a0c1c96d134e24ec0c188f5098e205c296898b31fa23c240bc99f0eaa026c049805900aa014c4a786490d0219ec4c78961088e0eb4489982f02a626540ff88173211267e4cf88fa929f0164029844c91eb24ec47d88f5129e267e4a8857d0a3a1544895898b1196075c7ac494f898e026c049805900aa014c7a98447075a244c4a781529227038c6d198fd131523d647d896d030624ec0ec805500a6259c489822311ea23e404d8093129f63f40ff48f583b2254402b8551029a262c0eb8fe4830725440c1834911f5060e263846b11e2455c3a6893b03b20154029818311ea23e616c815291eb14742aa89a711f644ac46189ff00b2015c4cf89990dd253a2478c5511ea5060e2bd874d1276076418f8f690a3a15442a08147029a262c0c1891512a244ac46188790eb20054049846b010a15ec02b82230cb611bc0eb88f511e21a04a4e8e5d1e2211cc860446f9eb644aa0c1c98b002a024c235808500b2015c02a8981129e23e448982231ede39547f08f011e7a13c49e281831fce11bc7dc85651fc53da623584c71ea5368e296940f1b45) (ReplayFast.packedGroup 6 0x3cd4c2b42299aca64cc0208583096e1e3c3c687310f221a8c28e936f09be038c1d68193122217da0dfc0410b06016c3c48d6130ae538499195471241010600a805b0f123584c2b80410bba06fc22f92df08aa0964c5983d9078a1ee401481772f8106fe020822900b6349c0df83930b3628c45c980752a1639222cdc7891ac21774366985708aa59dc2b094590e7e19d43bd43938b2a35243c787291ace57048cb41bf80b608a46a48d651d06010469a98571d1e06fc1c986310a3e16bc6a08e5723723bdc4638ccf15ce0abc73643938f1235842ee86cd1a6a615c3c787330e52359cae08e8d0aae0e4c23394590c92502c071851309330b4c08c8198872713a474785dd257e3a2cc1c8337093214042cd8e89110a4894bc7404180b6615c23780410726158c4674393b0ae1e246b0822908de35946a980410726016c350873b2f821b3c991980932411a86be0845f25be52b412b8213095a1d7437f4455af12518a1c9cd672b8224e2020c7891ac21b3c22f858530ae53849a5874125be096448a919d008253da114c0151aca1e246b08581045216842cf859d0d421b342ee9243199e115422f92df295a652c4bd8b930c1a458c8ce82ab00fe3d5c1e28e6908220e4c73344558f12358435086cd0b0211543f7d3711acd1156350893b045216746a08d350a46349c3c48d610d421b342c098572486333c2cf805b0fde28c45c9807508aa359415587891ac2177436698570f1a1e4495f994b0ade092c19b93b904ea306499788368fdf00542c0816f28c6522c23385bf322e56ba350c2290b3a35042c08d351aca1e246b08d530d421b3c9b88d670a4624e2350cd53045216746a08d3500b635943c48d6130ae349c1ee83b70fde1e94439816f291659dc19e86a10e8a518a439cd2714622e4c03a950b1c891fbe3988d6732666634c6542299aca08a42c0893b0f123584c2b94e10ad2188e2338513802a450a114c7891ac2354c114845f0d9e4d2c2619965233908a669a86231a4e1ca43988d6732664f84c7b405b802a1e246b098570a26016c3f781d3111212dc2c18873045217742a6936f09be01141e395ad0e8e1d7c3ae85ab258223fe2328ee690e721cc19a97c0845322242c184b70a26615c693854d2aba4dbc26f94170ade038c1d68a3102ba08a45c948898fde074c02d87891ac2615c47f85dd1112161422f8873127e52b2498c4ad110d22263c48d6111fe17743668d350fde016c6a4851330ae2224746851f1a8212f43af91b92a7a60043bd98631e1219d4b96488980b6352469387891ac223fc2ee86cd1a6a1fbc2ca85130f1e1ccc28e977d111221e426883ad25ba45e43bb92c10ef6158435548ff8fde074c02d87891ac2615c237858508be1b3c43983350ade221c39e84ad324121ce367845f316a1abc2f192c08fdf144c3c48d6130ae151c3f784b70b061ecc92c8175066a1534aae86cd0bba0b949cd953d11b91fbe02d98570f1235842a38d491d1e144c69a846f0bba18c428e851f0b5e350472b84bd0ebe46e477b8515038654f4b5581fe8c6334d4693878f0e661e3474686310b0e28c43f783ad09a221f4439847b00ea2e4a3f7c0150f1235842ee86cd30ae4b748bc8e870eee1dec2ae855b0fde3a2c01f846d1c911dee5738d5b30ae54f4bc88c190446396a318c7891ac21774366863128b24d4c2b446318ef61e822a3d34b2fea1d04498446f9aa634d43188d2680b7144c3c48d6130ae160447f846f096e151c9c284df008a256c477839b282e15bc098833511c2016c3ae92c092b71b349b8446f91fe074c28987a51aca1e246b098571a6a256c28e91310fa2349c2378f0906ce095c1728d530c630f74318446f8b021e942d6846e92b734d42ce8d410b021e943c48d610e624dc43e886cd1a4e354cc5f887d112e63dc3318ae691ff160428987a511fe151c2e048ff8a26188e69a98570f4a1e246b088ff146216049b887d10d9a349c6a983dd17260edc03a8e453246171a289c6230a3a144c31595c08a27144c3118d670b3a350429189138fea34d2289c6230a2657048df99388a270054311851d0f123584c2b858129c2144c69a84b724b24d2c23391432ab9144e2c086230a3a359c3c48d6130ae131c2918d41097a4db482d92f92a26349c0ba833508ce170428987ad11ba0b942e18d5307ba04cc1db8e7691171e3c3c68791238e216c99346238c463594445891292a312dc0b781072f826552445c1d30b2a615c6a48d670f12358439493171272222c6a9977d0bba349c2c2845f295a62d449fc4ad066a221a489c01530ae1e246b089131a6a160c92c94e108ce450cc2b95470b0612dc3c48d6111de04042724913b0ae1e246b0810314620b143118d491ace359439484c7262e24e44458d530bba24c4693893b2dfe1d1c74681d70aae14049af8ccf0ec630641aa831b1ab608e4573868d2085040e2c381028d4724e46b3469f80ea3932311c01530ae188c0e985811ace35943c48d611272354c36692430d3e0b94b8f825904ae656c1b3469f802a0b1478492c132164ee2311c5811aca188cc2b87891ac2359c49c8d5305ca0cd449d856a8c470054c2b858129c21e246b082a10c4634d425b87b324b2551c0ba833508ca1a7c3518915014e628c92182cd2d55188ec2b87891ac2040c1628d671aca131c489879b1272))) (q (ReplayFast.packedGroup 6 0x21ba6a5c579038126562c889949a870c4463c4d1f8cb6352a663c80b09c131e608091e8944f27ec63c8cc71452350c608834f03ae39a2510ca210afe15e468f4a21944e15dc5104e8d812e45420ffc54903fd3a2ea5f8ede9d133c8485f846d215d3a1e08390f29d070574cd14b57849a5f920dbc1b718c20d1c5ab4e7785aa1282734cd51198e07cc6084e67856e41d272dc7410e8a670272bc1cb2b6539562c891c101f615240f785c50ac6068a512ca2f0a462892727c1fd0b9502ee0fe80a681131d4c0e0404d8176022200ac0150099392600a8e9c92f700544bd4517802a145a3ffc0150ffd039e00a80e68f7300543dc49f9802a27e20a4c0150291391e00a8f428fe700543f940e5802a0392722c01523b9035600a80d481e300540784007802a001a4b7c01512dd390e00a999a9c770054cad4e37802a5d4271ac0153269384e00a98d09a8f0054c774adf802a638a505c01527d9269e00a971693470054a4046e5802a1b924cfc0152cf9266600a972e932f0054b3c438b802a0e2a4c8c0152595263e00a98a4931700549de4989802a5e724c1c01527e1260600a973292ff0054c154977802a4cc24bac01525f525c600a8d4692db0054bde4969802a5ed24b3c0152475258600a947092bf0054806495b802a5d224acc01512b1251e00a8946927f00549694939802a5c2a490c015206d244600a968091df0054ad648ed802a56ba468c01528a51f8600a87e0918f00549f748a9802a4f0a445c0152005222600a931283c700540f14885802a46a2439c015228d029e00a80a680530054014480b802a448a3f7c01522591dee0eb837c8e732734505834b16d91cb636386bf171d1b8e15390648c631aeca174623a2d2191a2fac57d0af628822f9c57d0aea289a2f8c24d223517be3a984b3058217cc2f885ef0bea1ce22f9c75309664c943b688c310f220842f9949c8a0b1744c1784c91041127ea02872d2b6d11be36991ba87cf0b0cc9342bb8af60edc7ae872b0e5a50c415d4337aa5e43c2198c6c70d722e32088c11129910c9e12688ac851b0d04160834f0eaa5dbc9ed832705cd08ee3aa81c08223044444d42298cce193456f41bf896654d20dbc34306822db201ec0150f12615c6b0803d08de06fc11d84b70b0608a40db8177051a119cad6802904b20ce400a87891ac200f42379857036e05dc0df823b0b06177436584b704520a34233802904b20b9437695ad02de28c40ba9339199e0d341b38ef307ce51a46a499391116359a146c01502ee160c36584b704524afc7738259005252a438996dc836f0054c2b803d08de1e246b081bf0476160c25b82290ade119cad6833f002a1e246b09857007a11bc0df823b0b0612dc2b7846508ce177411495ad0e8e45f45c98d270e061e2c12c86a7066248ec0148a312a16031403a8e371c9e390c723849f051a1b8c0db988d115106fe00a85dd08be4b7ca568259037e1ee43e883d90e264b720dfc01508be177496f8259037e46741ec83c5305508ee237893b0c46161c5188d270f12358423785dd007a615c31885590abe4afc9bb825904ae0cdc19a8b932a16084c03a8e43047654f43af8239183207243bd423b8b021e246b0846f0bba615cae08e4b0aae14049af8505183208ec3bdce3505c238ea318c6230b0234d43c48d6108de177401e86cb30ae1e3c394863128b2192433f8ae71ace57041c0876d01c6233446790f310b60d3418d8b930d475cfc66746318c46161c51885811a4e1e246b0846f0bba00f43659857257e3b9c2b886eb172601d4a8588cf30c623443af84fd2b82392a311c46f1276615c23787891ac2349c31881770c46615c0b78a3102ba00f43c48d610d964ce46678d350f1e15a42ca8b9307ce64246a495c103ae4c649c694a48c63615c01e846f0f1235843659339199e1774394856f28b2192433f8ae71ace1dbc466885b172657e4b9f446f8f123584c2b846f096e18c48ce83c30d430f5c4774631b0ae18c43509323002a11bc35187891ac2119cc2b863102ee0964aa380288d47615c318816f0f1235842379259172600f4bb18d5b0b2a28c40ae8d270b061b2c99c8ccf096e354c3c787290e623bcc1f38d491ace075c98c864d1016465444a851d268a0aea350d85702de28c401e846f0b061e246b086cb2672333c6a98791069a0cd477983e70e3635246b38d5b03ae19340f98c19268664e4a3a4631b0ae233c3c48d6108de160c3d99857007a1b2c99c8331067e1d0c1658f090d590cc63d981d30b0612dc2b784650d964ce412b83310d5218c4a3483668c636424978446f8f12358401e846f08be5d8c6ad85851aa61b2c8ce83ad0c620f9c6b395c111d918c63c48d61007a11bc8ce83ad08be5d8c6ad85851a6a354c365878f0f1a4db46a0996b0fdd06fe00a97c102ee4d2c22f86cb066a64d4357916500b701f4a7b404180ea391201ec01530ae1e246b0805b008212dc2c1803d045206fc31884670aca56ba318c015096e160c2ee8229257e3b9c2b7825904ae6024256817700521bfc31a83c70755166e168839384b20ce2114c3db2a8500f602084b70f123584c2b8d530726117c9a597c1282e05740bb8a310b3601cc11486a111ce00f4c7a459b802a62ec1eb900887270e4c69380410b0612dc5188b9300ea392422ac08b289a00f4272439380b6) (q (ReplayFast.packedGroup 6 0x3f666fb8b2b0cb638527ebc3892f863f4e09483029bef193468fc66716652b7632d8df6845352e411494b91a3e2b723d8c7ab110a1ec40534fcd896e160cc1980d10add3efe377840f0c793ef615987269ebf1eac3248885301e029a419c7ab0c92170cc10883303d21bbc7af4fb994e22f5403a8d8e9f2315d42bd8aec9f170254b104f838d961ba438e41d19a8607427bbc4b70e8d205e405898083a33d9463d88171f1607440e98f770dde3e427bbc1d103a619247c184071eee3d727c1cf8d04623e0a0e8c31105861d943ea830503a208c47de8f8d0dde3dda7c8c6f11f1b16ac05387a90aa207e42e54f8b98f63d9440b8fb91f2219240f38771118621e47c58fbd1f1a3eccb398575293a0eb4002c00508913e2e63d8f65102e3e447dc87711182220c18882c30eca0c240858f8b1f1a3ecc1f484f29f071d943248f830c7d3dde11787650c923ddc31e4fbd845e100c71d41e78c921ea42a881e69f73192428e8fb10f52079e0f386ef30413ed694683049f672c243338dc29f633ec457d86671b4b36946d74afb95f6149c57e4fb1aa0a148c29698cc83cf19243d4855131c260840f38f5e902f047c40b4fafacca2f527d3c34716bd3e86b2282da9f372b5c3338d089f231d4c7c6d66b1bc93e2e32494e31f07179c7bb4f818da667227bbc5e51c753dce2d581cd0add00ee01d81529edf26bc3338a009edb1614a7b856900fa1ee2247c489323e123a7b4c34932513d96c8786710cca2caa419c7a91066612c2e04e378f52192436995231c6e1412299c79f0f3a1c7a1f0d71d0a660f849cb4f639c8a13927afc6f1014d3d7637784070c81393e72780a698f731ec7adc6670cbe2cf2513c78b144d3d662f194689eaf048c28b4f558d9244d27a9c0e328c9172e2c085ca9e6b1d941498295315d3c0611794e29da305b4c484e698f72265a6a7c7891c3534ae3c48cac9a3b0d6c0534c7b9c3e19b45954a61b05a15f45304a239b7e19b457f45f586923cea2f9c4bf133d07d62f981f5144502de2fa80b71a3927ee49f8970922727ec5188d531aca1afc60c87551da2244c01e8c7b038215cc2bc857f1a92349c92186cf1ac2509c5734c7b93f628c4514c34b172527ee0c282c52c02244e4fd8c19007a354c6b28a311da2333c35f8349047615e42be89131a9127ee0c282c502de3cd49c481d30206587a0c2c1851acd17be29993968b47160492141f58be615e46954185983206142f781f518f63bdc1bb8a311aa61d543d58d350afa168cae098ff0d6a1b148dd8d268b4734d46a989fb0a3a148c6a081fb0a0a0f7469383b71e0207ec04e831b0b4624440e58fcc93f727ec1a6809c93f734d43aa89fb118628a43b640af8b3a02ba4fdc84710f20ca47808d41317e63f469345ef83ea06145fb85ef183227ec3a4803d18f6354c5188ccf1a9e39a46a4993929e6075c25a86c50d7221146938d6102ba5f026a7cd4f1e7b14743154d4f999e28c43aa912b22ea230c0ea8549108e14141948d2703021b14c7f481d903a488a282c7a90a0917be60c87550bde07d44fd8749030a00f463d8d531a6a28c466795c10a4615f46a08f013346212442588c510821e646a794dd2ede1ae43248d5b043a35843b18f0a9e03057482d45ef83ea27ec5fb8185183217bc734ca31199e467c6a445ef98322fdc3d4875513f61d2401e8c7b1aa634d45188ccf0afa45d4c7f85ef03aa1b146a08d270a7a14162c585ca83eb14141bb81f49453199c573403383da03e418d803302b507d60fa8a29183139560f680f9063600cc0a84a298eaa00f463d8d531a6a57046a485750ee2230c5c98a27868654e20fac505030a07d43d58e5483eb14140c28c190eaa354c69a81f50f562b9c333833708de349a282cbf7030a30645138c7b199e141451491c3327128a61a08591225652bc46181d5108e47141944a279832061401e8c7b1aa634d46678341144e57046a4912b0aea230ca9c8b92944f16343d483410e9200f49c18d610d72289c11d945b0f32199c108884b0519289e2bd92d11a4d14163d48e54830b359c06c850506ee306479e8c7b1e022fdc513851d030a3d4c4618d4e830b2fdc1b08505145239a4080868f0309289e5fb8c190eaa3cf463d8f010a0a1db44618a271ea7211c1948d651462333cbf4818103e5289e3fa8a269e7b03642828377183214147808c7b020e2fdc79e851d2f593d0e3d791409e7b1d542c8876d1186211c194815d03460754a578cce9e570834b964f018a0a31ec1a08377199d3a0e3d694348a0b359c06c85051e023cf428e8c7b1a6a570429185811d063cac6a04f3d807a354c60c8d651a6a28c43aa86bf2ee5141606c85870a0a147479e81ed01f20c6c0d48ebf02b53cf62828c7b1e023a0e60c8d35199e57042918d4f1a82230c82d88471d05141663d8f0132a63cf46a98d650d7e00f460c8d350eaa0cdc3b693251a4e230c2ba8d490f5a1f442828d609e7b3c045fb8d651832333c89588cd10b60dc41558b929e571eb42ce950883eb14740fa4f0198f60d0c5c94ef798f60d1451841f583ea65ca768cd53326635926a7c76f0eaa30620c2c1d51eaa06140be8f2b1fae3afc98281528e5b1cb4be68d4e944b28945114e9d8de61bd40534bf79d362fdc74d991918c13a6e63d834f1831188e311930c9d1f1f9c724482b9056) (ReplayFast.packedGroup 6 0x59458780150ed619247b286d10042556c79796dd07b6410410b880b25da1ce49668f632f961dac010803d144264e4adb52d39f9a4dba820d04117061aec5c650418d7a1b246904d4d936615fc56c4b89807a3524518982317250cc61988b890d7a35320b2c16525a53cbe2ed91dc9dc33cbc8208ee0a5fb3b3c21390b4a5f703449c452c181e24d420b2cb0f02ca3d943d485891e7d05967b28671002a05942948531259a2c2a0b2d2ed1eca2c3caad83db0c921b44b6e85db002a4bf40b2955725f6104498192c10de24c8208ac17102294c0e2089506a5fb3d943b592ed161e19242ed91dd004200547b48db7259a03fcace95492b6d4bee37792b30e414bce1a58b76a5db0ddc58752e7973615dc5e152d7994615dc6404b0f961e4b5c6b2866d15cd31c66388341068e2d9a638cb7d068631c296bcb0f25a719ac3388b3ca5a3587c7028cfb18922f2492a8ca6a54f1e2c3c48cb8a0b74b2c24f4b8fa0b6357435e8b8ea0b71adc3618b8c947f15f42bd8a3e961f2c3c58486711a692c3e7b28015259a2c3c29785231a812c3e7b2905b0ed6008458787390ce2448a587c0151eca4b34aad83ad0ed600845878671254d2c3e07f8771118621e4587857d13894b3610b955b008e176c3b192330e8e13044c54b0f961e4b2e39984d0961f127ca4e8a8d0d7a2c3a960d3232316072cb3152b9ae222a6a93fc57d0aea29aa82dd05b24fe34d2955c31b12d149fe7b2905b2ab60eb43b5802124fe4a9e6a08ad314614a3605083572d65416e93f8f650c921dacaad80470da21eac82d9339237616041ef855725194a8e2be951ca51b0e641cb527f9eca1d8caad80470bb6005410b92330ffd49ce1a28343135549be1a0834716c1496e6848e1b17aa32c492ac24d236148ee372863e92230c6c1ab893f03ee2442914c7ab24520e1a919c649245b19142068938a4530e240f28884a44f05040a3838889b3180c26c52258f161e245b25223878a60da805d00b29092c06580865b1b8d2cbe571865b0ca62cba90dc22f06094856cce86c13369480601f8043035146561a38341150619b45b34ae3a32a2b8a8ffc78b0f1231ba8f0c6d10796629a8eec3d5306d471e1a98384a38b336c3648b7ca3531ee42b4519f88925f14b1497e10916026404151958d6e1b0c5eb518f8f1238928bad1751b6a15dc6b751758aea57b28b6c7891c5d45960128e3aa2bb05042e0515b869a5cfa580cb010ca62c12586d1570ca62c042918b0ca2af2c142918b10a2a71e7c3cd925aa0332ba42bf89b6959315ec4da4ac595a22b1456390191591451e32d8bd89fdf451c18586531fde2c62185c30b1639451e336865b1c0214b46e341d18142025415c401583a200548a3866d22a3196c714514783a2005459e91218ca62cca877c78916714386870866d0cb6371c2ba8e00a1c3355c3298b190aea2c026abcb1d0aea2c12597d121152d2b8e71186bd17b1196632c876b0fc62b8c32d8d568cb319c43358659165d41fe1a18a8495f7376c33687ed8fda2bea7dfd07f153507460e882b58bb61d94161821704321ffa092c8e120a900560e886d1024a43bc324801503063eac3d492791f7e0ad40af90e125b9450e4e2865b14e943be0e886d121de049281bc5392ba93efe0e886d1024a5e34bd0821701de44227b1c0f12ea527fe00b83db134f1924b6e860b0e821cec7b1439d8f12223c4ff959e824b074409282ed2ab6011c4d38025073a265a4d3d55b008e176c3b28649206d049608f81d1002a0bb43b387a90da21924aad85db1f7e437c39391432f66103425f94d3134e049428d82c326ba2214ade5143aab6011c2ed895aa27b03d4bf650f18bba5b9a6bac52d0a4635d2831d2b324f5005687881d120c6005289ad40131b544b612e828f21d1448e4e2910d86922b5a884c6492211418e32483110432085c831885f078225a2884c8d112ee182a882c3cf2b29440e701865b1641391e1e7854b1c8d43fe3a4852d0a46291c89a8d74a1ef0c541ad811b060543d66e4865b1611418e831811712ed43c60e880150da243bea1f90e187824152646cc8d0a4e323a86fc7650de208c431f50d5886a002ca4250979b72149c6d65093b13633bc2918ce2a123034c0ab4a55ab8614b4ae64a4794aa291a844c4fb0b49421e04192312df141f60eb96fe89b313643a34015802a0bb2723c6492dba182c3a085e11c8d418e3a19062a0f30ddc2ab50658c9225dc4c5885ea0c71cec81c505d81de144a82dd14d0125415610b8e3aa0730c2445a83069a7f34fc2d550298bc203c240bc53731b10bb6ba69724802b1dac0e886d12ab640a481c80470bb61d9432480152dba563c1178816802b011c2ed87650c92571c1ef93530aae0e64a42800b2772456c00a82ed02ad40e60e8955b008e0f143b286490bb640a481bd58f045e24843ff502995be074280cc789285d40361a3834913ad402e005844aa0132ddc1a18c6a98db2de41a18c6ca00f3e2c1a850058d8a5e12801c7b90ae13ffe36388b89b770b2ccbf94ec95ff14b457f8dba9ffb193433396531fdf14b45804d019a02196c5664f69b2523da41a2834b16a93fae2b895cf1fcf009c00d821a9fc71c743cf85689fc315fc6b54aff8cb62bfa7efc1fb2d353f765ed8343196d34ae3c58d2a95bb2b7458b4fdb8f6612947e641d183a2)))) (q (q (ReplayFast.packedGroup 6 0x15ec61c4c2db0be15ec6148cdf069e322a5fccbfb0af62fe24d6cd8f0af6370a019c1650176613c01948339066307c2bd8c2c906715dc2ba8c1a8f6333fc2ba8cec806700ccb3985751f651bc603b838903a6146a019c0bb0066613c0b2460fae362e02176cc4d0a5a30e2019c0330de202ecb0f80151b6e0bb452a87b1259a424c3f681b1068e0a9cc2688330c1d0bb600a80bb2c3e00cc37882ed259a26b45f4d71b29062e024d6c01501fe1dc44618db70e92567444742ed9b6e36248c982ed0eaa26b4adb438b83a6073c28c40338de202ecb0f8165002a0e2c01986d130f2556c7af83c12456078410b851307065bc25a0c5e70c8526b67d78343135900ce00a80bb006605921c5c097012a02640f88369071500ce3d5960103da0c6c72a803307121504c7c47b1a11e59ca397c72f068e0d045a0472f97d20d0c5a146f19ede05949f280bb2c3e1bc43978c6b06864bb2397c34706823bf2378c0bb2c3e3dbc0b293e523260bb47cd86f12ce50bb63a482ed24664cbc10a83430e5e1ec2378cfb30a5a1bc27b7c6d301761eac8a049ed93da15e42bf8c1e9ec72bb4529857b14852bb62be857f1ae526d6a7a857d0af62832084d2a3185a15e44f440bb817615cc0b28aed2ed204247b789b48213192436983c909261fa42248403096e23e40848939010618bca8a4aed817615cc0b28aed27ca28cc3d48f3e95db02eca99857d1f6526d6aa586670a2314445768579136928e62be857b1471079e3d5846e8177059405d86d12ab60f4c1e08217221224e47b181e71f1a3da271bc3491c6d079e05d81652ab60f4c1e089390da2085c88481e71f1b05dc8c541e782ca02ec9f2959d002a3d8c96680ff2ed21b443248db703ce1ea47d59279235a3e34adb41e781fe1dac0f395b730ce425c3f682a721fd3e3628e85ca9ec702ec0b2955b07a60f0418d8ead842e25a271bc34713c1313e3b18409097a4fec0ba966306723ab4b3a4833869e617c2968caa8de31d546db95b72256230c92d98c10d722f82307d85f0a5a31320f3c76b180e1d54c3495b6817754cc0b2864903ce02ec3d48fab0aa21c843cf86ef0de25a6c30781f9014d02ee0b292b901764cc462780151f3659cc7d78fb30a5a075c7b18749111e4f5c42992651565079e05d933102ca4acc9048e37058a4ae47d881e710663e3414995e6a6630d2c1a4910d0cce2dda7d8c2a3189e00547cd96731f5e3ecc0eb852d06ea49d442987553182314a681d95d2a52340a71bc2a3189e02ec0b287491ed2464c7d885511c6e3e6c6c49144a5730404bbd5193802a61c43338f9b135a0d3c5595125808600a27d8c0bb1ed2313c00a87491f3659cc7d789ad1ec6075c8929393069e0a9c5594f6f8a8a18aa7b1c6c71ebb1af470d4c6b956a199c63549ad9586199c65848338c921024bb080bf25124a1c37886408f63313c00a876b05da48cc35e8c532b6e199cce540bb863602ea0f4d5552ae502ee1bb87ab0c9226b405d8387071a1c840fe86ef130502ee00a816501763d8c7b789ad02ca02ec3d88c4f106607a24d6d33d002a059405d86491ec647dc7ae888500ee3ec44d68f6f9ede49cc1a1866713ad26b605d87b11066464c4e247b1802a26b433389ee81770ddc0b2801501760d2c1a28efd1ec60c6c3d58649070e47e41ab83551eba1ec27b1c2b10c9247dc9908f5d2662221277eca830cce2d8205dcf6301760c6c419c6491b1205943d598430dde3ea415986b524f2029c990933110660d3491448338e924ae43338cb11c363bf45ea40bb989e3d8c0b287490c92223c461933703d23eac390879f0dde1bc4b3f87ab26aa183c05d41e98e92223c46187ab002a192418d91f71eba22140f4838903a659fc4195337a66e0c6c99e5343abd21fba99ec1650f5600543248387071a47e40e28f5d0e421bc43d853379ec61d546278165002a0c6c8fb86491eba221403b95b71f63192428e8fb10ec61024a638642a6630d5c991532f802a2a743338bf0a64f1cd42fe4f63802a3d8a4f6c9e70aee27b298cd57f14c94c5e1db8cdea6271e2462d530daca22eac35e8dbca6071e2453d5019a032306c2bf89e8a03315f42bd89e6959340642be8ac89b5f1d8cc724cd599aa15fc50a4a61b05a29846d752ed96ee199c5425233802a2d343338a80a3271d543338d4f2b6d423e2968fb29ec72acc3338c52989f1e24a3b8d4e85db00546278667155905960b282ec9e5f075c9324d0b98261af45a249a781ee269a641c6c90d762f5a611cd911906308a34cc6d90d31320e5ce8cd724aa320a1cec7490ee20e744614b0f8aea56da516cd0b0d7a2de20b2c165161e00543b58f63122628b4604c591020e348c6c2895905aa144c09d8ed0945b19245878165002a1dac7b189131e5e28b458781651ec64bb460480150ed6244c60a803d171e1ce4be595b71ecb1474426c1010b1221346c284ba982b1624cc84c09a5da059439c8f630ed61924587801512263cbc5c7803d0e92288446c880f10ea30243aa95b7182a64da6a6c2171015305628e8165002a1dac7b189130bb62c3c3248763096a464c1ed92330e8d30265108b45182a27946048f65181d348e2c881071b0a138425dc4bb0a2528b6516866d1a9928b6691857f14593d9603a834b007a4cd48478451075a23e425b85830ade038c0ae81929ec7) (q (ReplayFast.packedGroup 6 0x2c040f7858d15d62c8c3b184092402086c94a8b4095d700cc562801502ca35bc5754b01842200cc575d15116792b1656280331e5a2cf2562c01500665ac40b28551136e2b1407c81ef0b1a348c0d1930b24020724ad58aeb27ca021a575c165006619246f48b0115721e24a1789b9079660dc36a8ed0958b00cc3a489b703b6084458689bd16022ae43b8857d0f12494a3f7c1072fda08646a64699806626dcb0f92a72b6e00cc9538165002a19243a4872b0eaa461c62c8b4f17e61a64aec40df81be144c01383a30fdd26e657a865b1b25269e8a38a968a6b2c7432d8e0083b700cc0b283cf042e08644058fa503b600543248abb0a6a461c28e89b7137256dc3c48ab883b715cc0ed86d5134d2aee1e784e3267e177c0784ab980662cd432d8e22937305941e78219042e202c7d289b7006619242ed93e5267e076c28e8c54936f00cc0b28b2f27ca365a3e9caf50cce362a146cb110cce378a108c60d0066059400a87490ef61f4c9f28d97189e35bc64e866d21de2b243cc883d10962b1410889b715462c0c5748a8b00ea583c9e994d904ea0d34b058ab884231d243cc884b042220f49ed8aa513722a34575828d05564f4c03a8abb206f0d346f6d60b04e9327600a816500661dec3e98d6f189e4f94b58916d147e365c3a487992b6e216c41e884b193935be3248232993b365c8ab8c9d0a46293c6e58c3519d635bc5d880752e7e0a9ca6c8275069a582c64a4c9d9b2e296c61f8ded19e235ec5de80752e7e0a9ca6c8275069a582c64e47d38fa636c6336865f16551f4e00a816500661dec62787d323c215f4582cdbf0cce2c12627c5510c920c6c0fd809d189e40dc55f4c4f813a0c6c741829300ce0ae255fc159227a621a3e9c03302ca45b4628860d002a1dac3a486490fa636c4abb87990422212c70f8667189e2c141468abe989f10243228c4e9b63005401996b11b62467cadb4db1806658fa511cbb129b232524f9c9f314ee277450d94d914091dee0b280150c92288c119801502ca288c10c92f325da19b49f280330c92365c2ed8db10e921dec18d82db01c603bc10b851311a2100c3f783ab08a243bc45c88d910f621d4997939916114cbe4dc8aeb161611dc54652f38c92270257dc74911722314a6a95b70eaa2a923bdc03302ca288c57d92ed0cda4f946cb8db10e924bcc42a88b90f122c6c4df8ad10ef62a52979c015118a53548958aa4a5db05945118649002a4bb4119d5d91b5e0a7c10b8232a5db005401991871bb6059451193e51b2e36c462ad16d2b6d288e6d88033002a450c336865f162e2c945118aa90a5a31528a1cdb1006631443aa8e170f120c2c97695b6861737ec185852d0cce36fa6fdd1431bf5385e0198e170cce2cd2976c0332aed27063228403127126f64e086530cda26f296dc55128314b366cf857f14f937a66f4865b16214a8e25e859d2a1d4a2e3d6926f83f64a2a919c3ad15a506460ae8190a45731242968c34a3c35f5c5374db1806605945198db114ce4f9432f8a609b63299c3298a639b6215d42be8a629b6336c42bc8a4aa12f425c526857b1479425e2be857f1ad928fe51f909698ab1d54c1349ef988a15e44f74a738d6e5e624e0c9c10cb629ca557c01518aa2aba628c01518a2199c557519fa2ae199c8cf4f2d8cce387a6dac3b715a5299e5338a4f0af236d2533c5750afa299a586cb0d0cb63cb46e3519f9b7e148c6f151938ea61d5461e51878ea61d5461f4c558cb631528a5cd7b0d7637b28a1c667163944f60ad80cf02b1425e6b7857f149d138640584e0a0530f4402184e689c3152c270854b32e203c2804d3231d320d9a04fc5d7013d3dbe29685271b4d369684b852d2cf506e606581b899eb05d467a856d0e8a5d5267ac1750add05c6baa938882430b4c260812102e20382636c1f70566620a579caf3137d2d8e636834706822d8a648c9bf152a2bce03a8af295ff0e1c1c481e111092926648857b190128e6937900893ff33d42ba8ce4921728e4524439daa0a3692019c0330c920e747b786d1121605941ce8f6f13fe40a4ace96f72c3e36dc019801515fe50847ee865b15360d0c56149ff8da21644bba83cf13fe1d0489e897692171ea40c18fab24f612b448592da9b231af46c851418e860b1c16490f591a24d92814cf6f073a1b4401981650c920f2cca6914b1da31d0c0a7c73b026f25dc0769245029e113c09b8ed0829f15040a7919e9fc3041cb34439d8c920594019839d0f523dbc9bd86d103064b6c3d48fdf03f61e7c2e49967030529267f08a48873b43d40b28f6f205214741ce4d01a01a4bcc50a4acf9a0219343338acea053192436897752dba40a4c6a49a7934e1392881c7892d3e14b470450ff9b9214b470150f5873a00cc57f508f94ea3cec6e4439d806605943248fd92286440c2bc8faf0739276684389d9068e285a843c34906962de2618cc470a5a30c27fec177230d0e768a1839d069661921ced59d002a56e4a10839d2dfa463a0ccc2d303313ecea6c8caa9847320c6114fb1a4b6314a7d7d1e11f3700fc8434affa20614b487a4add9ffa1dac57f8adc9f1b0d2c5b54f6f80663f627afc4bd272215a498294d10a3104c609881cb1dfb4e3c16d4addaca62b72019c0332572059205dc34318d100ce01981652ab60f0405d93e51cab521c2894c6b9852) (ReplayFast.packedGroup 6 0x8ca55ac2a916e52a165658ac7150a2ad41a18cae9fc333ac29c8fe09cf339e41e3895893ff27fc7d251878f121d244d88acb1c462a128bac6bd0be9455e1e38938a2a3175c11183f30c352a0e1a083471505451e340802081eb041407a8976a28747e410693228943041c2508e789227244c3e350e18af25caa6b6cd6d0aee36ca83fcbc72dfe2e7a5bec6bd0d6e2df282dc6bd0d762dba7d9d61f1f662f327f0c78901be2df496886bd195d3f6e0e098270d7a2df27e6c6b70d76336a632cc65049a2dc250acd011a063cec50a4fa581be0a340e04c6396de0d0c6314f918d9215ec1d8905a85bf12cc3aa82de9e6b1e5c1a48347293a274a796c6bb18493c5635e86bb168d2d769eb972b06822d72768c5770475396e1a4834713a128065f98a0085bf175c9a683f30c360b7c2794e4786920d1c4e34a1196e628446778e238d7a608a70bc0df0e7228848208b04923b24745b24bd7b1fa2e72537ce2305562f5a489c17d2de90b4e3a28a6e822b0b4c08a429185223cd2327c76b12250aee29682ba845308a432742358ea208d2637c72918dd37ee33b95d89b5f19dc6d740538bce014a6f4c58726c5378e2c298349bb70094a434db18bbe488a6c9c7491e290bde17b98f8897312e4b384d478ec6351a6bac74b322535be3cb92709a9b1b1cb4a4a378afe28da657c57532091fe606587f8993b19d4cc34c6f8f1a63ca62cc5852ffd3156161973698a315ecb124c4f8d72540a23bc6c908ed30ee60e85771875291e523852d0a4e2912624c34b175d3116622834b0686280a622cb65068a276a61ecb1d16e20d0c63249e393c60d2c5a14a13ae46284a5f9cb730696284252cca4d273229625eeca0f16f60d0c6374a0f868e0d045b241bf941a06fcad483370f7b2dc41a58a0e837f17b43cb83470692274c3de81bf13a128365a78a0d06962dba5a7c3470692273a5a0ce37143e2cbe1a58b80965b2cb45bd834b14312cb61a3834913b52c8e1a08c8a963b0d0464c4b118e7a396a574c7630e862ba449c4b0f9f9a11a4051938f1fb52c36c3886c730dd2c16992823b222d2c062308fa495fb30a42bf89f68f77287c2bf8cde89931d242e8953b09921eea57dcc490aea30d2575cceb186a372c5d8925519292a965528d410a4634d2574c40d0c8d2ae625e899e955b36cc2bc8a4c9557370c553c57d14e12a96294852f1b592a8e16c95630bfd2a8670485751b9d2a766e185751bf92a4e4e3857916952a066108577188929be16380f131ea24e2502cdcf1e7629ea500cce11e7628424ded57f263215fc6c0446187a20efc078880b3089084607f81c083b71d2445c81c1112a1cac3a987550bee30f20d3c4df09ce12e40784165847e41c206fca01034e076c019816501be269c1a58b011379037e50081a703b600cc0b280150c92176c10c92f308c22c0418d80df0421118600a8165034e086497985db1402076c01986490cda2c0418d89af01bf0b6c10b918b251a03bc88488d10052037c3cd8403075611844b68067089126be93989af06962a0a4d3c9a70ca619b45494a0183b600cc50085392c3e19b48ca907f15692806457866d221a26ac1a399aa834f00cc3b58b231b62069c333803316791f4e53b834b17b9069e6d8803303b6059400a87d3195e0b145008a6f01f205bc19f91d90b0e069a500c34b17a11f4e1a083451a0a2ae453746998d3228041a58b608d330d0c1a289d68a73587c638428dac3e28e2108c211140a0d0c4ee4211868a0d2c5b341db802a076c329866d051a2aac00a828d15024c4c0b287d30c9200cc0ed86530cda14e434c93e504222bac5518aa1285e2a92540c7d302ca00cc0ed86530cda14e434c828d002a1d245518aa715562ab42ba82110f1222f4b0f8a81160220e454e8327153d1f4e29c87d302c92b162c88fe094e728042bc8ca28ef7295c2bf8d76851b0a3429ccdb103b5144629c92a2851b076c33690ef14e605943bd97670f3e240c32483cf27ca076c329866d0d320a3410c87ef042e202c55d851d0a2219b400a8afa94e729cc0ed866d21dd2abe2bd8d7494e705943bd93e503b619b41468a731f222bf42bb8ae894e700540b2877b0c92076c329866d0d320a343aa8749111e230c10b87710fda26de6d795d72bb11dee0b2877b0fa7391c2a581010f3e4d5a3bdc1db0cda00cc0b286530d320a3459687890eaa2c3234cc6b7165a4f9453945359b9e326467694d917690a360b2828d06170f3cc238fa501ef03dc25c8512851b076c336865302ca00541468b330b1a07bc07c81a3261648042a893e51ade021c0e497aa851b076c336865304222cca0edc033051a314400a8033158a0a340b28aaf03b644149158c4927ca30942bb869883b72b140ed877a851b26dc29a8ac50066059470b87892c7e37ec3aa830b01f6470ccde828d268e1f4a185cdfb06162c3c5824ab981f2192418d960103da19149798409007200fcb6149b78a6a1d54562803302ca005432489b7220a2ae49f291750d3208cc6ed4ab9958a00cc55c8789161b43847f795b6960303e418d960103da0b1c164821922121e6c3cf8389071a06a414995b08a6b2b140b285352572450a29acac503b61dec3a489b715721e2401989bd158a14d42bc888f11861d547f7877095d71d8c20499772d7d2b165628c15158a00cc0b286490ed6))) (q (ReplayFast.packedGroup 6 0x17b4235876f1182220c464889f1052230c43c949d075a556c4f08aeb151e2f142eb822305be444c30d8247055a0fd41dd4aeb8eaa1dbc4618809263601ccc534ac783022742545c0df15161d5406f8789064a4034b4181c095171d5454546938eaa1d243494a8bac9e298209bc8210ed62b1c36a81371e8526ae1af962f135615d454749ab86be58bc54541378daa00849f283cb329a45043408769043204da410c54b013e1e243aa80df16aa28cc4d58f69104207024d5c09f0a962bac5aa8a330eaa037c3b788c310f21e244d58b73ab3a07024d5c2c50f2a0d241a38e5b169e274c79a95dd075a385c10c89ab231605dc4bb93652c2227725aac54b013e037c3c4961f16aa20845b6d6f7047520863aa80df0ede230c3a486bd0d7657345cb8b5909661a4e8d8869310412d5604f83470682587c5b541bf96aa06fc0e041879b121e243aa80df2c3e4a9c0c38fa48a971fd42a5403b8b1204040f796af00752d5606f8d89201a0702403c1a3006a5ad22a5c1010a96023c4034b17869e2142403c09f0eaa037c3b7854b1812201c465888d0f1255240e086bd0d76570c8c089ce900f04047b482c5231607242c18199100d29ce53986bd2aaa2f0c5b08b0583ae5bd2539c78904762c5c539454b81be4a9cb4180df013e2b1c2a592a70f1208ec58b8b0514e52cbe8ad9322962f1e243a49255069e2f0ca7989d6960b037c3aa876f119a216caa387b714e24c8c870834d17864a7458b4aeb958e027c06f854b0eaa037c3c492a72a9653ec0e0454b8692152c5384ac78eaa037cb27961f1f612916b0f8184944b1dac5228529144928b606f87891ec608ea50dcda90a5234c2508c1ef0a09280636a855127ca0f2cccb91592f8a1fa422349b19d9a3b5c34a8ebc92971aec9a04949929215ec5d0948f24aa321a4a4d48f15d5246e2bd8d9e909b65a4a4e47fd9ade4f3a1dcc3b91bae14c469c43b98a52354a0c3d2d724aa4b9a04fc755013e061c1dc87fd109a1e2406f876f11862df450f8ced165e3cea2ccc59916fa1e2448d8f3b115e4434b179086909b1524426491b99d6339cb178ac68ffb1d544a48187077212ec66180df0eda230c04f891b2ab60eb46768cf310f21ff450f491b8eaa330c06f876d11861e2450f891b16e61af4500491b8eaa037c3b688c11106232444f8789123615f44a593250e720b7c4ec494b81be1af451682df16d912ee36887a90aa21a047d584bb24f24fe42e5494987721b44779818689771b443d485510d023eac93c9209256646b494488be830f061c662809f0f121d5406f87490eda230c46488c1113e220c1dc84bb306228445a081c10d7a2df44e58b7116da2b4c16f83ad2ab628b248dccc119ce454456344bb8202252425d878901be246c5824949811e553a25dd05b011f0f5425c84bb011d246e7b482c52316160c0bb88079b0a144a2a5c7952c99061e1dc809f0f121d5406f87490ede230c2a59093100e2844c1887550ede232c44688c9113e230c3c48fdb10f222bc3de8a131dfe461cb1789d927ca2834afd96ff030e272a403d8310eaa037c3c4880712332d040e048078d02416c9f28fae8a970ee4271c1010a960f3c27188070975219e3aa80df24ed1c1e3c48e228dbf3bfc0c396fe8b3326c450d962f142d027e04f858d03de0ee407c81a30b3218c60b6860f0c0e18c2307cdb10a25166606f8755013e0ee407c858d03de068c0e485b70ed6008430785990f123f3466f857b038116de07c858d03de068c0d485510b6d00ee2c681ef0a920be4ad5803a8c1f027c0f780f9291e183a318c6d502da515428945b782a600d4ccb85650b91166667684838b1a07bc07d8549331e068c17c81c907b656ac80b43b98eaa037c3b788c310ce3422192c75524ed027e67f809f25a2037c3aa92a30f120c941dc8caf0ed600845be43b9a126037c3aa876d11920d8c3b5802119d61adc386960f16e10c9604f92d101be1d5495190930eda232c44688c906c61dac1dc8021016b1e5406f876d11962234464836302f61e24b0f8fe1064a1c1c3868a852dda1b7c05a82a91232246c8cb43b98f2e1e540bd876b19c2252c4a48cc1004216dc675409fa5a2037c3aa92a321261db44618749013e338c67784b30772334c9f28cf70bae2084b0f8c6887730ee43c486308773587c05dc0bb16e9027e96880df0eaa4a8c849876d11861e243a483b927ca120c6768caf0d7a28b4b0f8b73013e2d52241d61f0c1d0ee606f875525461e241dc848320b632ba241c78919c2537c66843b9a5a21d54951909325da587c633961f18c6037c3c48795150a1e5c3b688c310f25274cc183ad077216542cc821901be1db4465888d118621c40bd8ddb127625dcb6a936508a23f84b7f93352bf6120a976d61f1879319e633834316e54b4606f92a321263424953c7552c9d4a8e951955119890b4e16982daa54749cc07d88430b2239566c28e54a51b12dca7587b2a4e749cc684484387aa1fba2dbc32510861c1c38685b70b321b7c90852738eaa49c606f964ea4a758ec629522bac3e323a07bd7f707aa03dc7a2520fa41e2eba911ca952e522cd6b9f963106e12a5654a8b35157a0aacb84520fae7e0d3c64951e18daa467e1e29454894339e425049878d7a593247bc987263a23da8cbc5752dda465c0d9920ea32b0a9c5de42338cee) (q (ReplayFast.packedGroup 6 0x201e68189fe8bdf4c0477e45c5a59e65142f745b78a7a646a135c53d142106de33b89b681ef027c07b850504d606dc6cb87890eaa037c48c45058a7a1674b52426b81ee027c29e87a904d612d62c0859d1ebe160497c859d29a2171428c94c3026643ca135c7a90a7a5a620dbcc151ec50666a648dc2830f613c0104137a9a2519a07bc09f0f12037c0c380f7026e066452a8a330475066606f81990a62570c11d85733321066606f8101332215cc11d8d8926b6410209bc755026e0d241a3876f13aa230c298852d1126273472d810126b653248064137942614c429687390f7a12d408097b126b60eb4a9d8d0081ef061c04f875501be587c8e1818d01ee1dbc4618847026e09ac0db8199173109ae5d494d9245504de3aa876f1186211c2968137172a0666a6c8c7c81ef587c06f8187013e470c0c6875501ed063661e852d017702ec1a08fa6826f1e2435d8ed081ef1e243b780f7118614b4b7d8136830f027c3c4875501be061c5a091bf1466567499241878332027c3c480df2c3e470c0c3818d16da037c0cc961f013e470c0c3818d04d644ac460883f09d21af4ae195cd1b2e2d6454482c12fce141461199691b4509ae3c486bb036e08ec2bb8ba924aa323a0c6c7550ed60d041a38a8316be09ac0c68c708a0b44ac46188470d7a2d641a787c72dea51e4782426b8f2a1ff20dbc7890d7615ec11d41998f121d5406f905b0332553c5a093248333416c04f87890eaa037c8e1876d11860664992813719a215dc671419981be1d54b0f8789013e470c82d9273150a1db4464889f118621c43b58797187a318c0c685392c5e2d8c11981b7016a0ec45ba847b04d64f3a0c6c0210a8208cc3408b63044623a482441378e92223c657857b19a503de3c48ce319a21aec2bb81c0813f027c09b851d033206342c5850501ee16c45008aa48b6307bc07c930b034607242db96b88a0b027c09b875501be1dbc46187891e7a141415685b10a46186c52b91751771186e3c486b92a7613340e045b1826e3cf46e1875501be04dc79e930d27c5141606f809f026e06640c68f3d0a3a1d543b788c3106a07bc07c930b0a0a01ccabb990d0a972ed42918bc08a6b63f4abb42478a3a4dba0c6c51d0eaa037c3b788cd10b6230c42388350f12091c07b81b1068e1af4a6c87ed04765cfc1539265069a16c429a8a4713fa06346f64535ac3e48ac2918c9a848f1d54123927707390ee635c913a848f14743aa810131ae3d14ab083b8833304dc0cc82471eca14d435e86bb2b9a148c5cb4535813e04dc28e824707ea06647b28a2d055b0d241a38e5b0a46274a123c1370eaa027c06f876f1186211c3c48247036229541a394d904762abc519961f1919091e79e8136833304dc28e8755013e037c3b788c30f1236240cc87f507ea091c156890b08d7509c564424791261e242fa824687eb07bc2c680f9100e4c2a0cccd890331091e291824714690b7e6e185231bc9091ec0e8a5683331d5406f93e307724ae41ce4137813e037c1238199026e0b7c2be87550ede23241b189e1223e29f216fc247026e06642a58755013e037c3b788cd10b6230c41a81bf94a62ed46e987930f2e0df4155818d04f104de0cc81bf026e1ea416f43bb8eaa037c3b788c3108e14d216fc5731e7d06660df8247026e152c3aa809f01be1dbc4618879108e0b7c1dd858b0daa28041fa86bd0d6e21b45c78bbd13ba46449cc83ad01c6244c5b382c50f42462cc5881c90332116c28943f58f121d540e093d7069227821ddc75501be1dbc46187891b2e0ab40e085f5077622bc2a882b71d4e42640ec867713b10b7e0df8247026e152c04f84bb31fa1d5406f876f1182220c464889f118621e43c482ad07761af435d9041172e464416f83ad2ab62f5a1ddc7550ede230c43c81c127ae17d45a789cd2bba274a156c0df2b9a396c0e041bf848e1d5404f80df037e55dc1dd82ad24e22a9a156c0df0a960ab21ddc7890eaa0704192900c837f04dcc7e82470a9606fc3aa80df2c9e242a0dfc247026e152c3aa809f31fa1e2406f8d89037d0ab63aa964f1b85091e09b81ef0b1a03e40d182ad0c6204dc0f780df048e4a9c92d42ad813e1d5406f876f1186211c09b81ef01f216340d1815d0f8e07242a588cd10b61e243b582ad0b6e00846cb83bb07ea1e5c55b8949055e30b41b843f58eaa1dbc461887916ba070461e8b232bba06da1ddc137055a07bc07c930b0432021c04b93212d564c8a156c09f0eaa037c3b788c3108e04dc0f780f90b1a068c0ae87c70a960ab41dd964f14910eee04f875501be1dbc4618847026e07bc07c858d034605743e382ad08d6152c3c483bb07ea0702235c6b90d7632021fac0df14720cdc59143bb8eaa1e24a9f8b1d03810ab6a468136848f03e4a4741378a961d5404f80df0ede230c4238137048e3da41dd89fd24aa1f1cb7a82ad030215d44ea43bb8eaa1dbc461878903821af415683f508d61af45db83bb16bd11ae0eb96f516d50fd635e89c913a60eee2598692855b2d6c4e88b051751091e2a58137048e49fc06f87550ede230c3a48bb514a61c1c6dc4247858a037c04f854b104204dc54586d50eaa1dbc46188790f122d040e098270d7a2ed48c5815d055a527412383ad13ba2bacac842ad8eaa1dbc465888d13a646045db42478eaa1e240e086bd0daa) (ReplayFast.packedGroup 6 0x15cc72a8324830333e42ba857719d2210c66c4161813e587c5ee80cb0ed61d5406f81610ede233442d8181029e488a0c0c75501be1dbc466885b118220fc46188472c3e05ec0c0823b123a0b041a787c7223a5dbc1b882e704fa080c13382510ff220c20c0d61f1b6d058604f961f17ba032c3b5875501be2dec8ff81c10dee1b0c0a78d108197027c0658161165a06b453681bf03010ba61338370837f15f43fa8dbc8303060406f8d4f047506b604f816101961d5405a80df0ede230c44981ad0a720eec2b982e90d2615f40df43bb813e058430d41ad965a1d5406f876f119a216c4618835112606042cc8573035a0ba41dd973f054e585a1ddc9bf0afa2c0a174c1010a92631c27341ad93b615f43fa8bae830314d46c4416181961d5405a80df0ede233442d88c3108e027c0f7858d01f24c2c0d1815d0f8e05845e78cad164a47645974161816a1d5406f876f1186211c07c80cb03de16340d1815d0f8e4c2c0398835013e587c1dd40cb8eaa02d406f876f119a216c04f81ad019629b45e78df903ae499459240cb965a1d5406f876f119a216c460883f1186211c17487fd0c36205c160834f0f8e4474bb7837305ce1ed40c080cb13b60584b9f88032482207240bca030af232923fec0df0d8e07a45e38b6503ae66c230dcb2d0b331d542cc42e9965a1d5406f876f1186224c29c82e90f1e15cc30d8aad0bea15d4532461ba37a12dc55145398d8e2f82174c0df1e7106b63aa80b501be1dbc466885b1186211c04f80f92c3e283c0d68cad1a562f3c1a787c7223a4f7c1b8815d04ce07540e08573034506b604f80b52c3e283c07c875501be1dbc466885b1186211c0d685930a720ba43c9878f0c361a4c2ba8ca5069e1f1cac493de8d271d5406f876f119a216c9078b028c37037c5e38caf175d0ba604f80b52c3e283c3aa85990f1a0ba22ccc0df03e514e63aa80df0ede230c4498c6f05d21e4cc6495be87772d94a288abc85d31d5406f876f118663045f041adac3e283c3aa80df0ede230c4498d8905d206b40e083259ada15ec2ba8d80835b1cc43c581ad19090ba66c480f90eaa1dac47c936f2aa20eb428e9139148909ae3b788c3118a224c6ba41f398de07020dfc09f14f506ce0bb833e835b324cc7b8cac81ef5d7c46140cd82de324a05dc6c132f25bfcbbe870d05d20a0c0d99210816b345404fc75501be1e2404f80f7016a1dbc46188cd10b606b40f988170176033429e81bf04d61adc2fa89e106fa0754146c59d0b8509ae04f80b5035a07cc07b8817017606fc3aa80df0ede230c3c48a7d2b0217d20dfc75501be1dbc466885b118620d43c48e5b10da06fc11d40cd8176027c07b81f3102e06b43aa80b501be1dbc466885b1186211c3c480cd1ed20c942cc826b0d6e17d465789d484d73da44f98b6709922f22066c8170eaa037c3b788c30f120b14066826b0d6e17d475393ce84d71d5406f878910421af45f240cd8eaa037c3b788c906c6227c3c48e5b10da208411d89ab10ce298a05dc09f0a0a03dc04f81f3102e06b43aa80b501be1dbc461884709d21e24b0f826b019a1adc29c86b70eaa06343fe80ba84d7587c1dd40cdac3e05ec3aa80df0ede230441f88c3051a1af4ac88b670a5a03320f9c0b5035a55dc06f86930eaa1dbc71b81f3118609ac30d92709043299c45781c08d27027c282809f016a1d5406f876f118606b4b0f91c32aee211c3c483bb2c2614e66578fb2851b1d5406f876f1186211c3c48539144632bc65394d9179109ae3c485f514e107ce07b809f0eaa037c3b788c3112653040cc41ad8eaa02d406f876f119a216c07b809f09d209ac40b828d035a3da42db83250b3261b40f98bcd0eaa1dbc460883f11861e242968caf03ae03344e4459993a22ea45ad84c983ae3dd2192c7550ede230c42387890d7a53644fe823a835b03dc135876b029d0336423834f0f8e5bd40d688470eaa0b043e3869305ce033493e428d84d603dc3aa80b501be027c3c4961f0b6e0a3493f8b4103821af45e680df0eaa1e240e086bd0ede232c446852d23022782146d61f0b6e205c3aa80df0f12396c6dc828d03821af45da428d8af2294a135c0b501ee027c3c4875501be166413585b71ed2530414681c10d721af4986987514e50a363aa876f1186211c460878914c227f4160834f0f8e53642648ac703e509ae410809f01ee09ac05a85990eaa037c3b788c3108e1e244898325051a32bc65194d91785244e04f80f7238602d41dd859981be587c2db859910431ae4b414599a9821e24192900d14c208ea05ac0f7013e530405a859910422df47b487890eaa037c0e0880799da15f450f4599816a03dc403809f2982037c41082c50eaa1dbc46188c9113e1664433c7630bb61f643a384bf0a25208605a809f01ee037c3aa94c131fa60c43c48b4103821af45c045f182ee183c289860728a902d604f85050ed603dc403814f16fa027cb0f94c10f121d5406f8a850ede230c41a8821016a32bc5ba8c690be233ea05ac09f01ee53043b588072c3e053c06f87890eaa2df4542876f118620d4410818d016a02ea410cb7119d630f4632911a829f086436a802127ca0f2c3409141029e6532403c09f01ee201ca6087890eaa037c3b788c310ce28546724807813e1414b0f8d03013e03dca6087890eaa037c40394271509)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8c71781bf04ce46e41238dd91b6637e435f83b52c4e4862123d1b90f4e091c8dd88aa84cf46e435a82471bb236cc6fc83b5243221f444b94a1178d091e38688b110f2091c77f8dce848f369ca2f8de084230c6cbd082c3042e04bc913962b0611078e18d800101fa1ddc16b81db8c02085c3ff41ada18e3b3c21690ae830f0e34ca183888303192c2e784d6815f1d9c29e811f015d058644e876e829f27442bf8b948213078cc8b40fb896e4a341cd856e816b4eec3728980813f1d4c2939324803b027c00e8c5a813f00740b080b5013e053a05ac01d030e05843c480df013e02d40ed9597035902d608480b5013e00740c3878901be4f94adc81db01f504260c0801d030e042404f81610f12037c0ed81ac830300740c38109013e060405a878901be1d240ed81c12d6256e46038b531bf61b643e2409f813e14140c041adae5630e42978c18826f167497c84bd026d061e3b5809f016a06040c387a90a7a16dc25a4181835a058400e814f030106b60c08573016a027c0f780f9034618c40c082110af6037c2b980b5013e16c428e877311920d8c0d68161003a2fe45a3911f1849084606f81810ae602d404f85b10a3a1dcc4648363035a058400e8bfb186a447c5a441ad8302058405a809f003a1dac25d802131fa40620c0c1810f12007406f81db035a565c10841ad81be007404f80b502c2060425d98fd03b61e2478a81ad27b62ff44f58c1d181a14bc9a041ad8f122fec6158c1b13d2302c294894a830302d404f8789003a037c3b581ef0b1a03e42d881a30a3a154401095972e5605bc39741618fea027a084c6b71e5902d600e809f02121fd405a8505029f30e42be89f6816b0074629810901be17443c980b4821300740c08c5301be533205ac0ff2275027e0b080b5013e007406f876b011e0424b0f814f15f606b441b88c50ee6091c3b741ad835a15d45ff8b4b064e2fba0d6cb4917f60c9c5f64161813e00740b080df003a1dcc46180b5035a27bc4c38a92835b20d4449961f299230045548b4d0dc62fc20b0c2ed29820404cde9116816b027c00e878901be1dac05a808f02c2099c6d593e518621d440e086bd0359099e00e80df013e02d40b0808f0f121dac3b9972b11961af4acb888d16922d0c5a5814f04fa271a05ac275030200743c480df04ce032c35c80b484cf060400e878901be099a13ac181013e00743c480df29820404cde911704cf5cac35c8c5282c305840ed42479b561d449f28c3081f7565c0e0409f803a027c1238573106627b407d8e54848f091c133801d05d9099e06f801d03021e2478a972a848f060400e878901be040478a82472e55060600e818103b5027e00e80df013e20cc4f691c301f630ec3a9936f11f214741d6982f150106b677d8b4a813f1e2400e809f01be06b4b9582ed01be00740d68789013e5cac28e810104224d641d69252835b06b400e81db9c8e278a0d6c18101be007407c809f0f125cac176972b0a3a470c17c83ad03b5060600e8161ac3e1cba065d52b185d02d6176972a813f1ae435d8c20803b027c065801d02c202d43aa80df0ede230c047878f0f261e5c50240b58eaa007406f80b50ede233442d80cb02c21e5c0c0809f0ed607bc07c814f291e488a0b0c01d0302032c04f875501be05843b788c3108e06b43fa9096835b15cc0f780f9035a23c40d141ad83de06b4a478c850af6324a0b0ccd90afe15ec50c8f3319d1007604f80b5003a05845968be12b021d5406f876f11920d8c46287491172447c8b640cd8446396200ec01d31fa060200ec755016a037c3b788cd10b6230c41a88c5013e1d240668b2d003a365c45c878b17c2366c65d8a7b1c5e01d415582752c1a0dc200ec1810f52007406540cd8eaa02d406f876f118621e442381810196027c3b581ef0b1a03e428281ad03460fd40ae851d0aa21f1c0108d9704a20d1c9eb803d019a3e44a478c8484a32e7c5d78bbb2bba2e320d6d42309050606065809f030206b44de808f037f2ab42ba857d14c906b604f8181165a032c3aa80df035a02d43b788c3119a211c42d808f037e094411d8267194a2f1c1a782e92239099e3aa80df0ede233442d827b04ce14b453d81d724ca5bd455e427b96ca13244ed41bf858a06fc8c54267949a2ebc7978b02811f040404741bf8daa17c20d6c09f03022cb43aa80df035a1dbc46188cd108e216c0df825104762474ae1834f223a0dcc1b881d704ce276a128c75501be1dbc466885b0f1648945018ca503ae499455e41bf8eaa027c06f81ad0ede233442d88cb111a230c4048181058a0944ae1827b2b9a29548c5815d037e276c13ec1d72dd909ee6cb95c3058a032c3aa809f01be1dbc466885b1196223446188090302040413d918b20820574298827d037f1b240df8a3c84fb276c0eb907e84a31d5404f80df035a1dbc466885b118620d40c08b2d17c209445328b1b1b025cfc1538075206d0946162875501be1dbc466885b118620248c58a7b02ba06fe0eb931b24ca2bca0d6c181013e28645bd8cd900ea1bdc67c8b2d01961d5406f8ad10ede07044618879035a33a42968f912bf6332c68882190d02022c72641ad8202551c25b88f901160f1c8408e4c8303027c3b580cb0eaa037c07c961f17ba05840c0876f119223341b1885b035a053c54a8b35069e2d9488f8cb8835b) (q (ReplayFast.packedGroup 6 0xe04b4f42759b9a0ec46cc4163863614e202cc0591d71050e0a1863102c5078eabc932482c7078c18d8143005606fc14882750e0a07943fd82d7008603bc0b182170eb60e5c31d99992d520ba23adc03d1456357469d8ae1171a2e3c6098d5f06961d6ca0e463b8bb60e5c2de863b0c6a0ba41cc91712b750ba61769107306e037c6cc8dcd2d8e381a0b1c143063609d4382829103c600ac0b1869284eb0a4401582ed03c6050c174827501be441a13ace2d04ea357a174c02b03c60b0cbc6829102860bb418d876505d2085c2ed87fe85d3058c86542918286078c18d868f05221c140f282e90ff75d5c0ab42e98286078c347868d0c0e086410b802b0be243946b041e380560dac3b582e882870c6c28e802b02860eb402387fb0ffa085c0f18a2b1aba34ec6978ae1171a2e3c2be8969293a0aa41a58db110fa348441c894e83c7050c18d87fb03c6155c741809d05260ae404c8fd504cd1ff6b3683e283c7147401581e28ff7050c015836b0c0e5f4c1744143828600ac6b087f9863606b20a1c1430ed61b8cbe947e386365e8416197c3025e0c223e2d8870db917c616b80ef0be11ed68fb91f9070d1bde8fb91f92535050e015836b05d1044e18d80df0ed645347418142805700ac089831b0ed645340c5ce83031518ae18d8e830fb6155c55f42099dee4c92089c02b041218ac318831b022518ae37b820900561dac3da81fb1a520794315868d0c0e086410b831b01be1d244b480ff004a1db409388c302ae0b5c2f890e5171e2e223dac20906361bdc382cabf0b3a0e1237bc62b00561dac148c2b50d19082618d802b0ed6155c741809d05260ae40fd82f723120b5c37b829101be02543d684db276e08242b288b6852318ac18d802b0ed6155c0fd809d05ee03bc741829305721bdc10c85130132462410b80df05220e5420b8705073622da382c39509ce1bee28290d08def18ac015876b0dc7155c30285a28daf1d943ff469383f6155c694864b8636432a318c5812831044e06f876b022518ae015831b01be5f4c86345b78fc6358a148c765052216dc15c93b70ff5186ebd082c30eca04ac18441819ac634cc6ac8d510302349205fc097012a02fc1b487da8be318a42dec81922e2649a2dbc2c307ce20648b8459d82b201dc45f459992764ee22acc9890736085c1f145398f4e14d6cdd941285ef0b6c17b815089af47e497a801b07f6260c90b42118f4e0de410891e5157d0846344821704320a4c15c8969004a02541bc87a70eee0844093815105ae135a02cc059207514164088d6483bb02c40ee44e79dc21c1225dc7410e7a4d0a1ddd0b5296a3b3a169c4dd07860b4a17cd0c9217e1a548264275b2c20e543468275222100c6018910685cf13c485e42758cde026e32a8b3080bf349c6288d52805700ac1238d67048e017c25d8dd480bf0c6c0fd8e83013a091c13a82f90546026c02f8dd514fe37d417380e307750be66ea82f9097714846fa43bb8966134c43e88390d6e36845f3834b129d0be66ea8a7f0afa0be4b488e2085f312cc6fa42759c66091e18d8e832262154c8a682f880570c6c015818b8aae018669490c280570c6c3d3802b236e46d439f839505b6091c03095eb219a3b5c6a4842b084a42ccb5490bc80c30c6c3d3802b236e1cfc16d91b5072a457c32480610d6e062c40890cd1d02404c13a82a30e122e244584275a49e0e340cf918932c5062e861852b0a4a36b2030cd650636430c29585251b5100ae3d3831b00565e84bc682c30ec247d40a0812f071a0c2410293ff0c421d8416187fe80570c6c0158061288e19d43248a6b1462294c52f8a710966313a030c39500560c6c53e9283219100ae015831b0f4e01849889227273e0e1c8e582db0bde1d143a191f703160a549c0987f0ae1062ea5e91690b7a15c2030c31b288e19d43ae87a700c2472c162992501de03f40a086e5071a1d1c918918b101a545c2ae939b09161b5a030c3fb2fba0eec18d81310eba1e9c03080ef01fa05041c686e5031645a420881af874615c20c5d1f70c8d01861fd97dd07760c6c098875d05b61d143a197fd22d215c2015c02b072a57ac18d90c880570e543d3831b0f1212ec8e582c501fa05040a2812f244e0e341aa82a3231648c48fb880d09ae09d435b818b102243447cf902f20a63fec76b8f27035e0904101828523fa00ac0308495082e42f20c5c579031619bc32a8b32831739f47fc8f2503164de213ac7a7071a09d46b244d78eee076c34444bb863612ec264c7a70636061a25dc14100010fee05292348777074c1fd92f082ff3f3c0bf8f2085d334541dd82e8896b0a5437d4483a17a40bc30990d087770eec718851d09060c6c8db873f23c646e40fd8e83013a0be41498067312e43742e4855903a6136a241ce0906ee46e46e7851f1be10eee718831b0aaa430a193cc331606088c6e242e99a2a0ba471883258a3a0ddc18d87a7237246dc8f1873f05b6091c17c82ed85da34ec697851f1a890be618d81fb157e0272176c2ed240614846ec42eda1ce36ca174c1e31c610b9e879813124623bba0f1c1e304f7153431541e3a3721e9c18d81e3288e457ca22873f05b605040a29227071a0a4c6b082758572026420b8267a5fa431a0f1c31b03c6430a123c13d2825078e6b081e30c920c6c00085530f4e0c6c0718141071a) (ReplayFast.packedGroup 6 0x794018804301de067c10b92dd0ab24afc77381bb8536096a0cfc181005603940c5c0d90d25060618d8181005603940ad913d02b20b5c0c5838d0c560e14741879b05fe34a40cf860f26a601620cfc0d90c95062e0c0913d0056039400493e903161774366860f033d062e9f4815b008644f406c8705252a086c01385eb031606ecba598a3036906ee8a98d29220d060601580e50012155c9038e8327d206042ee86cd033f516495f4181805603942ab87ad021a010c0718009240e147406c83dd033e086c013841509ce00f439680b703025b2c10441b591ce1ab20cfc7ad021a010c2f192950436009c0c3818b8eca563a0b4c4e70309039618e915f288a0c5c39f82db02821322015c31b02d20394c0b868f0c0e086410b80090d1a062c0f281fb12d200c469482d70be2065c752973d0055065e95f82e5074e4932072c1690316002418e87a7070e071407291e30f061cf439f873b0eba0fec1b4914f25520a6430286ac81cb1e9c0b4818b063a0e1c0048197042e180430291a306f61ab435884a701c9065e0c580090d12178c3d3831d070e07dc0a097a109ad062e00480c127d2065c34780c1031605048da8689032f4b64172418baf4247248fb874325b20b9435998030d1105fe18e87a7071905a6004831b02d20e343ed87a70d1e1a34315821706b2052412d92be82d30c6c00493e902d205fc347868d257e085c0a4870482ff0c6c9cf91b5042105a69f4831b001205a4347868d0aae4afc10b87ad0292061a0b4c31b0f4e4e7c3bb82110cea1f8c0c3402ba1ca2b9a004c02b0012013e18d87ab0a6900260158009009e043e18d87ab05b61cfc1fe810d03ca07ec2ab8030821b0c6c17b8388809f002418d804f03ca07dc0fd814125fe34a4128404f85ae03bc0218009063600ac3d597df0712013c46d81590e0a04340878d2902d21c0425685c282d3236c69487ab303e5062087c2ff11b6432c114821720c9043617f82fb05620acc08686ef25c5043632080530b79013e01587ab2fbe013c086802b0f565f7c027800906360e24c4985c703a6167c442410d8e22168a056d58d0c6a2062027c02b0f560c6cbef80090aae511c9ff804f01572b9c8638ecf013f0904813404f80561eac18d8009288e511439e826722d24fac9d98fe280130c6c01587ab0a6a0022018d1e90ff50026004831b0316002418d802b0f5600c48f490f305b60b243e2809d0712155c0f287fa806300c401582b126421c5418d804f22d20be46b0404f8056013c097831b02521c143d5838905fe03bc00482d7312a1c5402c87410c8e24ec3454059808645ac3a38e450bbe086a027c02b0062625400486490636013c01e81fb06f2050469481f506063d4460b8b4513ca303c6068d0b0696027a028c0ab01623c0a027c02b00120c6c0ac85570e320162018c02b01de0ac499098950e2a1c640048169267200c4028804f015a0de49919792815b0c6c0ac80590aad0146c438f40809f002401587150086044c0b4916924620ac4990831b009e07ec0a08060809f3c847fa848b215e42fc17c817f08da28f2018d23105ae00ac1589321063643dc9d485ef006204bc2c0806080630b748b48f0706d60c24181876506f2105c0ac84950aae16b405680311fea3f3c7cc817f08a500c6027810f00623a5c0288eb2815b065c7578e911d423aa4056810c832f06d47f281dd102a1fdc7e1921d1ef905a6021811306360eea089c6070ff901662c0933880a302b49064031850a0a2c76040098012358401586790cfe0c6c004832500621eac1c6805125ea006c20a91c91cee0eea028c04302824a54b9e8b3880630024015867f0cf20c6c01891c925ea39dc00d841507763582018c02b048e0024192867f0cf2010c10d87fd004e10546b0867f0086086c01399010cf24ffc38c90e500b21ddc3f1832700624ce42ad8e4480631d34021821b004e0b5c0719901246206fc24593391c8a3624258855d09a6462c43f8db7188a2362004c02b0cfe19e418d87ab006214748f291b70f6a1cfc8e4804300120e341c381f704361ff43db819f004e10540288ae70226260c253848b204e41bc11e8ebd1d2a3a2c1328b828227409c02f84f5294e1254089823d1d9d044e763930f20d241aca35907680bf017c11e89b080bf412c0b4907680a3147487240098a3a46dc39f91c900860c6c3d591e50f6a19fc33c864905461c542ce923106f2086c3fe87b7025248a49918027032e105477c90e50226002402f82f9094a3dac02882e11f2a3bd47ce8f671f2e0bac0558ea280131474872849520423c347bd8eb52046403c05584ef03760022018c03104a30c6c8614031863600c40004051a15a3c748508ec9213e02ac30a8050828742a47ce82e12055044e5a28c1102222faa02fc28505160a2482c4031863600ac3d587770cfe19e4324804302820b5c10d87fd2fbe009c1058719246200c499c918b0aba1d1a018c4150546629c3a384b10776017c6968c7702222e12015c143063600ac8a68e828057050c0b1802b05da155c1288163229a4a3c0898097013238b437e803084a3050c0b1868f0d1a176c75f86490aae00ac17681bf063600e400599bb251e14d410b86050c0e186c04b8099017e1e743ad84930dfa43cc2f880e30c8e38bc3a790eb04ea1d249f988c3118a21e41288a5932da))) (q (ReplayFast.packedGroup 6 0x27e0a080fd01de5d648b88217040e1a2c991810d0309013603b87ab063600cc1c480090b4e013416d87450e7e4942026c12902821462019c0770146093c004831b274e43cc019840f094612ac20580ef0a261a2c10893068067002403b85a70636093c159807701460ddc05691f9009a0a8c257871513221bbc1338247218e027c0198d25145e305c5c88d5900ea088c74840ad8636093c004807701464e9c87982b100860b148fc83770f56129c0778559015a039426d855f1e7e1a2c17fc229218d0396159918901ca0042056c7630dca191a03bc24f05660ac418d80a700ee02b491490f30db902b618d9229015a093c15882b3014e002449f81d303960bfcc1c43179fce104a17fc4bd07420c5c8be97d4815b093c15882b3014e0ddc18d80092452074c0e59839063600243d582b10566029c25e82ff00861d3c39d893f03a6072c0778559015a36dc7f5885f0c920eec8208ef71ace35246578d34815b4fa436593830d5a1c5427380ac8643011c9b94317a9a21c6c9bf42ff80ee1bc4463851a849f1eac18d8009071a0e1c17f97a12f1a0b0c08f83590282093a17fc7ab06360e341bb8387038a0c5c1b482a10e461b441ee831b062e1eac1c68387038a0da415080010f561c8c3688141030a0bfc86143178f560e341c38009122243cc077814102520c5c20784ab08161c84289868a862f169c28c424f8ece0c2410285171346093c40c917b2d6d0bfe767842b215d0be6337865d1c4d0bde03a8d4c85d700f43278d51145e34945c8874b1ea90ba61a580752e4d0ae602387fc84a30e5c958810d821a094421784291dbd026e04d8b3a8523178c1324289842e176c13242758d961c9a132c7d90be600a20aac2290d16139c3278055182e58cc6ac410d84a243b42158ee880ab193c5724009821a0c6c29c831b021a00240aa914d00a90556004907901f20c6c08680092f420b6c8a682c903da0e14c438154821b002413287a702190996132800920f21eb408642658012097618d81ed329109468758ee5085a441a113c02107b904360f680f9021900261bb800884231e7c3d5871c84131ba4bb18f2b0e3507de87198cf044d07d63278d66837f1edc38d41b9a2d24fac773419f84ba098404b80a1014a25b20cbc4e70317141486880df0b6d05fe918923e82c743cc1338184821f06b40c2402b8f4e2e9a004c02b009e002206ac31b0a6900260158009021e058c18d853500724a3c3ce87ad1f16155c694910701b2085c06a8968821f00ac0b1868f001200ac18d853500724a3c10b879d0f5a25a47c580d5804a2452056c18525ba572423e971480631c6c172868a805700ac018810f01de03f400486cb015a07dc0f2899101a902b60158031021e03bc07e831b0f560024365838d07120acc05680d50dd61ba420b818b02fe15644c8891125ba139c1ad8184831724449f4417fa57a4afc2f5821a81ab06d43db88e70c1e5d12056c02b0f560c6c1c4838d0062043c16b80ef01fa00249c18317288a1bdc39d80d50dd602b448893e9257a156427380aa81ab1b2c38e4031801200ac06a831b0f561b2c0bf81f703ca605c018804301de03941c3818b0d1618044c886ad29ca22a20c5c6cb0dd213d2072c31b0d961c540da82070f6e1f84072896882ff0c6c3d586cb021a0e341c4804301de1c540da820727d21edc4b4891101cb118c77340d58cfe0c6c3d586cb01aa07dc0f2817f02821e0c39d89910d5a6094072417f8d9647248e5874313221ab4072d3e909e9035633f87ab0d9605fc0868715008603bc045c7b7036900ae0cb808b00560b14004831b03ee0794879804301de04a40a088e70642062c10b92dd01aa15640728ee704ae029c37987e50ed20d4c181418b8116065c015831b21e60504190818a832f022c0158009063643cc02180ef11ce065c0cf92dd0732144a0cfd169058a609435980ad815a4faa0cbc02b032e08441518009063643cc02180ef11ce022c162832303ea085c36692dd0c1e03542ac92bf1dce095c0cf82b9041218340df8637012a1c149648557013a490c19a85b9048e431c04f8eab1d9a3b4c75181b91d95091e01e89b315b62a1c56c874d1ea9084618d91c70c55082618d808b04cd07d60cb802b00120c6c879804301de239c0458d93304a4ea431598b505460f74273803d0c9e28bc6928f551721065e0158009063643cc02180ef11ce022ca23939f02fe0d540cf821b004e105418d808b288e00ac9cf835502fe0024879804301de239c0cf87a7062e03a40cb80aa83bb628c356419f8d9a4b7415c85590132652a0cbc7d107ba139a045c31b011506068b486251dcd022e0c0868d011618143008219042e00ac162800912d2065c12b819f03ee079405386f308c61aaa0cfc02b0116085c10c860103021a340df819f0e0906fe16286d6833f022c3718181801200ac04586010c0a19d40c082570f4e43cc3038219042e25a40cf814103ee07943c180a70e7a118c4b783aa833f022c33a939f042205fa0c0d32305ca0d54c51408b80560b14004868f0d120c743d3860d0bc61d7487998250f061d1c021992526460cfc28e856306aa151c0a095170986022c0bf86b32b1a0ae405483bb03023a2c6934181a18a2404b669309216900ae18d802a81cb4b7436685dd257e117cc28402b805603940c098170012) (q (ReplayFast.packedGroup 6 0x6682252c7c7094a4472264c7510eaa30c2261cca70aea325225ac6e9095f178ca6d44a584960574c9f43219b1e1b245ea425184a20c845bf44a38e96604a24ad37f24b25ce49ee93b286430944190449398ea0b04603447d876e5174c7b417182de05c408144638ede230c0e095390d7e2f9222ed3212011114e2bf8075120d10be9bf92810d5500ce0198be30d7e2f4a1d5c40f07550f6e1ed9156885b178ccd793e70d6110a635f86c713b9108e3dc856a883b0ef43679700881f0d0c1a38c72881b05bc2c3840b8986119c2b743ff814a52ca1fdc4bf2a4d0eae5b4834116fd0e9e2e78617274217e21c2c3250aea57ac55043818e7a1cec1d5437b917a2bbca02889709950de62f48155b20e05521b4ccab19fe0d3c62643358016099a193cb2318c509863538260864b374c91c8dce855b0ab41a383218692277a046c08d08460c84876408d811a441a17cc2f90d8a1b1c5ca408d811a43aa190c41d21f10c5e23383aa85670e841ff994a85630ac41598dc085f32eac3648d6a85d708ec62942d38cbe0aea164ca09191601d45b542c78d9e4b7c0dd86aa85670ec41da8d8c85630ecc1da8d70852b1e743c142899cb61ef212ec56b0ae21e7ca9295ce84a30d2c1a38a1c849f1e2c65e424790162c020fac2c51272641c0fa42118e9646820fac74302aa24e20f2d8670696557a0cbcde30051062e12d81dc82d33f4c1c24163868632ea0aac45d25bd0506200844a823b1d2c3a68dbe821f1b6c70a40e9a7aa15aa072ca4b06962eb206ac78b196102fe05f86c30d821afc5cd40bf817e2f443648d8a817f1b143638ba081370d5c46740778d6a0774abb40338d861b1c70e4009ab721dba000c00100121eb406a4009863600040048033009f002cc734033809e00040198ebf03da035407c98aa809f013c00040338002002401985391d7e0ddc06a879b00724534cdd928f042e0e1404b8099017e25a416290f3004a177c2f981450d1a4aa430794591dce4c8404d96d70cb20be403b409b8d1a57048654033800214e434780d9218d00060198ee3000100ce000831b001200cc07280210cfe026a072c0012c0600248dc800103da000418d803312b2006c0728385071a1e6c3ce80f924be395c1b48097233e021a072c001063600cc4ac801b004a039430780f9057e497a072c001063600cc4ac801b0012039416d91f70c0a1a345748295315a497a072c0f9000100ce00096010066000418d8009058a07b407c825d02a20e141c698ab023a13fc01f83691272025cb83809f88b6021a019c0012c0200cc7f3800106361eac16282d7127200fc04f83fb2819027e3d5888524c62bfa019c0010066580204dc75f288900ce00482c5006646e40c2403385ae39dc163821b007e47dc39f8743058a00cc04f80092372002434780e88067000418d80330d1e1a24a5e92d903e2497a019d44502d10006000831b1d060004004803306f21eb429e85ca80670274000c009237200240008955000200cc00440558f9e4ff450340018002079c02a405f80be409202ac09b06ee000418d805526fe039487982db0642122c01f8de31271039618d804326fe03941cc8ead224d039618d848b316205fa02ac00101360c6c004840d00aa43cc16d82c90642144c3478185021a140c27d81512f264fda02ac009013603941bb831b00860b5c144912705ae010c3479295043640b410580550a020432072c09b00020c6c00480e521e60b6c8fb92310e860b24190848b07424dfc289868f030a03a6a5b810f02190396000809b01ca4dfc918848b0732569c20940e580120b5c02cc0430ec60164c808ab8813700040f3809a815b181c345405985ae21cc07780588137026c18d868d015a011c021821921e605a2056c09b0d1a0c6c056800105b60b24307868d0636058a056c09b0d1a000405680ef0c1d02b61bb809b0d1a3f9c1f184e703e9026e00081e700121d8c18d80ad05b6010c04d82170416081431940ad80020b2416286450d1e378c289409b85ae268c077899e809b0e5c16984e680030004004895500120004019c2c32f1a5e84b2c98e701de08140144001801246e402682a300660c6c1bb80010d1a03a40a090f305b64fa4164809b26fe0c8404f92bf2b4e12d4072868d0359026e9f480e90d1a0a8c05682192b4e05542ac92bf096a026c072d6d7048e22dc6aa8d5f2086304a03bc68d00ee3cc4830910101ca443a0aad5a70d1a4b7427396d722921bea0a0c04d000200cc34683770636002402182d702824dfc07795a7013e25dc280914904a23b9c0c54141808603a434680ef015a569c8a481410ab23b9c04d818a828302b434692dd032d02b61ee8154800302b4000410f89560a5418d80090a06054406081e5014d000618d8000815b002405685db00860b5c10b826481cb1a5464840ad86ee013415180330d1e0bac1ee87f8813f569c18b409b8d1a099a03bc6590135013618d800100660ddc026831b01fa1a34474902d00ee0b5c077800912ee2b9c128850104cd01de06c83dd0f8243b2026c37700660c6c00480ef01fa0b5c3b186e5133e099443982050d1e40b4321805509ee0942019c00923721eac18d8009049e00cc3b3925706f21d9cbdd895515be1f8a019c7ab063600241bb807700660e24026840f0816027c87982db05920c84289868b021d) (ReplayFast.packedGroup 6 0x1e4c4f089b303ae1b643f89248939b07945c049bf88be17b43b597630d163e043b788cd10b6230c44986c7137e270453a8b331e5e380a4e0d36904fd26fe3638ad710de31bc6648a17288233da4a6c1e5003a06fc22f85ed0ed65d8c3458f812b721dbc4618893114322845a995b90ede233442d88c311262acc437926513e2075c62348a198062d0c4378a9e88d74e2c2a2846a8d431a848ce47fd84b225c23f8c595100107962f681e50ffa31ea0f2c7f10f1a49dc0f2478d8e561ca43aa8b53189a27dc4e686c70af208420f2c3770f1a25340df876b0fe21e343cb89d10f2a07949b492f68f1b1fc43fe846318de070493f8a531a9636e2231c78d0f26118a3fec1e7037d1fee2c5990889b7163c25b845f18b260cc1d6802309b617da3f8c1bf0f774a2c000446b88be1b3c25b92cf07924964be081cd1a7d06fe2f687bb037e199c57c41bf8bda1eec0df87f108d62834c3b89be8fe317b46c49549138213ba235c3770bda11ac30e87bb18de1fec3f8461d8c3a00023fdc001017e18763d587fa88d71eec23583770c3911ae3ca924108d51876adc87bb037e361cc3b861d1ae51eee3dd865f0cca199c450800106ee1eec33380df1fb231ec25a87fc937f552427747bb837e1eec3629549168213ba4a6cbe1069629ea3ddc6c5037e552427789cd0eaa1dbc46188930bfe0edc1bb89d08c9b380c15d8dc884771bbc20394e883fb0c6cc1241bf8f7606fc06f865f0c9a19943338af515b2060c57841bf98de1eec0df80bf0fea1fc20dfc1fd0f762834637801d30ee30a4521823b15da49046ca9547037d07f61bb81fd017e1eec63787f19852290c57c8d9f1ec62e943aa834b283911ae5ce834b147507f67f389bf00021eec47d89c109de15cc2358545129a1fc481481fd0f6e274a4e0ca4306962e92235d01908d6425a4dfc6b50b451eee2e587bb0cbe199433388a1914200723ddc5cb137e1b145a084ef0afe4b3457e87bb0eaa3a9c4e049bf8b9600743658ef30b963d8c5a089be93ab0a8c4c149d3920e167c4fd45cb80021eb40fd85510b952746529834b1769273e6248a4c939b27dc1a58b5293930edcbaf46b188a2092c35844d5876e1352455c74910a62154455888e938f01d4a2849c18d8a4f3a4dfc6c509dd26f62bf84ee91432cf47ec8ae7096a4ae43fe426b8e9209ac3958729114126de41e8278829f053c2bd857d139d26ce328996e8b2f1b342cb494f8f52253a25ac67b096916ce44d85b2936319dc80542d785ae39da220c44121a9165e0528596935714b4a6b46f981a21be24d1c6c50d7e367a4c3d7550b55260e18d8e8289df31bc277496f8f5626524b6c2a90e1913e61db83b31a6909d603384f882bf1c8413a815e929f1604c0c494b896e26024a4c57b0a5e0ec448c490192022e924a0c95f2351048e091820e921f243c2919214924b1b0c3608b6e923b167c232925881f7160c0bb80fa92371e246f849198e9221cc461876d0e525712439c87910e5243e48786b70d8235e248ac0a523e503d63a080f52fd9244e3ce8568921f4854291914a920f4b4c9b791d307362c3a3ebc91b1ba50c363eb830c845b08b40ee49018d921b045f248f18aee4de2463c3d30782259a421c8c906c6230c43888428b9307ec2e448b78f162b0a0e1c1190ed1049e0ad81570386049a455c729121d227622f94ad30fa0d42439d2cb111d210e88c997908a2210a422c57f2a01210e36c8ee690671e840d481ef0f5d20c61a18be48de31bc45a948218f5260fa40ed2b30e45205e52186c913c1205636286c7168d20364068f8d141107ce0f9878b09df13bc0e041f397ea1d540f9481199021b245b0480d86860d144f04803800215cc96d8a328ffb2c2459589c515f236d458a41838d961ba433d81828ff719ec7c147f99b92370c584886f1769136626c95be8fef0c2409794648fdb25dc3ff47e38c3e531a1d4c79d07511f8633194c889a315f426847db91c25b221c7d22f071d1f661a494f28c47178c31147cf81de4492139c2a904e5189636186248f8b095c05347c19952325c28f8c9e8f7b161c0b680f28eb700fc043438d81f207b418d838d24be0afe01f82be89b339e469187ef05aa1362396c34110891b7636e8cb489931324b954715a9e25e5a264c4c903811c4615394e68e0b2ecc5df851f17951bee10c867713811bde16a973c830319dc0c046f19f762274b1746438c8630da371c7410d55190e3218c408dbb0edc4a046d7a99e36ca349cdef1c0e147c6e6464b842e18da30bc617152e1b2457a46438a3e312a31dc7ed163e2c4c28f8b068c6f25dc87a463587e640fa319c3cf2f6118ae5348a510a3e2972045d9010115189615493d08c37192496e80de8a6b14d45d186c117c5185e36186c1151117ce53c85791c0d14e629c8a1d068a31ca2f8d4571dfd171e4ef8579179516e67768d668b6f1924108459dac9222e2158c2b1124915763a591768ab30c5c0144547976635c403a8a508a7b2f7cb1d8bd28a730d241a08a0687a30f4447c45358d921b0c6ce451b93221ab218bc7b9062d0c86c3b832082ab239c0aa80288a3345749524517a93e56f42b545058052119c71a45019be2148c6e744ff9436148c2978d3c855b1dac14482ad0a462fca27dccf30a4633b2277c72b0421136e2e682c689af12b4ca544cba4fe)))) (q (q (ReplayFast.packedGroup 6 0x20420c2c0110d02089c96e8207030a231c9f4825f0e41061611380110d021b4410392dd11a20f049d781850dd60c9c3ce8727057e222c1c181a0864f1a0496e80f311a1061638e879d01e500462da8021040e06149d78227002216d43db8043007e64540d0879d0d960c9c9748722864f1ba43454185844e00442da81850dd265ea0c2c5b50042161c4b084f9044e1b2c00885b50f6e011c01c8043007e551c6f493e91d4a1c8c27a98ab322a075434597631dc611442b38185132a491437b851d214a2c341b4987130be15d41da9361064e0dea37bd5c121b61bdcb90499585aa053446a90e492c3089c36589610dae1eda4b0c5b5004113e62da80210b1a13e23eec58d0f523cfc27cc7b703de4802273c167051f64543db4227ac3e4a12008c0110b6a1b4c103912d0dae653c3db4011840e44b400886ed051e1c82008c207225a00443ce85b500421edc90087ab235a1c843758960802316d452c961f132a1b2c11392dd0022297401c97631fce1c743ee84e7045213e48764a5d8d961a9c38e4a59840e096c9f492850dda1b2c38f45b594b200043d1820730f6475c12d92850dda16d252cc09723ae4f9a2cec6bf0b390f361e68210913b1614367889c89af0f2c01043cd8b0e117c1e697f519ea1d0426b4597a57e165c9f344718cde1c3213cc74b0d92224c41a888f294211c413c4489a2d25aa424449b78bc61fea2d9c74b055626dc2d945098a12143c8b545078a1a141c8b54a578ebe1e1252acaa52da108b6a00822d2269110e2218f8f09d63e22522ca45156a33c227ccd5309f2349a525c33905264022524c6d522652916157919482bf1ea40af42618d9a09822efd1e90086085c2ef8946947b19d43c045598ab20a9c8ed455995220aac59342b38566156251dc21901de25dc30582171446156251acccd14673494516ca2f145a2e4240ec41727d62072516c2a71ea928ae4e691e8944719dcbe286810566622477340f5879e03d43054a1da80258ac19c45df8e82177c091c7671242048c0144925924a471250dd6892649285e36a85dd1139285636696c482b71fa4c91815a8d4b092c89b42618bba077212fc25f0d4a0984b874a139cda39aa1c2c6d914120e12508c2113165283e1d795e105961774a344a098bba52b2503c6830631281636194072bfd280eccc96a90c1527fe1029134878b0f141ec892093fb1d943f8867b21bd27eeaf089fb166e2c1c57286b90ba20ed42ae47f9840a1fe24f2c9e513f6533459b49fb95aa0d244e149f3872a658484e49f1a4960c0a3f9c0012f1a1fcc4aa415baff6056a4f7c6cb13221c724f6cb3f0ca238aa4f5c74b2009279658f85791385278e6e685751c0d277e58f8575160d274e3b2871b1d4a3c2a1bdc74b06f527463c58b6a939b1d843d195110f0604bc4d949c1a3c626fe2aa800093670b0c81c44599c1a15d46ea43d18d9e026422c8350820b04141e8437b86f61cc439994310bf9263e6d083b71ba925ee27c9646929b4d2ca5698b52f823e2c0e6897a926316e471548dd8d9e4d2c22f83ee914338342bb8da08fe7047c94987f3045e237a444d74f1641201e5e6857517691ff616580b48ff73a749e0451b8d96146a3fcd70527fe1c8a3f8c0a50542104432347e784521f462f182088f1b11ac00e86cf00fa17b436b87b73206086a112c593044900ee8e1803a8daf164c04092128d57178c74e94da8c9b164c04091a489af1b3c8b186ab25be01fc4bd43ef89ae1aaa108c3cd0e820842112c22501da0fba2fbc7ab2706164c1c645bb8f5a0e322cdcf6f0dad136e159831688d717b403e846b092703e418d81ed071a4bd43ce920088d701f42f6816a886f191c21b863e82d703e418d81ed044a4bd2076c16b01da068a231d20b07110ace20182b287df0fbc9e0825900510f3622f94628423164c22f94ad2fea05bc67a893083ef4abc3f3898e83e7232c44688c906c6230c4388fad017507963fe8966837f19346ca41358d8e084203ec5ed079a31ec0f283cd037e11ac0f9876b003a0b1415b85e30d9e161422f94ad316a1f44cd78cf50de6237410682590f5e4e248b180a726da07243f4888900fa3db43fa897f0f7216ec09a924d154a07da0f9c4630f1a07ca231c1e5003a11ac2f183cd037e52b4c5a936d0db2092c07f876f11862324423836309b6124c2528ac308c632f2249c8471ed2346450f8c7509265fa4196880702ba5fca26dcc5d180e2acc231c6bf2be107ce0f283cd0ede23241b188c3108e224c0df801d08d6178cc5a824b295a1b647b4846309b65b842cd85f7094a28242be81f28bef346456b86251701166e62e8c072bde2d4a235c3cd0ed606fc0f2801d08d61ebc3e8446b83ca0f34adc81bf003a162c3b788c311261b3c44e8b4108c617349b485f6879b0f340df81e5003a63146fb43cd83ca00740df845f2ec61fc43fd81bf03ca00743678135233a0f342c2845f075a11acadc876f1186211c44985ed06a25aac450894d094a2d043fc927f04d61b1c5b5859b12fd25360df81e5003a11acc18894d04fe2764135494d83ca1b1c5c048a1ab721dbc461889303ca22823f8c1e5003a06fc22f97632b721dbc46188930fe226fc891886f13b11fc64a681e5003a06fc22f85ed0ed65d8c3458f812b721dbc464889f139a2e4c54d8bcd17b6079400e81bf1382) (q (ReplayFast.packedGroup 6 0x1f3cc48449980463d5a241d961090612620e6c1cd204d130601c83f786360fda24cd045221e185487c4483a08e184c87d41cdaf36120a033c025004600e49558081087e10d426080250046002c6d798410232019c8ef88eb2f46126417981cd0aca264477344998016007426182d909320d849709031003a38ac59f822318bd020604084c380720fde012802312d103863e782da81031504188811909820fdc28a8081080a4b740058daf3082130c368936524f61d0c3ce87ab0f52240c16c801d003e038471595e10aca66543de84992b3609449708b3f1baa1d3445c8841197e662c62f44c3801636bc96e83950982008cc2082d91576130c715996106360adccd289f3213642147a784cf1ba2195c58344c3863600721fbc08125ba130439d850d0c1660dc3cf94d10ad1020696e84c1001636bcc20811923be531c42f839506360adc00e8e2b334a658480f89f28097012c21580b1100a02021ecc6790e2d05b68a6937a810300bc1fb401f82da130c4038597049a15d41ec97e5054e007c2658d56803f0f6416e801f010200744ef44cbadee1b4cbd784ca8b2f15d41ec82dd003e020400e96f709961d64b1e89e2898715d426580812c3e0f6416e801f003a5bdc261963d0e3d15d626580812c3e165c1ec87030996201c040961f05ba007c00e836102da0aac1a797e5049a278c15b84a5863e419a0b6c01f0f610206b7b84cb042202020aad63d329d0206b7b86cf099615cc252845f02da2a740408154894b0f64b7b801f100e117c3cc97630b2e1ec42ba84a51092225443788888f33165c63f83d92dee007c40387970f620aac1a787cb09491c5e3d1943a87b31c5c1ec45759c0615d46e44597995615d464c4385aa6221ba00fd6f7003e0e1222cc45f0b2d007e00f93e50001007e444801f070b05ac265401f8ae6007c63f8573003e0e1422c88070cda11d445988c50ee666dc87f445988b21e6426587a707191ece154882a8f33132c2b9939b0daa05aa3accdcb0aea38120aac155040e640a396c31d3302000238fcc970aea32a238bcee3099505b60b684c52f810846108961e89231d84b6943d9987215d4626408181020f6424846f78ec20c4c3c0944b23c91bb62c496e48dbb1b0c9e9960d226d1b5e73198048a0b05dc28240f580421a0407a469182ee183a315c53706a64ea4bd0830f280256940b4462780221c6a173d0cf05ce3e7a275d0a9214213ac85346258eb2317a311c2c5201116d61628a4a8ab7189cbd441f183e2029a29bd3a9061e60949d482590d9a1774a7e80012f42251c06888d11475143e7ae8bd489fb000400e44f98a86295a272c7a5225d129e3ae959888eb1b0caff43dfa5ba011c10b922d05210ee6097973c87530c7c74343838eba1a221bdc12f21e50c9e18f8c78853f1d7451e425d8bb619d43ae958f1212029414f8411263d070e6a087570452356c6a98d611ace173c1dc41bd94561a2206ec67907f90316336862481871634c8440b98ab2341456682a916ed024e3b787511ab5018e368944903861c84253947308d21ba44ff86d103861c84a39885f008e512425384690dd24dec3d18063012602e425b87b3042e266428980f10ed2143cb8140b98126018c368944903861c84a3984a708d21bb4374885f008e0f7c9bd87a30f3a24ec4cc85130ad61da405c84fd0a1a029c033844c81271b44a24905480c71b44a24905503864dec3ce87a300c6008439086d12892129c23486e928e6217c2b380dd0ed251640ce804712e2159429b97d880c7070c39086d12892129c23486e926f61e8ca39885f0ace03743b484e90aca05740ce804712e21a44049841b0a2603142d2817301ae2644054950b00ce030c0ea81bd044e018a0ded72130de03ac749807518520b243968cde80c7018c0de8edb206a3ca4417905680c73e1c7628fc100c506f67d181bd00c63b620e1c1c30abe1594368944904ba5384289425d8da251249f481c30abe64ac1728469064e1e820e1c25d03850cbe523862a84bb1b44a2487410bba577c1d4825c84bf294c5da80751ae5070e12f87170da2512425384691f0652a4a2c992b0ab6217c0238513004626648a081c305e71f3cb8141c3819e0b6c179831f0385097e36894490e3a097c193c7ab2565097e23485dd25ba1ab402388ed27d1096e368882084874fa438f40dd8e8e45ac06e8988844f3b74113824304824052113cec5047e3ada104c441287d07de5e181d716ed06861a395408307060c771818d88d600720c1c183096e178c3b299308307178c0c6871b0dd208241068183096a3c2cce2873d0e4234dc9f4418d8bda1e34bb186e90e36083433d955d0d96164408393830942470c0a6862331561cf40fb84e4830b00542774011840e00440c286d30dae1edcca686810bba44b20c2c011049606143db8043007e096c324867b0d0a1f7411385871bd2551cc8a992f02ba3b8c0c68a3930e2068412f832b2b72601a0c6c32f2b720c9c0c6837b0342601c196437bab721cdc0d0913b05822052193c32f064e068439b82c1102a43f2197cd9308ea0ebc1d5825f19121b7464b4327ad46230c0d08847065a0cbc1a1986e84b7096c0c287b7008600fc6f4425b840e096c9f490e88343068465f425f8f16364c23a99c307561e64425832d0582317a0d0c1a11962490465b41a1b0ee) (ReplayFast.packedGroup 6 0x3cf400f48259cbe4512410cae71aca0aa4b044815a7d26094ad2481185160fe2396c72d056d201eaf28a8e825b3edc865812d1ec12016af58dfe8707460c1c184e490030d1c363883530aa3ce2230c5732d79069e2c48461034d020e0418ee70f560d8403147fd8d8a27223f4c0150edd1f2625b87c9120d0e161c2973e8fcf1c1cb0347798a5e4bda21fc75d0ef2280c133425daab610fc12e45df95be177a2d8c2c30672233c8798207280205dc0218e688b173b8c2d843cd879a587a24cc01709310f462c583d089ab15ec26a40498cbe012238bc57f0e2d1c4e1a387128fbb1b24422403b9dc600ea3e5c5e71e011efe18a934e8f631bccc5041e381be078a3ccc7ad1c9d1d662978f908e431d344394317804e0c5a38fc523325916c62c685b087eb3b8c1fa46c18d8225b238bc6c92b091c4e361932c8c97086432545198f52146223ec57b08f9044e02381128d63154c86e46af862a432a350c6c111e11a4618f8e788bc31f9c06c44839dc61e3212ec6d10bc2556c12e83c7090519e61898a2a894b0d8425245f38ce61f422f0c6791b6209722e3d3991b7116d615b908a8a7b1dbc46188c9106a0d8c267c8ad103e57ba07ac6d101e912566b486b1146d123e1e0943e88df158cc14445788be1b3c2168585313e08640fa893b249a1a442b7443db1622922219c8e90c050f5e34099be87ab1e9c4df95a087930c7c46d43c38ba215721dec5dd2ee90e7e1e7861a84870f3c12142558d066102121c67725b9084629b846a83e715dc0f941e98cfe451a0c9cae5007a34945c88a2f199a01d41538e3d1459020e365824305c90136026846f0f5208442c2819303d262c422f87ab058a597c041809708b907a60268585007e597a0c9c1930032006c71d4193858a013423798b108be0ef423787ab0b0a1ea4108804d3162117c033845b005207dcb2f925d0fd201cc29e8457058a095400f87a3132e15ac948815d0e42192479b83110a2645acbe290f30d161d3c07181e9088e14740c98251299a38820c9c7890ee6593c4618d010326286a0f4c01f165a133c71887730f3256dc461819383d220240c94255809a016e08088f8809b11bc3d482110f561e8c1d6805b096e0f541e183d7079223bc3508067009a1b944cb801d32821edc22e82512bc2595c99180a505420d34add86490e3e095471082512c764e1c4f285c711ea226a12ac5f322de3862026c46f00b60f5c1e184b707aa0f243508067005223bc3d587a30d16125412a925908ae4a443909853073e10cc0e18311009910ce1059568873f1edc2da425580b611bc2c287a907ae08443d586d30a7a664480341f784aa554a033c0231ff9016e023846f00b619243d4801f075a08442c287ab0f460e7ca7086af1282009c0fb82070416181c4b8895b1b260d3400e806683ef0e7c357805b08de1ea410887ab0f461614a708941004e19241d682070c0e07da1dec56723150e7e02d846f0f521eac369843308de1ea42c287ab0a7a33d4369821106a2026444381771f1612f404b87130f46009c8f08399077a0e7c34587170ffa44fa219c5850a7a33d410883510132221c0bb8f8b097a23bc014899f0866081c4b84433842216141a88099086612f4b5594690ece1784247843d23bd14f622b845b0aca1efc3ac405b808e0b1402d80271b62086a02dc6d308de1eac3d4853d0f6212f43df92c702ee00a43e5825900b51f2e2c2846f0f521b4c3d5853d0f6212f43df92c702ee2ae4a3d821125220d44369951529ed1efe25e85a908be116c2b288ef27f61d9c9c447b184223e2c023808329ee115c22d85650eb34bc4476453d8b0a538429e8047040a250229ec6af0b0a538423787ab0a7a12f4a3d85690eb22624162801915724a4439098e70b691d66357820722591abe2c286d308be016c4008cf504b23db44c8453d88de1e8c3578d930f52007c10887ab0a7a037c12896572bc222f444b95e12cae364c00f83ad008e3f9c3db8971069a1d645948bd30342341a3accf191c6114f623787a9075a08443d587a3008e3f9c3db81f792e20d346c9801f00ce1e640fb87590a7a18ec891972a83ef06c43b988c311261ec468089d716ee07dca3a47b1a9922f823cccc6f1a9d14f63ac801f034214f484994ef165a60bc680475983d24c3435e86c715a6378229ec1c1034253ba033c2512cae14f4af0871f0342019a357c58529c2183a282c93f0671016e369845f327e640c357850502ea016c4c8471f9a26341c67e963a8e2f1d8c3af868a8d27346c70681d714fd050610b803911a205042894625875a186a30cc0df2a75180e11190268b371d84af941618ea2058430c43f987f218543df88688b2f1e8ca0445758cee384a28ad87b0b69143633d844c899f166c34944cb9dae08f483b44c3855e198c35f8f39104a214c12297a710a113064749026890745e464e8047256110fe2188c9c8113037c04443ef85560d1c1b582b71cbe1b72179d76d32750466ac88bc70d863812033cb370f122c7cb0f94f3138500e603383c10072144a040c7510c49019e01c8541088a10042894039b082002c6d780810c06182403384c105e610fc21a80390932046447597a30e7e130c1f78395003a002c24144c382320094011856509850bce01c8435087e126401280231c56007408c88eb2f460fbc2b282f28987))) (q (ReplayFast.packedGroup 6 0x29d45ed82a705d10b4e466885b05a609fc3b58e15166629d45ed8d9524ca5cfc0eb834d1c0636ec82a8a0104b61a346d842d38c56276413f80150e922ccc53a8bdb054e148c3638c6f09de3d542be8d951b921714b6582d32cce3892169c04d113a17ac2f48e3a84ff18ac68741838daa653c7a14105820a1b1407b846b00fa15fc169847b16ea2d2c5c387550cca0ecc3b7827f11922f141b1818317921c34157880688f7041407b807d0afe0b4c23d91c301fd11ee03e8b930aee1b142c88665076614c43b788c3119621c4446847b2dfe01cc0ea95368aff1e342bf8d870f1a15fc6dc82d32ade007c07b86c5170e19943bc457f85a615fc2ca82bb0cce1994573459585a61e34693857f0a5a19944d583b50ee61cd446188930bf515fe07b857f0f1a2e522bfc5950cca15fa2cac2d301ee2e122bfc6c50a620ecc3b988c31126630a169c2d32aa201f2169c1bf05a60414333857f076e007c07b81b12f722a322bfc0f717690b4e0df878d01ee03fc3b788c3174a1ff45da41bf831a04142bf8595037e12d42f88c4d18720b4c62e45f18d8a03dc2f6875518f61dbc46189c9176916563629240837f15fc3c685ed1fb206fa2bfcac500f904163c680f71749040e162994081ef040c24180f6820703dc3c681030a461b1c2f6924114ea1d94adf40f7820615fc08185950be2180c6ca857701ee184c4618a27196e587c4b78d0f068e6304a30803d020a2542318c8ef067d184ec9d91c31bd5180e081818301ef040c36385ed18f6180c1d680f70ee61dbc28e91d51dc603fa301c103020e23e22f8c595020617b470198bd2b7d165636392408aff350c03e41038cbe18c42bf834717d22d046798ced19fe587ccc18595020515fe301807d031a17c430986270afd197e23585ed2f1a1edc9d486031dc62032318c5ed0c62197c34bc2c3061e5f0c8f7465f8a4618c430183470cbe0b0c00a86c721fa1734a34465f9dc666ca301c0150c0518c603e818d0c62189c2f8463188d615fc3c68613068e33fc2358cdf0cbe0aec67646138cbe180e00f86c709dd17c6235801f0d8e1e342f892411a3e13ba2f8c6c7068e49042f68cf719ce335c56782ba8aff11ac00f86c7167a199c3c684ef068e44a467d82bb19b5148e0bd807d002a0d2c36385ed09de007c1bb834b0d8e01f400a84ef003e49047f385230ede1d3cadf45238af2007c36388c3119a224c42d85f90b9a15fc2c5852319ed162e40092648aff007c58c8523aa8e252a280c50100fa1b1400a85230afe0d2c4de457f8a0229ac362807d0aee2d040c245238a02278403e80150d8a15fc0c297230576350c144450197aa2cac6fe8d0914e2075c153926509ff597417444fb86b2347224cc613216d122e369872288fb40b40d68ae6877f2b544e181d7163d0e5e3b38409136219dc24c87cb11a10d562e7865102690c7618e92ba867324fc19d431d89524b9433e916685bf45a424541f9b1ee1cd426a402b863a00aa0ccc60727b103262f180c90d4e191a086c3972d520432015c7a70f0e00ac3428000805718c43d3878700021a0c16f81f9033250240158b2b1e1e226443f837706a900ae01591e311d207e419c860318990ce63d3878700021a0c01591e311d207e419c87a70056478c16f81f9033250247878899086621fc6218eff06ee30e21aacb1516423bfc584433998a6180c59542df85be07e40cc87a70f0e192419c800106ee13fc34185cf09f658fc6e985f10bf10ce627f83bf05be07e40cc87a70f0e19243c1873b0e7e1cf401585ed0b9e0ddc3189825067223741aa81dd0d6a17e444c887f0a0236e4259847d1b05140677f8dd2877f0efc27fc7a70f0e00043418e1e877f0ddc0fc85cf0f4e1e0c16f81990e9e478c1df84fb8c62382a1dfc74b18ba32f46e9878b058250b216fc1f90f4e00aca0491e3187e23a43018b3c83f31e9c3c1873f05b607e401581011b9107e63d3802b281237ac3d3802b0f0e19240cc80010d0a1a0c3c1873d0e7607e400084b31c52385470186bf05be226443f84d524de365216fc5ff29920edc71292071b2907e677f887d112e38a470a86bf0bfe53241db8e2511ba36520ccc7a70f061cfc92340318d1e1a2c3748030811307e4a1b40458d2e140404481991be202241df801d1dc6011406f84fb1cf6297a044c08905bd0efe3bd851d0c61022604483bf09fe1dec12d890f008a147406f8749123618c4156858b14be35f46f98f5481131dec12d84ff121e0efc02285232d3e02242918a530696152a27fc5010f1e0efc3bd8a0109fe1adc3c487530a460efc3c98a248f1f0efc3c78dac8f27000402280df19860d240e0478f8ef614bc5008d4089ff0efc3bd825b09fe28043bd825b22da0efc022890f0f1e148c5278bb1069602223c7c25b14b635ec12d8749167a2ef47aa82a3130629121dfc3bf0ef7369434bc10106ee519400e458b83821d4c5e0404590560114799858b154a4a2c30ccee30039162e41580451dc616ec00e43bf8a3a162a0ccc0df0ea649da022c0451e7a2a92022c82b0fea01143a9852310561e3c3c9879701be3d8c6e7876f1186224c0cc88a304b6665c9f28dd308a21a5c84740458a3a011407dca5f0afa36b2022d36f096e474c9c587c9008a0eb41df83cf01f600a4722820b0e9e1dec3c9807d0c32252c13f8de69057) (q (ReplayFast.packedGroup 6 0x486a0d6c0b50732204c1618001251e002c95a8fb4809f0e6402780b50732204c00089150fa902d61cc8e3b073200660118019062246f428983e2809f104c208822f31cd006e02783a507460e8400d8025004e0b0c0008311103227e405a87612766105c04c928f035a12fc345860512262072027c311009d083e32a865d0452096c59e406184ca176c10d404f80c24a3c04c804f082101861618001035a0b7c10782ed22e6187c31696e911be073c28592bb13fa0d948de90f3025204bc2e1806085db083c176868a841f204c16187a32a22479420a850309ee083a16fc1ad05be1a24176c5df08290b7e27781ad090e192440982c3000219d48b9861f0c5a0b3cb749519039e142c1f391690fe265d49ce83270132569c1b2801f20de43cc05c80430f6e04bc8fd86b321863a2416f82ed141a5332277c1ad10261a3434785db0c5a0b3c28944bf8ec218a434640e18e86179407044698b0e47aa200c4bf08024caa224cd09262e33b2206c3ff25e10e9e32883a687ef079c23443c58892052c2224387878a0e1a1ecc3612d5614521e2c81526450dfe3ce878686fb081402187fe802f005c1fb434f8f465482196c1d710c90ca632b8474859b155401542bb8d0a547a151c31f098104de36181d7304604da14dc31b0981098e1bf82b684873984412423f9efe04ec8244211a1c640cc11f907a83371c5412d9734831302841ad87e5060504de429837c80e31b440b7961f081a07a42ee9741002218c2037c74d258501b61a18a0480d70d2c1aa4053831201ac46180530fd21d444cd8753002a1dcc4c28d4312f214b46a3898c80a7245c03588c300a60624cdb899b00da24f43aa912b0ede199c33889a51326257425a825b04863692036c18900d6230c7dd893c80d701c402981370bba01ac48f8585141262d414d93e7009a0f3422b8a1680d720d4036806b00de0d1c291826e826f264c41a806d00d624aca28891680e320d4495806d00d601bc1a3985a80a72684029818901be0ca2029c9a1031201b41b5801d01be01c40358053114a229c46288750fd21dcc4c987510a3a01144cd819b12d608444d29335026e26320cdc51d03124f94c6c895d0a5e25e2029c18900da0dac00e807100d601bc02986b70d361cac3f488c3106a1c4c49540538336266c02989a5132608460c4806d06d600742ed867321be08440c480df00da0dac038806f04c6417c7e3949f00c508460c4806d06d60074165859880a726940c4806d06d600740cd899b0da6014c2e689930ce65d046d8893b1301014e0cd899b00e201bc34e86d913261b4c0c4806d06d600743b285db0ce6556cba08053078a1ffa0cdc07100de175c34d86bd1255026e35b95da80db254c0cd806d1326079c3d58001013666243408f3f0432021c52c8f070abe3be2036c06d0422062449e89171f762692108c19b00da254c0c4830f0586264c48b89a51276177ca0d93b92d95066e0368953031211ac00a82c3122e0ca44d0819b134a506ca6e875313363d644c2419b831211ac00a832913421eac0f386cb11f625aca54898d057625e2036c9530312230c44988791146084403689a503ce264c2359315054623ec07b819a8547062423597a101c65e3400a89630d8a07e49d289730436266c25b82cc80db01b404d89a484ef1034289409b8002662432586810f5605dc033809b13dd09ce1a993a92b4a0c541c3406d918601b413b894303120054000978d2f42085c13942778312230c0368015106a01ac03780012f1a5e8410b8273124e0d0c13b86bd0d92267422c896484e71eac31b868101a229647e3406d908e20d44a28001125601b4035806f06860cb413b826f05821b241518937125a1eac3408fa8842324ac46188350d8609cc48b419b8bda0624036806b00de248c108978d061e5e843db8f131f8a51f40cd923c84e701ac0378272865353249be9314831313bc4a9892b122e0a9c2f4834900d601bc13781891072215c93241898bd20a9c1a4806b00de09bc41d880f263a16c44d48189063e0ca44d283d90866266a194c06b126624dc12d918307b2171449a4189854e26a418f84ef0e060adc2f4832900da01c4035806f1cbe398478b906d1f92412c1a7950b23b215cc0c48f4b0aca4784bf785128b6317a41a489a9065213bc036806b00de1d842f5870305561c4c15b883910ae0dc41a6831305863f2418383050b624c122f5c5e9069226a4194806b00de17ac59e82a704de20ec407913111ed17ae4d487610bd20d24035806f06260b0c9ca9511211a266c32485eb0d8e173cb1c85f88bd701ac037890d054e09bc41b8839104e215c12297a706e117a619488fc8b8b266c32485cf338d16563a591148aff1e94c1f434f868e01ac037834e865326a42778328869f1b0cb1a4329a3ae0ca20b8c2c502e10ca677189451256254c5f4806d127a0d3c194884710a65cfc48b4523854e245a277c9a908f726fc01542d3936609fe09791e883ef532c3fc830480ef0b4c71583132bee273423d82d31c5657dc0218761062609fc31582c3056e086c94a87b7255a07dc1058309060a01dc1a691d713b244c425b801f0dee04bc3cd878503ba19248c7882501725334537447b85a638acafb80430ec20c4c1618217143a0c2406787ec85a73b8c00a82d30ede2554b6542d384fe230c41a82d31666) (ReplayFast.packedGroup 6 0x38343498b3f14fe2f9c3f38e30825f006c00e80ab1baa1b44a5440ab815619fc1ea40ab8cf219fc3d1877f02921b44097906302be153433f87a30efe04bc15d86d102924534bdf9209278e1774c2c819300c64d4c95f815b04260c7c21f80aa832719fc3d185dd0efe096c1fe873d1299057e33f83c882b7233cb8a415186c2018cb8a41498cfe1b443d18726825f09748d7412d91ca19042568986824b53844a0411382ee400a004c0bb0011042e1c7872481f7350c08240f380320634365801901cf5a4c03e40e1a35a1c9a06dc7650a6e53f41a993a9302a121418640d392021b2406940bb817600543f4875317821dcc06d8aa51b4a1d446f587290e56172c7718311055a03ec00281351bc9036e00a8773017601143f487510ea637ac2f1874f05863dda069c6c31b3d02ee6a180ba818314c46dc40bb802a1dcc28e87e90ea21dac05795c121fe619c1cb80f7016f5a2c04940b585960d7411894ec812737f4048c0f71799014ec7e87db2cc1012e029804a80a3014c05d401380a6004a027c05305c5000e0298002808f0d640b440058bb619dc02792dd00a24a14305879b053e1e7c42f8031002a4f943b28091045e0014203840329a218e405b8093016a0bd40238512816f100c01f950b0052039c07940b58f36637c1c481d101824a1a002c6770009024ecd282b720d2412c83690771e2e11b434a8d98812319dc2ed8765059e5214201851280a3176c33b804f25ba217c3b2890500a20beca42863f080e5f72028c677009e1d9496e82cb23160c2411782db0086039c002404f8cee013c1e0803107a624843b285db0f9618240239108809f1d9422083c107a624849dc85db0862144c06d9090808f034c16d40318cee431a013cf4d243e651c5c0401986226564013801b00320874048864915ce00040188d6701262324414824517260a9c66740318036009c10282c30eca02d2013d8e71dc60004161801b012202dc02787652a32183400c802721e6350c07e80ef025604a40898031042e096c2de8149056e2084836843d1d8641ac834950b092e0144984403180361a3c8bf8047307d009e161801b012202dc02795190eca0c140e780012792245499d836505422c449dc868f22fe00c42458026816f47a4771801900021ce402180e31a82024400d8649007a0b0c07781010aae044c694801f216202dc10b87b927721d5c34680e102b63c8c08584731a4d042e992821f0a8d03860268196816f19246a987b7299a00c46b040b58c421ffa048c7610002024415b87a32a221e0c00d8001056e1c6490482c327fe07dc1bd83088123006405a8d5300361924573800105ba024419190f300861edc10d929526460804813834d139a1a24410860d20961c94142881b105a49ac12994c91136216c3514091803200040708019000202dc3b0801b05860b7408583091f0a22d414e855b0c1a18b41b295bd20ee41ac0d5907309e20242085c0b500323f9cc808001016e4ad448a876100360b0c17d81cf25c6409c99d82a12096080c085812511ae649a092d07705ba41ac902881113160e44834410b837a006a070ca2b104102de05a876105863e8418240b580361d84161821903b5009e00c8d530e960cc4000873915ce00f401340478032000439c8ae7007a1ad436886d30d96354c3a58027804e061451a40279fce006451080b72b7e0f843b281c28037011c00d859b1dc60c4400c82c300020b6c0778027002a036430782b72a16064a023c019008e255400d859b0622350c05a90cb1a52096c47d81c2816b0c4416182db01de350c00d859b1dc60064573803d000200541148ccd1a66183c3a68a32808f006c2cd8ee306220064573803d058600043b282db1a86010c0778027002a1b946668d330e9a28b4692860f252a3f9cc73958e804f0c44863401b8036009c18882c30fed009e1888027040a006c16182db01c20df2013c01b06220b4a00dc01b06220b0c16d87610ece0c4400c8ae700020514080902d0aae0adc3b2876104b60bfa00dc0190ece1d943b0873b1dc60c44161800100164ffca00830105fa1f9499180970142006c2ab82db271e009c28d825b0385009e5738d652dae41d47e882af18c1006e08081ff02a10066188801900360eec00c801b05860004947800b008e009c8f4812b028a5464046804f8d16096c346404785861d842488309256a04ac8794027a51e002cc738f8b0586006c16d812b028a0404b9890c28033009c18880190216006c1618047050251940718101025e4b143b087650d1608a405a402780320c4416192990032047c188810b00360b0c0279055078e23843b08301204e0b6c071812f015a02d400a80271c5634a424c40b5a1763b54212812c809f0b0c3b281248033006c0008311009e1d843b28019016a4ad494780ad04cd02d61888303009e1d943b0801b015a0cd2013c015041e38aa00cc04f0eca0c441618019004e28741814027809e1d843b28311015a01dc8798ee30036000417e81cd004e4a3cc2999bb218e0514c3e815f002a19741df9184804f0c4400d82668033009c00c404f86220b0c18488e1040a38ea00dc2c30002006c1cc8813016a06b4027826506221f54184829d0f9e568a132c04f00360e6440982c3023e045c02385bc809f006c02780b50732204c16180010622047cc4c96a9122a))))) (q (q (q (ReplayFast.packedGroup 6 0x7d646483630bba477401e892517020aa4238415f8432085c56b80ff02cd02b607080f3007a1924338866b00262cf2030c0f301c2018410c86cd0bba057c3a2873f058a24e4233841e80c302b4079806101c208640fa924508ae177444e41a3968e279c7978c1e80ff0a9c1578ba080c303cc0708219042e0b5407f8001007a057c056802704d61dbc46188c91182233441a882906c6220c42d807f16820dc40b38249048a01842678c5d125e115c7144061976a2d4c4f0822305c22f6c0308bc115a610842794167967a14f454d407f8ed6086410b82d501fe1dbc466885b1186211c41a802705b21b342c98183106607bc039807f03460574112853d02ce2a6a112cbe518ba0d1cbfc87c704de0d34b058cbc81ff56e403080fe82cf05742ee98fb0a7a2d4c3e3822316d62f6c11281671d3909ae01382851702346436193ce815b03cc070876b004217cc00980ad3165057e0798001007a09ac0af80d303d219cc12d88170012013c46188cb119a21c4446885b05360a74364907d1799057e13580f3000200f414081e90ce6096c5a095492b7222ac3b788c310e20a6c0af894914860a766c38af91e5e2e920afc00116822c240af8bb48537337c6768b81143e0ec438b428184d603cc10b821900021dac01e868d004e018407f876f11920d8c1408ad708e23462140c76f118621e49e78dd317ca367c1a3875884d703cc10c80e10d9a1774000803d25ba004ca2c92eb056e034c0138ee70e9e39cc36c93d11ba634645f28c5d0fae14bc9eb40f38ed600f4132807d0cca041414d80f30d1e1e344d1828107ba0a740f780f926164004c6182bf112e420c464836f0ede09ac3aa8c6a853b25ec01e429b84ca041403e8f33007a09940008ced0a5e0a14332878d066e337a142c755180d0a06132807d020e0994082807d0b1a15248e081ef0346158c2e14267aa8a4ab2008c011264509960008d09000200743b5825304ba314c3aa876f118620d4132834d30e24c8c5ea824b002222b470f42658eaa1dbc466885b17aa5cfc595425d82b6314a129c6490bc108fe2d08173084504962ee86cd2e821ee43ce92dd0f56096c28b812502ee23bcbaa938921e216aa0c9c6cd330a064a118c39312fd08761dd803c84271a0c366860a841f0eb41d988f30079080e1da803c83ef19ac0fb41ff876e4c9c26a41f7873e00f20edc1013379074634086d1329a4f941e585dd1f36629a0e6c3132b0e00620e1d3e902d1056e16e807d1a12070c16e807d17aa056c59541c385ba00740e181cd03a2631463d41d185ba01f46c7801d0386140447d8c7a839b0b7403e8e1483871d5416e807d0ede233442d88c906c600740e18d0114e20dd40eb8bd51bfa23ec88f8e1e83870b7403e8b2b054e2f520dec223053506b6b25801883270834c06416d83a6390c003414b814602644f741499c361b6c70f410f9c1e043c70841378642223a063c14502963afc777403d8292031c01e87a5063e154c3c1875d1ab504be55f88ce807b0064000803c80b30b1402c91ca81bb0c7c27c403d999e05b4063875d01ba2b9c0c98d531aca0abc3a5813706d6031c01e8b93056e0d1c09783a9003e1b720c9c13706d6031c01e80ab0d22359400f8d35172620843a6834727a61b7474d41379a920dac0b680c7007a28c40c98d5301561cb46b28b93104204dc18f8e5e8327075c514857915ce031c3ae803d0326526442d8594832703746b2416d8292356a0b0c74b0d8e06820a4c60d00322b9c60c822300320a8c063412f818e00645fb84a4818f031c00095f481c3000400c801c818f00646b384fd1ace038406380190c9d031e0708d670d96006406341198f8a146a078c475103e446a073c66d0a7903860008ccf1ace2b9c00c80e11aca096c01080130ce6057c5c94013803200043e8801281c32b9c3368019172630643aa853c818f354c073810481830b443f5404f8a5e0302016c1190a5a21b200dce39029a3902009c25b0156008400d88e9005a013c00980e10036064c5e68bdb16a62784821822303ae05347f44013809e006c12d80ab0da2004c3ce802d018e23a401080f1032641245ed822316a503c612d80e1868e057a063c219042e1474ae096dd01e2331a027c0130f3a096c573804f0a6214a42978b0b332236e2027cb3315ce00b400d825b015600848f688cb111a2c844e28ab303ae41f4b7a8af9009a2b0a016c01b003a4b742ee86d1085e23a412d801b15ae2e046878cff199e301c32d99b72086088c2988635207e232416c8f4720920fc4414823f029a09140638fe9054a013a009c25b00361b44bdf812f0bba4b74217816d0e3a1b640a495b901c22b5c6878cff199e301c32d99b72086088c2988635207e230416c81611d763d1c1f6883f047e1cdc2ec802d018e004a0c9c65b0ce22e2a070c01b029256e412d80ab00421b445a080e115ce2c844e2853103ae53fc93a40e1815600845a08149025e1774c2c801b0da25efc12d815f17262f6c5a989e1179a197411181d701c23fa20afd5b9054e057ccdb815b119a27dc1968c4c82bf356c7018a750a62539a0adc92f24ce66da0a4c6d1025e1774c2c801b2f7e02ac010825b1c5605243498b3f18be2f9c6b38223054e19748138fe927f240720a4c0ab1a3504be055801b003a346c12d812f0e9a02ac010801b003a) (q (ReplayFast.packedGroup 6 0x189424f40b1966600c43a886531a961b0c54d409183a2004a02bc01d0bba004c0f4994d00ad01f60fb853c806300bc595803100fa007412482170bba2c84185825b167a2b5c5598b090eaa059c32486530c360ccc59983ad00c606dc4e28ad3162901f62e58b2080f300bc5954031805e2cac03c97a101c60ddc05d88c310f20c4400a8249042e00c462a85cb1616007c2e3407995ae00bc5958b2104b62cf403c82b5166501e63a880bb11920d8c00a8a9b02ce0d7c59c405d8ae6138400f404991962234296827c807f10548b49762806b163cab5402f806a00fc017804917c21b2c23580bb1186224c00a85ed04925e84bc6830f2672022c07185730dd22f6c3f993a517820c8438f81db1769012601f8035005e11ac05d88c3112600542f686c701ee0924bd093a50bfe0eb447d8e2502d219ec0959696807f00bc23580bb1186224c00a94c8806b00bc23580bb1186224c00a94c9007e00d4017846b0176230c449801505ba17b43b582492f1a0c3cbe1821b0f6e3c3c813820b02164144343876506ee012436c8181296e413c2e581b0809302ec4648363009100fe01a802f08d65e84071830f002a3b8c4ee8377176215f43f9871f177900d601f803501ee1b1c017846b0176230c449801505ba17b43b582492f1a0c3c161841b2f86086c78794c90bf2409c10085d305160fe41158823109e1724373849b218e42d485f86870ac245ca01fc035005e11ac00a80bb11862324414889305ba17b4bc68b3d061e5f0c10d94c910de0a0481382010456208c42786e0806b00bc23580150176230c07b86c710f2224c01a97a101c6532471792071b3e0ddc0ff8dd2806b00bc07b846b017623241b189d5274500be01a80f7007e3b8c017403f806a03dc2d6878d00f100d603e803f006a1dac3a4824913a201742d681050176230c46588cd13d6223442d8b81174a076c00f888f01621ad47a1842880bb01745e6848300f101f6048805d0b5a03dc4f0809100ba16b42f68501049201f405d88cd10b6232c44680f7170202c62d6876b053a076c5da80afb0ce09f2048cee3031a030c082407980ba01e4771805c80f317b4079855103de0a341fa405d812200be03e8249005e076c2a298770176230c44980150bfe0eb48e9402f80fa02ec4618893002a02bc01789cb00ba5324a5089b526d22862017c0af0bda056c01a89e100fa02ec466885b119220a446188351126005436389c529425cfc4379265054e5bbca288c6f0bf209e41388245005e02c403c85d5050e1f7c11540af80fa02ec466885b1186005401f80af016a162c06588b73181032e2be8b08816b01f405a857d176902d601f89d10176230c01a85ed0e92223c35c8bb506422f849b68bc124664672057cced0afa2e0402ec0bb118600fc5138c74809b4ae4124403f80ba013403e80bb119a216c01f80350bda0c446a191e9304a3f9c67687cf264662dc1a682f9030a053cb9f8ac880bb013403e80bb119a216c4618893002a00fc6a18ced299229345d7858b160500fe01f804d9dc605c40c6403f8bda01f400a80bb0622230c8f48fe70ffa03f43e787b712e20d3401f9877006a131c03e80150176230c02688931e7217fc2b9801f1592642402e404d912653242f68d89212e3ce201fc07d002a02ec4618893299217b46378035316e0134abb85f91e761cac4ed8a770f86286201ac5ed015e00d400a80bb1186224c7718f6905123f9c3fe94c91c762834c5b8b2c806b01f408285ed0f1a092407c855103de0fd4985803502a600fc10d85090b8502be07d80b504921e542c48545015e1dbc8e988c3075a5d7a05ac2490ea62d0456294ef068e2f02057c0df32123d6a03fc545034d017626386670bda02fc224807f015e017426688aa815f01fc1b840838a8a5eb2031c3c10f7a144a02bc07102a1013e0b880d480231b3477382e5010611940318257024a1c72005c011023e0c44c7380190a82002c0ac4011819602bc0ef91bf0196047c3b3801503d60044a8d80b5045e013c0fd81ed292900460f581df237e032c00881fb00ae639c0ef91bf0196047c00a82f505761abc3f194688577047c02740578576047c00a95d323325bac027805685770d64cd641fb8a820922008c0cb00223a34b6c98f080af015c0f6d88b219507ae18880ca83bf2554065c011019607ec0dfc07d04b9032e8df801100fa37f40ea8011019601f46e187550a5a1dc4465888d2dd9032e03e8c52802307bc0f68ee3002203cc0df8d08802307b477180f303de06fc00e91c303d6077c0ea82bf01961d54b42801110aa231415d876e857f07b477180f303de06fc0ea986b119a216cb42801186e60dd41a698710022156215dc6490d562b72027c51d009e00f425e9424855b148401e42a585ba10cc71542a383fa4c8a14dc01b1c950a160118e8e85070c6c1c3428185060a2c122426fa1ca111c01e426ba20a092600c8012844b095c28241f59c661f8471840db8596036a0c0d901252a1b9421b416985865e3418792952a31057e46280ba81ff0c5427d8168815b06040dc4061986627a43838b48802702b407980610026181c02d40e1968203c2009c0ad00c203cc070800125ba004c1ed815f01fe346400082b717ca0a9c84a40ff81e6000407080ad00c2004c96e83db02be086410b80ff0ede0adc0fa82af2129) (ReplayFast.packedGroup 6 0x617cc2e8ad301d5004600986cd0bc619ccaad871b0dd25d8cba08207073600a412493e5056a0042009c01d06ee0134030802d003a01cc00982490466085c022805100fa019c468407dac3e273c9f2950b042e19dc00f80df287e1e6c18d991d1e4a067c07190510e3e09a45dd4051808a013400e80610026092410b93e5188a0144a1f879b0719014600b88d0808b0134016806100e6004c1248233008a4f9400f80511b6e56740f14051809a00b40308073002655e41248233008a4f9406f876f1186007c00e80b11b2e078c07d8dce80270144058961f0f12092403e801317ca0d2c53e407d80a202c4ac080732c3e1e240268061005a007c06f803127ca08cc02287732e56230c4658879111a01f45d28bcd176a278436f8bc080fb0d2cafd8a4280a31e240268061005a01f435b824900a208cc0224051809a018406f807304924f940188091003e00741b587732e5623244658343068a0d8c4468ba5125201445e6409181be32ac5b58c99055214b4471407d8f1201f4009c02d00e6007c06f80132d620412009c04d00c2176c016807300266534339959d0122536ccc28dae8123007c06f80452e5501f6030802d00e6007c02680df0492085c0db80450ee6230c43c807d06862f945da884d178101f665e8c99109a3282030c02d00e6007c00e804d01be01846db80cf00fa024457180e880fb033c030802d00e6007402680312b7202440728be100fa2f92072cdb72b72007c06f80e519760d0c082d58103810396adc801f0d7a01f4264834319790246b2a8090819f01846db802d00e6007c00e804d01be00c447480cf0da2004c3d5868133124a14072810502161af4264834317ea08641118087202209a4788410b803e36dcadc8cbb01be0d0c5b9410581be2f8400f8b6b174a1aec00488c30e925e7ca4589e081cb2f6c6db801f01be0394074cfdd099103966418d90819f36dc00f80df0e9200244618d97111e037c00488c906c656e47ee80cf00fa058c5f040cf81be38bc418886119790186030801d005a01cc00f80df0062587c0588009118623140828791019e03943e940cfac3e1e4406f800911861d2407480df00122314b0f80ce820b007c3a4810501f721e400f991d0e66440ca1e40e994fa382c3838be481cb2f843a4996d14f5033eadc874900fa2f6ccb68a7480fb01f437840b1805a033c0264061805a01cc00f804d01be00c43a48db90012230c464889f2c3e018405880cf81ee004a058d69f064a21b444780e52c5a273a016cee3003a0924026830f000a18ac6db97a101c6085c10c8073016202ec4618879003e1d24406888f1b2e00b443684d30962378c2c2819702460344067818901d102c600e804d0492005c325401d803a02ec4618073009a037c3a48219042e02c435a879f0da2182430282b70216009c83a8e7305b2223c724801e8163007402680b10ae6161408a959d021603ea08ac5850ae6007405d88c3106a1d246cb810b111e161c3c49303004e2f841748d9a82172fa4b0f8b40820b560444740b1809a01cc0588249042e00748b2864a81f7092405d88c30e92223c6db80f780ce192a058c76b254101fe844844e80e7013412d807f0daa560412493e507964564039928b003a009c05d80f7118620d4c8680b11a3103161888e6080ff0314026825b056a172c013807f01ef2f845f281d917b501fe0628249009a085c03f959d0176230c12d874901ee34648b687d72c0903de026825b004e031405d959d11920d8c06f870c818b172c00e40b1809a34540ec82b51a1d01f636d80c4809b013403e802f0162036e06d8a70816303dc03e802f1a9e037c3a4810514e22f54058996d02be0baa058c02f00fa03dc058824901f6253c70f410580fa00bc55540fb805e29c400f802f1a9e1d2407d80bb1186223c34c87bf1a0103ee00f802f1a9e037c17580db86962f52058c07d005e02c406d850f01f5036e34c8d0101b618aa07dc045005e353c06f8aab2e5503de017850e816301f406f8045005e464c3b688c51a9e1d245388e1b17aa370c1a586bd0afa22e203ec61900f305ac2494031806202c403c961f01be1d248778b391536271435e87070696352c461875501762aca03cc24900f21774058807d01ee2cf434087ab3312052cc2c893f1e36029a07bc0f715661d5403c80b1006203ec30d876f118623244388363020a2a6c57c99790db23b9c228847701e62712082c5ad142103ee07b8ab30eaa01e401885ad075a0f2c30383cf15f2007c584852d05e61dc458a884307be448203ec0f715661d5454d8079006216b456b80fb167a059c329807d0c362ccc00f8b09075a064c2968daf05e62c5207dcad7153601e42ee86cd016200c43a4807126ca0ef4ca6950b138a0eb45848af903ae125403a852d053503de54d80790bba1b340588749002a02ec29b88c311922b5c41a8363099e2cf403893650d026534a8589c5075a2be434f849481e7587c3de82768197144cc8e8177022a4e22058c0790162138c12440c3901618ca058c02f16562b0c05889c501860d0c54d40c3916e00c42d6801f16122a6c29680b50d7a1b0c3648b39167a055457c40b182f626bc0178b2b006222dc0588b3d161214b40bd85ad003e02d412481d11f7d02c6584802f165600c429680b10e0616b400f80b50c2e4f9412440b5ae56))) (q (ReplayFast.packedGroup 6 0x9ac030800b00ae00244648363003a00c40318343010e1b0464540878022004c024801d068617dc65e40638022004c02485f717ca00440098049142a1dac005805700120dac0bd8ba5179a24a4c3381f280c300440098049142a007c2fb800b00ae00244648363118620d400a801d0062018407889d101a61322030c0570022004c02485f700160054adc80d3003a093c0e040578022004c02485f7142a007400580310cb619b432c89a713720e7c7f78cb31b8e380436485770f160d0c05a404980c20044024858d0016004c00a80570bba1b3400e876b0492086410b80630316025c043809309b62562049c2d91065018600980150022015c00e845880931dac00a801100ae1ebc00986cd291500b60178749135a04da00ec01d0022009e1e680f2803b007403c8010803b005400881710025005677180118026004410c82170492024c12380af005a0184024800b003a1b342ee8947045a027400a80270a96238a057c02d00160074024801300221b342ee8217045a024c04e80bb11920d8c4618835002a0384018402d80c2012400880130016007436685dd005a085c1168093013a0adc10c8249048e02ec4628749115e28fc45c80270189027629b830f2f421eb40c5835913e1024e0058013003a012400886cd0bba08b410b80930a6e5e840c58097014a5d2c07f40938092004401680132a1600742ee8947042e086436680bb118a0b0c00a82490e920adc0308b41004e552445c87ff0f1639847398e3f05e2288c30382c9062e08c2030c049005a034a008c011005a024c030401181260124005876b0d0e00bc00e80bb118600543a48011013a0adc05c8d011ce6223a04ec049005a02fa008c0930092002c3b58687005a007400a8249005e3354008855905b2399a049c02f005a007405d88c50492004c3a4853701aa024c35a879f0d3222e4aa5890b013a151448e835b06b21e62049c02f003a004c29b80d5009200b405d88c50e9202fc34c88b90b46552a03ec12b07710126024802d00fa018400e8091049101f600986cb003a092429b93390ae601f4048c21700e638ea03ec02d003a02ec461802f0e921a6406a813680e700943258fe6809323ec009402d805a63f4016824903b6007405d8013005e07446e18a7101260124684978d002e117c3db8e3480cf5e843d58fd6805b09240ed80130d9e007405d88c5002a002c017876b005a4a7c15b802700ce2aac3438e7300e5019e009802d0492019c00e4073805e1d2470f8bd532da29c2016c24903b6007c00e80150016004c0178585142e370c0168e1f17aa036c8ce86c3075a2462033c5dd128e280202ec0a50449013e0278bd9055e2de2027c2a705523432022c2a71809007600e800b2b7209240098031008a013c62b89f7180e2d4c32d99b7054e14f446188cd18ba20d442d825b03a20ba40d1404f808a007400595b9002600c4027825b004e01446878bdb01ce38a2028c65b044649a4cdb404f803a01145a0800b002623a410b82190bba56e412480310ed60174061804f0cb6088ccdb88c9119620a44468245004e4d940e88681289a397478881c104be205c1369559015e2f32027cb41001600c46878a7517b6380c87f8710808b007410b8219002617743668249002e00a432588d1056500760058031005e314c70a81bd02b50046485854526dd002e008802f001609940228511002200bc0058265008a0074027855107e9013e008800b008a172c0df4045803a0044017800b04ca004c2f180450ec612d405f80510c92013caa58067058a6542033c02f01aa1a64175404f802201e402740518812178c25795d10c8a12ecab3404f808a002c008802f04ca470c00f801d002612d405f804f00a231ec1754051805e5a1a022c01d001600440098031005e01140498de50a4e019a022c02f0c3a189c0ad850118410076009801d0d9e117c216402d805e02da00ec013005a01143d8801d014e1b3c94f82c5009a261c22f98b71ed901362f182c50ec66542022c011002600b41ab82a2805b004c00e80110016188c01681bf0b26139a016c00b0022004c0178265003a0d9c12e86cf0c9a10740f2401d8bc6025c05082570ff5002e16180110016007401680bf008a013415b802f01720142033c02f1b1e2f54afd8e1e80c300bc2808d8e80a300bc77183110a023404aa58e611aee43046bf404d808a004400e802d017e002c00a8013005e14dc06a8ee306ee200c34c839d2e5501162e58011005a00bc00e80bf0026178c3b280bb11861d2415b80b91dc63404a858f771216223c7dc8e3e805b0044009802d0cf60922016d7630bc61d943a385670e36274c78588cf05de609200ec013318a004401780bb11920d8c00a80130bc600c4a5686d917aa11d470f400b8016004610c80130d9a09242478217005224e433b8291056a064c49d801d0c5e00b40d992bf0dea1bcc9f287bd2a16178c3ff9767002201140268da5002e00a401882b712d20d8416c9703026604ec42e80eb04210136366848f005216042d1823f056e09d40534045849203440b9855f05b6029c3d0826304ea1dac00b87ae805b06ec353817710c604b4089401d84924f9400982190d9a123c10b80290f7a24e415a8193052250fc1d686772ece00441728641086a005c49d82191272085c01882b7205a0b6406591a3044e) (q (ReplayFast.packedGroup 6 0x6cc0a788bd06c620e432b801302da02fc2678196806305cc07f80fb021e0e5473a88bd06c602ec0098329019d00b61628867000e06cc8df81971b2600cc026801501fe00c40a788bd005a225c3f080ce80630b14b2d8763097a1d1c2f387cf323900b659e80c52c3203a2003c2c500a6001c3b19763096a178c38d874700320834064400780a6001c02991bf01aa00b400980310b0a64ba018c19702e6033c05f817b32f900b60b981970366542c06b8fe72d9200b40728063002602e40b38040805b542c0a78051005a18ac06583b706363c7c004803081cb044c0cb85cf1b26468206bc16b032d035647d8052819703941a580d4805b00b41a580ca80a746fc06b825b31fa060407b8053033a05ca07bc1970366000409d814f0125035e00a82c501ae219c0cb85d1026646fcb2d876301ee053c0d99901033653341d68649097a5b7c0ad84090a82112a0adc22502b5035e07b82c5237e05cc0ce819f0072462c3258073042e035c0688e3b058a117474699b8833f0054067819f034b1af4009419f829e03fc0d8809d00c6004c05f8f3b2c0d067607f816d032d03de07f800101ee065c0ce816d02e5067600087ab01ee09cc0ce950b036d0676000867b0f560b143698fa9033e07d4ad2850480a71d8c16291bf00a5024e00a80ff078500c6049803081b71eac231405181b601420cdc5fd1136216c0678013017e05ec932416fa99a005206dc34b01b505b60d980cf002601ac031414b80ea0adc08a8e3f1ea90426771810a804f009c05340ed800a066a038c071014d0306155885b107a0302070d619019d029e005879f014d03069d688ac814f05bc162828f067d027e155833f0676092c1a6958a801705bc2c387a1001603b404f80c10816029c3a284c506760cfc01482990211029e2c3840b018215ac2df80a6813f161c04f957d0add027e00580ed2d8a161c3d0957d0ad646ac2df81a5322e052c19f80e111de025c04f414b92fa469c22d88a911d903b62c3859f0ad63a143a284652315002e2c3961f01da002c2328e850ade12b437140edaf2a0cfc19e87433035002e2c3961f0816030400580a7b22e03b4014400b8b0e002c74281c7110d002eb0f814b0b0e102c06080a7012a64544b388ef00525aac96a85a5098a1aa40058986814f029c50581c52f0e15aa0a5c1e103e104860b3819681bf12f406f856a81c30cfc19e81d32755037e2d485a7014d018606f80e1055e0182073c2ad043d024e049807501cd046600986c30175017611280ce8047117c2c282c70ade15a401197c8800f08640a586810bba12f40058007012e017423380012d56233c0bb802904b2188a02ec14b0d0200040a5802504b602ac773868100e21c3c2c18230800f0b1408c800700ba0ce40ba80a682331bac47f40078bba001c09081750231048625e833f040e095c01480a708ce5d542b840078bba12f40058006804b02ac067400782ee009401188cf000e1f3c090414b8bba12f400586d12e82182c11783cb078223bc325817711da0cfc0a596ab07fe0f640b685710ad60674299414b8f5607d40a5833880171d9c005422f81560084368825b042e0004067822f0463004c0588063017e57041538858845f160cb6e92c0807b109401e422b884e00f2113c42b00790896334803c84270fcc01e42118a4a00f2100c52b007907fe337803c83f7198401e41e38d8e078a0fbc34123a107d63d58fbc83e71afcb2041ef86822c5a01cc681007106562bc819480bb025c02e41ed8bba084a0c9c19311d107ae055872c81eb02ac07a41e5815600820adc1b302b5078e1a385b283bf1d2c2ce41d98cf21bda0e8c6570f6506561a4819483831e2c46941bf816e0494126832b037b006408541b78f5600046368283228608ec49f41b3836e1fd40d941b780c615f404e41b3816215e403141b1800205ea0d3c649075a128a046c445011a00f2086c10d0079068e05880bf0fb2018a0cfc6ef2a19066e08795e2801300241524197801238820c6c00903e906260048704830b002432141818012066a0bdc0090d2505ce0048e2a82e30024498416b801227b20b3c009131d058e00488a082bf0024507415b801227ea0aac0090f81054e00485b882a3002429c414f8012094209dc009056104de00485348067002401941338012595a096c00907550496004840e80ab002402a412380120eba08ac0093349044e00499c2821f0024cb0410b80124b82082c0092e2503fe00495e081f70024ac140f380123102078c0091bb903a60048d1681cf002461340e580122e8a070c00919b9037e0048d9c81b700244e140d580122902069c009163d033e0048b3e819700245d940c580122f8a061c009179502fe0048d1a8177002471940b98012368205bc009197d02d60048df48163002470640af8012317a04ec0091ba9024e0048b50810f00245604063801229fa030c00915ed015e0048b1280a3002454c404980122ac2018c00913e900be0048b06805b0024528401d8012374200ac0091c61004e0048be680230524087400b85961d1a004c04900a20074017800901aa0054008800b002600c470a8e1f18a632c4365823506863424cdb87ab2caa230c977802c80930124028c009005e2f52024c0310552002400a800b006200bc70a805118a5002600e8011002601242fb84590022) (ReplayFast.packedGroup 6 0x1b342ee82e5045a062c14c81c2805f001c187800100121c0c01795a70082001410b862b22925d0c82982e50209010600480072f1a02743a680cf002600743db93a9007f048c01c402f800e5e3418780cf013a1d3400480130552007483b90751cc2156c01787b7275200e603680b6805f001c18780cf0012004c15497a100021c0c002821701da18ac0dd804704c1005e00086770636005c10b851311a2123c201879b078a061a012c0a1239d0076003801f0f7606cc00385bb003d002e2bd88bd1172225c43d81f8801302ec0058007000201cc0048217043225a2004c0cf0176002c012802f003a02bc00387ab005e1ed40008009047648a200ec02f003a0024057401d803a001c3d5802f0f6a000411d92f10cf6409c01c807300f224440988a590e360fdc082904f20a209042b88ebd087212ea01cc007000200bc03987ab0f6a007400f8185031218ec00b80090a2619ec11d8d9324520d344888a5902aa1c6c1608215002900be00e801f000e00043d597a100e600bc0c4863b1dc641740bf832f032e5f0c0338c6d06960d4c27d8123047600e2017c01d000e5e84071801f000201046dc80c301a603c401784b3032e5f0c033803f09a5010604e801d000e5e8407180010026033c05a802f1dfe065cbe18067007f21f41ad889710de05cc0b4823b110a01f2017c0070122000200ec0070002005c2a0801d0d02050200ec007005a1a5c03c8055032e00042a0801709d2008400f80231fce00bc3a2873f003a0b5cb6f81730b9e16dc227402f800e000403c87ab05b605fc63691b3041603f43db8697032e1504011802f0142028c914838b0396074c1f4840902e602040f384bd01be15c43cf94d10d5a1b641d380ce805f001c00080790f560b6c0bf8c6d2366082c07e87b70d2e3f9c01680550a8213a401080db0bde146c09e802f08121014283922907ee1c0444284f50f3e15b2017c197003e001c00080230a1a113413781a702e5009605d8007000216047ef401d8cf60132005c31b000f002c05d809d003a018c05f874d003a06cc0058023069200bc01f8007056e045401280cf2eba090c16c8e50804b0d3406788cf004a4c8c12c800b022a0adc16283490e9a00740d98023016a004c03785dd008205cc50e8049062207240578769044611bc72c8f79203613b410f40499cc20fba020c00b264609644678115056e00740d980410092040c0e480af00c2510a037c013058a065c33186dd01821cc4aba4061816a008c52a80e71cde051c728404982ee15d2020c0191c760c440028fe6807f0d2401181230bea214c01f80cf06221d3400e81b3004601040b986572215010600c82c3003a06cc3b280050986065a01fc10b10a2033a017c01d0366008c017874d0692048c2fa88531ea6042c4288373010e01240be81c0805f038c1a4874d004a00740d9800b000e0b1487982b7022a0c44081803f0e66008472c802f019e004c057809f0182088c0e48175110205cc72984ed05c2134473296ab27623a7417289b7024100fe36e8012805f396473880cf002602bc04f8223039215940b98e530bc60b847328f0932ad009605f801d00c6008c005801d004a027401780150f121d340d98151117a225c020810f0172033cbae810b00324f9401f4041803a06cc0058151013622c44298789004602e406781152eba52640f98709069a042c0bd819703fe63c4500402f813a1d3401180150f1200740d9814f01c2004a012c09d003a008c3a680150f1206cc05f814f00c6009405b802f002500fe0208196805f1e24155824d08a5009605f874d00260aac229824b0e9a586c9e9401d9dc6007401380b6803b02fc0578025007e007c1a083230216002c07c87cd02ba1f1c423885306e201842bd801d03de00ba01fc32306c2042c0058023022a0adc36b40258016045400980cf03ee2d5cbf28173002a092c2f198b48043048c01680b480170084c7e8013007e03fc05f8021004a1b4c00f8023013a033c3a6888f0342214c932817b0016042201fc021318a033c009801f017e00840128173007e065c1aa997d024601c40bd403f813a004c00f86d300460f5c01f95c110a61c841d6919a807f653c1eb80cf0362499201cc35502e500960a7807102590086010814f019e008c05c80bf002602740318075004a00b4a8580b50072096c058817b0a3e4994429829b1e7500e605c8075017e0a9c04e8023032e059c4e39637107a1cc40374025817202743a680bf054e048c7aa4021819e02e4009809d0af600840cb80bf00e2048c08481608047008c3648012804300843de864a804702e401181970d8e004a011c039004a00b406485dd004500e601c9655023100e6062803f004a060c07d81e509ae07a401c860f00fe4552012c0250193069400a403f84b602ea012c0c50176096c1eb85571a5200fc1eb80190002040c2f9802502e606e4064903d044602ba064c3d702a500fe12d83d70aae34a41bc803f003200042f9810b032600941b081732066435c111821301e5008e25e8022818b1c0c08c4053aa16052a028d0c704563b3a026c4090c8901060c680ce805b009c01680070c56033c057803186360022003c007017606cc003802d029e045415b8031009a1d340288119008101460b980cf0cae39cc343815f02060334057404da37e0272020c173019e)))) (q (q (ReplayFast.packedGroup 6 0x5e8e48004802b001427c9183001600dc077814500d260ec3c280951f161e7439e81790ad5002e002800b002a005c18f90f3003a09ec07781450c1e0ae40464017800a002c06e8005002a002c18f90f30086005c13d801d251e05147c5983b0f0a02343ce873d26ea15a200ec005063e0054005801d00a242ea00ec005063e002c00e8051000a0c7c00a8eca803b001418f8015045642d200bc0050016460a00ac005063e001400584f9000a0b1487980430016000400c8103002a1d7420b96a901324a3c28a847c802b2064c8899272b1a028c97d923a8017001416280010032002c3be877721e6010c2a180ef002a649c2de80a5040e402200ac00500161df48798145058a1ddc00a821c80170014162801900160c7c00e400b800a0b140008019063e47248eb80ef004602ac25385130c0e181430083fb004e005c22e80ad00521e843ba947f32960264947800a805300143ce878308ce0e02013c57f0009008e0118581000a09ec18f838331fa0f743d2853b058a47243588519027a3f9c18e821c8047001416291c9063e006400091d7002e4024010c0fd0f6d007600d875f0b2e016434484bd256d006e879812b025207240974017812e3a349478158802b13740cc4013b0e21944b90400984f60012003c31f000b001c0048005237e138c00a801704b6004c05f80b5019e018c05882a70422216200bc005000e023c09b8009056e045400a814f0366001400384e30176033c0ff8a12802b001400384e30012164407a87ef0076182495040078026005c004801502f6018c00380b9000a01d400e8033289a006c71c802f1c81007600b800900c6053c0d98197000e02e4362874b11b221d401a8716802b005400288f3002e018c00380b9000a002400980750b12053c0d981970d8a009c1d6809303c6642405d4017800a554400ac005000e59bc02d40078012008c0d9800503b6163c0cb91bf096e001c0a7801902063f9cc8082672a8a00a439d87690f6e62dc9918623002a0ffc15094cd0c9256ea003c1970e96008c00481230042001c00a86b9000a076c01681a2800f00140ed802d0042163c0038009237e1b3c00b801d23ce08a4244868b21b100be09f936e8043008c004814f036600140ed819702025d6c37683ad0062005401085490b1e00ba018c005020212e40ed8019004646fc1e88253082263f40038009022a1a3c2da402f8da61ea4a9180890ac20d42011c00503b6163c8df84b7020e0064250990104ce1da401c8012800f004c00291bf004605cc00380b4804700140118107094216441f4802f003200c4c8080390e7a1d0425d868f0e1e1b4c323956d252900e60cb8005014e16440049333117655c4b4687b70dca0eb4240932925be057400a8f19112248dc0df4031800a12848df8f33020e1644bd6814d03521d6c7c5807b096e0a1445d92af12be4962017d5510009001e0028023020e065c3638009014e049409185cf0426076c04180070e7a5fb41d681630ab9009e00480be8047008c01380130012065c3a5806300a602e2013c0270046044c004814f0366065c00280bf0172018c0098075006a024c01781730b9e11e42fe963708a222641b68583096e00c201ac063002602e403a8009017e065c3a58005075a083c0bd80331eaa0a9c0674033800a160c25b84550036137a013c023022600240a781b3032e001401380bf0172018c009807500660eb410780b102f64f7c42988f91012038c0ca4033801202fc0cb8093005e05cc1c280ce8063203c0c8856e805f01d4bb1871b08a2092c43b87dc804f008c004814f017e02e403180bb00260aac27f83708047008c0138013001200140ed8197017e02ec0fd961c804f004c0178015004e065c2e88009029e00140ed81b3019e089409a402f800a076c0cb91bf005e004cc628173042621bc02b402f912a009c004814f0366065c3a58fff0025009e00281db237e03fcc6281708047008c00281db004e00b600481bc804f0d34369800526461edc8ec8034804702ec0118013006600240a781b3032e02fc88f8f391161008e0cb800503b60172010c0d92c7500763d8858f237e12dc22f8f73002f117c92c400b821a181c137400986ee0012003c4d9000b033c004800b0cae05cc00380010cc6065c9f280b90026001405b80272a16018c03a831b1e41001606780090016195c0b980070cc6065c381809d0e9a004c154801d00460c8c3c58343111e22c43858005002d002e005809d0e9a033c009801d001200bc274802d004200e2017c00b013a1d340678013003a002400380b50b9612cc05884750a3e22c443c84d301c6647401f400b8016033c04e874d0012004c1548007000200bc01893e50cee1bec05c831b2c02172c73f806301620d2c3504031801602bc0678031000d00be00580af019e004c0048197005e07440b9402f832e004c00e8041004e018c1a5816f0026010401380630696065c36c80cf00120aa42f18047278200bc05c873105ed011e0fe80068083065c04e874d019e002400982a9003a008c09180b70686044400a85e30d4a00be0cb86d9003a008c9e0816722dd002e067809d0e9a002400982a9000e008cbd0978d01c600bc36c8005032e1edc10d93a90416048c05b8343022200549e0800b0171001636c8007061e5e8400080090e06001410b862b021e) (q (ReplayFast.packedGroup 6 0x463407787cf080237ac00d8021001a0072010c005304a23440f6400d80222014192851f009e41c2001c0030003000400b4003800a002c0038003237200348e690a4801b0014001853f23721d7c0058401002e0fac1b38361016645840e5918d008625d2001c0050c1a002c0038003004200aca96800d0dfe0ffc25684ab09d5003600280210056000c005860d0472409c0038011001a5f14011840d095216acb6d90ad214e428c94b81ab1fe20a2c308849b213e012c855843b1d91008e002860d0006008400697c5004607242b8856d0e7a0a52011c0030042003430680070046429c7c984ed2151008e002800b2f8a00ac1ff83670832072c0d7401b9f3e433c27690cc801b0014015800b0c1a08e4813800700225e041f5840d0045000e002860d00061554002800b000e00aca9686ff07fe4292001c0050016001c001802100560fac8524003800a000c2aa8005000e0044015840d2149000e306801100365f140108ddf000643142d790c280070014015800b000e000c85680251ff5000e002952d0056002c3068239204e001c30880270876003485280050056002cb558367057a06ac0e2906f1ee2000c75840278016001c8558ff9004b07141b340218aaa001200dc0050016183411c9027000e004485c8ddf2f0215540029027005602142d78367038a3fcc30a8ffa8017001400880a1014a005c8fc82a1204e000416685552b0e0d848eb8e8d0016009400d88bf0042009c04290b90046377c2d78ff4804f001420c83a32f8a10ec1bf85688047409c04290b909da3a7a010c005002e0004166801106c2475c746855501420a641629389001622fc00d802502ba43cc07e80e302ee09ecac3834f05420a4c0528b331bd600843c3843b009e110c86140219bd600443cd879d036a008439e85692f8a0b9c40283250a3e343c8698a74804337ac008962905ce2014192851f2185002e0028001059a0d8487980fd0ebe12f412a92ac800300040058360802f001c852401588f60012003c00508f6001a009c9c10009001e00280070032561c002800705860d343b08307001e004418294012646047c771811b022e05e40ec879d040a1f94afb80250f9e51fc2b6400f800a281c00c4007800a0054b908013000e003c3ae829f03d619d42ed879b042e0864816860b330a25a41cc863c801f001400980ab056e0054b908007001e23a4813823d20dd001e002801504f6617c00980ab2e4200441b48007046e1a0c00b8555056e6174474851f204e05948654017800a1d7414f879b0411003e002801301560054b9082b730de003c7614013800a09ec00a972130e2004c112985f0406005cc2e801106d2084400f949d10fa225ca50986e802f001400a801300220da48df985f0402150c8614013800a0054c3897210022004c324867d0d0a61cc010985d237e007c26082230e962fd46038c5d002e1e2c1a086bf26f100860028015002619f4c3986852e4200441b4827b0aaa617c28f88e9204e088c15b9071002f301c1578c5c8027001400a964330ba00441b4801304f61554c2f851f2195004e00280150026561cc394015800a002c2aa800521e6010c1a69323040e233c068800b002a234434189772b6a1e1a00ac34d004100460028011069a005c7758683002a0086991802121e5005600280171dd600548f888e90d06153ca9680110b965c84c399871204e088c15b986f0e5e008c7308c0718ba0014437889b10b61e94a4c846103bd008e1548044802f001400880150b96002c29d985d04f6154cc2f82ad2185004600285cb002a14ec2a984e50eba0044005800706c2005a008c00509ca1cfc00885810d6204f48e44011800a460c3418011000a13943ae853b2f8a154c13d80150f4a16047f39901024e010c3d0826f08fe0f92008c0050022460c34184e50e7e4e7439e8553002a14ec2c0856f0392055cc7586f90f6e4c8a008c0050b96460c341834f002a13943ae88e90e7e4e74324873b0aa609ec29d87a507b20d841ff92a92396038c02185810f421ac435a87b703aa04f44ab815d0b82159435990270046132c02f8325002229ec2be80270bfe2264407818f06923452013c0050f4a0eb41378fe70639008e00280150b9613943ae87a50aa6460c39f834f07fe4aa41b091cb0b021ac434180430f6e255c2e085650e761acc864801da4c22cca00bcec9214e00f411390a12d52427a00ad1310009003e1548f48800f001c75f800f08d24a3a007d28f000a005413d80190002002c1b080bd00ca005c29d8543327a1e7400e8005001602542f785970a761d7c05e8ebf0002026404b8019110e12f40078023292a04ac16d87431272102c37e94bd004e00a4c2f80eb04022172014c0190002002c1b090a4804f0064000800b06c20da47788297204d008e1d0893911a9005e00280bd002e3e2c2c086b0802f001400b80bd04f60064000800b06c2170c00ec01d06d2429200ec0190002002c1b089bb30be08048614017800a02f40548095012e00543bb81450aa63e2c00b82db028a006409c8ebf0002002c1b087452602003c00e8ef10046050c435849d138a409c7e58f9304421232011c01913ed007600580010032031c0754017800a3e2c3bb8099012a45a4c938745260215c200ac005230613e400a80170e8a1cfc3c0879d251e02547c593010ad5) (ReplayFast.packedGroup 3 0x10c50383191dc619e41ca80110012007c00982c30ec2001c15b92950612409c03e812b2026132c15481491cc205840358a1e802b001400080090032001c50380050cf245b4009811d1dc6346453e963f0fb1002e00280010032590c33e89548007001400082c3273a00140008019140e001400b8001002619e415b8015167a002400c82c30ec20044afb91b3063215544aa820500060c240948ff71fda002c1559012802f00140e68000802b0044590400b99da33cc28f8aca80072b5c0eb89c480030014000834f000a005c0008003001609ec00a85552b0e0facb5583ff06ce0d848e682bd0dfe072c87982c51d32))) (q (ReplayFast.packedGroup 2 0x1400082c30ec20c1418481cf001e409c00580030012004c00c86791bd601dc0ec922124da15543cd95f7008604ac045800d099500560028001002619e416187610c1a006c0ec879b002a57dc02180ef11ce08b41848305039e022c1509221304a077200dc00f0001005600280010032183400180152bee) (q (ReplayFast.packedGroup 1 0x4a540068dfd19fe0e145e64009800a0054005800900020064003800d002e37ac45a8555214e147c6e4400d800a000416187610612003413f81ac801b) (ReplayFast.packedGroup 0 0x1418f80050002006cafb8043001200440018013000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39446 : (runProg 6 (evenMask 217) (s39446,get4 s39446 0) p39446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6523 := (m.poolC false [23, 46] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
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
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h40 h63 h64 h69 h76 h82 h84 h86 h90 h94 h104 h109 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s39446 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3443,Z7466,(R u1 Z4 1)⟩,⟨Z811,Z4973,Z811,Z811⟩,⟨Z1793,Z5437,Z1793,Z1793⟩,⟨(R u82 Z2590 82),Z5844,(R u82 Z2590 82),(R u82 Z2590 82)⟩⟩,⟨⟨Z291,Z3715,(R (R Z7707 u40 40) u104 104),Z291⟩,⟨(R u7 Z1137 7),(R (R Z5058 u84 84) u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1957,Z5536,Z1957,Z1957⟩,⟨Z2704,(R Z6565 u28 28),Z2704,Z2704⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4142 u84 84),(R (R Z7835 u40 40) u104 104),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1387,(R Z5152 u84 84),Z1387,Z1387⟩,⟨Z2223,Z5638,Z2223,Z2223⟩,⟨(R Z2877 u127 127),Z6933,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z656,Z4614,Z656,Z656⟩,⟨Z1651,(R (R (R Z5246 u63 63) u86 86) u127 127),Z1651,Z1651⟩,⟨(R u126 (R u109 Z2377 109) 126),Z5734,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨(R Z3119 u122 122),(R (R Z7233 u40 40) u104 104),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3505,(R Z7588 u28 28),(R u65 Z27 65)⟩,⟨Z922,Z4991,Z922,Z922⟩,⟨Z1822,Z5458,Z1822,Z1822⟩,⟨Z2643,(R (R Z5862 u63 63) u127 127),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z330 71),Z3801,(R Z7734 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R Z5091 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),(R (R Z5558 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2755,Z6751,Z2755,Z2755⟩⟩,⟨⟨Z532,(R Z4214 u86 86),Z532,Z532⟩,⟨(R u76 Z1439 76),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2244,Z5659,Z2244,Z2244⟩,⟨(R Z2927 u104 104),(R (R (R Z6996 u28 28) u40 40) u104 104),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4719 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1698 65),(R Z5265 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u109 Z2431 109),(R (R Z5752 u63 63) u127 127),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7258,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R (R Z7618 u40 40) u104 104),(R u65 Z68 65)⟩,⟨Z980,Z5010,Z980,Z980⟩,⟨Z1860,Z5479,Z1860,Z1860⟩,⟨Z2662,(R Z6063 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z368 71),Z3858,(R Z7757 u28 28),(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),(R Z5113 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),Z5588,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z2786 62),Z6828,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u76 Z585 76),Z4386,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u62 Z1504 62),(R Z5208 u86 86),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u76 Z2277 76),(R (R Z5679 u63 63) u127 127),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u121 Z2961 121),Z7073,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4918 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1741,(R (R (R Z5284 u63 63) u86 86) u127 127),Z1741,Z1741⟩,⟨(R Z2501 u104 104),Z5777,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3328,Z7303,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3642,(R (R Z7680 u40 40) u104 104),(R Z165 u12 12)⟩,⟨(R (R Z1074 u69 69) u86 86),Z5036,(R (R Z1074 u69 69) u86 86),(R (R Z1074 u69 69) u86 86)⟩,⟨(R u109 Z1908 109),Z5509,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2678,(R Z6495 u28 28),Z2678,Z2678⟩⟩,⟨⟨Z436,Z3881,(R (R Z7790 u40 40) u104 104),Z436⟩,⟨Z1358,(R Z5134 u84 84),Z1358,Z1358⟩,⟨(R Z2185 u122 122),Z5608,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2847 u63 63),(R (R Z6864 u40 40) u104 104),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R Z621 u45 45),Z4534,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1601 u127 127),(R Z5229 u86 86),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u109 Z2332 109),(R (R Z5704 u63 63) u127 127),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R u121 Z3048 121),Z7168,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z787,(R (R (R Z4936 u63 63) u86 86) u127 127),Z787,Z787⟩,⟨Z1761,(R (R (R Z5309 u63 63) u86 86) u127 127),Z1761,Z1761⟩,⟨(R u121 Z2542 121),Z5803,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3382,Z7416,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3452,(R (R Z7481 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R Z4978 u63 63) u127 127),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1799,Z5443,Z1799,Z1799⟩,⟨(R u82 Z2605 82),(R (R Z5849 u63 63) u127 127),(R u82 Z2605 82),(R u82 Z2605 82)⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z3759,Z7715,(R (R Z297 u69 69) u86 86)⟩,⟨(R u7 Z1146 7),(R (R Z5062 u84 84) u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1971 u104 104),Z5540,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2715 u84 84),(R (R Z6635 u40 40) u104 104),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4162 u84 84),(R (R Z7845 u40 40) u104 104),(R u90 Z486 90)⟩,⟨Z1391,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1391,Z1391⟩,⟨Z2228,(R (R Z5642 u63 63) u127 127),Z2228,Z2228⟩,⟨(R Z2900 u64 64),Z6942,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z665,Z4666,Z665,Z665⟩,⟨(R Z1655 u94 94),(R Z5252 u86 86),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2386 126),Z5739,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7241,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3512,(R Z7593 u28 28),(R (R u65 Z34 65) u69 69)⟩,⟨Z940,Z4996,Z940,Z940⟩,⟨Z1832,(R (R Z5463 u63 63) u127 127),Z1832,Z1832⟩,⟨Z2647,(R (R Z5867 u63 63) u127 127),Z2647,Z2647⟩⟩,⟨⟨Z334,Z3820,(R Z7738 u28 28),Z334⟩,⟨Z1195,(R Z5096 u84 84),Z1195,Z1195⟩,⟨(R u71 Z2021 71),Z5570,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2764,Z6766,Z2764,Z2764⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z4249 u63 63) u86 86) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1470,(R Z5181 u84 84),Z1470,Z1470⟩,⟨Z2250,Z5663,Z2250,Z2250⟩,⟨(R u57 Z2938 57),Z7006,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4731 u63 63) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5270 u86 86),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u109 Z2440 109),Z5758,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨(R u126 Z3304 126),(R (R Z7267 u40 40) u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨Z88,Z3593,Z7628,Z88⟩,⟨(R (R Z996 u18 18) u28 28),Z5015,(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R Z1867 u104 104),Z5491,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2666,(R (R Z6083 u40 40) u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z392 1),Z3862,(R (R (R Z7762 u28 28) u40 40) u104 104),(R u1 Z392 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5118 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2141,Z5593,Z2141,Z2141⟩,⟨(R u62 Z2792 62),(R Z6839 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u76 Z589 76),Z4429,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u62 Z1516 62),(R Z5212 u86 86),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u76 Z2281 76),(R (R Z5692 u63 63) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7113 u40 40) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4923 u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1749,(R Z5295 u86 86),Z1749,Z1749⟩,⟨(R Z2505 u104 104),(R (R Z5782 u63 63) u127 127),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3339,(R Z7343 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3649,(R Z7689 u28 28),(R Z190 u84 84)⟩,⟨Z1084,Z5040,Z1084,Z1084⟩,⟨(R Z1920 u69 69),Z5514,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2682,Z6511,Z2682,Z2682⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z3955,Z7801,(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1365 u28 28),(R Z5138 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2189,Z5613,Z2189,Z2189⟩,⟨Z2852,(R (R Z6876 u40 40) u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z4550 u63 63) u127 127),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1605 u127 127),(R Z5233 u86 86),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R u109 Z2342 109) u125 125),Z5710,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨(R Z3069 u127 127),Z7179,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z794,Z4956,Z794,Z794⟩,⟨Z1765,Z5418,Z1765,Z1765⟩,⟨(R u121 Z2550 121),Z5808,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3390,Z7421,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3469,Z7576,(R u1 Z16 1)⟩,⟨(R u65 Z853 65),Z4982,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1813,Z5448,Z1813,Z1813⟩,⟨Z2620,Z5854,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z317 7),Z3775,(R (R Z7723 u40 40) u104 104),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R (R Z5067 u84 84) u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1975,Z5545,Z1975,Z1975⟩,⟨Z2719,Z6718,Z2719,Z2719⟩⟩,⟨⟨(R Z518 u12 12),(R Z4178 u84 84),Z7851,(R Z518 u12 12)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5162 u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2236,Z5647,Z2236,Z2236⟩,⟨Z2908,Z6969,Z2908,Z2908⟩⟩,⟨⟨Z676,(R (R Z4690 u63 63) u127 127),Z676,Z676⟩,⟨(R u1 Z1663 1),(R Z5256 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2393 126),Z5743,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u62 Z3183 62),Z7246,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,(R (R Z7600 u40 40) u104 104),(R u1 Z40 1)⟩,⟨Z961,(R (R Z5001 u63 63) u127 127),Z961,Z961⟩,⟨Z1846,Z5468,Z1846,Z1846⟩,⟨Z2652,(R (R Z5871 u63 63) u127 127),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z339 7),Z3827,(R Z7744 u28 28),(R u7 Z339 7)⟩,⟨Z1217,(R Z5100 u84 84),Z1217,Z1217⟩,⟨Z2083,(R (R Z5576 u63 63) u127 127),Z2083,Z2083⟩,⟨(R Z2770 u125 125),(R Z6783 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u76 Z577 76),Z4334,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1484,(R Z5185 u84 84),Z1484,Z1484⟩,⟨Z2259,Z5669,Z2259,Z2259⟩,⟨(R u57 Z2942 57),(R (R Z7029 u40 40) u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4908 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,(R Z5274 u86 86),Z1723,Z1723⟩,⟨Z2467,Z5769,Z2467,Z2467⟩,⟨Z3317,(R (R Z7284 u40 40) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3614,(R Z7650 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,Z5019,Z1046,Z1046⟩,⟨Z1871,Z5496,Z1871,Z1871⟩,⟨Z2670,Z6127,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z418 65),Z3868,(R Z7768 u28 28),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R Z5123 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2157,Z5598,Z2157,Z2157⟩,⟨(R u126 Z2809 126),(R Z6844 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4466 u63 63) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1574,(R Z5220 u86 86),Z1574,Z1574⟩,⟨(R u76 Z2286 76),Z5696,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u57 Z3020 57),(R (R (R Z7132 u28 28) u40 40) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4927 u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1753,(R Z5300 u86 86),Z1753,Z1753⟩,⟨(R u57 Z2512 57),Z5786,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3353,(R Z7360 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3672,(R Z7693 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1098 u18 18),(R (R Z5046 u63 63) u127 127),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z1942,Z5518,Z1942,Z1942⟩,⟨Z2686,Z6523,Z2686,Z2686⟩⟩,⟨⟨(R u76 Z470 76),Z4086,Z7813,(R u76 Z470 76)⟩,⟨Z1374,(R Z5143 u84 84),Z1374,Z1374⟩,⟨Z2207,Z5622,Z2207,Z2207⟩,⟨Z2858,Z6892,Z2858,Z2858⟩⟩,⟨⟨Z637,Z4570,Z637,Z637⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5237 u86 86),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R u109 Z2347 109) u125 125),Z5715,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7192 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z798,Z4961,Z798,Z798⟩,⟨Z1771,Z5425,Z1771,Z1771⟩,⟨Z2563,(R (R Z5813 u63 63) u127 127),Z2563,Z2563⟩,⟨Z3417,(R Z7444 u28 28),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z7584,(R u65 Z22 65)⟩,⟨(R u90 (R u82 Z910 82) 90),Z4987,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1817,(R (R Z5453 u63 63) u127 127),Z1817,Z1817⟩,⟨Z2635,Z5858,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z322 71),Z3782,Z7728,(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R (R Z5071 u84 84) u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),(R (R Z5550 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2741,Z6729,Z2741,Z2741⟩⟩,⟨⟨(R u76 Z523 76),(R Z4201 u86 86),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u76 Z1430 76),(R Z5173 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2240,(R (R Z5651 u63 63) u127 127),Z2240,Z2240⟩,⟨Z2917,(R (R Z6987 u40 40) u104 104),Z2917,Z2917⟩⟩,⟨⟨Z680,(R (R Z4706 u63 63) u127 127),Z680,Z680⟩,⟨(R u65 Z1689 65),(R Z5261 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2408,Z5748,Z2408,Z2408⟩,⟨(R (R u62 Z3194 62) u64 64),(R (R (R Z7252 u28 28) u40 40) u104 104),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3531,(R (R Z7607 u40 40) u104 104),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z968 u84 84),Z5006,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1853,(R (R Z5472 u63 63) u127 127),Z1853,Z1853⟩,⟨Z2658,Z6043,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z362 71),Z3833,(R Z7751 u28 28),(R u71 Z362 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5105 u84 84),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u121 Z2117 121),Z5581,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z2777 62),(R (R Z6813 u40 40) u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u76 Z581 76),Z4362,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5189 u63 63) u84 84) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2273,Z5674,Z2273,Z2273⟩,⟨(R u57 Z2948 57),Z7059,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4912 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1730,(R Z5279 u86 86),Z1730,Z1730⟩,⟨Z2481,(R (R Z5773 u63 63) u127 127),Z2481,Z2481⟩,⟨Z3322,Z7294,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3618,Z7659,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1067,Z5025,Z1067,Z1067⟩,⟨Z1900,Z5503,Z1900,Z1900⟩,⟨Z2674,Z6407,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z427 65),Z3876,Z7780,(R u65 Z427 65)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5127 u84 84),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2164,Z5604,Z2164,Z2164⟩,⟨Z2825,(R (R Z6851 u40 40) u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z597 76),Z4506,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1584,(R Z5224 u86 86),Z1584,Z1584⟩,⟨(R u109 Z2325 109),Z5700,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u57 Z3033 57),(R (R Z7153 u40 40) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z779 u12 12),(R Z4932 u86 86),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1757,(R Z5304 u86 86),Z1757,Z1757⟩,⟨(R u57 Z2522 57),Z5798,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3373,(R (R Z7372 u40 40) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z269,Z3708,(R (R Z7700 u40 40) u104 104),Z269⟩,⟨(R Z1102 u18 18),Z5052,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z1949,Z5526,Z1949,Z1949⟩,⟨Z2697,(R (R (R Z6549 u28 28) u40 40) u104 104),Z2697,Z2697⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4114,(R (R Z7825 u40 40) u104 104),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1381,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1381,Z1381⟩,⟨Z2219,Z5634,Z2219,Z2219⟩,⟨(R Z2873 u127 127),Z6920,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z4587 u63 63) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1640,(R Z5242 u86 86),Z1640,Z1640⟩,⟨(R u62 Z2364 62),Z5721,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3107,Z7216,Z3107,Z3107⟩⟩,⟨⟨(R u76 Z802 76),Z4966,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1788,Z5432,Z1788,Z1788⟩,⟨(R Z2582 u18 18),Z5839,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3427,(R Z7451 u28 28),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R (R Z7469 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z4975,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1794,Z5438,Z1794,Z1794⟩,⟨(R u82 Z2596 82),(R (R Z5846 u63 63) u127 127),(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z3716,Z7710,(R (R Z294 u69 69) u86 86)⟩,⟨(R u7 Z1139 7),(R (R Z5059 u84 84) u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1959,Z5537,Z1959,Z1959⟩,⟨Z2706,(R (R Z6583 u40 40) u104 104),Z2706,Z2706⟩⟩,⟨⟨(R u90 Z483 90),(R Z4146 u84 84),(R (R Z7836 u40 40) u104 104),(R u90 Z483 90)⟩,⟨Z1388,(R Z5153 u84 84),Z1388,Z1388⟩,⟨Z2224,Z5639,Z2224,Z2224⟩,⟨Z2878,(R Z6936 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z657,(R (R Z4618 u63 63) u127 127),Z657,Z657⟩,⟨Z1652,(R Z5247 u86 86),Z1652,Z1652⟩,⟨(R u126 (R u109 Z2380 109) 126),Z5735,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨(R Z3120 u122 122),Z7236,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R Z7590 u28 28),(R u65 Z31 65)⟩,⟨Z926,Z4992,Z926,Z926⟩,⟨Z1826,Z5459,Z1826,Z1826⟩,⟨Z2644,Z5863,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z331 71),Z3803,(R Z7735 u28 28),(R u71 Z331 71)⟩,⟨Z1182,(R Z5092 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2016 71),Z5566,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2757,(R Z6754 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z535,(R Z4239 u86 86),Z535,Z535⟩,⟨Z1447,(R Z5178 u84 84),Z1447,Z1447⟩,⟨Z2245,Z5660,Z2245,Z2245⟩,⟨(R Z2928 u104 104),(R Z6997 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4726 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1700 65),(R Z5266 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2432,Z5754,Z2432,Z2432⟩,⟨(R u126 Z3301 126),(R (R Z7260 u40 40) u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3579,(R (R Z7624 u40 40) u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨Z989,(R (R Z5011 u63 63) u127 127),Z989,Z989⟩,⟨Z1864,(R (R Z5480 u63 63) u127 127),Z1864,Z1864⟩,⟨Z2663,Z6067,Z2663,Z2663⟩⟩,⟨⟨(R Z386 u104 104),Z3859,(R (R (R Z7759 u28 28) u40 40) u104 104),(R Z386 u104 104)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5589,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u62 Z2787 62),(R Z6829 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u76 Z586 76),Z4411,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 Z1509 62),(R Z5209 u86 86),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u76 Z2278 76),Z5687,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u121 Z2962 121),(R (R Z7077 u40 40) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4919 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1743,(R Z5292 u86 86),Z1743,Z1743⟩,⟨(R Z2502 u104 104),(R (R Z5778 u63 63) u127 127),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3333,(R (R Z7327 u40 40) u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3644,(R (R Z7681 u40 40) u104 104),(R Z166 u12 12)⟩,⟨(R Z1075 u69 69),Z5037,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1909,Z5510,Z1909,Z1909⟩,⟨Z2679,Z6497,Z2679,Z2679⟩⟩,⟨⟨Z440,(R Z3903 u84 84),Z7792,Z440⟩,⟨Z1361,(R Z5135 u84 84),Z1361,Z1361⟩,⟨(R Z2186 u122 122),Z5610,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2849 u63 63),(R (R Z6869 u40 40) u104 104),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z625 u45 45),Z4539,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1602 u127 127),(R Z5230 u86 86),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u109 Z2334 109),Z5705,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R u121 Z3058 121),Z7173,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z788,Z4953,Z788,Z788⟩,⟨Z1762,(R Z5310 u86 86),Z1762,Z1762⟩,⟨(R u121 Z2544 121),Z5804,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3384,Z7417,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3454,(R (R Z7482 u40 40) u104 104),(R u1 Z13 1)⟩,⟨(R u82 (R u65 Z847 65) 82),Z4979,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1802,Z5444,Z1802,Z1802⟩,⟨(R Z2607 u122 122),(R (R Z5851 u63 63) u127 127),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z3760,Z7716,(R (R Z298 u69 69) u86 86)⟩,⟨(R u7 Z1148 7),(R (R Z5063 u84 84) u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1972 u104 104),(R (R Z5541 u63 63) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2716 u84 84),(R (R Z6655 u40 40) u104 104),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z493,(R Z4166 u84 84),(R (R Z7846 u40 40) u104 104),Z493⟩,⟨Z1392,(R Z5158 u84 84),Z1392,Z1392⟩,⟨Z2230,Z5643,Z2230,Z2230⟩,⟨(R (R Z2902 u40 40) u64 64),Z6960,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨Z666,(R (R Z4670 u63 63) u127 127),Z666,Z666⟩,⟨(R Z1656 u94 94),(R Z5253 u86 86),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 Z2388 126),Z5740,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7243 u40 40) u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3515,(R Z7594 u28 28),(R u1 Z36 1)⟩,⟨Z943,Z4998,Z943,Z943⟩,⟨Z1833,Z5464,Z1833,Z1833⟩,⟨Z2648,(R (R Z5868 u63 63) u127 127),Z2648,Z2648⟩⟩,⟨⟨(R u7 Z335 7),Z3821,(R Z7739 u28 28),(R u7 Z335 7)⟩,⟨Z1197,(R Z5097 u84 84),Z1197,Z1197⟩,⟨(R u71 Z2022 71),(R (R Z5571 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2766 u125 125),(R Z6769 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z4251 u63 63) u86 86) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1471,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1471,Z1471⟩,⟨Z2253,Z5665,Z2253,Z2253⟩,⟨(R u57 Z2939 57),Z7007,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z705,(R (R Z4904 u84 84) u86 86),Z705,Z705⟩,⟨Z1706,(R Z5271 u86 86),Z1706,Z1706⟩,⟨(R Z2452 u127 127),Z5759,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨(R u126 Z3305 126),(R (R Z7273 u40 40) u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3596,(R Z7633 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z5016,Z1023,Z1023⟩,⟨Z1868,Z5492,Z1868,Z1868⟩,⟨Z2667,Z6087,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z398 1),Z3863,(R Z7764 u28 28),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R Z5120 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2145,Z5594,Z2145,Z2145⟩,⟨(R u126 Z2800 126),(R Z6841 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z590 76),Z4431,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u62 Z1520 62),(R Z5215 u86 86),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u76 Z2283 76),Z5693,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7118 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4924 u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1750,(R Z5296 u86 86),Z1750,Z1750⟩,⟨(R Z2506 u104 104),Z5783,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3341,(R Z7353 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3651,(R Z7690 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1090,(R (R Z5041 u63 63) u127 127),Z1090,Z1090⟩,⟨Z1924,Z5515,Z1924,Z1924⟩,⟨Z2683,(R (R Z6513 u40 40) u104 104),Z2683,Z2683⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z3963,(R (R Z7808 u40 40) u104 104),(R (R Z466 u12 12) u26 26)⟩,⟨Z1368,(R Z5139 u84 84),Z1368,Z1368⟩,⟨Z2194,Z5614,Z2194,Z2194⟩,⟨Z2854,(R (R Z6877 u40 40) u104 104),Z2854,Z2854⟩⟩,⟨⟨Z631,(R (R Z4551 u63 63) u127 127),Z631,Z631⟩,⟨Z1606,(R (R (R Z5234 u63 63) u86 86) u127 127),Z1606,Z1606⟩,⟨(R (R u109 Z2344 109) u125 125),Z5711,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3071,Z7185,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z795 76),Z4957,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1767,Z5419,Z1767,Z1767⟩,⟨(R u121 Z2551 121),(R (R Z5810 u63 63) u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3412,(R (R Z7429 u40 40) u104 104),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3470,(R Z7578 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z4984,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,Z5450,Z1814,Z1814⟩,⟨Z2623,Z5855,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z319 71),Z3776,(R (R Z7724 u40 40) u104 104),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R (R Z5068 u84 84) u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1976 u104 104),Z5547,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2726,Z6720,Z2726,Z2726⟩⟩,⟨⟨Z519,(R Z4182 u84 84),Z519,Z519⟩,⟨(R u90 Z1424 90),(R Z5163 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2237,Z5648,Z2237,Z2237⟩,⟨Z2909,(R Z6972 u28 28),Z2909,Z2909⟩⟩,⟨⟨Z677,(R (R Z4691 u63 63) u127 127),Z677,Z677⟩,⟨(R u1 Z1672 1),(R (R (R Z5257 u63 63) u86 86) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2394 126),Z5744,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u62 Z3191 62),(R Z7248 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,Z7601,(R u1 Z44 1)⟩,⟨(R Z964 u84 84),Z5002,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1847,Z5469,Z1847,Z1847⟩,⟨Z2655,(R (R Z5872 u63 63) u127 127),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z340 7),Z3828,(R Z7747 u28 28),(R u7 Z340 7)⟩,⟨Z1228,(R (R (R Z5101 u63 63) u84 84) u127 127),Z1228,Z1228⟩,⟨(R u57 Z2086 57),Z5578,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2771 u125 125),(R (R Z6788 u40 40) u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 Z578 76),Z4343,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1485,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1485,Z1485⟩,⟨Z2269,Z5670,Z2269,Z2269⟩,⟨(R u57 Z2943 57),Z7032,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4909 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,(R Z5275 u86 86),Z1724,Z1724⟩,⟨(R (R Z2475 u40 40) u64 64),Z5770,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3319,(R (R Z7285 u40 40) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3615,(R Z7651 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,(R (R Z5020 u63 63) u127 127),Z1049,Z1049⟩,⟨(R Z1893 u45 45),(R (R Z5498 u63 63) u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2671,Z6191,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z421 65),Z3873,(R (R Z7771 u40 40) u104 104),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R Z5124 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2159,Z5601,Z2159,Z2159⟩,⟨(R u126 Z2812 126),(R Z6845 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4467 u63 63) u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1580,(R (R (R Z5221 u63 63) u86 86) u127 127),Z1580,Z1580⟩,⟨(R u76 Z2287 76),(R (R Z5697 u63 63) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u57 Z3021 57),(R (R Z7140 u40 40) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4928 u86 86),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1754,(R Z5301 u86 86),Z1754,Z1754⟩,⟨(R u57 Z2515 57),(R (R Z5787 u63 63) u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3355,(R Z7361 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z247,Z3675,(R Z7694 u28 28),Z247⟩,⟨(R Z1099 u18 18),Z5048,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z1943,Z5519,Z1943,Z1943⟩,⟨Z2693,Z6527,Z2693,Z2693⟩⟩,⟨⟨(R u90 Z472 90),Z4094,(R (R Z7818 u40 40) u104 104),(R u90 Z472 90)⟩,⟨Z1377,(R Z5144 u84 84),Z1377,Z1377⟩,⟨Z2213,(R (R Z5624 u63 63) u127 127),Z2213,Z2213⟩,⟨Z2863,Z6897,Z2863,Z2863⟩⟩,⟨⟨(R u109 Z638 109),Z4575,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5238 u86 86),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2348,(R (R Z5716 u63 63) u127 127),Z2348,Z2348⟩,⟨(R (R Z3097 u28 28) u64 64),Z7193,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z799,Z4963,Z799,Z799⟩,⟨Z1773,Z5428,Z1773,Z1773⟩,⟨Z2566,(R (R Z5815 u63 63) u127 127),Z2566,Z2566⟩,⟨Z3422,(R Z7446 u28 28),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,Z7585,(R u65 Z23 65)⟩,⟨(R (R (R u82 Z913 82) u84 84) u86 86),Z4988,(R (R (R u82 Z913 82) u84 84) u86 86),(R (R (R u82 Z913 82) u84 84) u86 86)⟩,⟨Z1818,Z5454,Z1818,Z1818⟩,⟨Z2637,(R (R Z5859 u63 63) u127 127),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z327 71),Z3783,Z7729,(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5072 u63 63) u84 84) u86 86) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),Z5552,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2744,(R (R Z6743 u40 40) u104 104),Z2744,Z2744⟩⟩,⟨⟨(R u76 Z525 76),(R Z4203 u86 86),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5174 u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2241,(R (R Z5652 u63 63) u127 127),Z2241,Z2241⟩,⟨Z2922,Z6990,Z2922,Z2922⟩⟩,⟨⟨Z683,(R (R Z4707 u63 63) u127 127),Z683,Z683⟩,⟨(R u65 Z1692 65),(R Z5262 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2427 u45 45) u63 63),(R (R Z5749 u63 63) u127 127),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨(R u126 Z3201 126),(R Z7253 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3533,(R (R Z7613 u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z969,Z5007,Z969,Z969⟩,⟨Z1854,Z5474,Z1854,Z1854⟩,⟨Z2659,Z6051,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z363 71),Z3835,(R Z7752 u28 28),(R u71 Z363 71)⟩,⟨(R Z1232 u86 86),(R Z5106 u84 84),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨(R u121 Z2119 121),(R (R Z5583 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z2780 62),Z6816,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4366 u63 63) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5190 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2274,Z5676,Z2274,Z2274⟩,⟨(R u121 Z2955 121),Z7064,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4914 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1735,(R Z5281 u86 86),Z1735,Z1735⟩,⟨Z2486,Z5774,Z2486,Z2486⟩,⟨Z3323,(R Z7297 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z141,Z3619,(R (R Z7662 u40 40) u104 104),Z141⟩,⟨(R (R Z1070 u69 69) u86 86),Z5026,(R (R Z1070 u69 69) u86 86),(R (R Z1070 u69 69) u86 86)⟩,⟨(R u109 Z1902 109),(R (R Z5505 u63 63) u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2675,(R (R Z6431 u40 40) u104 104),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z428 65),Z3877,(R (R Z7787 u40 40) u104 104),(R u65 Z428 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5128 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2173,Z5605,Z2173,Z2173⟩,⟨Z2826,Z6853,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4510 u63 63) u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1585,(R Z5225 u86 86),Z1585,Z1585⟩,⟨(R u109 Z2326 109),(R (R Z5701 u63 63) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u57 Z3034 57),(R (R Z7163 u40 40) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z780 u12 12),(R Z4933 u86 86),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1758,(R (R (R Z5306 u63 63) u86 86) u127 127),Z1758,Z1758⟩,⟨(R u121 Z2535 121),Z5799,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3375,(R (R Z7378 u40 40) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z284,Z3710,Z7701,Z284⟩,⟨Z1129,(R (R Z5053 u63 63) u127 127),Z1129,Z1129⟩,⟨(R Z1950 u40 40),(R (R Z5531 u63 63) u127 127),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2698,(R (R (R Z6551 u28 28) u40 40) u104 104),Z2698,Z2698⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4118 u63 63) u127 127),(R (R Z7826 u40 40) u104 104),(R u76 Z479 76)⟩,⟨Z1384,(R Z5148 u84 84),Z1384,Z1384⟩,⟨Z2220,Z5635,Z2220,Z2220⟩,⟨Z2874,(R Z6922 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z652,Z4594,Z652,Z652⟩,⟨Z1642,(R Z5243 u86 86),Z1642,Z1642⟩,⟨(R u62 Z2365 62),Z5722,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3114,(R Z7217 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z803 76),Z4967,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1790,Z5433,Z1790,Z1790⟩,⟨(R Z2584 u18 18),Z5840,(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3428,(R Z7452 u28 28),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,Z7472,(R u1 Z6 1)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4976,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1796,Z5440,Z1796,Z1796⟩,⟨(R u82 Z2599 82),Z5847,(R u82 Z2599 82),(R u82 Z2599 82)⟩⟩,⟨⟨(R Z295 u69 69),Z3753,Z7711,(R Z295 u69 69)⟩,⟨(R u7 Z1141 7),(R (R Z5060 u84 84) u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1968,Z5538,Z1968,Z1968⟩,⟨Z2709,(R (R Z6609 u40 40) u104 104),Z2709,Z2709⟩⟩,⟨⟨Z484,(R Z4150 u84 84),(R (R Z7843 u40 40) u104 104),Z484⟩,⟨Z1389,(R Z5154 u84 84),Z1389,Z1389⟩,⟨Z2225,Z5640,Z2225,Z2225⟩,⟨Z2885,Z6937,Z2885,Z2885⟩⟩,⟨⟨Z663,(R (R Z4619 u63 63) u127 127),Z663,Z663⟩,⟨(R Z1653 u94 94),(R Z5248 u86 86),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z5736,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨(R Z3121 u122 122),(R Z7238 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3509,(R Z7591 u28 28),(R u65 Z32 65)⟩,⟨Z928,Z4993,Z928,Z928⟩,⟨Z1827,Z5461,Z1827,Z1827⟩,⟨Z2645,(R (R Z5865 u63 63) u127 127),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z332 71),Z3805,(R (R (R Z7736 u28 28) u40 40) u104 104),(R u71 Z332 71)⟩,⟨Z1183,(R Z5093 u84 84),Z1183,Z1183⟩,⟨(R u71 Z2018 71),Z5568,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2758,(R (R Z6759 u40 40) u104 104),Z2758,Z2758⟩⟩,⟨⟨Z538,(R Z4242 u86 86),Z538,Z538⟩,⟨Z1461,(R Z5179 u84 84),Z1461,Z1461⟩,⟨Z2247,Z5661,Z2247,Z2247⟩,⟨(R Z2929 u104 104),(R Z6999 u28 28),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4727 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1701 65),(R (R (R Z5267 u63 63) u86 86) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2434,Z5755,Z2434,Z2434⟩,⟨(R u126 Z3302 126),Z7262,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R (R Z7625 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R (R Z992 u18 18) u28 28),Z5012,(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R Z1865 u104 104),Z5488,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2664,Z6071,Z2664,Z2664⟩⟩,⟨⟨Z387,Z3860,(R (R (R Z7760 u28 28) u40 40) u104 104),Z387⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5116 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5591,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u62 Z2789 62),Z6830,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4419 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 Z1510 62),(R Z5210 u86 86),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2279,Z5689,Z2279,Z2279⟩,⟨(R u121 Z2963 121),Z7078,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1744,(R Z5293 u86 86),Z1744,Z1744⟩,⟨Z2503,Z5779,Z2503,Z2503⟩,⟨Z3335,(R Z7333 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3645,Z7683,(R u76 Z178 76)⟩,⟨Z1079,Z5038,Z1079,Z1079⟩,⟨(R u109 Z1911 109),Z5511,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2680,Z6499,Z2680,Z2680⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z3923,(R (R Z7798 u40 40) u104 104),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1363 u28 28),(R Z5136 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2187 u122 122),Z5611,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2850 u63 63),(R (R Z6874 u40 40) u104 104),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z626,Z4543,Z626,Z626⟩,⟨(R Z1603 u127 127),(R Z5231 u86 86),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u109 Z2336 109),(R (R Z5706 u63 63) u127 127),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u121 Z3059 121),Z7175,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z790 76),Z4954,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1763,(R (R (R Z5311 u63 63) u86 86) u127 127),Z1763,Z1763⟩,⟨(R u121 Z2547 121),(R (R Z5806 u63 63) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3385,(R (R Z7418 u40 40) u104 104),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3455,Z7484,(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z4980,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,Z5445,Z1805,Z1805⟩,⟨Z2613,(R (R Z5852 u63 63) u127 127),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z302 7),Z3762,Z7717,(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),(R (R Z5064 u84 84) u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1973 u104 104),Z5542,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2717 u84 84),(R (R Z6675 u40 40) u104 104),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4167 u84 84),(R (R Z7847 u40 40) u104 104),(R Z514 u12 12)⟩,⟨Z1393,(R Z5160 u84 84),Z1393,Z1393⟩,⟨Z2232,Z5644,Z2232,Z2232⟩,⟨(R (R Z2904 u40 40) u64 64),(R Z6961 u28 28),(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨Z667,(R (R Z4671 u63 63) u127 127),Z667,Z667⟩,⟨(R Z1658 u94 94),(R Z5254 u86 86),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2390 126),Z5741,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u62 Z3181 62),Z7244,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3519,(R Z7595 u28 28),(R u1 Z37 1)⟩,⟨Z954,Z4999,Z954,Z954⟩,⟨Z1834,Z5466,Z1834,Z1834⟩,⟨Z2649,Z5869,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z336 7),Z3823,(R Z7740 u28 28),(R u7 Z336 7)⟩,⟨Z1199,(R Z5098 u84 84),Z1199,Z1199⟩,⟨(R u71 Z2023 71),Z5573,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2767 u125 125),(R (R Z6774 u40 40) u104 104),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u76 Z575 76),Z4327,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1472,(R Z5183 u84 84),Z1472,Z1472⟩,⟨Z2254,Z5666,Z2254,Z2254⟩,⟨(R u57 Z2940 57),(R (R Z7011 u40 40) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4906 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R Z5272 u86 86),Z1712,Z1712⟩,⟨Z2454,(R (R Z5760 u63 63) u127 127),Z2454,Z2454⟩,⟨(R u126 Z3306 126),(R (R Z7278 u40 40) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3611,(R (R (R Z7647 u28 28) u40 40) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z5017,Z1032,Z1032⟩,⟨(R Z1869 u104 104),(R (R Z5493 u63 63) u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2668,Z6095,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z405 1),Z3864,(R Z7765 u28 28),(R u1 Z405 1)⟩,⟨(R u121 Z1276 121),(R Z5121 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2147,Z5596,Z2147,Z2147⟩,⟨(R u126 Z2803 126),(R Z6842 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z591 76),Z4434,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1553,(R Z5216 u86 86),Z1553,Z1553⟩,⟨(R u76 Z2284 76),Z5694,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7123 u40 40) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4925 u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1751,(R (R (R Z5297 u63 63) u86 86) u127 127),Z1751,Z1751⟩,⟨Z2507,Z5784,Z2507,Z2507⟩,⟨Z3351,(R Z7354 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3661,(R Z7691 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1092,Z5043,Z1092,Z1092⟩,⟨Z1931,Z5516,Z1931,Z1931⟩,⟨Z2684,(R (R Z6515 u40 40) u104 104),Z2684,Z2684⟩⟩,⟨⟨(R u76 Z467 76),Z4062,(R (R Z7810 u40 40) u104 104),(R u76 Z467 76)⟩,⟨Z1369,(R Z5141 u84 84),Z1369,Z1369⟩,⟨Z2196,(R (R Z5616 u63 63) u127 127),Z2196,Z2196⟩,⟨Z2855,Z6879,Z2855,Z2855⟩⟩,⟨⟨(R u109 Z632 109),Z4554,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1614,(R Z5235 u86 86),Z1614,Z1614⟩,⟨(R (R u109 Z2345 109) u125 125),Z5713,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨(R Z3092 u64 64),Z7186,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z796 76),Z4959,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1768,Z5421,Z1768,Z1768⟩,⟨Z2560,Z5811,Z2560,Z2560⟩,⟨Z3413,(R Z7434 u28 28),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3471,Z7579,(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z4985,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1815,Z5451,Z1815,Z1815⟩,⟨Z2632,(R (R Z5856 u63 63) u127 127),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z320 71),Z3778,(R (R Z7725 u40 40) u104 104),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R (R Z5069 u84 84) u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1977,Z5548,Z1977,Z1977⟩,⟨Z2735,(R Z6721 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u76 Z1426 76),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2238,(R (R Z5649 u63 63) u127 127),Z2238,Z2238⟩,⟨Z2911,Z6976,Z2911,Z2911⟩⟩,⟨⟨Z678,Z4694,Z678,Z678⟩,⟨(R u1 Z1674 1),(R Z5258 u86 86),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2401,(R (R Z5746 u63 63) u127 127),Z2401,Z2401⟩,⟨(R u62 Z3192 62),(R Z7249 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,Z7602,(R u65 Z62 65)⟩,⟨(R Z966 u84 84),Z5003,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1848,Z5470,Z1848,Z1848⟩,⟨Z2656,Z6035,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z342 7),Z3829,(R (R (R Z7749 u28 28) u40 40) u104 104),(R u7 Z342 7)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5102 u84 84),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R u121 Z2112 121),Z5579,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2772,(R Z6808 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u76 Z579 76),Z4347,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1487,(R Z5187 u84 84),Z1487,Z1487⟩,⟨Z2270,(R (R Z5671 u63 63) u127 127),Z2270,Z2270⟩,⟨(R u57 Z2945 57),(R (R Z7048 u40 40) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4910 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,(R (R (R Z5276 u63 63) u86 86) u127 127),Z1726,Z1726⟩,⟨(R Z2477 u64 64),Z5771,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3320,(R (R Z7286 u40 40) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3616,(R (R Z7655 u40 40) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1060,Z5022,Z1060,Z1060⟩,⟨(R Z1897 u45 45),Z5500,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2672,Z6299,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z422 65),Z3874,(R (R Z7777 u40 40) u104 104),(R u65 Z422 65)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5125 u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2161,Z5602,Z2161,Z2161⟩,⟨(R u126 Z2815 126),(R Z6846 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z595 76),Z4478,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1581,(R Z5222 u86 86),Z1581,Z1581⟩,⟨(R u76 Z2288 76),Z5698,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u57 Z3022 57),Z7143,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z758,(R Z4930 u86 86),Z758,Z758⟩,⟨Z1755,(R (R (R Z5302 u63 63) u86 86) u127 127),Z1755,Z1755⟩,⟨(R u57 Z2516 57),(R (R Z5788 u63 63) u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3357,Z7367,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z267,Z3677,(R Z7695 u28 28),Z267⟩,⟨Z1100,(R (R Z5050 u63 63) u127 127),Z1100,Z1100⟩,⟨(R Z1945 u40 40),(R (R Z5520 u63 63) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2694,Z6529,Z2694,Z2694⟩⟩,⟨⟨Z473,Z4098,(R (R Z7823 u40 40) u104 104),Z473⟩,⟨Z1378,(R Z5145 u84 84),Z1378,Z1378⟩,⟨Z2216,Z5632,Z2216,Z2216⟩,⟨Z2864,(R Z6907 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u109 Z641 109),Z4582,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5240 u86 86),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2360 62),Z5718,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3102,(R (R Z7197 u40 40) u104 104),Z3102,Z3102⟩⟩,⟨⟨Z800,Z4964,Z800,Z800⟩,⟨Z1779,(R (R Z5430 u63 63) u127 127),Z1779,Z1779⟩,⟨Z2572,(R (R Z5816 u63 63) u127 127),Z2572,Z2572⟩,⟨Z3424,(R (R (R Z7448 u28 28) u40 40) u104 104),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,Z7586,(R u65 Z25 65)⟩,⟨Z917,Z4989,Z917,Z917⟩,⟨Z1820,Z5455,Z1820,Z1820⟩,⟨Z2640,Z5860,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z328 71),Z3784,Z7732,(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z5088 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),Z5556,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2745,Z6748,Z2745,Z2745⟩⟩,⟨⟨(R u76 Z526 76),(R Z4206 u86 86),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u90 Z1433 90),(R Z5175 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2242,Z5653,Z2242,Z2242⟩,⟨(R Z2925 u104 104),(R Z6992 u28 28),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨Z687,Z4711,Z687,Z687⟩,⟨(R u65 Z1694 65),(R Z5263 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u109 Z2428 109),Z5750,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨(R u126 Z3202 126),(R Z7254 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3534,Z7614,(R u65 Z66 65)⟩,⟨Z976,Z5008,Z976,Z976⟩,⟨Z1858,Z5475,Z1858,Z1858⟩,⟨Z2660,Z6057,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z365 71),Z3840,(R Z7753 u28 28),(R u71 Z365 71)⟩,⟨(R Z1233 u84 84),(R Z5111 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z5585 u63 63) u127 127),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u62 Z2781 62),(R Z6819 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4367 u63 63) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5191 u63 63) u84 84) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u76 Z2275 76),Z5677,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u121 Z2956 121),Z7069,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4916 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1739,(R Z5282 u86 86),Z1739,Z1739⟩,⟨Z2487,Z5775,Z2487,Z2487⟩,⟨Z3324,Z7298,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3620,(R (R Z7668 u40 40) u104 104),(R Z162 u12 12)⟩,⟨(R (R Z1072 u69 69) u86 86),Z5027,(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨Z1903,(R (R Z5507 u63 63) u127 127),Z1903,Z1903⟩,⟨Z2676,Z6443,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z430 65),Z3878,(R (R Z7788 u40 40) u104 104),(R u65 Z430 65)⟩,⟨Z1341,(R Z5132 u84 84),Z1341,Z1341⟩,⟨Z2177,Z5606,Z2177,Z2177⟩,⟨Z2828,Z6854,Z2828,Z2828⟩⟩,⟨⟨Z599,(R (R Z4511 u63 63) u127 127),Z599,Z599⟩,⟨Z1590,(R Z5226 u86 86),Z1590,Z1590⟩,⟨(R u109 Z2328 109),Z5702,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u121 Z3046 121),(R (R Z7165 u40 40) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z783 u12 12),(R Z4934 u86 86),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1759,(R Z5307 u86 86),Z1759,Z1759⟩,⟨(R u121 Z2538 121),Z5800,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3376,(R (R Z7388 u40 40) u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z286,Z3712,Z7702,Z286⟩,⟨(R u7 Z1132 7),(R (R Z5055 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1955,Z5532,Z1955,Z1955⟩,⟨Z2700,(R Z6561 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z4119 u63 63) u127 127),Z7828,(R u90 (R u76 Z480 76) 90)⟩,⟨Z1385,(R Z5150 u84 84),Z1385,Z1385⟩,⟨Z2221,Z5636,Z2221,Z2221⟩,⟨(R Z2875 u127 127),Z6923,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z653,Z4602,Z653,Z653⟩,⟨Z1649,(R Z5244 u86 86),Z1649,Z1649⟩,⟨(R u62 Z2367 62),(R (R Z5724 u63 63) u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3117,(R (R Z7222 u40 40) u104 104),Z3117,Z3117⟩⟩,⟨⟨Z804,Z4969,Z804,Z804⟩,⟨Z1791,Z5434,Z1791,Z1791⟩,⟨(R Z2585 u18 18),(R (R Z5842 u63 63) u127 127),(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3430,(R (R Z7456 u40 40) u104 104),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3447,(R (R Z7479 u40 40) u104 104),(R u1 Z7 1)⟩,⟨(R u82 (R u65 Z843 65) 82),Z4977,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1797,(R (R Z5442 u63 63) u127 127),Z1797,Z1797⟩,⟨(R u82 Z2602 82),Z5848,(R u82 Z2602 82),(R u82 Z2602 82)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z3756,(R (R Z7713 u40 40) u104 104),(R (R Z296 u69 69) u86 86)⟩,⟨(R u7 Z1143 7),(R (R Z5061 u84 84) u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1969,Z5539,Z1969,Z1969⟩,⟨(R Z2714 u84 84),(R (R Z6611 u40 40) u104 104),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4154 u84 84),(R (R Z7844 u40 40) u104 104),(R u90 Z485 90)⟩,⟨Z1390,(R Z5155 u84 84),Z1390,Z1390⟩,⟨Z2226,Z5641,Z2226,Z2226⟩,⟨(R (R Z2899 u40 40) u64 64),(R (R Z6941 u40 40) u104 104),(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨Z664,Z4663,Z664,Z664⟩,⟨(R Z1654 u94 94),(R Z5251 u86 86),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R (R Z5737 u63 63) u127 127),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨(R Z3123 u122 122),Z7239,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3510,(R (R (R Z7592 u28 28) u40 40) u104 104),(R u65 Z33 65)⟩,⟨Z938,Z4995,Z938,Z938⟩,⟨Z1828,Z5462,Z1828,Z1828⟩,⟨Z2646,Z5866,Z2646,Z2646⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3808,(R Z7737 u28 28),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1193,(R Z5095 u84 84),Z1193,Z1193⟩,⟨(R u71 Z2019 71),Z5569,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2761,Z6764,Z2761,Z2761⟩⟩,⟨⟨Z545,(R Z4243 u86 86),Z545,Z545⟩,⟨Z1469,(R Z5180 u84 84),Z1469,Z1469⟩,⟨Z2248,(R (R Z5662 u63 63) u127 127),Z2248,Z2248⟩,⟨(R Z2930 u104 104),(R Z7000 u28 28),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4730 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1703 65),(R Z5268 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u109 Z2438 109),Z5757,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨(R u126 Z3303 126),Z7263,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3591,(R (R Z7626 u40 40) u104 104),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z994 u18 18) u28 28),Z5014,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R Z1866 u104 104),Z5489,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2665,Z6075,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z389 1),Z3861,(R (R (R Z7761 u28 28) u40 40) u104 104),(R u1 Z389 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5117 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2136,Z5592,Z2136,Z2136⟩,⟨(R u62 Z2790 62),(R (R Z6834 u40 40) u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z588 76),Z4422,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u62 Z1515 62),(R Z5211 u86 86),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2280,Z5691,Z2280,Z2280⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7105,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4922 u86 86),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1746,(R Z5294 u86 86),Z1746,Z1746⟩,⟨(R Z2504 u104 104),Z5780,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3337,Z7341,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3647,(R Z7688 u28 28),(R u76 Z185 76)⟩,⟨Z1080,Z5039,Z1080,Z1080⟩,⟨(R u109 Z1914 109),Z5512,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2681,Z6507,Z2681,Z2681⟩⟩,⟨⟨(R Z462 u12 12),Z3939,Z7799,(R Z462 u12 12)⟩,⟨(R Z1364 u28 28),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2188 u122 122),Z5612,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2851 u63 63),(R (R Z6875 u40 40) u104 104),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z628,Z4546,Z628,Z628⟩,⟨(R Z1604 u127 127),(R Z5232 u86 86),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2339 109),(R (R Z5707 u63 63) u127 127),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R u121 Z3060 121),(R Z7178 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z791 76),Z4955,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1764,(R (R (R Z5312 u63 63) u86 86) u127 127),Z1764,Z1764⟩,⟨(R u121 Z2548 121),Z5807,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3386,Z7420,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3456,(R Z7568 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z4981,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,Z5447,Z1808,Z1808⟩,⟨Z2619,Z5853,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z316 7),Z3763,(R (R Z7718 u40 40) u104 104),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R (R Z5066 u84 84) u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1974 u104 104),Z5544,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2718 u84 84),(R (R Z6679 u40 40) u104 104),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4170 u84 84),(R (R Z7848 u40 40) u104 104),(R Z515 u12 12)⟩,⟨(R u90 Z1421 90),(R Z5161 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2234,(R (R Z5646 u63 63) u127 127),Z2234,Z2234⟩,⟨Z2905,(R (R Z6966 u40 40) u104 104),Z2905,Z2905⟩⟩,⟨⟨Z675,Z4674,Z675,Z675⟩,⟨Z1659,(R Z5255 u86 86),Z1659,Z1659⟩,⟨(R u126 Z2391 126),(R (R Z5742 u63 63) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u62 Z3182 62),Z7245,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R Z7596 u28 28),(R u1 Z39 1)⟩,⟨Z958,Z5000,Z958,Z958⟩,⟨Z1838,Z5467,Z1838,Z1838⟩,⟨Z2651,(R (R Z5870 u63 63) u127 127),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z337 7),Z3825,(R (R (R Z7743 u28 28) u40 40) u104 104),(R u7 Z337 7)⟩,⟨Z1200,(R Z5099 u84 84),Z1200,Z1200⟩,⟨(R Z2024 u104 104),Z5574,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2769 u125 125),Z6780,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u76 Z576 76),Z4330,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1473,(R Z5184 u84 84),Z1473,Z1473⟩,⟨Z2256,Z5668,Z2256,Z2256⟩,⟨(R u57 Z2941 57),(R (R Z7017 u40 40) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4907 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1713,(R Z5273 u86 86),Z1713,Z1713⟩,⟨Z2461,Z5768,Z2461,Z2461⟩,⟨(R Z3315 u127 127),(R (R Z7283 u40 40) u104 104),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3613,(R Z7648 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,Z5018,Z1044,Z1044⟩,⟨(R Z1870 u104 104),Z5495,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2669,Z6099,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z415 65),Z3866,(R Z7767 u28 28),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R Z5122 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,(R (R Z5597 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u126 Z2806 126),(R (R (R Z6843 u28 28) u40 40) u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z592 76),Z4462,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1554,(R Z5219 u86 86),Z1554,Z1554⟩,⟨Z2285,Z5695,Z2285,Z2285⟩,⟨Z3018,Z7127,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z748 71),(R Z4926 u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1752,(R Z5299 u86 86),Z1752,Z1752⟩,⟨(R u57 Z2509 57),(R (R Z5785 u63 63) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3352,(R (R (R Z7357 u28 28) u40 40) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3663,(R (R (R Z7692 u28 28) u40 40) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1097 u18 18),Z5044,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z1934,Z5517,Z1934,Z1934⟩,⟨Z2685,Z6519,Z2685,Z2685⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4082,(R (R Z7811 u40 40) u104 104),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1372,(R Z5142 u84 84),Z1372,Z1372⟩,⟨Z2198,Z5618,Z2198,Z2198⟩,⟨Z2857,(R Z6891 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u109 Z635 109),Z4562,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1620,(R Z5236 u86 86),Z1620,Z1620⟩,⟨(R (R u109 Z2346 109) u125 125),Z5714,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7189,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z797 76),Z4960,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1770,Z5424,Z1770,Z1770⟩,⟨Z2561,Z5812,Z2561,Z2561⟩,⟨Z3415,(R (R Z7439 u40 40) u104 104),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3472,(R (R Z7583 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u90 (R u82 Z899 82) 90),Z4986,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1816,Z5452,Z1816,Z1816⟩,⟨Z2634,Z5857,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z321 71),Z3780,(R (R Z7726 u40 40) u104 104),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R (R Z5070 u84 84) u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),Z5549,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2740,(R (R Z6726 u40 40) u104 104),Z2740,Z2740⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1427,(R Z5172 u84 84),Z1427,Z1427⟩,⟨Z2239,Z5650,Z2239,Z2239⟩,⟨Z2913,(R Z6982 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z679,Z4702,Z679,Z679⟩,⟨(R u1 Z1675 1),(R Z5259 u86 86),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2406,Z5747,Z2406,Z2406⟩,⟨(R u62 Z3193 62),(R Z7250 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3530,Z7603,(R u65 Z63 65)⟩,⟨(R Z967 u84 84),Z5005,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1852,Z5471,Z1852,Z1852⟩,⟨Z2657,Z6039,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z361 71),Z3830,(R Z7750 u28 28),(R u71 Z361 71)⟩,⟨(R (R Z1230 u84 84) u86 86),(R Z5104 u84 84),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z5580 u63 63) u127 127),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u62 Z2774 62),Z6809,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u76 Z580 76),Z4359,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1490,(R Z5188 u84 84),Z1490,Z1490⟩,⟨(R u76 Z2272 76),Z5673,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u57 Z2946 57),(R Z7058 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4911 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,(R Z5278 u86 86),Z1729,Z1729⟩,⟨(R (R Z2480 u40 40) u64 64),Z5772,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3321,Z7288,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3617,Z7657,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1064,Z5023,Z1064,Z1064⟩,⟨(R u109 Z1899 109),(R (R Z5502 u63 63) u127 127),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2673,(R (R Z6331 u40 40) u104 104),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z424 65),Z3875,Z7778,(R u65 Z424 65)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2162,Z5603,Z2162,Z2162⟩,⟨(R Z2821 u86 86),(R Z6847 u28 28),(R Z2821 u86 86),(R Z2821 u86 86)⟩⟩,⟨⟨(R u76 Z596 76),Z4486,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1582,(R Z5223 u86 86),Z1582,Z1582⟩,⟨Z2289,Z5699,Z2289,Z2289⟩,⟨(R u57 Z3032 57),(R (R Z7147 u40 40) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z774,(R Z4931 u86 86),Z774,Z774⟩,⟨Z1756,(R Z5303 u86 86),Z1756,Z1756⟩,⟨(R u57 Z2518 57),Z5796,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3372,Z7368,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z268,Z3679,(R Z7696 u28 28),Z268⟩,⟨(R Z1101 u18 18),Z5051,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R Z1948 u40 40),Z5522,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2695,(R Z6539 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u90 Z476 90),Z4111,(R (R Z7824 u40 40) u104 104),(R u90 Z476 90)⟩,⟨Z1379,(R Z5146 u84 84),Z1379,Z1379⟩,⟨Z2217,Z5633,Z2217,Z2217⟩,⟨(R Z2872 u127 127),(R (R Z6912 u40 40) u104 104),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4586 u63 63) u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1637,(R Z5241 u86 86),Z1637,Z1637⟩,⟨(R u62 Z2362 62),Z5719,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3105,Z7200,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z4965 u63 63) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1787,Z5431,Z1787,Z1787⟩,⟨Z2581,Z5838,Z2581,Z2581⟩,⟨Z3425,(R Z7449 u28 28),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,Z7587,(R u65 Z26 65)⟩,⟨Z919,(R (R Z4990 u63 63) u127 127),Z919,Z919⟩,⟨Z1821,Z5457,Z1821,Z1821⟩,⟨Z2642,(R (R Z5861 u63 63) u127 127),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z329 71),Z3789,(R Z7733 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z5089 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),Z5557,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2748,Z6749,Z2748,Z2748⟩⟩,⟨⟨(R u76 Z529 76),(R Z4211 u86 86),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5176 u84 84),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2243,Z5656,Z2243,Z2243⟩,⟨Z2926,(R Z6993 u28 28),Z2926,Z2926⟩⟩,⟨⟨Z689,(R (R Z4718 u63 63) u127 127),Z689,Z689⟩,⟨(R u65 Z1695 65),(R Z5264 u86 86),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u109 Z2429 109),(R (R Z5751 u63 63) u127 127),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨(R u126 Z3207 126),(R Z7256 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3572,Z7616,(R u82 (R u65 Z67 65) 82)⟩,⟨Z977,Z5009,Z977,Z977⟩,⟨Z1859,Z5478,Z1859,Z1859⟩,⟨Z2661,Z6059,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z366 71),Z3854,(R (R (R Z7754 u28 28) u40 40) u104 104),(R u71 Z366 71)⟩,⟨(R (R Z1234 u84 84) u86 86),(R Z5112 u84 84),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨(R u121 Z2123 121),(R (R Z5586 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 Z2783 62),(R (R Z6824 u40 40) u104 104),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u76 Z584 76),Z4382,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5192 u63 63) u84 84) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2276,Z5678,Z2276,Z2276⟩,⟨(R u121 Z2957 121),(R Z7072 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4917 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1740,(R Z5283 u86 86),Z1740,Z1740⟩,⟨Z2490,Z5776,Z2490,Z2490⟩,⟨Z3326,(R (R Z7302 u40 40) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3633,Z7676,(R Z163 u12 12)⟩,⟨(R (R Z1073 u69 69) u86 86),(R (R Z5028 u63 63) u127 127),(R (R Z1073 u69 69) u86 86),(R (R Z1073 u69 69) u86 86)⟩,⟨(R u109 Z1905 109),(R (R Z5508 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2677,(R Z6493 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z431 65),Z3879,(R (R Z7789 u40 40) u104 104),(R u65 Z431 65)⟩,⟨Z1355,(R Z5133 u84 84),Z1355,Z1355⟩,⟨(R Z2183 u122 122),(R (R Z5607 u63 63) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2829,(R (R Z6858 u40 40) u104 104),Z2829,Z2829⟩⟩,⟨⟨Z620,Z4514,Z620,Z620⟩,⟨Z1600,(R Z5228 u86 86),Z1600,Z1600⟩,⟨(R u109 Z2330 109),Z5703,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R u121 Z3047 121),(R (R Z7166 u40 40) u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z785 76),(R Z4935 u86 86),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1760,(R Z5308 u86 86),Z1760,Z1760⟩,⟨(R u121 Z2541 121),(R (R Z5801 u63 63) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3378,(R Z7413 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z288,Z3713,Z7703,Z288⟩,⟨(R u7 Z1135 7),(R (R Z5056 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1956,Z5535,Z1956,Z1956⟩,⟨Z2703,(R Z6563 u28 28),Z2703,Z2703⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4122 u84 84) u86 86),(R (R Z7834 u40 40) u104 104),(R u76 Z481 76)⟩,⟨Z1386,(R Z5151 u84 84),Z1386,Z1386⟩,⟨Z2222,(R (R Z5637 u63 63) u127 127),Z2222,Z2222⟩,⟨(R Z2876 u127 127),Z6928,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z654,Z4610,Z654,Z654⟩,⟨Z1650,(R Z5245 u86 86),Z1650,Z1650⟩,⟨(R u62 Z2368 62),Z5732,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R Z3118 u122 122),Z7225,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z808,Z4972,Z808,Z808⟩,⟨Z1792,Z5436,Z1792,Z1792⟩,⟨(R Z2586 u18 18),Z5843,(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3441,(R (R Z7463 u40 40) u104 104),Z3441,Z3441⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39446 ok39446)
