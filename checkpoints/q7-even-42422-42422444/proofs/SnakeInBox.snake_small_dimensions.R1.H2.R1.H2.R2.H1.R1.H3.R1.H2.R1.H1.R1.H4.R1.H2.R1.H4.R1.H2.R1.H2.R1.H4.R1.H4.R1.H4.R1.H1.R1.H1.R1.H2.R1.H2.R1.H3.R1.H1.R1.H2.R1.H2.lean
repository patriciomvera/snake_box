import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s34696 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326235) (lf 90117) (lf 90117)) (node (lf 6375858207) (lf 8265096191712208519192) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 8634085142770878251080) (lf 1630279) (lf 1630279)) (node (lf 14832803997) (lf 675621312126959636) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217805837) (lf 3539285) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005875298467) (lf 9150566931048665137180) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314768067) (lf 8855446081551400173658) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449927719) (lf 7453277321781414592534) (lf 7449927719) (lf 7449927719))) (node (node (lf 1220629) (lf 954846692946640920) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 8633941017687197483062) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461164236816) (lf 828739306377019400) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192090855) (lf 6494001601647080685604) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 101715631349909) (lf 1035944469373550603) (lf 101715631349909) (lf 101715631349909)) (node (lf 94905178124558541550665754) (lf 9150593969139103825978) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108007568553951430) (lf 909801897425715208) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 936857586492899398) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335431) (lf 3260715) (lf 1335431) (lf 1335431)) (node (lf 87046201075363972919787536) (lf 9150620972045170425880) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8486430125394151096454) (lf 8486466156383682871372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15101321375) (lf 7305658332095684329492) (lf 15101321375) (lf 15101321375))) (node (node (lf 647185) (lf 3375457) (lf 647185) (lf 647185)) (node (lf 401417) (lf 8043618180232095678508) (lf 401417) (lf 401417)) (node (lf 114912724082885) (lf 720650715424620552) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584145481) (lf 882787996242837526) (lf 7584145481) (lf 7584145481))) (node (node (lf 10537312389) (lf 1116978478555529244) (lf 10537312389) (lf 10537312389)) (node (lf 106114751783085) (lf 7896161326730020814902) (lf 106114751783085) (lf 106114751783085)) (node (lf 8855446076609906966728) (lf 828744803935240200) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1974385) (lf 828759099599880230) (lf 1974385) (lf 1974385))) (node (node (lf 120407194837147) (lf 1117015861950873696) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732417495893935505438) (lf 8633995066380284166208) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332287332425) (lf 7453151215494289850380) (lf 53332287332425) (lf 53332287332425)) (node (lf 1941725) (lf 999910174259609674) (lf 1941725) (lf 1941725)))) (node (node (node (lf 11074084997) (lf 3162431) (lf 11074084997) (lf 11074084997)) (node (lf 123708011454609) (lf 7527109337371195686940) (lf 123708011454609) (lf 123708011454609)) (node (lf 5436416069) (lf 9150666036628746534988) (lf 5436416069) (lf 5436416069)) (node (lf 12986944727638820388896) (lf 909808494495481876) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 1140957193) (lf 3408241) (lf 1140957193) (lf 1140957193)) (node (lf 1053944578930204834) (lf 8855337969871575646252) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8707854107422429315212) (lf 792721503199559712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407546245291) (lf 765696604954247194) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 118208171548823) (lf 1080963975187660854) (lf 118208171548823) (lf 118208171548823)) (node (lf 1507476) (lf 8634112154473037873206) (lf 1507476) (lf 1507476)) (node (lf 14430134467) (lf 7305649318299359805448) (lf 14430134467) (lf 14430134467)) (node (lf 958547) (lf 8781559997477323096102) (lf 958547) (lf 958547))) (node (node (lf 33537319477275) (lf 8264916047727113371672) (lf 33537319477275) (lf 33537319477275)) (node (lf 1597507) (lf 8855446067257749012544) (lf 1597507) (lf 1597507)) (node (lf 104576584816600607743361050) (lf 693631312589963276) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178761))) (node (node (node (lf 1630343) (lf 3195211) (lf 1630343) (lf 1630343)) (node (lf 15235113123) (lf 9150485866255372320796) (lf 15235113123) (lf 15235113123)) (node (lf 110514207752328) (lf 9150621005030519259220) (lf 110514207752328) (lf 110514207752328)) (node (lf 15772475619) (lf 7453205264187376533526) (lf 15772475619) (lf 15772475619))) (node (node (lf 14026940553) (lf 3187075) (lf 14026940553) (lf 14026940553)) (node (lf 97318390243469) (lf 8855419034664868462636) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 936845487368699952) (lf 16040730831) (lf 16040730831)) (node (lf 7315497005) (lf 765699903489130528) (lf 7315497005) (lf 7315497005))) (node (node (lf 48929945346057) (lf 981894675969933323) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107986675685179542) (lf 8633977048683239768122) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 120960574963860) (lf 101164197068808) (lf 120960574963860) (lf 120960574963860)) (node (lf 2023543) (lf 882802289893998640) (lf 2023543) (lf 2023543))) (node (node (lf 121506840682637) (lf 9150449835259330035736) (lf 121506840682637) (lf 121506840682637)) (node (lf 46734412128261) (lf 8486457146985404858440) (lf 46734412128261) (lf 46734412128261)) (node (lf 6241869901) (lf 765688908372852748) (lf 6241869901) (lf 6241869901)) (lf 3195157)))) (node (node (node (node (lf 155659) (lf 3473693) (lf 155659) (lf 155659)) (node (lf 10671579287) (lf 9150539907251877609496) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 8855473093253559795784) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690034775) (lf 8191029990041315360788) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 95118293082253) (lf 3490135) (lf 95118293082253) (lf 95118293082253)) (node (lf 1035927981061849222) (lf 8855473069064303984668) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053962173263995074) (lf 8855491117547673960538) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 131407143526567) (lf 101165136592918) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10182728842672787832836) (lf 1035911486239457304) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879702695) (lf 7822320307239519846454) (lf 11879702695) (lf 11879702695)) (node (lf 132505178595529) (lf 5682263782215928414216) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194343) (lf 747687704002871332) (lf 16175194343) (lf 16175194343))) (node (node (lf 720660063086346376) (lf 1008923973335646294) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550750362) (lf 8855491099955487916090) (lf 12550750362) (lf 12550750362)) (node (lf 1108007568553853078) (lf 1071931485487562760) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712122552) (lf 114361558040656) (lf 16712122552) (lf 16712122552)))) (node (node (node (lf 1597603) (lf 3457325) (lf 1597603) (lf 1597603)) (node (lf 106113677910169) (lf 6862963500321660567580) (lf 106113677910169) (lf 106113677910169)) (node (lf 1646665) (lf 8634058123372137234508) (lf 1646665) (lf 1646665)) (node (lf 14967070879) (lf 792714902438805524) (lf 14967070879) (lf 14967070879))) (node (node (lf 1187975) (lf 3490145) (lf 1187975) (lf 1187975)) (node (lf 90068884478223274941366282) (lf 7379562415175108132908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871749) (lf 720652914447876108) (lf 130305886871749) (lf 130305886871749)) (node (lf 843849) (lf 909809594007109654) (lf 843849) (lf 843849))) (node (node (lf 1237015) (lf 1035922479140667403) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 8855392018564662329398) (lf 132504104607917) (lf 132504104607917)) (node (lf 8855446076609906933904) (lf 5903651732698609958920) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7584194641) (lf 8191147093527231856678) (lf 7584194641) (lf 7584194641))) (node (node (lf 102815008776339) (lf 1117019159478976523) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738356162593) (lf 8043735284817523802176) (lf 35738356162593) (lf 35738356162593)) (node (lf 48933972287513) (lf 8781316788803793485836) (lf 48933972287513) (lf 48933972287513)) (lf 2015470))) (node (node (node (lf 13221601413) (lf 3408193) (lf 13221601413) (lf 13221601413)) (node (lf 8265006124671624773776) (lf 7527136358968959959068) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4899512329) (lf 8855401042256591503444) (lf 4899512329) (lf 4899512329)) (node (lf 123709890896033) (lf 6272586621870053474326) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 2214731785) (lf 3359091) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131661) (lf 8486421102795223040044) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 87968782680096) (lf 5436465223) (lf 5436465223)) (node (lf 129207851638955) (lf 7453376403172240179226) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 118209782145171) (lf 1035930175722176523) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 9150639002936354357302) (lf 1499191) (lf 1499191)) (node (lf 8043744303020015894674) (lf 6494001586253917896712) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974931) (lf 7453277332776530870314) (lf 974931) (lf 974931))) (node (node (lf 85837127663781805736280084) (lf 7822239225953552613400) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13356277955) (lf 8855491103254022799424) (lf 13356277955) (lf 13356277955)) (node (lf 122610245066955) (lf 6125039685380314759180) (lf 122610245066955) (lf 122610245066955)) (lf 3178765))) (node (node (node (lf 110511187435657) (lf 3490125) (lf 110511187435657) (lf 110511187435657)) (node (lf 11611185315) (lf 8265060165114212745244) (lf 11611185315) (lf 11611185315)) (node (lf 58829174317131) (lf 8486484176279750525014) (lf 58829174317131) (lf 58829174317131)) (node (lf 15772442787) (lf 6125057705276382412822) (lf 15772442787) (lf 15772442787))) (node (node (lf 7674638256168252833928) (lf 3416479) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 792728653582860428) (lf 9150593961442522431532) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 12349038680) (lf 14966972615) (lf 14966972615)) (node (lf 15906726061) (lf 792721501253402656) (lf 15906726061) (lf 15906726061))) (node (node (lf 48930482233353) (lf 1035937872303685643) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115288719513) (lf 8855355991966666555450) (lf 106115288719513) (lf 106115288719513)) (node (lf 1761367) (lf 936849886690279432) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 7674755358550294872112) (lf 7986798679) (lf 7986798679))) (node (node (lf 990878240020267148) (lf 8043681219631762702360) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13758931139) (lf 8043744296414825070664) (lf 13758931139) (lf 13758931139)) (node (lf 6510321693) (lf 882806691430170636) (lf 6510321693) (lf 6510321693)) (lf 3211543)))) (node (node (node (node (lf 548883) (lf 3211553) (lf 548883) (lf 548883)) (node (lf 35736342749213) (lf 9150548914451132366872) (lf 35736342749213) (lf 35736342749213)) (node (lf 98531217821735768159698950) (lf 9150666034429723279432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 105784551419033653416149022) (lf 7674539170375017906196) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 112711552835717) (lf 3440987) (lf 112711552835717) (lf 112711552835717)) (node (lf 2617548809) (lf 9150666010240467468316) (lf 2617548809) (lf 2617548809)) (node (lf 59928820162635) (lf 9150621011627589025888) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407143297191) (lf 999900282413105174) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10268876947) (lf 819740903148535836) (lf 10268876947) (lf 10268876947)) (node (lf 16040452263) (lf 8486403093894271664182) (lf 16040452263) (lf 16040452263)) (node (lf 114912724066449) (lf 828743704423596040) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040943847) (lf 7305703376888051138596) (lf 16040943847) (lf 16040943847))) (node (node (lf 828750302635262088) (lf 1117010364392734806) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4094124061) (lf 7896107289032050409536) (lf 4094124061) (lf 4094124061)) (node (lf 66526426882133) (lf 6051198665889813790732) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007707) (lf 114355115524158) (lf 1007707) (lf 1007707)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 2483101701) (lf 2483101701)) (node (lf 106113677893785) (lf 9150359765465805717532) (lf 106113677893785) (lf 106113677893785)) (node (lf 40136939708425) (lf 8634085144969901506636) (lf 40136939708425) (lf 40136939708425)) (node (lf 1843297) (lf 101165002588180) (lf 1843297) (lf 1843297))) (node (node (lf 1302663) (lf 3391851) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 8855301941074556616748) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510062301325) (lf 909809595953266710) (lf 121510062301325) (lf 121510062301325)) (node (lf 991305) (lf 6125039693076896153626) (lf 991305) (lf 991305))) (node (node (lf 84023517438318590189256710) (lf 918834388602028086) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1080969475564880044) (lf 8855401025763917086774) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6107603027) (lf 6125039683181291503624) (lf 6107603027) (lf 6107603027)) (node (lf 132507191877809) (lf 101166210547750) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 837756402579759250) (lf 7895909108658213191704) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1441187619047604256) (lf 9150539929242110165056) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 66526963769369) (lf 675616914080448524) (lf 66526963769369) (lf 66526963769369)) (lf 3195139))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 2617548835) (lf 8855301932278463594524) (lf 2617548835) (lf 2617548835)) (node (lf 5973286921) (lf 8855419056655101018196) (lf 5973286921) (lf 5973286921)) (node (lf 123709957996704) (lf 7453178242589612261398) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 5436088337) (lf 3539315) (lf 5436088337) (lf 5436088337)) (node (lf 90673421238059478307651620) (lf 7896161321232462676012) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6375989323) (lf 891803993939427366) (lf 6375989323) (lf 6375989323)) (node (lf 1062978719843958954) (lf 6493992592248802672672) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7896026205551489900678) (lf 1035933474257109003) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11437512780695877238806) (lf 8855301948771138011194) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 102762974726248130400632852) (lf 747672310840082440) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811059) (lf 101166478983210) (lf 811059) (lf 811059))) (node (node (lf 88521223397525) (lf 9150404799263056248856) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 8043699260418551283784) (lf 13624729795) (lf 13624729795)) (node (lf 999920078253867210) (lf 720652912099065868) (lf 999920078253867210) (lf 999920078253867210)) (lf 3293453))) (node (node (node (lf 900803497552822404) (lf 3260753) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1417381) (lf 8265096193911231774748) (lf 1417381) (lf 1417381)) (node (lf 99740291179273090748661770) (lf 8855446079352376918102) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906414757) (lf 6494001593950499291158) (lf 15906414757) (lf 15906414757))) (node (node (lf 1812127763) (lf 3539325) (lf 1812127763) (lf 1812127763)) (node (lf 1062946280693858444) (lf 8855491092258906521644) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750395977) (lf 114357061746768) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941709) (lf 882793493800976416) (lf 1941709) (lf 1941709))) (node (node (lf 10330573015638421438472) (lf 954875280248963148) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 16711622809) (lf 9150539925943575281722) (lf 16711622809) (lf 16711622809)) (node (lf 52232641372183) (lf 891787497708175368) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 1071953475720118320) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214846487) (lf 8855337958876459368472) (lf 2214846487) (lf 2214846487)) (node (lf 112713432342661) (lf 8855401035659521736776) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305051) (lf 7453376395475658784780) (lf 15101305051) (lf 15101305051)) (lf 3326231)))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1204357) (lf 1204357)) (node (lf 53330676293661) (lf 8486511163792654336024) (lf 53330676293661) (lf 53330676293661)) (node (lf 127007486189767) (lf 8634031101774372962380) (lf 127007486189767) (lf 127007486189767)) (node (lf 123710025195727) (lf 720657308400746516) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 918828891648401540) (lf 3162463) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 319497) (lf 8855256905078282829868) (lf 319497) (lf 319497)) (node (lf 100344827939109294114947140) (lf 8855491124144743727206) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1071983720075411622) (lf 82469278171158) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10537345173) (lf 981870489734168604) (lf 10537345173) (lf 10537345173)) (node (lf 7583703085) (lf 8486421108292781178934) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353737) (lf 666607517547266056) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040943791) (lf 891802892078989348) (lf 16040943791) (lf 16040943791))) (node (node (lf 85232590831888008332066826) (lf 1117012563415990362) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 8855337980866691924032) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287348761) (lf 828743704692031500) (lf 53332287348761) (lf 53332287348761)) (node (lf 893021) (lf 909835982286176326) (lf 893021) (lf 893021)))) (node (node (node (lf 4630683653) (lf 3440955) (lf 4630683653) (lf 4630683653)) (node (lf 123708011454621) (lf 8855256896282189807644) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973286983) (lf 8855473095452583051340) (lf 5973286983) (lf 5973286983)) (node (lf 53332287299617) (lf 7453376399873705295892) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1695903) (lf 3162479) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 8043681230626878980140) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854109071898132676) (lf 909811794976522266) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 109412288176133265261609034) (lf 720660608680460314) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 87421443301523) (lf 1008906381149601846) (lf 87421443301523) (lf 87421443301523)) (node (lf 1080969475564863632) (lf 9150566945342316298294) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14698586323) (lf 720650713075810312) (lf 14698586323) (lf 14698586323)) (node (lf 1085498367919390896) (lf 7453376409769309945894) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 981886983952621714) (lf 9150287705672744402968) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953518256) (lf 9150548936441364922432) (lf 12953518256) (lf 12953518256)) (node (lf 52232909840411) (lf 675616915825278988) (lf 52232909840411) (lf 52232909840411)) (lf 3482023))) (node (node (node (lf 581639) (lf 3227975) (lf 581639) (lf 581639)) (node (lf 11476967587) (lf 8043681221830785957916) (lf 11476967587) (lf 11476967587)) (node (lf 114912455598217) (lf 8855446078252865290324) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892579) (lf 6493974572352735019030) (lf 1892579) (lf 1892579))) (node (node (lf 11879456909) (lf 3424633) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292645) (lf 9150539918246993887276) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 909820591069544490) (lf 7449862223) (lf 7449862223)) (node (lf 7315742797) (lf 747685504979615776) (lf 7315742797) (lf 7315742797))) (node (node (lf 13745439023113) (lf 954873081225707592) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968320663) (lf 7896107285733515526202) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330785989) (lf 828759097586614280) (lf 121510330785989) (lf 121510330785989)) (node (lf 1859795) (lf 909828291610361904) (lf 1859795) (lf 1859795))) (node (node (lf 121506572230805) (lf 7822284261949826400280) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235375299) (lf 8855355999663247949896) (lf 15235375299) (lf 15235375299)) (node (lf 999919527894007962) (lf 7453232280287582666764) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260687))) (node (node (node (lf 352267) (lf 3391829) (lf 352267) (lf 352267)) (node (lf 6912598055) (lf 8855401011470265925660) (lf 6912598055) (lf 6912598055)) (node (lf 129206375243971) (lf 8855491115348650704982) (lf 129206375243971) (lf 129206375243971)) (node (lf 129757540286628) (lf 6494019608349008805910) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 10403111059) (lf 819738704125280280) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 8633913996089433210934) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 5682227753418909384712) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856929895) (lf 7674755349754201849888) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 88520954929289) (lf 963886877550231636) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576115755) (lf 8634058113476532584506) (lf 34638576115755) (lf 34638576115755)) (node (lf 122609976631447) (lf 882780299661443080) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023639) (lf 891820490707484740) (lf 2023639) (lf 2023639))) (node (node (lf 4228112411) (lf 8633995044390051610648) (lf 4228112411) (lf 4228112411)) (node (lf 14295867589) (lf 8634058121173113978952) (lf 14295867589) (lf 14295867589)) (node (lf 15101305045) (lf 6124994653782087483412) (lf 15101305045) (lf 15101305045)) (lf 3195163))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 155653) (lf 155653)) (node (lf 10805829787) (lf 8486457120597125791768) (lf 10805829787) (lf 10805829787)) (node (lf 47834058006599) (lf 8855446071655795523656) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832738461) (lf 7453160227091591118868) (lf 14832738461) (lf 14832738461))) (node (node (lf 80999653353768227677749252) (lf 3359063) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127005875364007) (lf 8486511165991677591580) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982156300482) (lf 9150593986731289870426) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 6912794663) (lf 7674638250666331865110) (lf 6912794663) (lf 6912794663))) (node (node (lf 46731190509587) (lf 963853892201398296) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228243495) (lf 8855301946572114755638) (lf 4228243495) (lf 4228243495)) (node (lf 114912858317001) (lf 7305541231908302716936) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194347) (lf 828753601907441700) (lf 16175194347) (lf 16175194347))) (node (node (lf 101715094446217) (lf 1080980467862077524) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178115550791936065562) (lf 8634112156672061128762) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 999917328870719638) (lf 936823495189987336) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2039929) (lf 108863999901766) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597575) (lf 3309867) (lf 1597575) (lf 1597575)) (node (lf 88521357631641) (lf 8855491081263790243864) (lf 88521357631641) (lf 88521357631641)) (node (lf 8486466154191170060422) (lf 8855401037858544992332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 14967070935) (lf 747678907909849108) (lf 14967070935) (lf 14967070935))) (node (node (lf 385035) (lf 3408225) (lf 385035) (lf 385035)) (node (lf 1400875) (lf 8486340038001930223660) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 792708309462679560) (lf 121510062301387) (lf 121510062301387)) (node (lf 925799) (lf 891795195497594902) (lf 925799) (lf 925799))) (node (node (lf 14295474325) (lf 819749699241558060) (lf 14295474325) (lf 14295474325)) (node (lf 132503030849709) (lf 8265096208204882935862) (lf 132503030849709) (lf 132503030849709)) (node (lf 8265082710607389065360) (lf 7305586267904576503816) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7584211025) (lf 7305703377987562766374) (lf 7584211025) (lf 7584211025))) (node (node (lf 102814874558611) (lf 1053968763756265483) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732417495893667069982) (lf 8855355995265201438784) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66526963769429) (lf 7674512144379207122956) (lf 66526963769429) (lf 66526963769429)) (node (lf 1933532) (lf 999913472794493008) (lf 1933532) (lf 1933532)))) (node (node (node (lf 13221568645) (lf 3309887) (lf 13221568645) (lf 13221568645)) (node (lf 7084274890716363292816) (lf 8855274910680699322396) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 44535120437257) (lf 8265105231896812109908) (lf 44535120437257) (lf 44535120437257)) (node (lf 123710025212113) (lf 936830092259754004) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 2214731789) (lf 3457393) (lf 2214731789) (lf 2214731789)) (node (lf 1053944579064422562) (lf 9150485875051465343020) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8707854109071898083468) (lf 792721503602212896) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407411962059) (lf 7453277323980437848090) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 118209782161559) (lf 1116992772206690358) (lf 118209782161559) (lf 118209782161559)) (node (lf 12349374612) (lf 8855473083357955145782) (lf 12349374612) (lf 12349374612)) (node (lf 14430134419) (lf 7674584199774221926408) (lf 14430134419) (lf 14430134419)) (node (lf 958515) (lf 936839987864404006) (lf 958515) (lf 958515))) (node (node (lf 15944730714125) (lf 8633850929201975492632) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 9150593972437638709312) (lf 4765294659) (lf 4765294659)) (node (lf 122610379350219) (lf 7453178237092054122508) (lf 122610379350219) (lf 122610379350219)) (lf 3227913))) (node (node (node (lf 1122313) (lf 3342667) (lf 1122313) (lf 1122313)) (node (lf 1017906985415508131) (lf 7822338307344378200092) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 114362699792520) (lf 8855491114249139077204) (lf 114362699792520) (lf 114362699792520)) (node (lf 15504007363) (lf 7674566193072293806102) (lf 15504007363) (lf 15504007363))) (node (node (lf 11879587985) (lf 3219847) (lf 11879587985) (lf 11879587985)) (node (lf 130304007577765) (lf 9150566939844758159404) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 96764875702320) (lf 13893198023) (lf 13893198023)) (node (lf 16175177963) (lf 828759099197227040) (lf 16175177963) (lf 16175177963))) (node (node (lf 18143619751945) (lf 1008916276754251848) (lf 18143619751945) (lf 18143619751945)) (node (lf 135252212498582) (lf 8855337977568157040698) (lf 135252212498582) (lf 135252212498582)) (node (lf 117112082825364) (lf 882806691161735176) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121147495) (lf 7453376415266868084784) (lf 8121147495) (lf 8121147495))) (node (node (lf 720662262378037388) (lf 7527172385566955733016) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953832472922519257092) (lf 8634031099575349706824) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6241869853) (lf 828759097855049740) (lf 6241869853) (lf 6241869853)) (lf 3227925)))) (node (node (node (node (lf 286731) (lf 3490077) (lf 286731) (lf 286731)) (node (lf 14966579355) (lf 8265105198911463276568) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 9150620998433449492552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332690034767) (lf 8781325800401094754324) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 112710479126669) (lf 3342681) (lf 112710479126669) (lf 112710479126669)) (node (lf 1035927981531652230) (lf 9150620974244193681436) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1053962173398212802) (lf 9150639022727563657306) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 127008828350631) (lf 891813891356016662) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 83418980732527781374738436) (lf 1035911484024225803) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 7896107283534492270646) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353743) (lf 5903624711100845686792) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058063) (lf 8191102056431446442020) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 828750302635278484) (lf 1035945571099918422) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12550750362) (lf 9150639005135377612858) (lf 12550750362) (lf 12550750362)) (node (lf 9076798001593970114710) (lf 5534689831825006821388) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712122552) (lf 130854232637528) (lf 16712122552) (lf 16712122552)))) (node (node (node (lf 873787397950718084) (lf 3522861) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863954585) (lf 7084324429206577840156) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535120453701) (lf 8855419052257054507084) (lf 44535120453701) (lf 44535120453701)) (node (lf 14967038159) (lf 7305703368091958116372) (lf 14967038159) (lf 14967038159))) (node (node (lf 1302673) (lf 3514795) (lf 1302673) (lf 1302673)) (node (lf 90068884532267569981440010) (lf 7822284272944942678060) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510062301381) (lf 747674512212148236) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121098313) (lf 936831191771381782) (lf 8121098313) (lf 8121098313))) (node (node (lf 30238650343447) (lf 1080958477629521964) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030833297) (lf 9150539923744552026166) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609772716176) (lf 7305604282303086018568) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7583965233) (lf 101166210334758) (lf 7583965233) (lf 7583965233))) (node (node (lf 120407194820755) (lf 1117021359509012586) (lf 120407194820755) (lf 120407194820755)) (node (lf 1441187619047702576) (lf 8265096213702441074752) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66526426865689) (lf 5682272791614206427148) (lf 66526426865689) (lf 66526426865689)) (lf 2015454))) (node (node (node (lf 11074183301) (lf 3440961) (lf 11074183301) (lf 11074183301)) (node (lf 8265006124671624741008) (lf 8043645193033766928412) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5973352521) (lf 9150548947436481200212) (lf 5973352521) (lf 5973352521)) (node (lf 123709958095056) (lf 6493947550754970746902) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 3288473609) (lf 3391859) (lf 3288473609) (lf 3288473609)) (node (lf 33538124898341) (lf 8633995055385167888428) (lf 33538124898341) (lf 33538124898341)) (node (lf 6376005711) (lf 87969185333280) (lf 6376005711) (lf 6376005711)) (node (lf 1071986469458690250) (lf 891797394520850458) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 6715326495144419672198) (lf 1116994971229945914) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307581975) (lf 9150666024534118629430) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 828753600028393480) (lf 1744981) (lf 1744981)) (node (lf 974899) (lf 792726998811541546) (lf 974899) (lf 974899))) (node (node (lf 85837127663781805736280076) (lf 7896026202248525037592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13624713411) (lf 9150639008433912496192) (lf 13624713411) (lf 13624713411)) (node (lf 122610245066907) (lf 828750301761896460) (lf 122610245066907) (lf 122610245066907)) (lf 3195149))) (node (node (node (lf 684626317392527492) (lf 3178833) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611185315) (lf 8855355975473992138780) (lf 11611185315) (lf 11611185315)) (node (lf 58829040083011) (lf 8855419057754612645974) (lf 58829040083011) (lf 58829040083011)) (node (lf 15906660549) (lf 6493992586751244533782) (lf 15906660549) (lf 15906660549))) (node (node (lf 1204243) (lf 3441021) (lf 1204243) (lf 1204243)) (node (lf 1062946280693907620) (lf 8634112148975479734316) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714439) (lf 8255111230) (lf 16040714439) (lf 16040714439)) (node (lf 1974509) (lf 101165807894560) (lf 1974509) (lf 1974509))) (node (node (lf 10330573015638421454868) (lf 1053952273028038728) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 136901614297241) (lf 9150503897146556252218) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232775721031) (lf 101164197281800) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 909823887658270768) (lf 7986798647) (lf 7986798647))) (node (node (lf 990879889489035404) (lf 8265042148516679974936) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14295802051) (lf 8265105225299742343240) (lf 14295802051) (lf 14295802051)) (node (lf 6241820749) (lf 909828289194442764) (lf 6241820749) (lf 6241820749)) (lf 3227927)))) (node (node (node (node (lf 548899) (lf 3244321) (lf 548899) (lf 548899)) (node (lf 35736342732825) (lf 8634058094784834912280) (lf 35736342732825) (lf 35736342732825)) (node (lf 113812943986883) (lf 8043735291414593568844) (lf 113812943986883) (lf 113812943986883)) (node (lf 12913153249393488019486) (lf 693635712381304852) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 112711552966797) (lf 3473755) (lf 112711552966797) (lf 112711552966797)) (node (lf 319525) (lf 7379517379178834346028) (lf 319525) (lf 319525)) (node (lf 44535388921869) (lf 8855491120846208843872) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805189808295) (lf 891795194289569814) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10537312403) (lf 900805696441352220) (lf 10537312403) (lf 10537312403)) (node (lf 1450033) (lf 8633977046484216512566) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 7231790284410349322248) (lf 132506252353741) (lf 132506252353741)) (node (lf 131407411994831) (lf 792723700276658212) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1269787) (lf 1035947770123173978) (lf 1269787) (lf 1269787)) (node (lf 4362575917) (lf 8043681241621995257920) (lf 4362575917) (lf 4362575917)) (node (lf 48934106603545) (lf 6124985642184786214924) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007675) (lf 7674737355146901635140) (lf 1007675) (lf 1007675)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 4630585349) (lf 4630585349)) (node (lf 123705863938201) (lf 7379517370382741323804) (lf 123705863938201) (lf 123705863938201)) (node (lf 48933703852103) (lf 8855446073854818779212) (lf 48933703852103) (lf 48933703852103)) (node (lf 53332690018385) (lf 81369766543380) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1433735) (lf 3441003) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 9150449846254446313516) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323533) (lf 82471224541206) (lf 130306155323533) (lf 130306155323533)) (node (lf 1925227) (lf 828750302701420570) (lf 1925227) (lf 1925227))) (node (node (lf 84023517546404981246148614) (lf 954863185621057590) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1080961229026328720) (lf 9150548930943806783542) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107619411) (lf 6493974564656153624584) (lf 6107619411) (lf 6107619411)) (node (lf 132507057660081) (lf 1071957877524906022) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 981871590655615122) (lf 8486204919017992585240) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1441187618913386528) (lf 8043744292016778559552) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 66526426767385) (lf 7231799293808627335180) (lf 66526426767385) (lf 66526426767385)) (lf 3227907))) (node (node (node (lf 73735) (lf 3227973) (lf 73735) (lf 73735)) (node (lf 2885984291) (lf 9150449837458353291292) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614661) (lf 9150566961834990714964) (lf 114912455614661) (lf 114912455614661)) (node (lf 123709823778976) (lf 7674539171474529533974) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 5436219409) (lf 3252619) (lf 5436219409) (lf 5436219409)) (node (lf 90673421238059478307651596) (lf 8265096202707324796972) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449731147) (lf 936839990213214246) (lf 7449731147) (lf 7449731147)) (node (lf 1071985919098699946) (lf 738678305724858400) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7896026205551422750854) (lf 1080969472745799744) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 9150449853951027707962) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974708232082422267924) (lf 8191102041038283653128) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 111830139851395718072385586) (lf 93464394448938) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521223397517) (lf 7379535382582227583000) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161600707) (lf 8265060189303468556360) (lf 14161600707) (lf 14161600707)) (node (lf 999920078253867162) (lf 738667310608580620) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162383))) (node (node (node (lf 900803498022609030) (lf 3293521) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11611185285) (lf 8486457122796149047324) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385788735498) (lf 9150593984532266614870) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15839543492) (lf 7674593214670058078230) (lf 15839543492) (lf 15839543492))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 9150638997438796218412) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 122054045843544) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941677) (lf 7453376406470775062560) (lf 1941677) (lf 1941677))) (node (node (lf 88520954929301) (lf 963882479503720524) (lf 88520954929301) (lf 88520954929301)) (node (lf 136902151184537) (lf 8855401027962940342330) (lf 136902151184537) (lf 136902151184537)) (node (lf 103367511432038939215151174) (lf 74772696776712) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130775) (lf 108863999754302) (lf 16712130775) (lf 16712130775))) (node (node (lf 4228128799) (lf 9150485864056349065240) (lf 4228128799) (lf 4228128799)) (node (lf 14295834821) (lf 9150548940839411433544) (lf 14295834821) (lf 14295834821)) (node (lf 14832853205) (lf 891789697939456012) (lf 14832853205) (lf 14832853205)) (lf 3424537)))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 1335429) (lf 1335429)) (node (lf 53330676293657) (lf 8855446045267516456984) (lf 53330676293657) (lf 53330676293657)) (node (lf 127008023060679) (lf 8855392030659290234956) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321435) (lf 7674566191972782178324) (lf 15101321435) (lf 15101321435))) (node (node (lf 918828892453732493) (lf 3277151) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3288637449) (lf 9150404810258172526636) (lf 3288637449) (lf 3288637449)) (node (lf 100344827939109294114947084) (lf 9150639029324633423974) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1108012517094375590) (lf 999881586957074454) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 117108525703317) (lf 1035913685262712860) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446957) (lf 8633995060882726027318) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085524113) (lf 6051207670890045292552) (lf 123709085524113) (lf 123709085524113)) (node (lf 16040911055) (lf 936838888352776228) (lf 16040911055) (lf 16040911055))) (node (node (lf 85232590957989897410068490) (lf 1035951068658057312) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211743) (lf 9150485886046581620800) (lf 35738356211743) (lf 35738356211743)) (node (lf 66526426882121) (lf 666609714825691148) (lf 66526426882121) (lf 66526426882121)) (node (lf 892989) (lf 8781560015069509140550) (lf 892989) (lf 892989)))) (node (node (node (lf 4630814725) (lf 3473723) (lf 4630814725) (lf 4630814725)) (node (lf 106113677861009) (lf 9150404801462079504412) (lf 106113677861009) (lf 106113677861009)) (node (lf 48933166964745) (lf 9150621000632472748108) (lf 48933166964745) (lf 48933166964745)) (node (lf 12986944728738600517712) (lf 7674737328758622568468) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1695919) (lf 3285391) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 8265042159511796252716) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 8117504253868195217548) (lf 909811795379175450) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 109412288176133265261609002) (lf 6272640667264605274138) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 100615582834835) (lf 1035927978913873974) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959873587) (lf 8486511180285328752694) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 6125057697579801018376) (lf 14295916739) (lf 14295916739)) (node (lf 132507124760752) (lf 7674737338654227218470) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1286173) (lf 7379472332187444281368) (lf 1286173) (lf 1286173)) (node (lf 12953518240) (lf 8634058116775067467840) (lf 12953518240) (lf 12953518240)) (node (lf 104576584825608357357961290) (lf 6125012663782550487052) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3514795))) (node (node (node (lf 1122439) (lf 3260743) (lf 1122439) (lf 1122439)) (node (lf 15235063971) (lf 8265042150715703230492) (lf 15235063971) (lf 15235063971)) (node (lf 114362699792580) (lf 9150593983432754987092) (lf 114362699792580) (lf 114362699792580)) (node (lf 1925347) (lf 828750302432985110) (lf 1925347) (lf 1925347))) (node (node (lf 14026940557) (lf 3449251) (lf 14026940557) (lf 14026940557)) (node (lf 97318390292621) (lf 8855401020266358947884) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 101166881873968) (lf 14027448523) (lf 14027448523)) (node (lf 7315742765) (lf 6494019613846566944800) (lf 7315742765) (lf 7315742765))) (node (node (lf 48929945346069) (lf 963880280480464968) (lf 48929945346069) (lf 48929945346069)) (node (lf 101167352037526) (lf 8043681238323460374586) (lf 101167352037526) (lf 101167352037526)) (node (lf 117112149942421) (lf 7305703361494888349704) (lf 117112149942421) (lf 117112149942421)) (node (lf 16510632146) (lf 101166881636400) (lf 16510632146) (lf 16510632146))) (node (node (lf 121506572230797) (lf 7896071238244798824472) (lf 121506572230797) (lf 121506572230797)) (node (lf 8338874188302428700867) (lf 9150503904843137646664) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1810525) (lf 747674509863337996) (lf 1810525) (lf 1810525)) (lf 3293455))) (node (node (node (lf 614411) (lf 3424597) (lf 614411) (lf 614411)) (node (lf 6912663591) (lf 9150548916650155622428) (lf 6912663591) (lf 6912663591)) (node (lf 129207314784459) (lf 9150639020528540401750) (lf 129207314784459) (lf 129207314784459)) (node (lf 15839297700) (lf 7453250300183650320406) (lf 15839297700) (lf 15839297700))) (node (node (lf 14161207443) (lf 837753102634795032) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 8855274924974350483510) (lf 7449485359) (lf 7449485359)) (node (lf 101553901283135817486237712) (lf 5903588682303826657288) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 110620845065368920025317422) (lf 909815091565248544) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 101715631349911) (lf 981901276059746388) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638576050203) (lf 8855419042361449857082) (lf 34638576050203) (lf 34638576050203)) (node (lf 118211661586583) (lf 7674737322161552801800) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023607) (lf 909834889216999492) (lf 2023607) (lf 2023607))) (node (node (lf 6375596059) (lf 8855355973274968883224) (lf 6375596059) (lf 6375596059)) (node (lf 13758931077) (lf 8855419050058031251528) (lf 13758931077) (lf 13758931077)) (node (lf 15101305037) (lf 6272568606372032331796) (lf 15101305037) (lf 15101305037)) (lf 3244315))))) (node (node (node (node (node (lf 286725) (lf 3391773) (lf 286725) (lf 286725)) (node (lf 10805829783) (lf 8634031073187070640152) (lf 10805829783) (lf 10805829783)) (node (lf 56630151028807) (lf 9150593976835685220424) (lf 56630151028807) (lf 56630151028807)) (node (lf 8265136760400524181660) (lf 7674521155976508391444) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 81000833945388945089052676) (lf 3408215) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 819750800901554310) (lf 8855446047466539712540) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053955576194228418) (lf 8855473103149164445786) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 61029808136231) (lf 792716003695263766) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 46731190542357) (lf 981868290710913048) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449600047) (lf 9150449851752004452406) (lf 7449600047) (lf 7449600047)) (node (lf 132505178595533) (lf 630578720528236552) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192090831) (lf 7305658340891777351716) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 101715631349897) (lf 1117009264881107028) (lf 101715631349897) (lf 101715631349897)) (node (lf 1532074) (lf 8855473085556978401338) (lf 1532074) (lf 1532074)) (node (lf 1108007568553951382) (lf 8191291192222633558024) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1693419988264583256) (lf 936859785516154954) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 1335443) (lf 3375405) (lf 1335443) (lf 1335443)) (node (lf 106113677910173) (lf 9150638986443679940632) (lf 106113677910173) (lf 106113677910173)) (node (lf 8486466157489772093574) (lf 9150548943038434689100) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 122610245099679) (lf 6494019607249497178132) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 647199) (lf 3440993) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 8855274919476792344620) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 74775045799944) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121016393) (lf 8191246163922941165590) (lf 8121016393) (lf 8121016393))) (node (node (lf 14295408773) (lf 900814492534374444) (lf 14295408773) (lf 14295408773)) (node (lf 132504104607919) (lf 8486457137089800208438) (lf 132504104607919) (lf 132504104607919)) (node (lf 8855378520966094717072) (lf 675614716802023432) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7584210993) (lf 7453277330577507614758) (lf 7584210993) (lf 7584210993))) (node (node (lf 120407060603027) (lf 1080990361923141643) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732412989545260630046) (lf 9150503900445091135552) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332287332377) (lf 666609716570521612) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577847519) (lf 1071971067906162768) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (node (lf 8264866511433774596240) (lf 9150422815860589019164) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5973286981) (lf 8486466160781729382484) (lf 5973286981) (lf 5973286981)) (node (lf 123710025212065) (lf 1071938082557329428) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 3288473613) (lf 3482023) (lf 3288473613) (lf 3288473613)) (node (lf 1417261) (lf 7822338316140471222316) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 101165808132128) (lf 1695823) (lf 1695823)) (node (lf 131407411962027) (lf 792718202718519322) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 100615985488019) (lf 954865384644313146) (lf 100615985488019) (lf 100615985488019)) (node (lf 1343636) (lf 9150620988537844842550) (lf 1343636) (lf 1343636)) (node (lf 14698569923) (lf 738665111585325064) (lf 14698569923) (lf 14698569923)) (node (lf 1007735) (lf 999890383050309670) (lf 1007735) (lf 1007735))) (node (node (lf 18143888187405) (lf 8855211858086892765208) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 8855473088855513284672) (lf 5033730115) (lf 5033730115)) (node (lf 122610379350171) (lf 7674539165976971395084) (lf 122610379350171) (lf 122610379350171)) (lf 3260681))) (node (node (node (lf 4899151881) (lf 3391821) (lf 4899151881) (lf 4899151881)) (node (lf 1351717) (lf 7896125283639350624284) (lf 1351717) (lf 1351717)) (node (lf 114362699776136) (lf 9150639019429028773972) (lf 114362699776136) (lf 114362699776136)) (node (lf 15504007331) (lf 720658409657204758) (lf 15504007331) (lf 15504007331))) (node (node (lf 14027071633) (lf 3375485) (lf 14027071633) (lf 14027071633)) (node (lf 130304007577741) (lf 8634085127377715462188) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 96765278355504) (lf 14966972619) (lf 14966972619)) (node (lf 1941739) (lf 7453277327278972731424) (lf 1941739) (lf 1941739))) (node (node (lf 48930482233365) (lf 1008916274136809483) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953526455) (lf 9150485882748046737466) (lf 12953526455) (lf 12953526455)) (node (lf 990909030104334484) (lf 891813890416492552) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147479) (lf 7674737344151785357360) (lf 8121147479) (lf 8121147479))) (node (node (lf 990879889489084564) (lf 7822320290746845429784) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111478853827) (lf 8855392028460266979400) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510321749) (lf 792710504392294412) (lf 6510321749) (lf 6510321749)) (lf 3277077)))) (node (node (node (node (lf 548875) (lf 3522845) (lf 548875) (lf 548875)) (node (lf 14966579351) (lf 8486466127796380549144) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821732469624815622) (lf 8855491107652069310536) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332690034719) (lf 6125012668180596998164) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 112711552868493) (lf 3359067) (lf 112711552868493) (lf 112711552868493)) (node (lf 8486322024707295297670) (lf 8855491083462813499420) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 9150666044325327929434) (lf 1679437) (lf 1679437)) (node (lf 135805726941383) (lf 909828289865531414) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10182981046451145187332) (lf 1080947482513244184) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11745452199) (lf 8043681236124437119030) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556937) (lf 6124985639985762959368) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194319) (lf 765702102512386084) (lf 16175194319) (lf 16175194319))) (node (node (lf 828746454143238280) (lf 1035945568885194763) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575931) (lf 9150666026733141884986) (lf 4362575931) (lf 4362575931)) (node (lf 53332287348821) (lf 5682263784414951669772) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039992) (lf 936857579513495614) (lf 2039992) (lf 2039992)))) (node (node (node (lf 872488965) (lf 3178801) (lf 872488965) (lf 872488965)) (node (lf 123708011454623) (lf 7379472334386467536924) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933166964805) (lf 9150566957436944203852) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967038111) (lf 792714904183635988) (lf 14967038111) (lf 14967038111))) (node (node (lf 1433745) (lf 3539297) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 8486367059599694495788) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323589) (lf 720657312494387220) (lf 130306155323589) (lf 130306155323589)) (node (lf 991345) (lf 999881586957287446) (lf 991345) (lf 991345))) (node (node (lf 47832447000599) (lf 1116987274648551468) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607889) (lf 8486466144289054965814) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728595) (lf 693629115311538184) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 891813892429758502) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 120409073901723) (lf 1117024658043895920) (lf 120409073901723) (lf 120409073901723)) (node (lf 1441187619047702560) (lf 8634031095177303195712) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 66526963769417) (lf 5903633720499123699724) (lf 66526963769417) (lf 66526963769417)) (lf 1949918))) (node (node (node (lf 13221666949) (lf 3506497) (lf 13221666949) (lf 13221666949)) (node (lf 8265006124671490523280) (lf 8486367050803601473564) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 48933703852041) (lf 8265123246295321624660) (lf 48933703852041) (lf 48933703852041)) (node (lf 123709958095008) (lf 828747003898052630) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 5435957257) (lf 3424627) (lf 5435957257) (lf 5435957257)) (node (lf 24741897609229) (lf 8855355984270085161004) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 792724802137096230) (lf 7449747535) (lf 7449747535)) (node (lf 1071986469458690218) (lf 909811793030365210) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7895918115861830975622) (lf 963875882433953856) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437512784544503578662) (lf 7379562422871689527354) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48933972254741) (lf 7305658325498614562824) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007699) (lf 101166478770218) (lf 1007699) (lf 1007699))) (node (node (lf 85837127663780156267462668) (lf 8633895965198249279512) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161584323) (lf 9150666030031676768320) (lf 14161584323) (lf 14161584323)) (node (lf 122610245001371) (lf 720652910354235404) (lf 122610245001371) (lf 122610245001371)) (lf 3244301))) (node (node (node (lf 7379382255801213173892) (lf 3211601) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1351843) (lf 9150503880653881835548) (lf 1351843) (lf 1351843)) (node (lf 58829979623499) (lf 9150566962934502342742) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906660517) (lf 7453223278585886048278) (lf 15906660517) (lf 15906660517))) (node (node (lf 1543675923) (lf 3473789) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693907596) (lf 8855473077860397006892) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040845519) (lf 108859906261062) (lf 16040845519) (lf 16040845519)) (node (lf 16175177933) (lf 936836688792502304) (lf 16175177933) (lf 16175177933))) (node (node (lf 10330573011789929414664) (lf 1080973870792310856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953526425) (lf 8265096210403906191418) (lf 12953526425) (lf 12953526425)) (node (lf 52232775720983) (lf 999900281473581064) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 936845485422542896) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302559) (lf 8486403077401597247512) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 8486466154184659615816) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241820701) (lf 936849886958714892) (lf 6241820701) (lf 6241820701)) (lf 3277079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277089) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53328528777241) (lf 8855419023669752184856) (lf 53328528777241) (lf 53328528777241)) (node (lf 118210990497987) (lf 8265096220299510841420) (lf 118210990497987) (lf 118210990497987)) (node (lf 12913148743045081579550) (lf 6125039689778361270292) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 774704907479523460) (lf 3490139) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288653833) (lf 7527091331768779194412) (lf 3288653833) (lf 3288653833)) (node (lf 42336231399437) (lf 9150639026026098540640) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108016365720846534) (lf 909809593067487254) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 117108525670547) (lf 954848891969896476) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362477613) (lf 8855337975369133785142) (lf 4362477613) (lf 4362477613)) (node (lf 123709085556881) (lf 7305577260705321746440) (lf 123709085556881) (lf 123709085556881)) (node (lf 131407411994799) (lf 882795692824231972) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 50031738724379) (lf 1035947767908483083) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575901) (lf 8265042170506912530496) (lf 4362575901) (lf 4362575901)) (node (lf 53332287348809) (lf 6272559594774731063308) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007709) (lf 891820484265033796) (lf 1007709) (lf 1007709)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 1409392645) (lf 1409392645)) (node (lf 106113677893777) (lf 7527091322972686172188) (lf 106113677893777) (lf 106113677893777)) (node (lf 5436416071) (lf 9150593979034708475980) (lf 5436416071) (lf 5436416071)) (node (lf 53332690018337) (lf 7305793440084505690132) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1695879) (lf 3457387) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 7527172396562072010796) (lf 129204361715875) (lf 129204361715875)) (node (lf 121509793800333) (lf 82471627194390) (lf 121509793800333) (lf 121509793800333)) (node (lf 61030076604459) (lf 720660606935629850) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 84023517546408279848181766) (lf 963870384875814966) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8855301943827497320592) (lf 8634058111277509328950) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839151123) (lf 828750301493461000) (lf 5839151123) (lf 5839151123)) (node (lf 132507124990160) (lf 7453367402570055188518) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 981886983952629915) (lf 8633778871607937433624) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115288670369) (lf 8634040102376557953088) (lf 106115288670369) (lf 106115288670369)) (node (lf 103972048137830297584074776) (lf 7453160222693544607756) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3318163))) (node (node (node (lf 188423) (lf 3162439) (lf 188423) (lf 188423)) (node (lf 2886000675) (lf 7527172387765978988572) (lf 2886000675) (lf 2886000675)) (node (lf 110514274869385) (lf 8486511196778003169364) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859683) (lf 693636811892932630) (lf 1859683) (lf 1859683))) (node (node (lf 9731940489) (lf 3375481) (lf 9731940489) (lf 9731940489)) (node (lf 90673421238057828838834188) (lf 8634031084182186917932) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6375989319) (lf 91267720216614) (lf 6375989319) (lf 6375989319)) (node (lf 1941613) (lf 6494001599448057430048) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 1116998269764829248) (lf 1253401) (lf 1253401)) (node (lf 135802102669479) (lf 7527172404258653405242) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726246480931749908) (lf 828755799051681800) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023651) (lf 7453376411968333201450) (lf 2023651) (lf 2023651))) (node (node (lf 121506840682651) (lf 9150422813661565763608) (lf 121506840682651) (lf 121506840682651)) (node (lf 15235342531) (lf 8486421118188385828936) (lf 15235342531) (lf 15235342531)) (node (lf 999920078253801626) (lf 6272640659568023879692) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211535))) (node (node (node (lf 106507) (lf 3342673) (lf 106507) (lf 106507)) (node (lf 1351813) (lf 8855392004271011168284) (lf 1351813) (lf 1351813)) (node (lf 113813212455107) (lf 8855473100950141190230) (lf 113813212455107) (lf 113813212455107)) (node (lf 15839543460) (lf 747680007421476886) (lf 15839543460) (lf 15839543460))) (node (node (lf 10403094675) (lf 126452897726475) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 9150666019036560490540) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192781) (lf 5460866824533992112136) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906480301) (lf 7674737335355692335136) (lf 15906480301) (lf 15906480301))) (node (node (lf 84122774184073) (lf 1035940071326973963) (lf 84122774184073) (lf 84122774184073)) (node (lf 1116998273120780440) (lf 9150548933142830039098) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 103367511432038939215151126) (lf 7305793433487435923464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 111063023042622) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375612447) (lf 7822338305145354944536) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853765) (lf 8265123239698251857992) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832853197) (lf 999876089399148556) (lf 14832853197) (lf 14832853197)) (lf 3490073)))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 1597573) (lf 1597573)) (node (lf 87045020344130017658339344) (lf 9150593950447406153752) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 127008023044291) (lf 9150539935839179931724) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101321431) (lf 720657310145576980) (lf 15101321431) (lf 15101321431))) (node (node (lf 918828892453707908) (lf 3318163) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 401445) (lf 7084387488397454164012) (lf 401445) (lf 401445)) (node (lf 100344827939107644646129676) (lf 9150666050922397696102) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1108016365720617126) (lf 7453367393773962166294) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10268876933) (lf 1035913683047514123) (lf 10268876933) (lf 10268876933)) (node (lf 7583834161) (lf 8855355989767643299894) (lf 7583834161) (lf 7583834161)) (node (lf 132505178546321) (lf 6124994647185017716744) (lf 132505178546321) (lf 132505178546321)) (node (lf 16040911023) (lf 828755801064947750) (lf 16040911023) (lf 16040911023))) (node (node (lf 87421711769747) (lf 1035951066443415563) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576148527) (lf 8043699256020504772672) (lf 34638576148527) (lf 34638576148527)) (node (lf 48934106505241) (lf 7231790286609372577804) (lf 48934106505241) (lf 48934106505241)) (node (lf 761917) (lf 936857580050448454) (lf 761917) (lf 761917)))) (node (node (node (lf 9463472261) (lf 3506491) (lf 9463472261) (lf 9463472261)) (node (lf 123705863905425) (lf 7084387479601361141788) (lf 123705863905425) (lf 123705863905425)) (node (lf 4899528713) (lf 8855491109851092566092) (lf 4899528713) (lf 4899528713)) (node (lf 12986944728738600517664) (lf 891794095985967124) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 927837191354318982) (lf 3309935) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 8486403088396713525292) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 8707800064226900869260) (lf 738678308073668640) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 109412288176133265261412394) (lf 6494019610548032061466) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 118207768879251) (lf 1035927976698888203) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416491669) (lf 8855446061760190873654) (lf 12416491669) (lf 12416491669)) (node (lf 14295916691) (lf 6493992579054663139336) (lf 14295916691) (lf 14295916691)) (node (lf 132506990543024) (lf 891803991590617126) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 18143888236565) (lf 7822194189957278826520) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953452704) (lf 8855419045659984740416) (lf 12953452704) (lf 12953452704)) (node (lf 104576584825608357357961242) (lf 6272586616372495335436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3547567))) (node (node (node (lf 1237127) (lf 3293511) (lf 1237127) (lf 1237127)) (node (lf 11476983971) (lf 8486403079600620503068) (lf 11476983971) (lf 11476983971)) (node (lf 936859236700815496) (lf 8634112170965712289876) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1859779) (lf 720658407912374294) (lf 1859779) (lf 1859779))) (node (node (lf 10805715081) (lf 3506553) (lf 10805715081) (lf 10805715081)) (node (lf 95119232770189) (lf 9150548925446248644652) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 101166881923120) (lf 14027448519) (lf 14027448519)) (node (lf 7584194637) (lf 828755800662294560) (lf 7584194637) (lf 7584194637))) (node (node (lf 18143619768329) (lf 981894675969933319) (lf 18143619768329) (lf 18143619768329)) (node (lf 135252279746726) (lf 8265042167208377647162) (lf 135252279746726) (lf 135252279746726)) (node (lf 121510330671253) (lf 792708307113869320) (lf 121510330671253) (lf 121510330671253)) (node (lf 991349) (lf 891809487940730928) (lf 991349) (lf 991349))) (node (node (lf 88521223348365) (lf 8633941001194523066392) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 7896161336625625464904) (lf 1613893) (lf 1613893)) (node (lf 6510321755) (lf 6494019602851450667020) (lf 6510321755) (lf 6510321755)) (lf 3326223))) (node (node (node (lf 1155085) (lf 3473749) (lf 1155085) (lf 1155085)) (node (lf 30239724199971) (lf 8265123215508996046876) (lf 30239724199971) (lf 30239724199971)) (node (lf 120410416439491) (lf 9150666042126304673878) (lf 120410416439491) (lf 120410416439491)) (node (lf 1892455) (lf 765694405930991638) (lf 1892455) (lf 1892455))) (node (node (lf 14161240211) (lf 900803497418096664) (lf 14161240211) (lf 14161240211)) (node (lf 3154468903) (lf 9150422830154240180278) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298487312) (lf 6124949611188743929864) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 13503521126143398363182) (lf 936836689329520672) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 101715094462601) (lf 1008922873824018516) (lf 101715094462601) (lf 101715094462601)) (node (lf 32439015923739) (lf 9150566947541339553850) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804653068487) (lf 891787498916200456) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781975) (lf 936856486981271620) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228112407) (lf 9150503878454858579992) (lf 4228112407) (lf 4228112407)) (node (lf 14295801989) (lf 9150566955237920948296) (lf 14295801989) (lf 14295801989)) (node (lf 15101304989) (lf 6493929535256949604372) (lf 15101304989) (lf 15101304989)) (lf 3277083))))) (node (node (node (node (node (lf 548869) (lf 3440925) (lf 548869) (lf 548869)) (node (lf 14966595743) (lf 8855392002071987912728) (lf 14966595743) (lf 14966595743)) (node (lf 56630687899719) (lf 8634112164368642523208) (lf 56630687899719) (lf 56630687899719)) (node (lf 1826911) (lf 675621313871790100) (lf 1826911) (lf 1826911))) (node (node (lf 81000834017446539126980612) (lf 3424599) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1035923583015338118) (lf 9150593952646429409308) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053962173398221003) (lf 9150621008329054142554) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 131407143526599) (lf 8191147084731138834454) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 46731190509573) (lf 1008889888475185176) (lf 46731190509573) (lf 46731190509573)) (node (lf 11879702699) (lf 7527172402059630149686) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573321) (lf 5534689829625983565832) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192090799) (lf 7674593222366639472676) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6789122479188201341064) (lf 981902375571374166) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1532058) (lf 9150620990736868098106) (lf 1532058) (lf 1532058)) (node (lf 1108003719927611542) (lf 999873890375893000) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2040054) (lf 111063023157322) (lf 2040054) (lf 2040054)))) (node (node (node (lf 1597587) (lf 3391789) (lf 1597587) (lf 1597587)) (node (lf 123705863954589) (lf 9150666008041444212760) (lf 123705863954589) (lf 123705863954589)) (node (lf 8486466157489704943750) (lf 8265123241897275113548) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 14967070927) (lf 765693306419363860) (lf 14967070927) (lf 14967070927))) (node (node (lf 81605370723245044590002182) (lf 3473761) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90067113590792198824411146) (lf 9150422824656682041388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849541) (lf 720652914045222924) (lf 121509793849541) (lf 121509793849541)) (node (lf 991335) (lf 7674755344256643710998) (lf 991335) (lf 991335))) (node (node (lf 7822122132367603810436) (lf 954857688062918700) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751766673) (lf 8634031089679745056822) (lf 106114751766673) (lf 106114751766673)) (node (lf 8855446076609906966672) (lf 8191029983444245594120) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856716849) (lf 792724799788285990) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 120409073885339) (lf 1117019160485757030) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581121) (lf 7896161332227578953792) (lf 1581121) (lf 1581121)) (node (lf 66526426865737) (lf 8191020978444014092300) (lf 66526426865737) (lf 66526426865737)) (lf 16510730462))) (node (node (node (lf 11074117765) (lf 3375425) (lf 11074117765) (lf 11074117765)) (node (lf 8265006124671624773784) (lf 7379562406379015110684) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 48933166948361) (lf 8634040113371674230868) (lf 48933166948361) (lf 48933166948361)) (node (lf 123710025113761) (lf 5903651740395191353366) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 5435957261) (lf 3506545) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131685) (lf 8265060173910305767468) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 101165808181280) (lf 5436465227) (lf 5436465227)) (node (lf 131407411765419) (lf 84668301426714) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 118208171532435) (lf 963872583899070522) (lf 118208171532435) (lf 118208171532435)) (node (lf 12349374612) (lf 8855491097756464660534) (lf 12349374612) (lf 12349374612)) (node (lf 14698569875) (lf 8191093033839028895752) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 828759099868315690) (lf 974947) (lf 974947))) (node (node (lf 33537319477269) (lf 9150359763266782461976) (lf 33537319477269) (lf 33537319477269)) (node (lf 5033746499) (lf 9150620994035402981440) (lf 5033746499) (lf 5033746499)) (node (lf 121510733373595) (lf 693631314334793740) (lf 121510733373595) (lf 121510733373595)) (lf 3326217))) (node (node (node (lf 79791760533807327459983364) (lf 3457357) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3020202019) (lf 8043699236229295472668) (lf 3020202019) (lf 3020202019)) (node (lf 1663051) (lf 9150666041026793046100) (lf 1663051) (lf 1663051)) (node (lf 15772442819) (lf 8191075027137100775446) (lf 15772442819) (lf 15772442819))) (node (node (lf 14027202705) (lf 3391869) (lf 14027202705) (lf 14027202705)) (node (lf 130303739076749) (lf 8855446056262632734764) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 12348989528) (lf 16040714443) (lf 16040714443)) (node (lf 15906726093) (lf 7674638256163890004000) (lf 15906726093) (lf 15906726093))) (node (node (lf 48929945329673) (lf 1035937874518523976) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639129) (lf 8486421110491804434490) (lf 12416639129) (lf 12416639129)) (node (lf 120960574849172) (lf 909828288926007304) (lf 120960574849172) (lf 120960574849172)) (node (lf 8121147447) (lf 891809489148756016) (lf 8121147447) (lf 8121147447))) (node (node (lf 990879889489084556) (lf 7896107267041817853976) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13490495683) (lf 9150539933640156676168) (lf 13490495683) (lf 13490495683)) (node (lf 6510321741) (lf 792710506137124876) (lf 6510321741) (lf 6510321741)) (lf 3162391)))) (node (node (node (node (lf 286739) (lf 3178785) (lf 286739) (lf 286739)) (node (lf 1318945) (lf 8855401009271242670104) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848774) (lf 9150639012831959007304) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 12913153249393756520526) (lf 693635710636474388) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 112710479093893) (lf 3391835) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288653861) (lf 9150638988642703196188) (lf 3288653861) (lf 3288653861)) (node (lf 44535388921925) (lf 8855473106447699329120) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805726941351) (lf 101165136805910) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 86321931657363) (lf 1116976279532273688) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452267) (lf 8265042165009354391606) (lf 16040452267) (lf 16040452267)) (node (lf 132505178579145) (lf 6493920521460625080328) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194287) (lf 828759099465662500) (lf 16175194287) (lf 16175194287))) (node (node (lf 828750302635278472) (lf 1080981567373705302) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124077) (lf 7822320312737077985344) (lf 4094124077) (lf 4094124077)) (node (lf 48934106603593) (lf 5903624713299868942348) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007723) (lf 111056580591678) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 1409359877) (lf 1409359877)) (node (lf 88521223381137) (lf 8855211860285916020764) (lf 88521223381137) (lf 88521223381137)) (node (lf 4899528773) (lf 8486511192379956658252) (lf 4899528773) (lf 4899528773)) (node (lf 8265145767599913156766) (lf 936849887495585812) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1695889) (lf 3359083) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 8633941012189639344172) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724033677) (lf 101165137043478) (lf 114912724033677) (lf 114912724033677)) (node (lf 925769) (lf 1071939182068957206) (lf 925769) (lf 925769))) (node (node (lf 84022336846697872777953286) (lf 900819990092513334) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 864788446912544912) (lf 8634040096878999814198) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839167571) (lf 6051252706886319079432) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107185) (lf 909828290939273254) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 120409073868947) (lf 7379400274593406222360) (lf 120409073868947) (lf 120409073868947)) (node (lf 11806208975238779502624) (lf 8855392024062220468288) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 53332287234073) (lf 6493929530858903093260) (lf 53332287234073) (lf 53332287234073)) (lf 16510730462))) (node (node (node (lf 13221798021) (lf 3522881) (lf 13221798021) (lf 13221798021)) (node (lf 1335331) (lf 8633941003393546321948) (lf 1335331) (lf 1335331)) (node (lf 5436416009) (lf 8634058127770183745620) (lf 5436416009) (lf 5436416009)) (node (lf 1013431976714698912) (lf 693636810148102166) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 3288604689) (lf 3506547) (lf 3288604689) (lf 3288604689)) (node (lf 26941055082509) (lf 9150503889449974857772) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 91267720003622) (lf 5302214727) (lf 5302214727)) (node (lf 1071986469458493610) (lf 6125057710773940551712) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7896026202252887867526) (lf 1035933476472012864) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437512784544503578646) (lf 8486367067296275890234) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726248130400632900) (lf 7674593206973476683784) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 811091) (lf 909828291207708714) (lf 811091) (lf 811091))) (node (node (lf 85837127663781805736230924) (lf 8855256894083166552088) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15235326147) (lf 7822338331533634011208) (lf 15235326147) (lf 15235326147)) (node (lf 120410684874907) (lf 7674566187574735667212) (lf 120410684874907) (lf 120410684874907)) (lf 3260685))) (node (node (node (lf 900799099506311300) (lf 3244369) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611185285) (lf 8043735265026314502172) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 8486511197877514797142) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15235326117) (lf 738672808166719510) (lf 15235326117) (lf 15235326117))) (node (node (lf 1812111379) (lf 3506557) (lf 1812111379) (lf 1812111379)) (node (lf 1062944631225090188) (lf 9150620983040286703660) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 111058929516618) (lf 1712209) (lf 1712209)) (node (lf 16175177901) (lf 87966836310048) (lf 16175177901) (lf 16175177901))) (node (node (lf 10330573015638421454856) (lf 1117002667811340360) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 16711688377) (lf 8855392020763685584954) (lf 16711688377) (lf 16711688377)) (node (lf 48934106488855) (lf 1071957875511640072) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040055) (lf 999895880608448560) (lf 2040055) (lf 2040055))) (node (node (lf 2214846491) (lf 8633977029991542095896) (lf 2214846491) (lf 2214846491)) (node (lf 13758963909) (lf 8634040106774604464200) (lf 13758963909) (lf 13758963909)) (node (lf 6241755165) (lf 76971720032268) (lf 6241755165) (lf 6241755165)) (lf 3293463)))) (node (node (node (node (lf 1106053) (lf 3326241) (lf 1106053) (lf 1106053)) (node (lf 35736342732817) (lf 9150566928849641881624) (lf 35736342732817) (lf 35736342732817)) (node (lf 127007083520195) (lf 8486457149184428113996) (lf 127007083520195) (lf 127007083520195)) (node (lf 123710025195735) (lf 828750302298767380) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 918820095555379332) (lf 3539291) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 401447) (lf 8633895976193365557292) (lf 401447) (lf 401447)) (node (lf 44535388872717) (lf 9150666047623862812768) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108016365720846502) (lf 936831191234363414) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14295408787) (lf 963856091224653852) (lf 14295408787) (lf 14295408787)) (node (lf 3288702993) (lf 9150485880549023481910) (lf 3288702993) (lf 3288702993)) (node (lf 132505178579089) (lf 7674512142180183867400) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040943823) (lf 7674737337554715590692) (lf 16040943823) (lf 16040943823))) (node (node (lf 85231410240267290920763402) (lf 1080983766396960858) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094009373) (lf 8486403099391829803072) (lf 4094009373) (lf 4094009373)) (node (lf 66526963769431) (lf 6493920523659648335884) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007677) (lf 936856480538820676) (lf 1007677) (lf 1007677)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 2483200005) (lf 2483200005)) (node (lf 123705863938193) (lf 8633895967397272535068) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120453641) (lf 8634112166567665778764) (lf 44535120453641) (lf 44535120453641)) (node (lf 53332689952801) (lf 882786896731209748) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1433759) (lf 3506539) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 7822320301741961707564) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886822541) (lf 747682208390889498) (lf 130305886822541) (lf 130305886822541)) (node (lf 58830516477995) (lf 7674566195271317061658) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 84023517546408279781031942) (lf 981884783385329718) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1080969475564880016) (lf 8855419040162426601526) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14430150867) (lf 7305631303900850290696) (lf 14430150867) (lf 14430150867)) (node (lf 132507124990128) (lf 882796792335859750) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 981886983818403986) (lf 8855139800492854706200) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115221553312) (lf 8855401031261475225664) (lf 106115221553312) (lf 106115221553312)) (node (lf 1794139) (lf 7674521151578461880332) (lf 1794139) (lf 1794139)) (lf 3350935))) (node (node (node (lf 319495) (lf 3211591) (lf 319495) (lf 319495)) (node (lf 11208532131) (lf 7822320292945868685340) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614601) (lf 8634085149367948017748) (lf 114912455614601) (lf 114912455614601)) (node (lf 7181492323) (lf 6272613643467817746454) (lf 7181492323) (lf 7181492323))) (node (node (lf 10805715085) (lf 3408249) (lf 10805715085) (lf 10805715085)) (node (lf 90673421238059478307602444) (lf 8855392013067104190508) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449731143) (lf 1071947979034574886) (lf 7449731143) (lf 7449731143)) (node (lf 7584194667) (lf 828753601639006240) (lf 7584194667) (lf 7584194667))) (node (node (lf 18143619768341) (lf 918844284206678088) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802102669463) (lf 7822320309438543102010) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400518164) (lf 765686709349597192) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023635) (lf 909820589123387434) (lf 2023635) (lf 2023635))) (node (node (lf 86322065875085) (lf 7379562404179991855128) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 8633995070778330677320) (lf 14161633475) (lf 14161633475)) (node (lf 990912328639266970) (lf 6494001588452941152268) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244303))) (node (node (node (lf 221195) (lf 3375445) (lf 221195) (lf 221195)) (node (lf 3691372583) (lf 9150539909450900865052) (lf 3691372583) (lf 3691372583)) (node (lf 120410282221763) (lf 9150621006130030886998) (lf 120410282221763) (lf 120410282221763)) (node (lf 15168209060) (lf 8191102048734865047574) (lf 15168209060) (lf 15168209060))) (node (node (lf 14161191059) (lf 702645113813434392) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 8043618185729653817398) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192777) (lf 5534653800828964536328) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 891800693055733792) (lf 1957999) (lf 1957999))) (node (node (lf 101715094462613) (lf 1117004866834595916) (lf 101715094462613) (lf 101715094462613)) (node (lf 1531963) (lf 8486484160886587736122) (lf 1531963) (lf 1531963)) (node (lf 122609976631495) (lf 7674728314962298044424) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023655) (lf 12348751934) (lf 2023655) (lf 2023655))) (node (node (lf 2080595991) (lf 8265060162915189489688) (lf 2080595991) (lf 2080595991)) (node (lf 13490495621) (lf 8486484168583169130568) (lf 13490495621) (lf 13490495621)) (node (lf 14832853149) (lf 5903633724897170210836) (lf 14832853149) (lf 14832853149)) (lf 3522841)))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (node (lf 87046200935750735069642768) (lf 8855473066865280729112) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7896134315035445444742) (lf 8043744298613848326220) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15101321423) (lf 6494001592850987663380) (lf 15101321423) (lf 15101321423))) (node (node (lf 253969) (lf 3342687) (lf 253969) (lf 253969)) (node (lf 303113) (lf 7379535393577343860780) (lf 303113) (lf 303113)) (node (lf 100344827939109294114897932) (lf 9150666053121420951658) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121098343) (lf 7674728322658879438870) (lf 8121098343) (lf 8121098343))) (node (node (lf 14295441557) (lf 1080949681536499740) (lf 14295441557) (lf 14295441557)) (node (lf 91882494649641645491191824) (lf 9150503894947532996662) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132506252353681) (lf 6493929528659879837704) (lf 132506252353681) (lf 132506252353681)) (node (lf 8855513644349823500462) (lf 7453250308979743342630) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 102815008792731) (lf 1080987064931844192) (lf 102815008792731) (lf 102815008792731)) (node (lf 96111964126363120197550110) (lf 8486421113790339317824) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526426882073) (lf 7305577262904345001996) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020074998952721350716) (lf 999907975236354118) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 10000343173) (lf 3522875) (lf 10000343173) (lf 10000343173)) (node (lf 123708011454617) (lf 7379535384781250838556) (lf 123708011454617) (lf 123708011454617)) (node (lf 48933703852101) (lf 9150639015030982262860) (lf 48933703852101) (lf 48933703852101)) (node (lf 12986944728738600452128) (lf 7674755343157132083220) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1187857) (lf 3342703) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430763) (lf 8633977040986658373676) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8707854109071898132620) (lf 747685507328426016) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 109412288167125515646877738) (lf 7453250302382673575962) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 100615985504407) (lf 1053942377423388726) (lf 100615985504407) (lf 100615985504407)) (node (lf 1507492) (lf 9150593966940080570422) (lf 1507492) (lf 1507492)) (node (lf 14698602707) (lf 828752500516749320) (lf 14698602707) (lf 14698602707)) (node (lf 958563) (lf 909818390100131878) (lf 958563) (lf 958563))) (node (node (lf 18143888236557) (lf 7895981166252251250712) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115221553312) (lf 9150566950839874437184) (lf 106115221553312) (lf 106115221553312)) (node (lf 104576584825608357357895706) (lf 6493947545257412608012) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3383707))) (node (node (node (lf 1368199) (lf 3342663) (lf 1368199) (lf 1368199)) (node (lf 15235080355) (lf 8855337961075482624028) (lf 15235080355) (lf 15235080355)) (node (lf 936859236700815496) (lf 8855473099850629562452) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1859747) (lf 7305631311597431685142) (lf 1859747) (lf 1859747))) (node (node (lf 11879456905) (lf 3539321) (lf 11879456905) (lf 11879456905)) (node (lf 130303739125925) (lf 8634058105779951190060) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966989007) (lf 909823889604427824) (lf 14966989007) (lf 14966989007)) (node (lf 7584194605) (lf 7674611234566125731872) (lf 7584194605) (lf 7584194605))) (node (node (lf 48930482233367) (lf 981894678989979720) (lf 48930482233367) (lf 48930482233367)) (node (lf 135252279746710) (lf 8486403096093294919738) (lf 135252279746710) (lf 135252279746710)) (node (lf 120960574963908) (lf 8191147077034557440008) (lf 120960574963908) (lf 120960574963908)) (node (lf 958549) (lf 96762929332272) (lf 958549) (lf 958549))) (node (node (lf 121506840682645) (lf 8855301930079440338968) (lf 121506840682645) (lf 121506840682645)) (node (lf 46734412161093) (lf 8265096218100487585864) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241869909) (lf 828755799320117260) (lf 6241869909) (lf 6241869909)) (lf 3178773))) (node (node (node (lf 42334217707533) (lf 3490133) (lf 42334217707533) (lf 42334217707533)) (node (lf 88859811120685952352403462) (lf 8855419025868775440412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509461699) (lf 8634085152666482901082) (lf 129206509461699) (lf 129206509461699)) (node (lf 7449927751) (lf 7305703369191469744150) (lf 7449927751) (lf 7449927751))) (node (node (lf 945840594210685075) (lf 918817895927611416) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 4228243499) (lf 7379562420672666271798) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298454544) (lf 6493884492663606050824) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13503516619794991923246) (lf 999887084515426336) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 88520954912905) (lf 1035944471588290644) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550665770) (lf 8855446063959214129210) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122609976533143) (lf 8191246156226359771144) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781943) (lf 107764488273988) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375596055) (lf 7896161310237346398232) (lf 6375596055) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 8486511190180933402696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832804045) (lf 828744804740546580) (lf 14832804045) (lf 14832804045)) (lf 3293467))))))
set_option maxRecDepth 524288 in
private def p34696 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c039414f80ba053a0a6c05d029901be02d806e88470184211442580c2109220fc061083d43de3b88786a0330f4480c5001808240027d7c05f1f5d43d6409821ca1e7199c0154829918a20a2878c4b31ff143be37887a2a1db01741028179029543ae37a82eaa1d31dcc3c3442780c2109a873c7030f59210e44e88429d1b3cbc1a58e8c90c72114431502d808240b2035c03f00d543960768157025d438e10590c4a1c3106c2c347d980b6010403740a78fb2029a86fc0412015437607384dd017943160738c1f89be02f23f5c571183d01ae0ba806a8fcb22ec3f247d780a6029c02987d711a61fac862812ea1b701e484a50d990aa1f0286bd0a70441435642b886191c62182841c30701790cae19580bc90b3029c84181308fa7029c3e987d711c2234c3e0885900ce001c20450d380be0c2405e50cf83f201dc86750d181c6194a867c0f106964252043c02d010d433602984370815432e43584fa8fbb1f7405350c9867a0d7a863c05302ba04c2862c3490509430e31b8ffca1831f4c05348cb91d2232c3a950bf86ce0d7a85ec0530066112403350bb8c6e13fa85cd0850ff541e600a80a720f21ec2411c89d1045214e469885290bf211442f50b7908622743ff47d58faa029a83dc37b014e41ec0cb4ffd814e13fc7fe87d2a16b0c2c39a50b390960eca858c0530182020c03390af8f861f32153c37b054d42b62ee85330c1216f2447c05f111d42ae03c82a6a1530e4c18a83b2906f23a441b50a7a10a204a3e8c823113a1f42849c0d905c2424a425c8d910951ede3db8874a14b09941a250a386120a12844c79f11ae23a447348c3815602c484447858eba14c42d585df0f091eee3dd887e911f0c24461452b8a5618f2423c8e9111d20d641a88f3108d236646d88d88fb71f6c05350a186ca0eea43cc8e910f1427e08c8340a13b0eac3dfc7bf1069426e11c83bca0eb0efc06b9074a133138405e481991a620623e1c8d30f85425e0ae821ca12b01540539083026d408647988349fb700fc81047cb91c61f2a464c7530f3e3f6c4645093808e025240fc8e3103d1ede05387b70fb942463eb80a6a11f234c42c508d878e15c4208508b83a20d02844c03f00d5421e84180a6a1034204053508591a61faa841c7eb11a61f5a840c7d9203a04ba83ac1dd20e91f9e47087e68ffb22ec3fe507f83ee04ba83ec05b00d51fe647187f890ab238442a507b8ff241e647187d4903702ac19747ed8fda22ec40d481d8fce23843e04811843a042440887e191c61f823dac7b5103922c647488b0a0ef03e40dc5075808a0252461c257050901c602d80708f731ee44614ff180863fc2839c3f30abd20ce38487a887db0fb42ff855e8f7b1ef4419507184be1d6a3c2c55110fe1e143ddc7bb11b941be2f482150c79211e42383aca0db06540e4506b82320622825d04b106941a607282488ae71da42038572a0cf1e741d6506584b600aa3dfc7bf108d418608c9060a0c7211c417c8f3105d41861b88340a0bf180408d8560a0bb0db408f8340a0b71d743c250598bea1e8a1a7c12d069d23364668752a0af201c43dc8db10f5223644688f3100541563b787a8a0a703941df47f58f761fd2828c895115620f2827c877209b23cc446504b91e62352824c0e3065d411e11c8652a08b21dc441c8f31105410e196832501794106301808b046e079a81fc261061e0af281ec76d0b3204b42ba503b861a0af281cc5ff0de20fe425c50378c7614ae46c88db1149148629080af0a5540d633987a10abd40ce3af858f0a5e153a818c019004e0ffa817c57f0aee03fa816c05b01be01aa7fdc3d11ff540ae27183d1091540a63538b84a04f409c6c184351af9409e22584391af5210605580af0c5e1de42c3478b8ede1e2a1d0c2f9063e0e8441688e11081409605780b90489408e03084210efa107a810c05b01ba05fc036501f90b6407645d87eca03702d4015425b84b61d6a2c1c77d0b0601842718420a0330184271841ea02f139424550158e6a1cf418584ed0179404e07b8548a02317ec25f500f8eaa1d642c2500d840e18ba805c0dd00b60614035489991c222620b9c173201303cc09350078bf6130a126c0a901620922123c24d0156091a802c6f50f45400e05b8248a003016c06f806e9fff21547fec8e110d53fee27184828b1316243ab85829ff319243d14ff78c861e8a7fac207048a19143d14fed87963fb27f9c4dd00c2114c1e484209fe3016c070845900dd3fbe02d84dd08ae10827f6c4a11fd7136c2414fe98a82150c7f2833e9fcf1e7c1d588e711d221227f2c27504da00aa7f1c7670b621e127f0c6f51fbf180c3d14fdd8bc21e4423686d90b761e7c4468fdb91e623927ecc30f057d3f5e12e82ba9fab1e4436c846d0d793f4e3c885e10dc23f461688fcf8f3e20a446288ec9f9b1bd47e5c5fb0f453f263c885e108da17027e3c5dd0b793f1607b80fd03c93f0e283851b01793f0607e81b29f7f1d643ab869b0d2a0c441424c719f7e31642c88c709f7f165c2d18c489f7b1d743b387849f773eec1c6839514853eee528839116a13ee65d7839315ad3ede1ca839715613ed65288393145d3ece29d853d00553ec63c9833b07320e341bf4faf84ba0c341464fad8bba1e4430485330b753eae36e85e709313ea618d86df05a13e9e27984f71869) (ReplayFast.packedGroup 6 0x45ec4498867231a126c4d284ef0e0620f619487388e871e4c402807700f601e441e83830e861eac3d488d111ca181c3818867209a16fc4d28995231a46462fa8974907b01dc03d883d107e22543cf875f0e8226042e085f31329219643286eb1349463e187918b84b20af2432c80510ca462a8c6c07b00ea46328c5c6d500f601e437289a323131af48c3c6f70f51219643286d500f601d445b88690de2463a413c7ab0f520e1418784ed0e3d2016402882710cb179c3788974904f201436a8779131a1dbc4d485970eba1d8403d8075104e25243c9905b11ae219445c86eb071e46444d248278ef226343b789a90b2e1d84413917f100d209e40286d50ef226343b789a90b2e1d8403b807b00ea461c4a88387231226540d3891d20b6235c41388650dd626948c5919192521bd48c7c975231b13d424d518b8daa01dc03a8079072e0b4c0e58313041e0ef28c4c5972301461e3bc898d0ede26a42cb877b127a01ec7de88d7108e3eb44ca8e8d123a46160d383869d1b01dc03a9184900b1de44c6876f1352165c3bd893d00ee01ec03a8e8d12a23ef446b8805108e3eb44ca87a30bb617dc48e9185872a08640e54e8d8ef226343b789a90b2e1dec3b080771d1a26548c0d0ad22fe2242746c93d131a01ec8c08949070e0e143d185c7034e06b40d78faf0bb617cc48e8153130214bc746905b11ae21e42a8810512170db4485518390f6153c1ee8672a3030cec3d1807700f217dc48e8391070620e48bfc8d920b545f626f851f017945ee29885c0a2f3035c05e51778bea175a8bac049012d45ce1bd83a4a2e3121c24583cb200d44ae072912aa2df1f2c42b4c1f840e039460f48e980aa15c4474901f026d45b633086ca873f0be41d487db10860e7a8b5c5fd03d545a601984310816436686c8066a2cf00f404b516586161cc4270871ea1db03e487651638c3e186c05e801f0365458610480f90361457e37a84c08b97172c7e046fb8e4619fc37d515d8ef21ea28adc1fd069604ba8acc0f5040607440d851198dca4462879c1b1036a03f42e8468d866602ec29246698cd243ca343c6870d1a1d6a8abc6010f4545563018098a2a71874325515187aa0f4c3ad507b80f20bfc83d4f758962078404b4e8d9d1a3dd28a7c3cf07fd453626e8420a29722ec44885baa29318d430951478e1a1e9a8a2c4e9084d450e323824aa2831de489fc61d0f5544f643a84fea27708340a551398dce1b4289bc6e71fbd44d638b87a6a21b037c88651338cb619ca367c6e30e061b3a886c03f221944c60be902ca25f1ccc3d1512d81c6148c29287331ff144ae3238248a25317fc3d151278dda1e8a85dc37b03f2065a3fdc19721761fea892c3370dde0bba891c6ed1fbd448629b83eca23f18e427c511d8e0a02f288dc0f302a5446632d86d0a2234444084511789ba107a10fc639043d23c606b88f0a22b0f241ff5113826244463f387dea21f15c409b50cb9156432a886c18320f9442e1e48426a21315a433e8426a20f441c0ac81671d51441e70181611c81441627583c90841440e020907ca203137421350ff8ef21e9a87ec0f3029543c6427879ea1cb146439e50dd8a1e1cf2867c6e70f4543363788fdea18f22243d950c181061f3485dc7e3021142c606d84af0131423607282449f8f1e7c42783ac896f17ec12443cf879e0f343ad42e7808e0b9c25b80989f6f1de430e87a682ff03740bf803f20f93ed647588a90c753eae07285229f5321a447548f382ba41fa478c52921e214923ebc05f0fad160e2c18584854f01e415348ef899642ea30ac4d90c2923b618190ce91d3134484648e780ea42c2471c1f121c9238603090dc91b707c486348d389924332043c075010d019e02980668d7b1e3c35e46bf8f1e1afa35dc78f0d751ae63c786b88b7f1e442df45bb8f2216ea0cbc077032d0aa603c82a8833301dc0cc419b80ee066a206c0590819102e02c840a810701d4041447180f611c2204c0590811104602c8410881f0164207427f80ae09fa09bc055026d04c602a813082670154099413580aa04d2097c055025d11be03d846e810b01d404248cd89ea3eaa2a9c75f0aa5155e3af85568aab1d7c2aa45518ebe1542155c079055511ce03d847286ff1e4c1bf45c18f2217022dec7910b7923163c88fc687071e4c1c143818f260e022a7c75f0a9d22fe7db8fb4917b0e4c7d4406b80ba01aa45dc8db1199221e46d88868fe7236c3f948b991d2239a432c8e910c9209e4748826900b23a4402401591a600523f1c8d30fc522ae47090c090a3238445c484f90a2213a41fc851107d20ae428882a901b214440647f790a21fda454c8ab115122564558894911322ac444487f915621fa434c8ab10d1202e455880a916b231445a4867918a219a457c8f3115d211642288be913f211444f488b908a222a43ac84510e9227644e88bc913722ec44d4815917620523d8c8e30f611e7e478879e91d723bc3cf48e791ce1e7a472c8e50f3d2346476879e919f23ac3cf475391a21d4a3d9c8cf0ea500563d980148f631ec400a50fb86f607e417f839ea0ff03c402a907ea1f3035401e907ca147017c85150ad8f2242b2142c05f05090a3602f828c8513017c144428780be0a1a145c05f051510860308420829701740a5415180ba05420a9c05d02a501b602d806c80e7)) (q (ReplayFast.packedGroup 6 0x3ecc093510381ba440a904c04100d9480602e9200a32314fc8c851078926123c6ce50d98eba3abe7de8393211139161c9831b1fcd382e86c84089bf7441c6fd815902ce3abc35a8e7c9bf739140b08dfb0d6a382a722ce270d6a3912903cda502c2362a902c6d30dce120a901c5b511161f1a900c0610b1147fe27587a6a3fb039406b8da2a3f7124c04250ab886e103a3e8c2c901061f4485551f98d220a328fbc8a911d547d606684c710b147ce7f68da0a3e303b40788d8c896712cc04c86ef0a4d216602a8858a17303b40e181f7032e42e409851ef809e00aa8f6c66323d71dfc3ad51e989ae19fc20551e7817602bc143801b00dd479610480f902a5478e2748424a397138c8e5508783e2421c09a51e185460e128efc2e50673036404c4331867202b419851dd847e0eea8edc52f0b1a15428ecc5f90f45475e2fc855ea3ab14fc2e951d381ea06c28e8d05703990fb629c83eca39f14e42af51cd8dc61e8a8e5c3d108414726375873ca38f036c04c51c587960ffa8e1c87f11d547061b88788a37f177431e51bd8be614e42b051bb8a7215928dcc271068946de36d88e5115e1af20a1c1430f02162a8dac3f3236714dc2b151b187e6159a8d7c5190ca546b646888b50d7d46ae3ac86750ce6013c1e683fea35314dc2b051a787f219e28d2c78102860d7a8d1c65b0d95468611c83baa33f17d423d85d0a33b17dc8c85199901623aa8c9c8a30c7546460d385d2a2f70fcc81a50478cbe00aa4d2c87f11ba416a4d1c891133b21ec2a8499587de130a4c0c8d720b525d645188a510f225a646c85510e92416a24dc4f50dba126a4a8c65f0cba00aa4a4c779127b196c3ad4929915e239248ec5390ba11e6e3d387570ba11d0e3a1899d0f3626542f8891d0dd625a248ec743133a1e6c4ca88058be21e8a3cdc9490f4624f43ce879b1292201444988670e86267403d80750de21bcc4ba892909360e5c1c984ef123a411c4a8493d929224f44d2919913461b5c3d186f322f624a24a4c949127a26943c888051126219c44a8743133a01ec03a87a10bb617f42fd85f9123a25d44c086dd0ebe12741ee88eb072e24a43d4827113531d5433c4949927a26943c88805112622d48268743133a1bdc4d489a3232225d436e85e1233a17f42fc891d13021d7c4728391232625228cec805112622d449e89a50dee26a44d191990f461b04374838512520e3c4a45199a32225d449e89a50dba1e8c8bd86e9125146463a1899d230717ec867517b900a224c414807500f20c6416949a980f601e436b86bc927b201444988b50e86267449e917b12ea26362fd8dc286570c8c195493da306370c3a1899d0c3a2634402889111b217e44c087a90ef61dbc49e89a90b223ef28c1c805112622d437588910e8626746e185db0bf617e44ba89810a6245ec3d387550ef21dbc4c689a90b22460a8bdc0790dee1c0c7ea89a2a0e7083c32648f58bbe45ea425c70f017908de42583ac844f08dc11380bc900b23d43a1899d100a370a746c1230689370e37587a291eb23d43a1899d100a370c87789749b871d0c4ce85e10bd626544c0861b0a7217443a18dc3133923d63a1899d100a23d44ca8969a1de25d44b489810e86267430d8e8d1d7f1b943d14e8d934a1b7403d807913461eb437b86bd116623643d587610ef21dbc4c689a90b22416a65dc7570f5525a64d2853919761dbc4b489a89b87192c326855f09b603941fc83f30a4925a6355907312d132ee3a1899d1217186c3d548f58e862674402807700f645ec2df85c11302181c2968533131a1de42c0864b1fe6157a402c07700f6176c2f885f91b851d0e65d8743100a23d448e860312ea1b7436c919891eb32ec3a1879900ee01ec47a89511d1a200c826890b134a1b744ba85f50bfe370e4ca917b1301242e3a1879911ea25447468803209a32ec3a18799100a01dc03d87ab0f52181c38185bf1346265436c919091eb32ec3a18799100a23d403b807b00ea01e43d587a90c0e13b44858803209a16fc4ca85f50b8a170c31489751d7e370c36e86e1061e45e44d2892923370ca41de490b8f321e6c03b80750396083c10a890b077546664d189a5231b1c0c3d44fa9a042200a432c2b30d991d0e4328743116f176c3d1474390ca1e8c7d48865100a01dc03d8743116e21a444a918d132a16fc8cbc6070f55463603d80750bee17d448e8975072a0e5c8c6849b12a224a44d284ef23130ca439e47438e86268c402807b00f246227d4c74313461e3c402807b00f232ec7d488e5115e46227d4c07700f601e43af873f0e82260435f85f3116e265444a85c0997721943d14cb98f3e1d1482d48098cb619d23a1c8650f46219403b807b00ea1d0c48e86010bee180c8cb8981132a25d44d2917b0e06224c433849b09de1cd23a1c74312a201dc03d83951d1a2024401880d10ce413465c89950f2217043a0879e9973219403d80750bea25d48c6849b134a13bc38187348e87201403b807b0e8625243d587a90c0e1c0c4d29197123a464c8cc89950bea17142e18975197632e47d4918ca33301dc03d87910b7e224c44a886711d646343af89750bfe26028cbc07700f618042fb8603130226544ba917b231a46564338892a3270e5c49482b307091d0e432807700f601d43a1838f072224a448e86010bee180c4c0899512ea) (ReplayFast.packedGroup 6 0x4c546be5309a5264c2298ad293262a4c8498e930f00b60cf46a2532180b64c3c6b5531da61e10e4149931ca63f196433a531d80be016c6a8531b8eb21d542c35319803e005c7ef8126a62f248410c8954a62b16b42d085af130a047c48753138efa4b6a988c0b5015201847ce92cd0a514c3e21e8e20a61b12ac3d14e2188a2018402f82991e791a7621e806100be0a6471046998d3a1d5434c530b8bfe46a2982c06126094c262d685a10b2a2614983cd0b13214c16228843d1f054bf6030805b086a4bf42278d64a5fb113c97e530380ea00b404287cd0f9242144558277025d4c060ae8e06a5ff11ec365508786960c0c84352fd886a13c4949806100b64bf42d685a10b5e18e42ca8977132226144878d370bfe06048d452fd886a016c0308d7ca5f71bd404984c2a5f314e431752cd8eee4b32694c0b1003e3f7c0d94d0b8ef24b6a684c5f30f4533ee67c8d0b19ea06fc6844cf999f233ec0e18d2899f307140de8cf8a5ef018402d84351ac94bd62f2863ca4df1db4297926f0aa54bce3758672a5e30ca41df516fa2de0212977c6f30f454b86148829525c20ed478952ed8a5e153a975c36f0f1545a61e19168a5d3253418e898e9e0b018402f805b1a9a3c1414d8f22a5cf018402f805b086611346a652e5a5ca16342d0895aa5cb258c2c78988a5c70a3c1488d5ca5c3017402d8e6f1a8a057476952df80be017402d8d511cea057476c4df980be017402d92df1a3a059c6fc52df80be016c0b0815b1a194b7696e92df131216bc4ad52df8b3216744b152dd920e23f42ca8902a5b7018402e85370b0d4b664bf827b126524e649c827b13354b5e2ff90ce9317262c13d8934a5ab35ac0af8d20a5a709fc3f68136a5a302d4054852320b24b3e05a80a90a521bb429152c3a58640f2966c06100be1c2434e52cba59634c414b8d32a5970a641508ed4a5930b641974d0f9a1e0a6470f4f0780be01741b14d439e0e0a646a14f0f852a0a4478752c784e20cfa8e0c76f23814b16030805f218f196434d45738ed2431c2b952c391062282960c05f00ba0d6a95fc7c510b610dc204800700cd1b2636386c90d294af683183aca5771d6413152b9870e0b0a95bc5f703d54ad61e1842d08114ace01e80d500d94ac638986610d294abe1e584828fa31dec3d44197a0e20a12041c37b0592020c0cb8003001e1f42041c7ff0ffa208c3e782a7000a020a956c5b903354aae100830507491f4617a87d0a55307dc0788136a54f1504952c3d90eb54a8e17e827ea54303ec2bd8152a53f07f409b529d81aa01ba045d14101154a6e32592011f854a66072864ca143079c8b580f50371410627386c307b21212045c7650ec2022c4858c6a81171d943a387490ec21d2c3b3876321422edc63a898f16621d743d587a90c0e188430f86f70e3a1c4405e904116e631e42db898f070a0e1c15181930116308c7e48fd50a2b22d4449408b817a145404582bd011a1bd494c408b817a009414081b306c60d74113808b22d605dc0a6504198f20e347ee8c2325361bd456d904110754a6e28a8c790b6e410441d8adb011a4a668b89010a083064c0ca904114f142865988c75250618843d4871d0c3e263c05e824121414a5e0a68362a52b017405e41cb8b7a22340e552938ede1e1a948c709251f1ddc3d3528d8a6e4a2e3c0875aa20311848808464a51300fc03852878bfa193a942c36706814a0e3bd87aaa50314e432385d322b246f293dc39724f549fe0f381e5008a026293ec6590ce5471633a8673009e471293dc6e10102127e4688867093d49e608b8344a4ef1be432b86b8a4eb1bd404982eca4e70f9c1fb802a9e67012404e4f1d9e3a3cbc35a8f32a4e30fcc230526f90ee220c2ba526d8bda0414923526b8ed6195c46448338eee20ca74fc1010aa136ce74f8db7091e36ca74fc493092a3a7a7dac4f51f6949a619983bea4cf47dc31e52658a1a194a3d9c7b310fe153a931c5eb24a1498643f87b2a4bf11b47d6525d8c0612fa92dc6610e221b4a92cc9750c79495e3d082eca1c31df487052558bf246a2929c6fd113a1f6a6e0cdab1b760d2c6e05251a2fe233a4b4c5e50eba168c47588cf10fe25a2927c46d0b7549362d2924b8a621542924c6091d590d3e3b6834ea48f14bc2c98550a08b17b43b6812d0b2604142ba90450aa149163c991c2a4871e840f34ebb854a3aea41dc6db054a0e0c35d88b5107548ee152892992521aea1bfc793071e0dfa707c8d10f721cb26e6cdcd1c1d386671981c31bdd373691d8e1903863732920c8371061383e7078eb4a47f40041df50af90fe23747de4087805a019c85780869b8b07140de8dc4933b2674467523da386153a3c4c7730f11383e70781c51b8148ee0de81bf1b3548e60e18dd0a46f14fc31185d8a46b0c3412e8286a46742f4918c81d025d48be071922d04ae428c3bf830906661bac32c86730f461d6c1a0835f0ab2077c0b9522d86124882915c04901310dfe36d82a511ca40841bf522984c21d6a913cfad0b2e1824912c847114618f2911c07905ea1f6a910c257050d487e0558526a1ab4354239521d81ce149a90dc0e3076a0cba90cc4d3078e1a1420852178d0a103a90ac07b09a222aa6c2c6350c723612309c6330c25484e0718207017948462758424a41f0c1c16c920d84b20aea905c02723da))) (q (q (ReplayFast.packedGroup 6 0x15346ba83ff25ce3f7a01bc05b00c20174691815b020202c400f8e350fbe340c01b8d2b0366076c0e98189120246a4481403780b6018402e8d2302b6040471a87df1a0602a400b8037012e025437a87a300c2016c25884b51af610fc6ba410b80b6018402e8d2302b6040469b8189037a23da01bc05b00c20174691815b01da07dc09887e90fc21f7c68181010376042c01c80371aea35046a681891202240c30091a89a9b02a417381e183c21e8a3efc05b00c2017469180ed0fbe34ac0fb91131be51f7e01a805b00c2017469180ed00be3534058801f036606ec08587df0fce456c6b84e3580c201748de89790b12185c949897d0b5a261268bc05b00c2345c6bd844b1af937ce01a81c3021535fe01180170bf24caa68bcd1700b6018402e8d2303be04046f98d3702ae37cc02d806100ba348c6be81890ada166c2c78d7f121e240432187870eae15826f9c05b00c2017469186471afe15b46be4d638ce6356e3ac85649a2f016c0308d7d0b2a166c68ad2931341344e030805f0efa1a6a4a6cfdf04891ede375927c89fb1edc27e4939854a3ec219ac06100ba1d643aa858a83bf10a405a80a90046005c19a8d1703be24e44a684ab07fe17e4291494d80c2016c4a68d65088e3de24a6c43b085a358a49cc1df1a2e0cd4214806100b638c46b58f83262210c47bf41df9a2e0cd42ed89390c0e480421480b50152018402f8023003e005c0ef85f10bf617f42fc852507fe344c4a6812706e20d9c68a8d5b25224b644bf84071e79356e49c860724020cd42ed81df0be217ec2fc85fd0852008c00b83ff1a26007c4a6812706e20d9c68a833d00be016c297855110fe2374694897707be35e479b82911e2934a63b2905a9a2b25e44c38991126a25cc2988fbd07be1eec2a74d13803e005c689812706e24cc44bc85a71321344e030805b1a2634542238e349a2710ec2168d1283bf345c19a89390c0e480421480b50152017402d8523095617fc30181df129a4b746f9818906e609324a6c06100b6346471e84311c6d077e19a87a10852345c05a80a90a464b4469484a30962180c2ff84ab091a13bc2ed89390c0e480402e805b03be4c640aa837106da37cc6ad894d0ae234942188ea0929b26244bc8917132225344ba82190c8137ce21492e5266225e26adc06100be017402d80511afa3a8c79e8ef71be63e6476581ff0192134407893029a2f0cd449c860700c23e0468b912d03be3e7c6ad8f171e313e7e303912d03be4804214805b1f3e4b9421d84330ad610b44bc855d1aed3e7e02f8f9f086e3d0c19e82911e35077e05880a903be0604122512d803e005c32885fd0bf206040934335866a4c148968061087a3c64994844d052a3d92994c0611e320a547b35305a60a0cd421e845100c2017c7b382951e794c9679882951eb54c1602d930500be354419a82971ab94c16214933500c2016c34ec439088a35d219ac06100b60cd434e8d150872346234ec3350d39345e0308d17264a10ec21b8e429a2f018402d8d171a290cd649c8607240210a405a80a900c2017402d83351f024c146b28d211ad610b48978d630a524ccc7fc818f264234d27c0c06126523e0421d84371f113e067c1844d1f010cd619a89389b0b11242288f94866b181c21480610f460cd432692cf1b0a4cde21e912d80c2016c8134f9f8c0e480402e805b1a72360c69286370ae226226c2d3271ab7181c900806100ba016c69b8d7d1b0a348c2b68988866b1e8c05a80b3016202a40c083b50496192c896912f0dea0cd249ccd5b087a356c49c8061264d24e649c8d5b1f3e10a40308643266e112499a8f94a66f11446ad53358f464cce05a80a9095a1bac29253318b36163c4c2532f86260a547824f9f80c211447cf4d5b80c2016c6ad9026a65717ec1ff532980c2016c6b28d6b086635a26adc9392652018402e805b0c8e356c6b28d211ad634d40c7861d2641356e49c93291ab602a421480b50a4a190c6e153238dde1e8a6adc93926464ca4995806100b6356c996cf3b1af9356e19e851308723fdc02d80611a82017c6a680b301521bd4199828f1ab54cae25689391fee4ca6030805b1b0e10e46bf53118046005c255855d07fd4c2605980a9066d3c1e3bd8f06a5f3177c92552e78046005c37883fea5b710bc6b14939927210f4984929313424b9c21480b50152018402d92cd0a52409a79dc42f1af124e698492931342018402d89391e7625f42d38d7d08923e5279dc06100b63cec96d8d7c9e7724e421480b5016202a403092db1f3e3e542218f9d0a4617fc2af853725f124e6984932300c2016c49c84ef26223c6496d8f3aa62313bc94989a100c2016c4be85a71e763c6249cd3092526268449c897d0b4e10a494989a126224b9e352899a92734c24991929313420fe449c52dba6124a4c4d093230b66047c4834939885202d40548023002e148c1ff8f1925ce166c4c492db0f021df449c52e7885202d405485231e32018402d8f3b9afa3e0c78bc33d05223c5a78cc06100be3cf49738f3a9e2f3c642268f16a64f113c2288f9ca64b113c71d5323a646016c0308d1508a238f2991c43d26454c0e0df9302a64710e402d8d18a643057c2b789029a2f34642198d16a62b083c0c4530980b64c3c98493151a314c7642d908f203a42440048130a62b4c24987806100b6) (ReplayFast.packedGroup 6 0x139c39c53498a8e06bc2e9534789b612128e1d1c30aad4d163be8694a6870f442718484a683116c0218462a67302ac99c533fa0ae41e299ec7790eb54c9e05680af264d4cee24584db098526d610c89b4a67306cc057802709154cde00a896ea66b41441c153338172052a8fbc76523ed464e4239192a663038403745118a2202f2997c541005542ce859905aa6571dec3d74f9f89ce0c3c99347419f3e1cfc3a086bf265314542e04f9f91ca46b48268f9ea64f0b0c014848aa643168c2d38c00a633168c2d38c02a6271d643aa8580a6230fbc93e530f86be4c1610480f903654c0e0728528a5fb164492852fb8eee1a5297bc1b3070d4b9e286864a839f46640e752e581ce0cda91cc5a524714b762cb85ad17b94b6e10c8a8ea5a300ac967c5430eb5413e29888f5209e153a450d04d11414b160828784934b26942ab52bf8b46155a75cceb9031d22ce45d88b30d7d08de11b8fbca55b143c1f7845ea547080c05e47518ea20e0a8d6c78f23594a7610c8402a50f0c1c19b4913802a244a940c01512b1072610c81c8a4f7097418682c2a4ef1eb43d587771d4149ae3b787aaa4ab08645e6524d8b42168c2c68bf2a47316842c689e6a42f165c4ff520591b2201a8fcc78f07220cec297926aa3ef165c92841cb8bc6072a850c5fd2141020e17c8082a3b717bc93d507b83f241ea8d1c0cd257d20ee1c7883a8c27132c30948e983fe23a28b9c2ff22e51bee26b86faa2c7082c8b14f1581c63c526a6c3911a99361621e8d84a323177c926516783f64ab28aac5f9250112ce06d84b2a1bb135c90b50458a5e4112477c6ed21b90a9e17f82a691cf0344477461584021852016c02d11cd3cee2f98f3a8747082c1d1512d8c064bea895c6d724ed444e18891f8a0f317948ed506d8bee464281fc2072255202637588089eeb035c7ba48e380aa238a7f1c75d1fc540ee37291a2a04f04649424ffd807a4a722e5c20b0b951b16362903e9faf0c347eb4f9f8e9e17027c0c4ed061e02f27bfc4f50c753de611c92869e77069c6b44f3784ae0a1278cc3dd08bd3c5e184828a8fa71f4c000800d1c153c561da82489e23095c1444f058cb61b9433a4ecba40a1b324c4c3b5131110361e1840c9d73054488d81909d47036c04d4ea189ce0c3c363871e9cd309549514e3d8ef214fc31185809c6f188c8ea4e3590f21542533c5df0bda17ac5334e199c323b1a0efc1df24723ae2710c5f90ac137ce07380e30ca1371e3bf86590d2935fe35686a3181535c6813843d264d35b606a91669ad314e42e94d658416474a6a6c5e320d935063ad83cf1a6f19940154d2d8792445a695c25d20750f8e01d844107c5345e373866708f21b2a682c32f0dde0cda4c4c0e30486092c197833712fb17f499143598d321a541ac877d02a524261848286920f0be4069872b1ff9227e03b80f103ee41e2428c5930b32167c62d47e18fc225f42cb89788fc3168c2c889888873241c2d19293121d00de054801722aa025200ac037002a10f402e805b087234923e6c60303d51f2614a829b1cd112de3788fca894b177c298854e880b1ddc9624403a3ee19021d1c5cd036509f62a4875a83bf07140de8dc683a7214437e4015a61e005421c803680a30dc44c8401583be03b401b81010852017402d87c904fa34e40c481f1002a13242028403099e360c48489030262360498987e9096e24043e58d7907be00e447f81d3094a341200ac7c900b6077c080805d04fa062469c805f1aa200dc21480b5015201441d1842f1af212dc3f08d811a0a0f1c00a81c5091a23dc8b585228747016c0ef810100ba062401b84291b0610ac97e8d79120e35fc329427d806e4cdc3e4827d006e077c214889f07460db43e643a3806e02a40ef87c9113e10a405a852307464b3c3d14d0387663406320894d9152213244fc0ed016202a402d801f002e18c432392011b0e07fc26a85710fbe240c3f88233113e245c30885b7036634b40e185b91a0a360425280968f93016c01b87c91e751f3605a80b10152148c967894c8f9300dc21481df00b6055c69c933726663fe499980b501521f2213ec1df00b609f43e6815902b635aa3e6c03700ba016c690843b1d1d1f26986852284fb016c987827d25ee35a213ec03700b609f498792da84fb016c987805f1a9610a405a80a91a5612ac6808529225e0a5c6ac4015806a01d407681f103a6030c3e687c9210a0054455827d025d3406695848d03be016c98784290fc2340401a805d1a4203b468b8d351a0607c40e985690f9a42140984d17a61e00dc0ef810100ba016c3238d6b031a480468b4d2ba61e00dc0ef8101085202d4054805d00b6008c00b852307fe495468186471ad6063468bcd6d0ad6240a681c05b00ba4c3c690803703be04040c38d35264235aa3f0d333016a02a425785231afe1e8a3efc1ff0ae204c201bce21006d12de011801709423fb48de83fe89630c6c1c983b2874702c40548603096d076e99780611e0a0a44788403780c2016c0ef8d651a2e00dc6be41d3838a030c042410b90860e8a01bc05b00c210a405880a90046005c01b854b0b4215342d38d7507fe074c08581db0bf6092412283731341042e02d806100ba348c0ad81010162007c0c4810b1206241c69585890c2e06ca0edd2e70f45074e21480370a96008c00b806100b6)) (q (ReplayFast.packedGroup 6 0x25bca1d831b27e61bdc37c83311ed2302c7fd92faa84b43c4a0f896b182a1694949942515662b3c496821b08da13d49f98641275a228c56e8879116250f48958aeea84b16943af8791283e30f418c943106622e944aa846d09ea4fcc9d68bb9267a15042448f6a9ed311b427a8f68a1e31e4461e896b182a50946338c1b15ae2ebc7dc936120c211b4503833104360c548548cdf21e150e62a0933ca84b1e4461e929318822bd4a1c8bcca8371d7ca0d879117465094611541b8a621e44236943916062edc304941aa87b1df43ad852d0a8615042a88fe502020d12a1dc31b0726383a50acae1142a50c45de54398ebe50de1c988e5209a4f6c9fa51938bba464c2dd543586da427aa19ccdf28563382a18c39304364da69b4879ea85f1394243542d8a821d6aa15c4db090d50a637883870346507c9f986730cea0fa47f25427a09a16f2a12c3930c12086c93354238b1e16a450554218b2a16bc4ff541f8242507613a8344a8374e6c7d6437386e61e32463c8a9118d506629986092079505e236912aa82b0fdc33b541387ba19ea1b5d385070a4a0c82a836b0d8a15e499e54118bd630caa07c2570d3550362728484a0670f7c81954038cb2500aa05c70d0a121cd29a2d34528130c44142540784b24ee2a02c2650ced4cae32c867698631e444b58c15070e4e141c28193033e30c461e88eb112a23143038cbb2655500e20d9344a5fb1d9497e54018dd64c7a9b8c6eb0cf530569b88c14a7ff181c9fec7790f554fee24e82cd0d7d4fe6298846d0b420f7c278854f09322a5e433887c952b2a5437086d9152d2a5658d86db152940de81b905a98ff0e1c0cf81a318fd231629888c4a49b30d49268c831f9232529fbc1e503d2035c04c504f88da413a9fac5311f914e9600d802907fd31fe1c28d2b0ef64e1494187d1274a30c43158579061e2f3c38f4c4d8f221e3c63f4c318ef64a0c3e8870d0d8a18bc2bc875a982b30542f385dd1825305660a85e118992f3e32c91ea95cb2f3c2f38bde958f2b9436c86db158d2b9661886e115c94fbe35393eea7e7197c32e93d0a0db188c83653eba7d646a29f8c5a30b4e16ac4f553ef8d622f82592c7670ec62c929f6d02b0b01023e30186f1003a023c1fd933aa7d716942d48c04a7672cfc2d08b16975717942ef8c82971f2e3c5d552dd862a0eaa926cc830a62316a5c7c5ad171d2c8e59185a7161d46a650e89f30b42282247ec01511f93cee8d4924d25ba3cea95fc5e5257d413e2ef904ea75f1ab44f8522b804a15249d751a9a76648ac8d453e98bba314a9eed3dd27a14ece6218c5b0b362f7a915c5910b4e2faa8d4cc050b1e31ca79dcc4b0b2a2f9a4b5c60127be0fe41f583fd12d641840918341068a0dbc136838724564f440cf80a9049525ae9ef8f3b07fa0fcc1f583f90c02048c1a2826d24564f44107801512ae25ac4b1896f12be179c8d4846d244e256a79dc6010a723cec0d385d709ca4eca9f3d0ad0c12464a9b0c48709ca139c9b053df8c024f7a9f2c6570df21aea9f1c75d24a14f862ee863b114216fa9efc1230acd4f7605982bca7b7064c1c353d9860e036419953d789ea3e229eac5b10b2e16b44f353d38a6e4cf29e8c02b03460e1a9e6c38703464f329e7d3cf0b3e16cc5f553cf93d6166c50553cd870e4e140cf814ca79702bc31753c98c1231f2915c1eb03ca48ac0d180a9005547d603d91f4a78f08bc0f580d503114f1605d80af06654cce81584872666162a9e1c1e503d2035c12553c19f9242b461253bf993e0c6c57953bd8f221e3c64553bb8f221e3c59a4cb991be32e299dd33b09814ee618382bca70b1dec9c28362a6574cac3bd93b7870a1b143ad53b58eae0d7a7dac5e71f694ece1fc93b1879612129d7c65f0eb54eb630491931f5930f661e86d90db61b5c56653ab89ea13c45fd5399a7321b6c36b8af4a7534ea436c86db159d4ea657986e1187d046e300811b0acd4e9e11a83bca74b0d8c1ae836902994e8e14093a18d361a5c988c4eb083d1dd6378931086d71dd41c283871a56067c0d1836aa73f478445e53738f224dca9cec8b910920eca9cccc9f0dbe2bca61ed399187a1b84578539b9122221c81e53998dba1b7c5655397910e224293bd27707094e560e881b2a727052c2c541c98bd207229c8c5970b5a2fba9c7c12d1b590dae1b1835d06d605329c6c3090e6d4e2e9c585e10bba30d29c5cc830bce30b29c4c77f0cca1d6a9c3d3871906178c54353878bba17a454053859a560e129c1c39326d54e06295905aa6ff1df43ad537da6fa29b42f38a86a6fb17bc2f48c34a6f717cc29c804f009615929bcc3151fcd20f6377883c94e34de42ee85e314e14de662685e914dd4dde29893758a5e31b253ec5ed14f94d669ac848694fb177c2f28a7ca6e714c491e53718bbe17ac2f28c26a6cb17ec9b2536f8a321cea9b6c1ad1976174a823c67b0cea0fec82350b5a16a1cf29b5c21b08054da642790a8a47b1d7c91e536791021fdc0b853658a26192a9b1c12d11021fdc0b553618ede1e9a9afd35909094d76023809ca54b0f5c9525359817602bc9ac535b8a5a15429acc32f269529a6534935914c6179c53853598bd217bc60a4a698bd617942f68a68a6af011c04b535594ee17bc60e535384323f1a9a8c31305d54d3e26d864aa69b0864859534b89b6) (q (ReplayFast.packedGroup 6 0x30ce1a28c33067d2ece298852f1765467630d919ca32b08e42fe86529d3f509c4724c318bbe14bc3b6812d186215d40c9888503ca21e474f5181804244ae2fe87a2a1e343c42ef85e1183943c662985eb185943a60cf8386a1171c3c3d450618c3e1eb27dcc5310a66312a7b4c2bd0709145628a8fc89dcb0f742304eaf8eba47da69bd42f2665340682183be8b7f1ae428a85be99bf1df43ad8cc18cc634da65dd3890055205e43a8816811f165c0474adf8a662b7a644d08b070d32062a0866326fd31fe0c988c4989f1ab46384a0b8b5616445054adf8eda04b456f4c4d86ea0d02618c76d18612b7e3048ade986704641ba4c31825a2b7a614c70f208630669d380bc95bf2b7c2de4499a32a12625f5c0a7113618425ddc12d24dd2ed60c981e4880713d42014bada44a231259bc1591d092c0e3c8878f19112b8682a84ed24d52b7e9cb857495ab1394317451189ce4a9424545038a061442565c5150d712b160148548942b04042ab4a13a2a2109a502ce411d52055c77d49f987ba4bca4e2c029245525aea108bdd0b322792463d42317d6164c4f54021a30a00821b5c5af17cd023e3b2918080430dac04794290042008c9ee83848d7b02e4291436b86d60e1c0cf8dc303b20d14136838513860af21b5c96b118e1af41b589c50d5a324a4e2c6bd06d625ac4e286ad18b1271635e836b138a1ab464049c592d630541b586bd189a1ab44e249f58a823f924e2c75d187a30cc573943717811af64b586bd118f0e1c0cf83851a56270c15e802904c209641a281d1077a0ccc05788c6938702ec18788a68d7b0dac35e86ad0eba30f44b58c151912318c5788bc90f22168c1c98eaf18622d1a35ec36b0d5a1e3c1b5875d187a25ac60a86bd177a314457085a31d5e2cdc8138a148d7b1e3c1b5875d283e30f44b58c150d7a306c4c18fb908da4fcc472904d1f5a312499e852d27b63f2235ec78f06d61d7461e896b182a168c35e8acd17460e4c7578c3116391af61b585a312d6305423686bd13ea270c4e249f5a04e27d454c49c3a83e24ac9f98ab10436489c56d933d0a8615042448fe5070e0d140e88efa8d7b1af41b585a31386277c8138b0313eb0e1c3b3819322fe22449fa49c392d6305461e836b0f1e1d74a1b46bd86d6168c3c78783283e30f44b58c1502aa1af44a993f313864e149e6933d0af232ea4e1c15506ea506c7f4933c8d7b1d7461e896b182a50c21b5c96b06d61af41c392eb03260e1464b8c95190630d492682a308da224c45a8fd522561bdc5558c908d7b0dac4b592930d791ee6276862e8d7b313461e8c1515d2316c5e1875f0726239482693db24990dae4b58c1506d61af46458c29189e2b7c644906125d613d45098bbb0b4a086c68090a88d7b0daca0f8c3d12d6305435e9435070e4bac50b819f070a30b45718c531332323418c85a51a5613d49f987b9077a0c1c19982bd015e00a4463c8a70e3e1ddc3d5875b245615dc34d48a7a2ba221e31787ac8f73083c0e88641068a229c13687b9057a1cb418786f90f521ddc64346bd8f1e0daca0f8c3d12d630549498c2d15c6314c4cc8c8d177e13d43af93f3110e50ec50b86f70df2046464383450eee1a54136875b07a64f421b5cc3d12d6305435e836b286a0e1c9758a250326327c6328af3187e0c642d284f527ce31ec3bc915d0f561bdc303872d118e18ea1b5c791187a25ac1b58c9f18ca2bcc61f8bcb0ebe13d49df8393110e289408c834504ca47847e948878ebe16949c1436b8f2230f44b5836b20c20cc444389c315aa30645028bad063213d410d94311982337c67049c38f2230f43af89c309ea2b2c5d0943113f1270e3af8791187a27d44e1943d13b927d661e85a513ea2abc10d831d0c82229c3dc94330e5927d62d285310ebe1e449c18b0121d22ed430492c30c75221e6318af11792288c3af94308d7b507c61e896b182a27d463f9435070e064c1c282a31a564bac56286bd183a27f44bb8b1f0a624fcc4438779267a45743d5830f09da15dc34d871e910f30949e0860927351af6975838505460e1c0c99435283e11b427a86bd1412261456c93f30632221c2cc8c4b267a457429686f71f921cb43dc8892910f4eb49f093ff18951af6236853127ea22444498887116a44ac35e86f70f5245743d687770c0e28845a2903d18ed2b16620846d158a319c28a93f4958b1afc35e86570dee3274555c7770f5127d64b590f1273e27d456c8aab158a4d84830846d137a0cc410d831d1dca3da466fc0e5049602e429349f5a73e43c43c88c3d12d63054a1289f5176230741c9846d070e064c8f0874093eb1e4461e936120c227d44ec8331063211b427a8cdf287b50eca19c6f720a950969cf90f10f2225ac60a92931762307418d846d09ea2ec461e8331286650c29cfd0f1283e30f44b58c15284a4e7c9498ab3159e24b44e3846d27f213d49f9811915860d141c3826d063a064c9e893f5112622d43dc912b0e5a5104577539fa84a1d7c8788791187a25ac60a9293287a50fc5d289fd072604643cf8345105609949cf543fa83e30f423684f5287e25544f093f302320d141c3826d0632064c9e893f5112622d43dc912b0e5a2f1ca20c6f70eee105c34a543f8ebe1e4461e9436a87b43c4949896b182a1484a1e86af17b550f63af8791283e30f49fc84f51736) (ReplayFast.packedGroup 6 0x1e8425d4033888600cc03348db82ba468c21b901d11b600440018e0a927f0c9c19080bc8f1b17c4a5346a5809a40c409344bf8d4a1e3425f86530ca2176c2f885f90bfa181c30e8b35164e28dc59785330b2604142a88877209a16f40c98195070e2be2355c21320ad1a9635585190d491aae5a3929315291a9658986a5168e4a4c35546a596264a4c3528b488f1b1e344e6893f06e22d225a0c7770e3a1ea249fc93f1682315a8bcc31d1fcd40ce8b287ac8f1b1e345a4893f20662d0628c8b130d4b1a944198b40a0671e345a48c578d5a2d1a58dc5eb20652c0602683fe927f273449f91c1169124fe8a08b2f097e194c32885db0be217e42fe85fb0c0e2cd45938c57146e2c6c299893f10f2211c25285510b7a16ec0de8981891e3bf249fc765130112fe25f8b47127e2a563568b48927f52bc3c344bfa95e1eaca5794b3295e1ea49629141165e1d943ae861b166a4eec323861f0c4224fc387884b044e45e4120823d146e2c044e683950bc6167c92886d5097e4c8c54a54af8ede2d243bb8b41258a1a7c6e18b4690971c3442552c58c8a17c42fc8b270bfa28dca588b35127e1eac3d6926b0ec21ddc5a48b41258a2734115823d017a1c34a5754b38f0e2d22a58c7ab0f5a49ac3bb870f16922d04a57c69f168d1aae3558b48a0af178c29881050aa2415c6a654ad877252ae1859212a95309041de54a78c36193a990c2190bd218f262bcb270b222cba5f1d32117c616b462b54a5a94a327c36e8c3ea94b1b5c36c8c40a94738c46b581591d1d528617882ef06420b0aa4fc04300e15276a348332a65b3614996549b82924c6aa4cc1490b0e511c2c2549782760d82a4ac75701fd035606a8098a92719741f58672a9230314041548f8cf619d432e83fea6e7177c9b9548d8f02161aa45c75506bd5226347875aa90f08e48b554858cae2f1a404c6eb0cb647144044ae595ca17942f58bd2a907136c29152398efe1a6a584cb09247152062f38eaea8ff197c1358674a8fb080c0dc547b8cbe374aa16c78128590c8e17782f106460b0a4b1d281002a168c4b14f4d9e8e3d341d48edca8f30d5c3ad54778e0e51a439c42d1854a0b42a3ac6a7172d2fb63538bec858f0b1c1d553ad8bba4eb2a39c3eb0a761592a38c7010d992e8637086db1741514612c9450a59f1df4967543199c650c2404d443101137866f08c5b0bce30726f0c5e50bd630d26e9c6eb0ce90b3e1678f4b1bce0b3478942cf9ba60b1c1678de09ba7374c1648f0ca8df02a4059832ea36f1e4c15291b6a71306949c4546d860e0afaa35c53f2515517605d945ca8d30c1c18586cca8cf471481d5465860e0aea35ec0ab0d79518e104814ca8c34fbc2d185a728bf1a9c5ff481b816e206aa2ec0af065d516e12c82c0a8b3082407c814aa8af148c39c522598da489463d4f3f9e7e360414a8f6aa8ab0f2c015543f87964d2c2414b6da87e2d742d38b6ca87f168ca1f5453891219741e58678a8a302ec15d530182c638749808d18a89f04c4a26c0091155512e19482f082c7512c69281631cc9512e0ab81591a710aa635a82a8a8930f5c2414b238ebe3f4a584cb230b5a2c22992d28b13eb4fcc4fa52dd87264b7285dd3251ad542de07790bb216e45caa23c4e90841511610680fea887196c375903b0da20964a1b54418bca0dfa9e0c4812075406e2fb8547034a406ca0685d6a03717dc9e085d3090a069480d53759f724dd462954278342174a584cb09161e168c58b53d58e7a509c39b4f219e4238ca787cfe502260d02457c8af0d7535666ac8d3f1e1e3c0a9e7d3d5279d50fe2d68b56a87b03ec3ad54378da21c1c15d54338cea197432f83452163044c0154ab79576168c55b4049809242c2a14c0b90841508e29f93c09ab3508c6ac542789c2148a794c4df0a45357e6af8f290542354a6afc2970532357aa12c311050d4fae9f589e50b622f7a9f5c5ab0b4627aa8d4c7490a9d0dae9f591a906d6316a9fcc6d927f1508e14d828f1a95276e1cc838d046d088e0d0822303c927664ec89daa8430674087822303c5506e0ce81e2a7e71e0496741158c023ecc01581150ac14f9e13882f0a4bb024c92e5239a7662caa5c7cb8f17362ec42d08bc2971f2e3c2d385a317293c8674c81591ae525ae91c896a9ab33c847878d588fa701643e953e1809a453a9eec0f70eb54f6e05780b904951dc63b8869a932b180c4ca5385a70a3c8414c8d58a2bf180c8af53cd9afe30243538c10a78317dc2e853bf8d4e266a9cfc6a7129d4e6e49d86a712854e5e11380bd011242829c4c5470ba54e1614b82a11a95498e3ae859124c52b4627b93ab17a1276e5688bb093b327642c889d90b56276a999c545090944ee2748462a023167c50349d9974e167c4ec45a9a66644ec2d4859317e511d623a9010a2e3319c513859318f92b465dc859313c112fe25f8475a2e211d480b49ff8b4e16cc4ff49bf95a216442d589be95a32b442cf89bc988f311c2d3859117dd311e5f1859b188d4e0e29885df1d3d4d863be8696a68347940c45333989628242ce8be6a27727cc2c78a109723462c1c24aff95b22b742c989c68b03161c89d858093af2e4457f812d13ad4b0e231934120f949be00a8924a49b192c329861f044d48ae1e48422a44f1464231522588da3092635c5310a5e31aa8fbc12d1d1d))))) (q (q (q (ReplayFast.packedGroup 6 0x560e436886108e113ee24784faab03082c07f557f840a080c07f529d85fe432a681c3950bd2340a781c1ad070d352e1ca929c897b216425e8011081134fe6a58299052634fa6a5cf03053e352a115c22b0ca119263248faa99ff08ac3264cfdaafe33fc14b8cfcaaff0a641508dd6aac3082c2e281b49a7b3434687cecf053234ba686c29f052634c24d1c531134616ea457cd0f115e0a5c6864d3baafe558469d957f2ac234f2abfc29d053e0a4c6a44d3b852e34eaa34c6e328d21c1c39b557d87260e54516557b808601baabcc0df00e555de10c8d4caaeb14dc9bf557388a619caab8c5fd046646ba7a3c2a51e8d498e3b292628807179c201556f8a5e16442a8556d871e0a9418d909caad714c4ab4c1050aa1412e7de904b1f61384e37591d883bf077c7095567884e116aab2c5f923614c2e08f930a959711b436c8acb0b75387e17f89cc915f0a641508e1e904b0b4415288af1049391636f8e44aac740847d8556185320a8414f8f00a73b17a41c8879304324e72aafd227049137260e18dc8a53b17a494e555da11e102a041c1bf010554be3bb86612a5d411e3789046aab71bc43394d5b8bfe0fe46ad8b34a9ef1e3c36c85ef117145de013854522ee53dc2e8555994ee17945435557805606bc1c3555585de554e06c809684d7197c1358b34aaa30e5c2f488b8aa9f40b41df554d943a13d44fe520981ba482241ec83d0041306649f8c18aa9708e432644af895e45d28b7c0c7057e124c8b755498c56451aaa3c7e11321551628f8fd4aa8731542d88a02aa83168c2d58a18aa7f168c2d58a1aaa7b52ac39a53298a3a1cf27eac23d0ca51d3e3bf83628b7f16fc2368fd50e9e4ca22dfc6d908da17842df553ba69e3c5c39b4ae186de2b82a56c203070d2b86570926b295a4152a9cc5cb276d52b6a5683baaa6f1c443665351871a0e647d883ab05464d42a9ac3992a671e4c1c68fe6aa630f5c2e4848a85a30e3c168552f8e221a52a96c045013954ae3798271263d54a63798674aa4f17fc1fc855eaa4b4fcc01554ab89da52aaa91c7790c5a1eaaa90c20b070d547e3bb87110d2d494613d925081ab17c42fe81b2807b00f406a551d808e471a927c533249d382e3308e0aaa371bc433d551981ea03dc2e955178a6e157a6ddc1c5037a36eaa8acc771442164c630406b81c201aaa89c1f301a21f72a88c71f09da1eaaa87c30f0585469e3b5827b234d543626e8424a13b3ec41cc909ca5334a643254f9b8ebe17b445c4f419f363ce433f8f409f371a0c3408f9a9c1b38346c94e15803a01ba709cda51c2606fc70e4e0d9c1a06fc70a550b8062019aa84c2951ce94b5696a816902ba3a3aa53d4a702d2057474254a7aa12347a68dcd1b02d2529aa84c15f1ab9346e6a2815f1a35541e145828706aa41c2a82d2290575540e27292ae9c9f07cc72755018f4612b489780e70a4934b62298d2ca9ff0f1c267840aa9fb02ac05c8524a9f703ec0a953b189b64ec2a7cc33b070153de10581b0a9eb08340a854f380f201dc6de50d793fa30940968b1e9ee707c486b812e9e5b3cb41a58f7293672a0c4d9821b1499087e068821ea9e309741868284a9df3cdc02080ad20f953b69e1820503c9518e07c9462a9d7138c1e88426a9d30d940258340a23f10cc88f54d1a9a2175c2e9867707965032a5ac6e529691bfe26c86fea9cf1bbc17554e58be2186c2e954e382ee5386079814ea69f0c4414546198c324d3c2e854df870a420c1dc54dd8b5617b49f154db8be638da8dfc609237d1eee3dd8d2889f7131c27d54d98bd2499aa6bc02b02220d02a6ac84f07612b36a6a94d7159e1ab44198acca9af43dca6acac90d4e4a4c567417386ce1dec84f94c729964174025835f02e60eeaa69c11f0ac553463ac85d30bae0f64a064ad389ca120a4e0c123237926f656989c10b4626f257fcad915d216944e34ad38b6216ac56949bf937e2bfaa67c119278d4d2e9a587050d95533624085d0a9970d941a054c9872222e2a63c365067d4fb680b93eca98b013ca2a51a586ce4692828c62328452a5e82885bc919b17ac2c688cd152e4bb2a61c05d070e03e401554c1856e0ab401054bf840606c2a5ed071051152ee24783e2a973109c509802906aa0a22a5bc4c90ade4ad215fc4cf078e1022130c2bf0576098436543a381f20e8a887c1ff221d52d632d86cca9670da496054b18e061cdaa57c7030d9935a62f98d68a94f0574737547f9e620d2c7bb54718c0e18f277bc06100ba39942b88ef6a77f1f1403353bb89de118a9c4c76f12a945ce2f292ed22e619029c0c06100ba162449a453581da14d42ba531d802a256a7bfc5e71efd42b60ca90aca58b250427a8930a4a30cec1a6520b87e64bca8e7c5e50b464e0268ac77900c2017429f86230b15341e02e805b1a0d266e4cd8d149a0f0a64683499b93364efa8d3c33b07320d328d1c7032075267e37783290e6d266e966840513351dc632c806100be1dc24cdc99f0d46266a432c6e910c945ce1ee915f89de117a843c3f324f926862b487e1130a16344d050818d2250920e4c39503913e7e0fc91729c171b8ca384a7d8126457a538ca7d14e1315e3638f9e966b1bc48d34b2f8bee4e22593c6f328fd2be62f991ce952b00a49054a3780ae421a4e6c05521010e7e0f9839e897b015498e44bb897a) (ReplayFast.packedGroup 6 0x44966c795c519e91f5e6c587b1ab8a363c25ec15f1b4900ee05580b70076362c25e87d70f620a1400d8e0ba7e241f23d8c03b09f512f601d8d8b015602dc0aa84bd19ea41f400d93b1050912f601d8d8b016e3664aeb83531e6d00ee01d8e0b19ea576c3eb424f8fe2217c207403b815602dc142801b04ae00ec0aa907d2bae33d201dd4f11b2a01e405b828500360a2c02a80ab0fae57140378d8f085200ec34884571b5236946d18d9b0602133439180d10c7244f4a89403b816e0a1400d80ab0fae01bc21495c51b1e53c46ca807903da367c8928da50ade00ec6d180d1099256c425e403b816e0a1400d80ab1b4a15bc145868f00de10a4a788d9500f2095c6c8824f0cfa01547f88d9d078600ec20688570f6247c4955c20b0f55449605b828504be4bec1454e0b9c1602ac14081292b8e365c14e8d991b2201041b3907c9c1702ac05b9221050e0a2c6c8801b20fa0a746cc8d9706d2449419747f98666365a3ebccf503da02ac05b95e3053e0a846d38d911b32365c79b922106a60d241aa8d8b1b361f5c6c78203076a486c6c691f1066e0b6483f8e0b1b2a1fa43f7837b0ff2210c8b3819b255636842db85111b51578e10682071b161f5c6c755c39b4a02ac05b81552bb633d4ae28d8f20fa057c00d8d8b1b32570c6c983530509570eaed8cf502aa02ac83e80412b85578644d885aabb748cc6c78205240d48ce0b48da4a3e715c420748db801a3654208867d24691f5e67a80c91b3607b405b80b10fae36a4aee829f1b22366412b8f37245a576c1aa83490cfa1a246cf875b087a236c6d3820b1b1a47c447992330fe240746ce885f0f8a47bc0338547000e234c2058da3099e47caaefc56d1b495776adf8d968faf33d43eb944d8542365a3ebccf501921f5c6c6820b1b4e1364aec8d9b03da02dc0588053053e36446cc82571e6e236c916834906aa367c345875b01fa47bc6ce90bd246651343e055db816e1a4491048db819207b405580b7087a15c426a87d311b60c1417c82ff1b4636a46cb8d950e623fce16c83328faf576467a8ff31b3e135caed87d69fe733d47f995db84ae575a7f9c0f12bb233d43eb84cd09a6368c6d095d707a207b405c80b7016233d479b8349246636740278ff308a6515434593f3083d1f5e078807703da02dc3eb55d9860a366aaebc29f1b2157561a48284aba7362cae8c56f1b49573e2758426ab9b0974a7893b12b8d572e17c83051b2e36a407384e121a557262728da6ab8f571406f8309050e572483e818b01be41f418495c7050d572602080432655571e1b48833066d57166cc90df06893fbe22b8e151fdd570e1498d90a4470a5c6cb50cb9b260a4c8658d908dfb19f41868d950612365c1888da900aa0bcc911889d0e4a1bf2929c30d1b2a01e41848d97062236a402a82f301a613343939252a5a707f402a834b0016424484a8819001e09fa005c00900164b4a954c2f30612364c6cd8255069609fc3f692a8ab8336a405d80ad099a135c26c84d31b46367c6d38da1083a106cae086611c163b2c30b8528ab83188c81555b185fe366a416c0df19ea039c6d180ab098e132426584cd1b42367c6d38da90afe53acad8882ca187132c86155bf854233d2adec34b1b35513e437886b210a513aaddc05b01be02f21d1d16b074556e61bb81bb036156de0f982f9115556d603c82ff212105e60bc95b502f636620bcc17927e256d667a819106a656ce14c8d92ab630a446cc83531b2547be1e791ee89f736641a98d8a8857034c215886f0e5613ea876c20d029910062b58da48183097412b8da30992016416284011b1e034489282ef0f4207ac12e8d9500f2093c0128d9b070a0eec87682ff03621f540608d8cab5f13346d4512584ba095c17480df06124492ad6d00b1b2156ae06f900b853a365a200c0dd080213bc805845b00e606146cc500b8086402c6cc55a981a61cac27f55a788663692ad2c30f09ce1b1c7508485090e00a42e39323057943b60f981fd03f2363c6c58d8d06a643b29d8c3531b314a8614c829f1b263cdc6c8413f827e0d7a865d0df1b31128625093b0908b1734815482da5421a1a37dd2351b290c7e14d8d9083a70bec39380d30992016421a82a1053a33d46cc8d9121be363c6cd81f303a647a41e0800d078e1f7448390cb1b42211431b848d0df6369c359940c83a7074c416829d1b220a8467a8d9921be363c14b8d931b3607cc39380d305f60c7c16284c900b22174847889d21221bec03c86b31a563652416c2a1053a33d46cc8d9121be363c1d48d9a83a719fc17d87270992074c41655a382fa568667a843b1b49567e0f98d9aab3b0a4c6c891311b314fc60be8d98a7d71a141e184d70821022604481ea96f302f4425914709be1ce22d9c5b31af210dc7cb45b3885610c46c145ad8f1e2de21b5c36b27d64fc42d985ad1401566e19f83410096049aacccb710b4a2e02acbc3a91dc1565673186331ccd564e7758d3502c2396aac8c16102ce05a46fb50978192425a57fc4a70f4526f64de8afea84f17dca134b798f221e4c5bc4de59bca38fc24a8da29bcb125c2478da09bbb377417f8de4ab1f057409a508189d642043488029084d56360f8856f0269562e2648639086613faac4c01d0841387e03c8e1eab0f187c8a340c1903e0a9a043c0c1010d561624784fb0d6a)) (q (ReplayFast.packedGroup 6 0x10046d38da3218a038430acd970c270a5467a44d98d861e943ad4401899623b2155c01f001e02fc0a080bd09c2368a09ec0f91b1a21b46c9801f001e36a409e80bf028202f46d184dd09be136c6cf8da71b4216e420082aa89a71acc95c8d9485574864af08614827b36a407c8d8d03f221b46c9805700ee0bcc3ea84d3014e424444d908f055615a409e84d91b3e4fac86e8d9d0852527cad044d98ad203e46c681f9004e007c007857f1b4e369430a86130b6e16e46d18da1229a140c7fd42ab81f2363403b82f303f221b46c9805709a61f6c44e87b509b2369c340886d1b2603e41798025001e1bfc35992b91b2a39a41a482ab02a113662698027228a367c6cc886d1b261a1402b80f91b1a01dc17981f921221f0c84784d929ea05540be95a3111633d226cc86d1b261a1402b80f91b1a01dc17981f90fb61ed407d802506920d5c734875b1b2a196c95c44d381f2136426b84d31b4e367c6d0902f29d51f563bb8a36855703e46c681f910da364c02b807705e603ac01380252572365412a837b0faa0a9c1558d99058a1ad40be8da119ea208405387fd052a066c6cb85b709160db4a2e4a379b5203e46c681f910da364c02b807701f60bcc0758027004a1d6c33092b91b2a09541bd87d505561ad46d08821014e1ff40cd85b7202e1eba410c0f9004e007c00784c509b2133426b84851b4e368c6cf8503205e445a3eac07705e603ac410881f0ffa1f540cd84d709a616dc6cf902b1b4121b69d8886c8d271a2c349875a91db368c07387c781c25772179d5d91b521f1c388913105e6234e01282869133009c01291130d221b0c9f995ce90db009414247c78f8e57646d442bf826e407c15f47c785e600943e382c32b6236523e3c2f3226200943e3828710c31a24a4447c781fa0e1a319c7a70eaa1b2a307ccf5089a18ccadf8d970282183ca858d91053248b46c9460f899605043e087c7113221d427c848d1ff616dc30743c5899a13bc6d08de50c221ad41e295828d2f1dfc14086968df707f46cd4011899a135c6d188e11b3d000e0fe80550282057400188610f821f0c42a87e72b1e04bc2b4800900221c9c6d490811b3e132446995b50cfa1bea430c14110a7113c033400383fa01540a08001000e000c018812f1b221fc4842922d10be19f44698d9f0d2236a4393c4cd060a4242380d5bb08bd15f642f8d9d085218e40a0800f0a02367c02c84c92b160f0ca5b92b5223e1c84393840b1b1615a42b5848d1b5219f46d390411d4236546cd807903e60ea4adb880f044205540a694f51b3203eca3c4501885218e42808da7099656a2280c3d1085218e40a0872b2b521404266848d1b5241047fd85c90afa1a1cae7457d8afa1d6a308c14109de36846f284c709f111c6275800f08b30c2cadd440d861642621f1c0c902d2019a154c30105510bf617e8d9701c21f64181c29d1b210bf626f80e1001e434c0368d9285f70bec1e88da1079236741e082fd1b4612ec6f284c71b4611040a095c51b1e369431c8bd309f221bc42983e31b2240046cb872b17b244f432942fd85f6038470a42fb89d257146c79447083e15a42bf8da51b1601b46c986911b52028c0f682fd1b4507b626681ec8147003c17982fb01450bf600780e10fb2434cad641ed83e201540a086390e46112ca2784fe814756ec6cb406d85260a5c6c890011b2d00ee3da8e68801f576c67a800f085210346d180ab1b4a55ec21f8d9c801f369401d8d93081a368c00784cb1b4e366c1068d8b0696081c6c7820b23e211646cf84c71b420f442668da9028218e40af915b1ee61fc423888750e42140424693431ff61c0431295ce801f366c2068da3028201b405182fd1b1e00ec6c9805703da0c0c0538815001e362c1068da70c6e430c39084712b860882238c0ab016e0e9c1d483371b2d003e01d8d9300ae10346d18141014607b4181909110320d2c13f800f097a2732051c40d1b46050401d8d9300ee028c6c682090416362c6cd8da72bbe4b4a17ec03b1b26432c17bc29919e9050606680d1224901b633e84591b3e10346d195db19ea57146c7806d08aa36746d2863911da11646cf840d1b4600ec6c9805703da0504a7585692a26029c455889b10d613e42468ffb0b6e18943088da6828310346d1803b1b26015c0f680b71b4237941e284f910de21b4435885310c222aca5d847105fa0bdc6c886b31b2a365c12c82d9057901b6ae28d8f08b2367c01d8d93017202ac2108425239600742b48da100da01ec0aa81411b1628dc6cd5513807644c6a898d9291db01ec6d0952329d5222e0338007081511662068da3099211646c582091b1a01dc0f6803b1b26015c1028d8f01a2366c18180a7113608346d38da50ad6184a22cc4591b4916d63418d9288b310346d184c90076364c2b784591b1e432c1018cf51b1a366c06688ec88b315bc2068da308661324068863902be11643f8885f10ea222c207958b0d3e16d2206c03b1b2602acaed8cf52b8a363caf38d97052636646c887d92262369422b840d1b16367c42d901d08b3057c01d8d932b7a5632206d5db19ea00ec6c9842908ae11646d28d9f1b3a1a0c206856b0ade578c6d355e78076579614b8d92abc708346c555db807656caa89c3031b3542761c6909ca7e319843638696a5f756f46c5513d8f421cf2067c0cf0196) (q (ReplayFast.packedGroup 6 0x7c0078da3183e137c6c780bd03e2038467a815d2ba2002c6d380131b1a00146cf813d1b160bcc07588590fa601ec2188da11b3a17347f6400d803e003c05f8141017a137c6d1400b8016364c012819b001a033c6cb8309026619f4143400d9b3609440028d9f01d604f46c5819b221e1fc442f90850016364c0ff857100aa0bcc01290952b6a00346ca8411061a19f414682a78ef60d7a128c0051b3e03ac09e8d8b0336443c3f8885f210a002c6c981ff0ae201541798251212a56d446d42518026363407e80cf1b2e0c24a83867d0265066e0058d930ffe365c0678349027a362c0ff802505121bf4142400b827a362cade82971b2e00146cf819b1b521a14128813d1b1607fc2b882f301d604cc005909484a300146cf813d1b1603ac1838d951b360d2c3f6910e83370a5c6cb813d1b1607fc0028d9f0ae20bcc075830b0556066c052c0131b1a009c012807900f636540528da0833756f484a40a7897a2162052c4e70d8e0b0c0d7848a8027029c0098da9014a364c09e8d8b03ee01dc0028d9f05e603ac00f800f06160aac0cd80bd2b76038c0738cf51b1e368c0ae84c92b7a27320cdc0131b5204f46c581f700ee00146cf805505e6131427384ed09c21f746d08da71b46217c1e385712b4e1022053c13d1b1602946c995bd1b2e066c06780a51b26029c0028d9f003e003c26284c9017a368c07086128337033c0098da9014a364c09e8d8b03ee00146cf80eb004e02ec1878d9b1b2a0d2c1bd82a7014e066c26785b71b421c642454013814a364c09e8d8b04a2365c067801284a309440028d9f014a364c342813d1b160c1c6ca95d1255109460028d9f014a364c342813d1b160944ade813284a304f46c580a51b26004eade80051b3e135c09e8d8b03ee0bcc03b80550fba217c3ed87b5014a364c34280eb139a09fc14b801304a2365c2058d91085201948008cf4826700146cf813d1b1603ac00f800f017e050405e8da309be136c6d388e91b41029601280a50266033c4848d9682670294099802508e6029a099c0051b3e007c00784c509ae13542648da91b4e368c18890c50f8e02f2053c0051b3e04f46c5807703ee03ac17995d1212902966cd8193000a367c09e801f001e029418880a7098a132447680bc814f04f40028193014a0c44155867d1b1607dc03b8d9f00aa0bcc075801f001e1f6c3ee80a71086217c80e87d5221e369c27680bd11da10d420583c71b423e7c1d28d9506ee1b1c93d40a5a92a1a543ac80fe800b001409e8d8b0266029467a800506920094851944c814b029433e8005069204f46c580252b8a363c0f88d9b0696364c17d828508ae494c6d142fb88a604f4013801905f601bc057841f2046150c2c24453827a1f5a0f6c13d1b16003c30840a5827a362c07580270afa109c210856903da368c22b8cf5240e140405280a102622074229450183da368c2be8005027a362c00785011b2e18460738d9b21a60d2c6c94501804e15f421081ed1b46115c67a813d1b16033c37d87c283db04f46c586fb004e15f4213813d03da33d490381410ad2362c17980eb0f8647d46d088452b6507b6013857d084e369421084290ad204f46c582f301d6571422a87b11b1e36740f8863903da04c46d487f108e221d46cb85010c211f0e013857d084210a42138569027a362c17980eb0f8604c442c901d00024efa3e1c13d240d15f60028349027a362c01280bb051a04ceade8d92800b04f46c582f301d6001426284e909c613746d38da11b4607fc03d81412bbe4252002c0190afa00146d18133266233d2099d44d000a368c013857d0842107c00f800f0f86039c470840d21065702002c0270afa108433e841f027a362c17981411046369c6d2885319ea0a840999207089a365c3f7901d10421ed43e28d9300ce001413f4853ab8a0bec0af8d8e90470504013857d084219f420f85430ad204f46c582f301d607fc265909500161a4c6c9457d8afa33d44118d9310425132229c453240e42f46ce4845827a13342658da91b4e2264422953101fd2086012800f0f860c24410482385ee15f641187f110ea10a4ae2845708aa363c6d18d9d1b4a18e4308857d1b2e1f0c23895ae9047208c6cd4133827a362c0758569240e04ca411c13d1b1603ac0fe812f0f62481c67a47c3827a362c02a82f301d6009c411830b06120c1c6d48d931b3636540fe80790f8642440a08da310a61a0473487b508ae1fbc67a920722b5214e20f84210ad219f494f87ed8fda39a2411c13d1b160bcc075801f001e02f447095bb017e038c6d18cf51b1e05740f8812f139a407400087c510a520860088da90d220a1a3ffc3090fab0094aea47c3a10a206409b91091cd1134e84a847386920a22153c7ff1086208c12a834b054e0c5487d413d827a11cc6cb83091b26567417b4473ab7e04f405680191c151006330951e827b366c4368d9300ae03e46c6807705e603ac01281f9027a0aac20087fd0f86131427584ed09ce1f746cf8da71b42218c2dc9167078e0dec26984728f8721b437fcd930d87003c14b82991b2e56ec67a46b38e224ae2200c13d055603e46c681f910da364c02b807701f60bcc00f800f014e131405e84011b4e1acc26484c71b3e36842bf868729d51ace09e80f91b1a07e403b82f310da364c02b82ab014e007c00784c5017a) (ReplayFast.packedGroup 6 0x223c12b835506a6131401d91ef1b3a04d46cf916902aa029c4c48d8e826b13a43d740c1801e0c2c05e871b0147010c67a8299053e364c9168d9080db36746c8805784ae47ba021c00f00b6015c6d480c10cfa04d40368d970616010c38580bc80db04d402b8da900b6003c0518da309c201b2051c135018219f40518d9f00ae36a402d800f099210d4af28311017a139c09b8da110de0f1caae4135818219f40518d9f00ae36a402d800501be03846cb8da3099210d409a8d930d1e0a746c8804104ae00ac43091ef07820f5c6ce840b1b42423c21540cf85f2366a060c0c11b26033c09ac0ad015e1b0a067c0a31b3e03046c9868300ae36a4ae28d8f00b6003c06795e51b2e0034185819b1b4602f46d084c9086a13b41e38da708163ffc47340cf8146367c0608d930d061c8491180438146367c02b8da92b8a363c02d800f001a0c2c0cd83371b4602f46d083a70282132421a84ed078e369c20581f50c6e216c847881510de088427c8155220e010c83e40c18146367c02b8da92b8a363c02d800f062248d4a1292212b3e365400d8d912b5602f483e806f09c205542148da30182033c390872b0ff1033eae28d8f00ae36a42708da309da369c31b8141098a01e40518d9f00b213fc861887105ea20546cb8221074e5172051c0571b5211c46cb8303019e015c6d484711b2e028c05692212bc9033e02b8da908e2365c34895e48147015c6d484711b2e13ac02d800f00db02f418895e480af016c00280570cfa1a0433f8d931b3e48d46ca806d1b4605042668723019e36440208257244200ac05683c107920f440518d9d1b4210a4ac240cfab56015c33e867f1b3e01b46d186811b2648d46ca95c51b1e003c051842908aa36746d28639078a138c869900a814701bc8f3958880db03847f7405780da368c02b8d9f09ae3fc46ce842f0786102c42e87b50146033c6c98135052e365cace92fa826b038402d800f1cd20a5c1498d951b2e3644841830705b2142419940cf827a1d0c02b8d9f09ae01b46d18ff11b3a10bc1e1840b10be0164ae28d8f246a3654180959f0fba033c6cb922d026904f602b8d9f09ae01b46d18ff11b3a10bc1e1840b211e016437b95c51b1e016c002800f0d3204f402082570056198c34a83590efe362c44794f103e2365c6ca8d9b019e56d209ec6f700ae1a646c881352b9a402a09ac06d1b463fc46c880a300ae367c26b8d9d085e0f0c2058857103e03840078d952b5a094c869830909b614246d08333058a0aa2051c06d1b46015c6cf8ff11b3a10bc6d284d70786102c42d889b2b8a363c17e8da703ea15ac8a4406d9b4a01b43a180571b3e10d4391814109ae0164ae28d8f2b1621bc43a908f0816103c1e385690ad615bc6d08da71b1604f427280a30fb901b602b8d9f03a6365c06f84350e46050426b86f72b8a363c007869921a63694ac5886f211e102c20783c70ad657246d0405780ae02bc0368d97026a1064800957b265504d602b84dd1b461c8cae28d8f09d2369c31b81350ca2323a09ac05709ba1bac37b873480db015c18980af01760a5c14e8d931b2204d420c87d880af016c00280571b2e0a5c14e8d931b223664020825700560f4c1ea86930eb60a243c094b880af028cae28d8f00b6003c06f908321a636546c9807904aa56746cd805700da362c0f984570696368c13f814110321c9a0f6c4350992088440b95a88337139c22c413d9b1e003c0fa81ef1b4e363427283a30b9a18ba09bd5c51b1e13242768da72b4e18dcad441359b2e0a1c12b83028267003c274944d014a434a053c15d09f5029678b80e31b1e039c6d180039b320d241a98d8b0006366a050c03107c6363c14d80e31b2d027e32d867880c714942fd85288077033c6cb81411b46003c03180a511c2367c6c595d1019e365c0a08da3001e018c052803b1b4e431426f805f0dfd00ee9038d8b019e365c0a08da3001e018c05288e11b3e10f4050809f014e00ec8f9805f0b69029e42d901d026a0d2495040a599ea033c6cb83092b6500ee00780bf0282368c0678d97081a36a447080bd1b3e136c01d83c71b4100ee21e91e8802707d490a400d81ce1032005c00b00be364c05984c50d85002e00795dd06164312002c027000a367c0098d8d01fa002c26284d709aa133c6d48da71b42173426c848a801704dc6d481331b26002c6d3801f001a363cae294ab0c29003601d81371b5202940058da7001a094409e8d8b05e603ac0f880a6826f00ec0058da704a204f46c581331b26003417980050336367a01dc2510266364c0028d9f027a362c179803b051a066c6d4403b817609440998d93000a367c09e8d8b01d6027c0a080cf1b46365c0f6830b060e04dc6d48d950fde1a1401d428d84a204cc6c9813d1b160bcc075830f1b3636540fe834b21b5066e34292d31b3504ce099819b0612365c067813d1b16366c0fe86fc833704f46c580051b3e574409983091b2e033c09e8d8b1b3607f41868d9500f20bcc075802509a504ce0058da70026363407e813d1b160bcc0758025001a09440998da910c2029414683490df64252099c251026600146cf813d1b1603ac012819b19ea10dc469867d081e216c80e828506924a7c6cd4251800a367c09e95d2833700146cf813d004a0a14ae381d31b2d04ce0058da7001a00146cf813d1b16)))) (q (q (ReplayFast.packedGroup 6 0x442c23147c78a72417a3e1c28104c50d3e19d834e8f7f1d7c4ce47b5a9f6446c2b047b18ef64c3c1c3479b8bc6065474f45bd8a62492c2de810117691d0e1ee8a1485531d7c154472f8bfa552a393c39522f107ce0f98f9c8e174a64292864a8e0f1a8c52e46ff8ca63fc40c446fd8efa161a37dc36729ae04741a04633817a189c38b879b0f4218ca312c625284d1b4e1cb80810bde3f3c16b46c78e2245b436986e91fad1b0e3bd835c8d731b84aa8468f87de4bca342c6850b3627fa342c6850b3e16ac5ee468593ca16444f34683aa7a1cf2340c96b118e2f7c500859d188519fe2c380f30b0118dea7883848c2b0dbc19f4613832a0e4410983991a9a3ea4a7c451588da145435c4611832a53e2307d063069916de27587aa832304640c8409f8dca027a2dac7930676232a0b7c6230a7e467a029c05500a605ba2bec5971a5115ee39787a28a03059410f44ffaa46212a27dc7770c3e1c6c3d344ed87de546a275c3bb077252ac3d444d989b228ac1c68a2889b30e4c1c78a3c89ab0e5c1c88aa689a71d7c8e144cd84ba1f84487420b836206dc10585d0899736cc74e44c5a2a2107a261c01b004a049a260c1210226330225ec4c920f512663c994c888e746a482d4471898617d424584ba88df0db419f44598eee1eaa22bd4e302ee548c0a5445396ba086c5a644438096011c0f4443d81ee4cba21ad1ed197504ce4a88271026510c61c891991a9910be07a81b2885703d410181b28847035c208c045012d103e8a88422881b151c2a28fe488171c0c8ae440995a24eac61543af87323ec43df83ae87c71b9c97f43d980520aec160830f1a2d0f561ea83d91a660a4476a43d985360a3c69843d59da234bc14a8ece87a3010403843c592a219da1e1c0d50f450f061ec8488874b0e9468783c10c6e350a1e0cf0b0532351a1d2cd0d053e0a4c6a986371a9d0bce09082f2874704841a2439f8dde46221acc70722390d5632c9414863f53a4a63430386ce0cfa180c04b0082063217ec28127e647ba17dc41b218d0bdea63836529960ee41dd835d009648ba179c26f06890aa62f682a8855718843d542a9820a2672146caf515d213d4567425d90a209742d585b1188509feaa0954284bb214412e8c7284f31434803425d90a21694625425384a62874504858d142109561058ad482c3528c0b08dff02ce34820b0c16102b63442129c25314162802129c5a3242d0946a1286cc844302dc14341f586520ee20f9c5b3088635f20e9c2191996352a0e7cca71952073a0cdc5e10db211b424c924e8333561caa280bc832f017c02b4179a5aa564a0b4c55d0689057608991b882831b5c9f2413787e604d62b1875925e504ce3798678819f1b9415c92732265029600c811327ed028e092937b06890286137812506890216aac85ed0bd2316a036cbab27d2316a021c4b9098200ee06d80948067080c1a080f52729004e3c8875f2705004637a925c801f1b7c37c86571049002e06c804701323f7c84940078996031c24985b9033220043fe88630f9e11bc0038084800b16e43f540038612223ca65832e800300ec05780ad0dfe00146c78001008633d40078d9b05f2572c6cb8da30006004a002c0010076038c0678d968003002c6cb804319ea0a546c9800b1b2e00040218cf5000a0c7a005c001007602bc05680e71b461bfc0058d9f008633d426584cd1b4e36a434881328017010c26484d709aa368c6d4800b1b4d001612b803b015a010c67a8287289a00ec056800f01ce00446d18da909921a446cf4001808633d4ad980051b2e0004009c04319ea223caeb40058002010c67a829b052a00146c882571b2500260568284800b00ec056804319ea0a541428d928003366c01d80a9008633d400281411b2601b403c807b1b2a368412e80011b3a53146c880131b46039c0044013800a01e46ca825d00f6368401d80a9298a36440218cf50066002614d8d96800301b400480010692004c6c581fd007602fc0218cf5026a365c07380e31b46363c221815d2462019a036c3490026362c0fe803b017e010c67a805311564244407908500da00cca26406d8026362c0fe803b017e010c67a8053000a003c6d191fd01ce363c6cb88f307520e7c6c695b9212d00ce01d804319ea038c05140138076010c67a819b01c6363c91981792762066c09b803b008633d40098d93014a1df403640138076066c0718d8f026e02846cf857f1b4e07d40738da30996369431c804319ea11346f98033017e014c009819708362c3c4b28168832f2cec3a1816984ee22aa009c03b0336038c6c780e71b4604dc0508d9f1b4a15fc6d380330ad202fc0218cf500a619f43078da104f2004a050c03310aa00ec0cd80e71b4604dc2b4804319ea10dc2648683081d01b601988550076066c0738da3026e15a4056804319ea0294447867d1b22065c2bd8d9f105a42aa019cda5026e00ec0218cf5033605046c980a50efa1f040718d8f01ce368c05f80a9000a11340b480a1006601b20cdc0432bb905e66c9814180860bda09bc005001e04da09ec3c9083d04de0a6817902a500ee01d8135808656fa01dc03b1b2d018e2928063200903061838ff2814f0c1c96440a38006363a01dc03b0cfa028a01dc03b008633d402f95b28077010c67a8005001e030414c829f1b2636446cc90d30612) (ReplayFast.packedGroup 6 0x37c47b18f5501063bca02ac0d329de010483e80ad24421dfc02d805708aa371c34493dd0ce2218407e8547147a0fbc061853d01d60d248818429025e43e403a81e3008241f40fe8055017e40b43d186050c62241c0c582ff086622ac421886b1f3e13e476184931b7d062e76d81571c4904be02d804108aa034c81694ef21f241f405692211b8e0d240fe812f0fd21f2c05f8bab0efe218402b80f701fa030c03a89cd05f2377475e8f49176a3892069c0f105ea3c4406990df054d034e12b805b05ea3c4493980f10222062a03cc1f100b213240698079211e53fc7288e031d2a1f6c73d4079902601e4068821f043a3a141d48e9881a704bc12787f110be53fc7ab8f8f1d9a1f6c72040799cb2395c069807890c7299c2f78c1a8dfb298c5368a6514ce20b2127c24f025d1b263958e4b0e563a1c6fe8e591b5e3a0417ec1bd000d0bd602d845505fa1b24344877f04ae0d9c17a46c98efe095c34a86630df50bf612b81ef96820a120afc05500b239fa078c1751021030e51584551fe210a4020805b220640b4a77907d21f20d243bf80bf03c603c440880c303e2057c47181571b8a4214409821d037e26c40f78f9107523db20f7cbdd0ade0ea47b241bf8efe4c6c17e415f83e203b475b8efd1dea3b9c6e78eed0386056c2b78863217226c415f8edf06ee1bf429f8ef90d924c9a061ce531d563a0c6db8e6303de059406183a91d2d03c688190f903c653bc1a48ff104ae010402d8e111c3600040df80f11c0a2cec71740f183de38ec721812901e215bc0af82bf136238fc37e854328a92f7674b856f1f1928ae5ee8ff118620d9c5154c3184ae016c93980fd0cde3c445f5c7770eb52f7612b805b24e603f4337804129de41f405691eb2441204659d8340818706f407780c3006a20425dac035038647ea51ec04100b6095ca2a83ef14792eae0fe8e1e849f15bc127418b86ce062a59dc17d06a653ba59ac653040e192a590c55b20252b562f086570df22b2a568c4b522e907e628f873883ef31c464b8c7d0b1a319a0f8c1f903ee07c40fe8eb483f32b440f781f91cb92b467278e46952f16448084a3d89ce5094957854710c1272e2a380fe8a5302ac05c8528936b26d48074009801201ba4e4d3550bda17ac53647258e4a27244e88591139527262c985ab16651c964e48b210b3e2caa164cfa50e4a3db2062c035018a0b2451e4a4f840a0eec40d4a3d81de070c8604a3781da444483f4a2b945238ba50aca1503c528a60808340942b4adc10442f58eb60d0407b91ee80f301e417a90909417039c294499d8ad24f3c602859913e513ae941836509d509ce3798273164e49ca474d3cf14222fcc2d78c728adb15ac2b68e928a2b14cc0ca8514906b1b7447248078ef6242a158c2b104c5200ea938759166915ce2ca85330c1215ca307c60f07591fce10a85a520ad1ca60ca85a08c1b4af48d3460b8b4210c692091a6870305ec12340138a6206543c98013133a18d42184171873220d42d040cd8ef20f24474842080f70fbc4294053842a16c43c9875d032a353421888071006203446c87f3209a4084456905b00a605c483786410e921d2c394844f019a183430585c107020e0c03d8491253928062d192f893ff1c448b648a1918a228499049f981ba1f624f2c6a714b9277618e8a9085d30a1c91a830905d109ce139867293871d640a480fe936b511c98d427392a209cc33d45b98bda06542988a9729f101de03b85b909a22faa4d1d2990486193206bc0d7048526562f493528b430e64a7c449f9f36228c3af83df09e216842698641038a127a4c4c21929b125ae64b85a518cd259627b8800923b14fc3118e370ef245842c249098c464ff2479cc9724aa2a42476c9af148e086c52d48e98c5647fa470c7111d95236e7d08fa31bea361c469c493010d082e10585d6919717fc893419b8c1213c40cd46c78cc21b1a463c5df2ad5227e2fd92e68fdf44dc3f7445781e6115a44ec5df1345226e23b917685a31b6c16848998bc2493a445c1f1212d21d610391428c3317c430c48718dc64d2a40ec025103921be378899490db02dc4e1486383f2524242ec6f520b10b6e16d93d890b70ca4a7348598dc652ba42bc6ef289521562f9891c88470774211442b83a210aa429c6e5226521463bc954880eb01d4a794209841241da257c0db095d21162c98c30905b1d7c97e47b38ebe1eca3a0c7910e812096371943686471bbc19148238eba32e2410c6df2875207e02a889e903b006480d47db83f242da342c6e328ed16a634285a88b6717ec93242238bee088a24dc5e7093511362ef93f8888f18a49b642558b9a095221fc04b20c910ee2fd8652886701540fe87da885b1d5c1b041f383e616cc21d8433085a35da0f9c1f3089a111c21f8d7a889b3e4c2268d7483e707cc7ca48198eaa103a40bc5fb0de214341f784b8902b205410a821b149d20564da89dc901f14b43ac89f90a9d200610c8d028fff17fc80247fd8c4617cc71e934312391fe61cc834e8fdf3f8401047ed825a3aaa3f5c3dd23b51f863b592508fbb0a1c916865f0ce91f5e19687d58dd64ca2295c52b1a511f4e31391468aeb0c4479b42d790520b5a29ac52f0eca168c2f2905b239e235c46a88dd10f2220c454956f25da15d429a863b007207c40ab810901a21f8c87a47cf88ca)) (q (ReplayFast.packedGroup 6 0x1741ad88f90732322447d472383a20e1a265c18713360ea402f805d00b6094c0c781010232083c96080d50b2234a43448e8f1e62235c1a588790996244206ac4c704a6046402e83a90162018400f87230f9616249c08399128e1eac3d68459070e0e1444f875701aa10bcad285d08f970ea405980a9228224d41cc89470f0f458c1c347718c3a1622391c05f00b63cac14c8d608d13164469488d711be21e442790672add061e96085a30c621a240c387230ee20bd484f83a900be016c12689171dae34d41ca829521651dc62d185e500c201742c482530c0e040492c4723830e168c31883a900aa02c4054805f00ba016c12588f91cb63b5c69a8fbd0696237c42782950761061e34485a3075201541078219030e166c47c8fbd11ae21e4514805525f23454482418780ba016c48189170232061a344c5a30bca015402e805b1a5214bc46b88790aa20404344820f030e23e4359c4f91d1d1a262f285a31a52235c43c92ed07ba237445484c700c2016c8af864081970bd48e740c98192032c85945a7a8fe3a3a02ac0550b4d077668a899880ab0554263878b0152018402d805503ba2644900887508c507763c5868900aa26140ee812d2582250a0eec59300ba3a3a02ac0b10152055412186b303a204041078689075201540ee86c9070e1d9c82d88dd0fea05ac09689db128d077605880a902aa0f5c1254055816202a40aa824b07ae02c4054815504861acc0ee81010496083c34484c70f160ea496080548d9316ac2cf897880ab0bd449a89330e4a416c29788d711be21e4427956f0aa617ac1ee893100aa263449184b112811ace02e805b02c11a260aa80b10152017402d85a70486048c0b04639869608da2d3c05d00b605e22cdc05d00b6063a2b6c1230681151612485018232094a264c11f04a5131e960805d00b6131c0c7817911f9131e3c59337002a24bc1d480b10152017402d820f099223f412181610246017447e876700be4a042d584c720b63a3c79888df06965352264c05d00b6063408c8015125e083c02e805b031a047c3c593370ece0ea4489824d072a131c26490b2898f0c4c00a84c7062a09c449244ff9a2a257a27cc4bd00c2017c796834b0ade3cc225ec05d097a3a242b78f7689930f5c26444cb8bda55ba264c4c90b4e166c4bc44c992b616444ac44bd80c2017c02e84bc898f017c02d8d58897b3cb4749414380ba017c21680610c3a050a219c06100b6168c231851913350ea61d4895527121e1a1d4c3a912a64b349cf43d78c3a48021d4c3a90d46253a1d4c3a90ee225521d4c69f080a253a17fc59125d90bf614d8d5085f3047c8de42f58eca1d9c49a42bf871e0e44518425380b6094a153c38f072228b213cc6cb0da20c3ca82425d84ba2d5427a8b6284bb13c427b8b6884a701740c6424f8de20fe42ff8d62843f03f49fb421d8bda0414ab741f18cbe095c33a41ef89fe45720f6c7230e563dc20dfc1e3004206e2002c0051d0901063568be48013001c020806f015a488412b800907a20d9c06981750681062e2e484e5289100167b38f611ede3dac7b68ec5091e00120b2c59118e9057e98d80f082b715c415f40d1862a0c7457a40c7818e03446e8415790c629d2097c5f90acd042e7d9856481e350b4a9240eb84ba094a003c00701e2001c0758f110ef642fa075c257000e07bc069c77f217d0316a1287d0818714cc5d440138722004a041c0590df501e63ad80778a8e1514015407596962f341cc8b8c80b30f5c8f64007808241f4056922101c2001c02c804120fa02b491094ef0efe1ea202bcdb30996015c6da40598d22116a02bc4971d4d015637a8278800f010402d80d329de41f405692210efe015c097804101a641f405692211022030c02a94ef0efe016c12b8455205a015c075867d017e02bc055834921f2440c7f88429037e01d403b80071b8e218407e85470c5e54bc41992930ca64ae42fd83bd00f2020c6d68df71cbe391c72b80590992070c83d408381061cac1d489df17922e8c4ec8bbd08da2812041cdaf02be39fc7258dfd1cf2071425e40799c0239747498e991b9a059403c40778082034c83e80ad244253bc22a8a3d1b8d001e0038e9b1c0239747498e991d2a36c42b68035038a45ba003c0eb0692020c43080fd03e21b2403b810b018a077c72a8db91d52001c756410b9b5e3a1c7408e4b05fa37f2062c639075203147048ea502ca07b2062c3a905f2239c085887280ef396472f8e651cc2399c72382f900b256542b5807681071dfc3d7407580b60104069907d015a4884a77877f04ae3ecc43087a880ab034c020907d015a488432c842901a6440ca7790f9008241f4056805b24421dfc22a805700aa056c34a93f3147a1d6c29e80fd018604a4075834903e201d487b902d29de0d24020907d015a488433e8129220607c404190f904ae1c4495c8271299603144ec8315137d03167778ec71bde38cc7a981570189020e7af8f5d010638a20add4ef008241f405692210efe016c02b812f8cb24f7202ac05b0082095c22a80d320fa02b491094ef0efe015402b8bcf0eb203f435986948107056c1274075898e132471c8df11f323bcc0e28501214e238a02ac0d329de010483e80ad24421dfc02d805703fa02fc87c902d220611546e3868910c24f7407e80c3147a015426484c71d92) (q (ReplayFast.packedGroup 6 0x521c4be8370875300b402e805b047e063a1b8c98d01310cd632a806100be345419a89990c0e14c42368acb0dee3d020eec98506e212940ee899086e3268497642df9242250c2b4898505be243c2c982c685bf00b4058805b047e0db475c42c780ba007c00b8155025a04140938e06849b04b44a142438f1a152211bc60720dd08762f991ba842f2cdc71641e180be0174a848e84830f017c02e8e6b052239c202ad2cb038a33f2016c02d00aa017c02e929306ea04363bd8362819302640f1407f843a2442033c39307320b1c7d8405180be016c14d828f1aa100b602a836700aa0054016805106e225ba028c015005a014435392cd12cd01460168015006b1ab44b6402d80aa061c016805103c21d7419e8271006a03241f9821705bd00d605480b3065e055400a83a900c2017c02e805b002e4ab4375813712e2026487289270dc233f44cd88af07260c5401a807f0102179c08687e50f8a019c68f8ca31a920d2c7f341e1805a015408381e0842f046c097824c820f018402d927080a3014405980a900be016c08341e186e22612028c3a900a200b40f0891500be016c25e899b049a086469e41e1823e0d12064c6ad130500b601680c900a304641a2402d819200b4ab880c90232061c028876700ba016c4cd85e50b46416c46e88a90312083c11b402d875200b42a2831504e224aa098c0930dea0bc2028c3ad005a0c4c1d48315125a017c02d82711a7500b602883ad0192061c02e805b0232090c0c482170376152c0aa8015016602a402f805b04662684098946f1a0a0b1496689a703c209ec6ed802d1aa1090e02883ad030e032410b811900c2017402d89910b1255c40c4899b0bca266c107860700c2016c121884d11524eec31f4243841e0ea41d890a9073224b44a586ef0f4607541c342178ece085c1078233133617942d1905b11ba22a411bc64109de132a10bc11900ba016c0c4405180a203240c380b301520cdc098c11900aa0dc42a583a900c2017c02e805b0312083c119899b13423d9c7938e850ae20d2c97a894d07610146030805d0262014498d83ad042e344c4d3421782620eb435189ac80a3014402a4131830e03241cd876700c2017402d85890486181c02e805b1336473c08c9314819310cc10b80c9016602a419b805b00c20154098846300ba08dc0c4903f0b120e6e356898e846f017c02d8181259504c602a80b30152017c02e805b041e062419e8107866e34ea064c217030e164406484332612017c02e8f271d0a0d2c7af40c9842e10cc0c383a900ba016c20285ed0b36266c064820f031204040838591215e55ba064c187042e0ea421984050b36266c0648591020f018402e877125d103261d4839500aa1d9c0aa801500c2017c02e805b046e0e6c2d081810b7a388c79e8d511cea041c08180c900ce1f043f387df02623d1417f86471e3116f602e805b06960a5469245a180be017476c834b1cc9166e1d4839500be017431885a30432093476c86391cc9101618e891e842f10cc0c38055080a0dc410b456f80c201747168dfd0ade38aa10bc0b10152166c10b824907ae264405980a900c2017c02e833704f639c4791856f1e4d085e2cd83a91242015400a80b30152018402f805d00b60cdc13d8ed51ce23c8c6a48219042e06240aa833d1e4e3c042b792032a15166e4d68545863a0ea227cc64708c5101602a840506e2269a219c3ad09f2151427c859b030e10cc2f68fbd11ae21e4030805b0b421d0c23045a1816202a4030805d00b6557c0c4459ba59a246a2a2d2cd134d13e60c3805506e2018402f805d00b6132c28c899b049a0624080833d08c2374c1ee931b09f2264498b858d04f63b6227cc5a3215e4afa265c06100b6118a17fc5910f760bfa0c3c187075a250c25e84c78d5a250217fc5ed05fd12f6030805b244d0eb61b88054848708cc8354187830e017402d81890202090c49982df80b6017408f818884870b7c4cd80550b1a41e443f88dd1a52090a16fc1870752266c02e805b2702181c0c492930202250c08f89330bca168c4ba9321023224420c3c99b00c201741078187126a4e0498d8d0b0c0e24cc9498943239e1d8c689893a830f01540c0820f1336061c121c3711285061e030805b0afa165c46b88dd10f222a48df8937237a45cc49940d580c20174a464055898e018402d846100aa0354263818707e624020a1c38d0b41035606a80b1015215142cd40d584a6047c121818712f2050c06a424380b601740c7823304a6047c0c383a9016602a49608933097a13e41cc81c90f0e25120e4c06100ba3a2c747856b1d21061e02a84c70f160ea4030805d00b6061c48781c90486094c0c781010232083c49083950bda0b7c298852f1332264430b858885bf0eb4030805b109221e4772855484871e2c0c38055121e017402d824302320632121c78b030e0154487824d0b350726058805f00ba0d6c4a1839912960d0419f8387070a040408c8193085e248468a89910486266c99f81c8848702cc05880a9003e0f0c8b182df0f5a1b048c5418780aa131c0c384cb0486152c00f80170b7a049c1a045bd93360f5c48185911a52235c42388790bfa16f432785190d131ab448645bd8bfa181c30d89050bbe16f2121c0550996061c4cd83a9016202a410782430f961a241eb89028d1328a434447cb80be) (ReplayFast.packedGroup 6 0x5647394023816a008c68a848312ee342c4c292f310a60cd44d540379e0e032c05985db02ce266c030805d00b600dc48188f91a161de468a87671202241421c8fbd11ae21e425283dd0d5a2434407858b08be181c2779036806f032c05985db02ce266c05880a900ba016c00f80170b62035401b85ff0c02342c04b82450366261c48b8387042a251c029819519f20564723403782ce266c2d880d51e0e02cc2ed802d016a017c02e805b0046094c3018483006e24d417a898712e625e47f1878511ae2374080816310f222a40b0820f094a0ed4320848f1e7d00de05982530c06059c4cd85b11e0e176c3d08037126609dc9ff81da84ef228c452887911b211cc1ee927d2735076e2d8863b258a4b349cd40378b623f8c46e88a9006e1de42ed820f080900de01b86ad13064b34353897e806f00dc3538993259a076a01bcfe311ae211c43c8a01020200dc9fe83870c0e31fa01bc0b1003e06e40f191b9006d094e0b3899b0b62032c05880a900ba016c00f8017048a049c98040d59e0e032c0598167016202a468a85f7126a03541228050838f17141c340d5816202a402e805b0bee09140bc40cb805a0db4264850102ce018402e805b031e094c1078101038e0da42c4860701962614490899b1a2a09344cc894b032a353444688c48197059c016836d0992071c1b480d500ba094c080805b031e083c28080b31336168c49989151a2a0934302897b128a12346a692050195071e016836d00be016c083cf31053235aa065c06100b63ef435685a313064ab44b840b3820e059c058805f019602cc1b481c704ee0a8414c834d1e2a3c9a1a6c05f1e6109de0b380b306d2032c030805d00b6007c00b8277024e4c0448788f71202240c77282fe85c7182417141c782ce02cc1b4839d02ce02cc06581c706990e7602d802d06da35aa1b4c9a12a8d0d3605880a900b609142668d38838f02cc06581671336017402d801f002e083c1a68127099a1e8c9808ca51a321b5448788f71202240c2f481c710590d361078277805a017402d836d031d0356016805f00ba0da421680d48167032c0b3802d01660db413b42e387221e6a13bc779005a017c02d846f069a4e12059c0b10152091405940538722014a059c01f002e049c01680b3015245743d183bd0af60ccc1718344849b02c400f8d1525ed032e0b3899b04ee083c12680cb1e0e4ff449989430c0e473c3b1893b1066131a065c0cb02ce02d4058839c849b032c0b380b5016209341cec39d230a18ba1cec0b501660e143d187ad08b21bac360871e849b00b413b8231041e059c4cd824d121e24043b3839c849b032c13b820f02ce266c12687671fc616c446e88a907aa0e769ff91ce849b083c4c285e50b4a1de468a87ab13320e1c30381931759032e01682770462059c4cd80cb121e26142d2824d2582250c1ce83b113210e760168231121e17942d2820f0ef234544cc83ad0f56181c31e88a310f24644080834d068d09360658167133626142f2802d04ee08c448785a5041e02d4058806100b6007c00b83b5049a1de468a87ab133206e4303863d114621e40ee919107ba04043d181e90966117a126c9851336243c2d289911e0e09340f040cb805a09dc118820f02ce266c05a80b3073a0ed41eb84331e0e1e8c37580cb0c0e11643d686e50e3d10ce4cd85a30bca02d4058806100b6007c00b87791a2a1eac0dc8607239e18f43a488a312ea21e4080854f03d20f7422f84b30f450f5e1eb8f0712650f5e4cd89010b623ef446e88a907aa25e409681e087ab1de4219439d805a08c4107899b25820e7448089330b623ef446e88a907aa0f5c219cd1512f61774202d1970c790f5e1d8897887ab4b0402f877725b23cc21cec99b0b464b04107806100be01741ce87610ef21ddc8e78f831e623a3c2b8898a873b0cfc1d6834d8f4602cc05482e30f5215ec1994277816602a43d182770de6370c1994277877a00b20edc6ad132d014616f805083930cec13b839d0699059e25e81c903b60f54138816687ab017c02d8d3e873714c4154416782ce0e6a0e4c16703910e6e05980a906660e6c1d6c05f00b64e121cdc02d06ca07220edc365005907264a086ad1285059e01681c906da0eb40b381db07360f5c36489908737059c2fc83f32a2e0e6c4c841db83b60724030805b05be13e4028c05f00ba016c980833d07aa529c0288d1a85bf00b402e805b076a4b7c980833d25c2061e692834b1ae5059e0e4802d00be017402d812d080a072405980a90b3e164c4c285f90f46059c379833282cf04b402f805d05be059c19e87c9030d059e0b38df9052a15ba16fc05f00ba016c68e82971a3d076e1a481c9005a018402e805b0e5e48042198991025a0b7c2fc864d076a07840ed8d270ad6348a0edc05f00ba059c265833d03b6061c2b582951ced132e6838df883c3017402d81e11a4910ce900802d00be017402d839b0b3e04b4202cd251cea078497083b5067a4c021d6c689121d07261d681c907521a221d8c05d0d6507261d683a9005a017402d801f002e05840bc81c90472049c1cd85f9016602c4030805b09f24a6a1d6c3a9005a017402d801f002e243c0b081790472049c98381c9805a005c02e805b02c2007c1d481790472049c030812d0392191c1f9845c83971824299808103950dc601680a9002e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1346a091ca84a71ab45cc424d8432084c4f542118c361e9a0fcc6ad181d076e8c6840b21ce1d541c382550d9506b63c8878f17f207e45fd86e303b606b45fa87950e8a1cd4949915d09de2ff45f48597206e181c3d641f98f224a4c3568bfc83b71e443c78bf90e0609345fd41ad83b61ddc0fc87a5035907e63c8878f17f202a40fc82b7070907e63c881db0ede2ff43bb8bf70d3e005412987910f5a188405e80bf03b61ddc3bc84250f1e2fe4054875510ca2ae45fb877b161a18c40c68b9312c225745fd86e3225621648be81f914b23ebc90980d904f6335c6688cbf199e32ac66984d704220c1404084fc84a71e443c78bf90152076c3aa8865031a1dbc5fe877717ee02bc34f8bfb065e21c2126c7110d462fda0edc79103b64a4c5fe41db8f221e3c5fc81db231a2fea0edc7910f1e2fe434f8bf70dca0184388952f22da187480c418d8f1e1e440c681db0c362fe49758bfd049a00540c681db0c364bac3c8878f17f2187c31080a90eee0e1415b80bd04820ef48218d7f17f5076e3c881db25d62ff43c78bf917ea063430380a90f2a1d1412987550ef21e941c38be904aa165c36590370dce1b8c20442538f22076c9758bfd0f1e2fe4126c7a9231a1c445fd869f17ed07764ce88e883b700540ed88330f1e1ddc3d48711181a1ab45708c0e83b74bac0c6878f03b6071c60741db802a063431486270c46181c0ed9043077a083c0ee81e18dc652c20eec7950f1e30045f793910a55076e3c781c7180e1a7c60641c781521b940e387a2831b02a422c81ad02ce06320d6d26b0f1e1e445fc8bfd17ee439c34f8bfa831b02a494193fd24d61eb422c9211070e47941c28faf038206b442a818d24ed070679d8cf319d633546768cb50ae20d2c585418d802a02a494193fd070e47943d6926b0f1e1c0c425832d18022fbc607939116260ef411d89ef025a32d20b3c7ab0eae116406ac7ad070a0e1c0d781ad0be217441e192770dda5692054c79301522d3406a92eb16c903563c8879316b603545ae861b0d5a1a9c5b1929116bd03563c9878f16c203549498b65231a1ddc3538b5e81ab1e4c3c78b610f222d6c06a81638dce416206ac79316c61e3c5b0825d02ce2d9406a915d0f5a181c0b141678f261e3c5b090550e221a8c5af41638f262d643ca874516ca165c81b40d58e221a7c5af40a98f261e3c5b0879116b602cc05440cb8c361932058c6ad16c502a63c9879116b602c45ae861b0be241cc3cb879301522d943c88b5b01622d74065861b0f1e2d843a290b321ce0c745b140cb8be2186c326864b123a45545ac859116ad02c63c98a3f043218c40548b650f222d6c05880cb05f22db2065c79301522d943c78b610f2a1d143cb905b2166237418e88a916c651c487340b18f2628fc10c863101522d941d389d3048e16c466540a9a3821e4c1d3879116b6274c0548b5d08a602c4123890916b202d62cc8cca81631e443c98b5b016227045ab40b18f261e3c5b0879116b602c4059c5f71d7d02c63c989d301520e9c2298a3f048e04146638cad067a32f4944829f194102a63c9879116b6023e30d926a80ff188c2c240618e224a3a02fd47d03d501765cb823f13d9014e00a8121216101460719286806f03cc0a6402da87a053200ac02d002a0dbc3c58014806b1d3471a40238a5e1efa00bc36d23b900560119337004600dc00a8f07125e014c94085ab1f7a235c43c8051133600d4940801502aa005c1b88913118e257c00fc5f11b85005e00f8017024e016e2fe8dc280a300dc0118053250216ac00a8f07125e17947de88dd1152005402e805b0162256c90086070c7a083c02892d480a700dc00a80231e0e24bc3ae805f13363f8c46b806124de014c3d18d09225218044af895712261e4435c4061802a008c3798035005a02a400b91572252025c138885680bf17e43d18053802a008c3758034806f008c47e806100a6008c016805d00b6266c01b805f134215f494088d70bca14bc43c855102020db40c6405f80464c7401b8053004600b400a805f1336258c016836d1f7a235c43c9281002a28a450084fe80c300b41b683a880a7014c01b405fa96624ba029d05d005900de47e802382ce266c05985db0196008c01b85970eca15f446b88dd108e22a4029805f0bfe18042f988ff11ee24143c88609011e3eb48df903703821244a40405f8196014c01b802302ce266c2be88d710f2165c05985db00c2016c4808ee525d9014e01b802302ce266c78380cb0afa237445488d710f2165c059805300be02c449b89330bee01fa058c05d025a3a3c16f81e080bf266c05880a90c0217cc1228919042a3bdc83740538afa237445488d51106165c01683a70c1214cc837903d0a6a24443008932806f008c2b48f07019602cc0b3899b016a02c402e890f128616640968037133218bc92440379336243c2cc85f30bee26141638920804700dc4c880cb121e059c4cd8d0b1a2a26144cc8023124209343f9894a804700dc4c88d0b130a34544cc85310196243c0b3899b0b4a1de405985db0c0625dc011887710f24134451805327fe16ec236918d1355014e4bb899b135a4ffc7bf4023806e25dc065890f02ce266c4c88d0b130a169468a89991e0e250c05985db0f4202d4054805f00ba016c0ee92f907ba49f44d3827b0046149c4d684f51a9e) (ReplayFast.packedGroup 6 0x23f627c83bc91f708b41dd48f98bc229ba47bc66505021a5c7ec826291d314e43ad48e7899647aa003c00708bd238e284851d01791a4e20b85490d2523761ae817d06c5011600d826f068a01141914535803a14d2463d463070d190e3d086430e691cee29580bd21a21cea439c12510e523161e4931091670e5426c48ab80a607aa2c5c7590d16162a454cdf30a3e44f494c48a78f421cda452c3951311228626e84c4913f1e3c9f146c9899a1b2405e41b781ea06da446d4eb08bd057eacd84c30292057a43ac6e10da521ce08b802a855314bc154438ba5060d8c3109463029a0e2c01292b88fd320d426687e890e3193431084cc90d70e1ca318362886b06944e5407780ee10d2432c0f303bd0eb60ca83ac90c70e547cd4855887a4dfa2a0c5410cd11f7e07a812687af0f5c42a8a568fb71f7c3ed8a5890bf29741cb8abc902320444e9485587ae17a45ef443b8a2610ea426c36d0681160e8ea853f0b06508a38ac4810d95160ea2c85890b0610748e547138e261c5405e44e38e264ac4271916c906f0a9441b484ba4520b02421c219039f02040e741db8e061b8c0ed483d854a22ca41bc46d0a66065499a85c0833317e47108757106a422c0cc48358c4233fa40ac12d162d20462cf8b58901f4a0c29584468feb065456f47f1aa221ea23f4cfd501791f9e29b86688fcb06547e447df8bc617bc5e847db8bc2295233ec7770cfa1d6a3e5c7cb0bde17a45e947cb94b6179c52a45658aca0d1429e853b04de09a40154497815a400a24ac62b0179124e77889811df5123e24a84970926123c6f444979ef6125c6f544959bda3e1424a8f7c8f9318843e2c71f0f591f0615581b880bf017c0f447bb97fa27a42cf8be8869f0e6410d92bd069d0eae46f884f11ae20dc5ae8c03172a0eac58747b99fb21eba3cdc7111fb11e5e152909c8f0f50a487e4785a8c653b20e0c1c1169a0e4c54f4771824631320ffc02d06c5056e0ff80ed02b51dbe05c871e8ec3188437d94a90b791d2626183448df70cb437d47438dde466c7fc839e8e174e9c0f79185077a4e9c11285bd0dce229c3d6875509be21c441e46fb89f216f483046e78f561ee43d4430186da0c04319c7790b6d0c0613b8385070e0db423791e507720eec1a082d906020964183822904760444215802b057a120431946c98482194a363c2410179059e30d8166888f17f4223409b81b2026a085c0af28ba18f200ac01502151b0600a8f808d670054951415f802a057a03cc01500f101de00a807681e300540784083802a020a21fc015087d09ce00a82728c6700543194689802a1bea2dbc0150b6d1a0e00a8682819f005406743c5802a0f12206c015081904ce00a8132887b005421e467d802a3302334c01519bd130600a84c0886b005421a4199802a06621acc01506b107be00a81ee8c9f00548f74641802a5312006c015001918f600a8b788c77005460c4639802a555a318c01512a1185e00a92d08bbb005449f45cd802a537a2e4c01529ad16f600a884a8b4300549e8459b802a50ca2bec01513e915ee00a8f0e8ae300549924115802a04522b7c015272d15ae00a8c288a0700542814569802a34022afc015208d154600a8d408a9700549394545802a420a29ac01515290cae00a832a844f0054113452b802a45f2280c015183d13fe00a90e289fb005486244f9802a410a275c0152029135e00a8fe4899f00547f440bd802a02f2266c0151f8500ae00a802a899700547d944c9802a3efa263c4050c0912f63339438896717d471b44919f6e18748a984e10e1511ce3b2859122fd114eabe8a47072e2aa2223c015249910e630d94e526661752219c31505a110b63709480884b4d0c71e4409871e4f8a202c6230f550f5e2f685e514b50f5687985d487570e647d883ab05460c4c18d927515750f1e2f8861b12161c2c3ab8618878748f43a493e287631bb482c43ad8c1222821d4cb6d16c90e763b393e286e3195c9304369aa1e1ea21a6c5df118e04148e843358dce54da182c39913290bde3bd82f685eb1bd404982ee85bf1d548c64277802a1dec275425d804a2b12126d52f08023fec36341c78eae51240c5913483830e3c1c68aa8835b1b043d1418da04220d2054c09d1e66011c04f408fa526023c0d6878f031a303c0548be3188e1de448540a98f1e063405481c11066301a0e0c78f031a1a9c60740a9838206b41268627038e1ddc33e80a904ee097467785cd070d09de2628cec84bb1e3c3c883c729fe133c86a41c1835a071c32c81c0849b11640e3c18d0f1e3034607869f180d063632d81ad031a1ddc388903b00c217243ad418d835a071c32d81ad031a070629f933c831b063404780a925061eb41c28faf070e48448f281c0831b196c372808f035a186c2f887ab0eae467c8e285d0816b1ddc38887a88147005403b94cd0055023e04791bd0359023e08f81ad015246140d680a904ba028c047876f031a02d429c893c816b091c3c789ef17de300413b80b4814706b42f98539031a02a408f80a30c36467422389a2814706b40549185035a14e408f80a303ba06343c78247199623b413b865b0eb61deca708cb5049a275a163c0150cd109de40a8c00814706b405480a3002a17cc311934910aa1de429c92a7005648a41c2425d802a17cc311934910aa1de429c855f1c7a)) (q (ReplayFast.packedGroup 6 0x41f407080dd127e4f8c69484930ec6308214ec0f1005e0c0c271800b12ce1dec3a7875b053a197c379886ba37219ec2a580f313991d3e18187590e031dec38044e38ef60e1491a886a853b1dec3ad865f0cba00bc005896709da03c418180d30f4219aca6883452202014c07a88c30361034e0058277066203c4017830312ce2704627867b07ee166c49f82471da60a74774402f81e21dec5e7802f0dca27fca978f0510a6138c02c9019081a0fbc241402f805e034a1a4d3dd024d00be5e780f102161034017800b069219643bd86710f561ea438d862f01560834293874f0a2f42040034349979e03c4085840d04ea09b4005802f0ef649f44a8845501f61d3c3d587a90e3642040cbc62f243e118a085cbcf2a561dec181899311ee0a0443540d3aa56002c13b8331179e03c462789ab12c21034078877b0f561ea45a0871b231640341c2898f021500be5e7952b0cb2002c0788c4f0ef61dd4378955b0a2e4c7c00481971a564f7407e80fb04ee26aca9583310692034c1c2898f02163b047138d571cfa091c0178159037628da496c6a718bd24ae353896e82af299c0ab48dd808e012c0f5480f8d4e167a380c7f1139a02dc01641578d5a055a295ca670785145e32c90c707924e82085cf532b2e3d2a005c0f10a2e002c419877b0fa21c3450989b10f561f7446e820d252a238c38087d4801720cc28b80f112aa1dec375883304da253413a8933004e258c498892f04e203c43e8870d142609dc4d887ab0fba0834016866f1b86002c996904112b651d4085852b101e1914249821313c9042e10680270fa21c344d8890f106603c43bd862f021620744f2809d10c91a0eadd87ce8a2f1bac9b8851707ee374c419865f129a25dc1a2451790660c0c9b8949f01e225543758dd30cbe25343bd87d10e1a284c4d887ab06c608340a69295003240c428b859b0e7a1a0c6b889e501b2219246ec77b0cde1d6c3e8870d136220cc3d587dd01f608340a6819711c623743e747dda4420d8a005c9b1121e20cc3bd87d10f561c3437592f3125a1974106800a82171bac08590491f564722078c7dd12a603c44b383f3130225ea078c77b0fba254c29b894104b624ac1fe866f01e12506375949312a614dc9b8893507e625024a9c5370cb24a2a3eec9b30fba276c493814912a627324cdc393071a1ab4552496f933625ba4d9c7dd13b626cc3bd89d707ee277c0a486310eb615e62bc87aa927f1a9c49f49df93b61f744ef49d79e0a4504276877b13ae277e78289cd8ef61fc44e687a88fbb276c4d986eb2a4626c4471873d0fba277c4f489b30dd626c4a9188e30e7a214405e80df08c927be5d08acd0db22aba4efc77b128e252a4edc9b30ef6196420d93f3218e0a042a58571265526ce4ed89b313be27a6337857093bf259c3bd892b8dd619cc32e892b0292135a4d9c9db12ce4dc46e9865d13662c041a249db8cb24fcc493896093af1eac3f8857f12da116a4e6c31106c5270635689b58d4e2f124ccc6a71332326436c8c388abf1bc42af49b38dd6374c2af87591281002e48f89050e7a002c23849b18e1e1f424d6c3f92ab526ae3588252934f197429d903493431b7c36e8ac8933b2e8c3708ab093371b5c36f8aea93331b5c36e8c36932f265c62c85e71835265e2f294108b6354fc62c85b1140d264e32c932b06aa0d141e7807920252646252854f0bd630aa4c7c6ad0d6230345b182a51581262e07a8386930f1bcc9f349858d4e2bb24c1c6ad0d4e323c2d18c5e930346d44bfc117124d25ee33b834512f3197449249778eaa25cc318435786ae0514016413b827619ca4bac6f3164e54a48dc89510eaa25ce079836286130a1c18482ea92e31ab43538c5f0bca323a4b7cc990db62bb24b6c0ad0176149a4b3c6b10f0635fc3538c0892c70d9ca4b84d6800f001c33b48e789962f3a3bfc6590efe4cac1fe83eb2746239a4b0c6590efe19d499586f127c20d124afd21d20a6149a4aec8732371256e3538bd492b3301c36d8abc92af1e3c45c94f70db62b324aad3ef0d6216445f649538cb64fca128d23504a1078e87c910303c52196a31886492a3152c3188672929f253c961411b87e6046a489c9510d4e244a4a8c9450bd61a9c617494fab9e1cd24a6c287284a4e324a5c6eb0cf651ec2a5494782920d8a2cbc9471286165c4a249478b4616443538c6e928b1a9c62a49438d4e311209dd48b027618c222ac4550012431a4a0c781293124fe4d982130432286249ec33d160219ea49dc6bd20d10bb69ab82ec926f0af418380ad27a924ae375892a926b19ec33a83fd0c6124ce318864f25e524c61e8949f0cf524be35386b113d924b6375951b0ce61d54495c65f06c650949168736924f135c32e85708abf19ec1f4855e924b197c43949238cba26d2490c3092a0d247e28b85050179092605780b90491246e1cf84ab1b850e2e3bd83851a560e2a155c77b05552466799803d08c9167e48c8c450b3e280a48cc5ab0b22283248bc6290f5524560048460922717942f38c1692232ab41c78b4e921f1c0c3e8490d813a03a2483c38d0f26465c93349058dde0cac39e44d989b222cc1c883971539240e27087310a3a1acc1de4473a5f211cc63449019ad2139447f41a1844a17dc0d0927e8c4b14fc312427f8d4e09fa47fc5390be6082e10580f50bad) (q (ReplayFast.packedGroup 6 0x2c444ac885f17fe2f843b385a327c51f2e00587830dde09c459392c72a524dc432e91b9009a21cca47802b123604441ba47458f261e3c5c147018eca1d9c59643c382ae1a241e146d9810222ca344c6e10db22baa0abcc3702ae2c621e1c68911ae416c3a283c316491a2643c875d117214ac3c78c5c8baf01043538c0689371bdc91d44538ece227a0abcac9173e055c5b341cd8eba416c4ab88d68163002c3538b10808354ac020892f00821ac441983a90bae010441981cd07521ddc1e387ab0c4202c43448253885e0e1a058c49b0d62114c4198701011e1d7440788e52042094c4c780b08d1317e471094730d120d120e6c49b0d62114c41987830082002c1d486590e02023c3ae87cb11d6202c43481cd0ece4f8c4a181dd023e1ddc1a2941d0eb609b426540b19f6202c24a1c6592aea0102498c3fd07d600aa0e6c7cb16262a4c58a8a33160e0734587449b89360104497c601024651cc74685610d1314f426b449b80821ac441983a90936175e3568bd90bde297a24dc6b1106601043c1868920ba126c3b383a90e02023c3ae93e311ca175c826877722820f1c3d587bb0c0e1ab46068bd911322fc2344c6ad15820e5c52f45d78f061964aba81dc89371ac400588330d1107360408397011e13d424d91db08ce11b41ee8b0d043a14e42f985d70202064c0e648bd91fe46f2423c847156a1b6455f48478db61b845eb4491892229ac2f08a7e892317bc2f18c2a87571ddc1c387ab2a721ea21d4c659135907061a2833f023e0dd2020d52b106607043588040838320cc32c800b0f061ac44238931128609940e085fd075216441d586ad0cb200bc2488bf0875717f413684d700a615ec1ba823303d607947fe80f903110ea61298701001612dc356808f162a2b045ec85eb21b10706129800b0042263c0e083a92631070601081c10e02023c3ae83ab15ca22e43cf93e311ae20ac3b3892f117a2a4a1d5c02103821c04047848d2ab60eac1ee85e50785250e498932b263e1bc41d189418eee453a498c8330d62211c380845312621ab40478a5f0bda20b48a08bf09263023c005875d07ae22e446b86ad125f2c5498c8fbc921b1df489f48478d5a211a459c1050001211e00588330d622c543b38ac10e021964459890d108e16ac8d0836d13e1211e5608c0d0e02023c82d88d710f2211c4978bd90bd64f8c1c78b63070e069c0c993f517f524be378955b20b20f742528bfa921b2b04380808f2632300c01085e508122d8a459c00b162a1d9c0478a5f11660e5ca6e93e313e2005c98c48f791ee0e341c98aa491ef2ac41c78b5091cf1bc482c48d995320e3c57d48c38a86135a45bc04d024d22ce2f685e50a9e12dc54243a98f062c245f18b8f156e008418d879707510eae0108b0f17a60eac7de486b8f261e3c5c4452b8a560f0a380c701181a1b6c560480f80161a223a7d1950092521a380c6d70dbe2afa344c6ad1629153e2f685eb14d514ae3a6854e8a2f0cec41b44738e6a34b434c42a1816e2e420abc2a5209504ee112919a81e308ec2b440d387720eec11484f88017002c06983f30ef60374136827509961d6c32e88730ac503761f9897a81a7034c00580dd12ce09b413a88e681bb034c005877b0dd6524c136827510e6132c3ad866f0ac5034e00580f10efe259c3759279126901ae8e39242805f0fa4aad400b8ef6034c3a7802f0016034c4b380dd00d603c43368700805f002c0698277138200bc4b380dd00d609c407884e31336203c495813b100a16b445b93e282771ab4045406b84da1dec1b3806b0cde193ca1e835e80d70d9c13a826d0ef604ec336868906821d6c1e9845b08c201ac9da40dd8016034c4b380dd0de62c9c435410b85de0bac06c841081bb034c005896709da2664078830309c6203c13b89c1005e1dec3ae899b02160f741fb880701ba16b43ad866b0b36055c46788d90a5634a44a1410b81a6002c4b384ed133203c418184e3101e00bc155875d0cee0d143ac865d0cbe040402991d329ca16b40ab88cf27c621ec3b2876308e6250a069c02f01e21dec27d80d30dca27fca97871110a6406410883ef255d034e00582772a560cc40178b41055613ec05e865901e21dec069827502161dd426682a1005a145c22a877b0f520d8c84084628a2f19643bd802f055603c4a958b4109f602f400582770662034c13a810b0eea1334150802d0ef61ea428b83628543409c034823d1219042e0178b412a561e0c07880d3231613ec005827706621dec26290c700120e144c7810b0b52355c1508f4a8217002c13b89ab2a5600bc5a080f101a6462c27d8385131e0cc415580bd06ce08f47a640d382162582017c77b005e034c3a7c65b0dca3c14429875b04da193c128849381f60d8a1e0d4b522320a7638b848281a7002c017896701e2034c14e870101a61dec078802f0016259c14e875b0a5a09d4136807904e224ac4b882771382313c1b39027250a1ec445981010b5a1efc4a18eaf12890a7613a865d0cda19bc09d910120fa0384057956682770d9c09d40d3801600bc4b380f10ef60a7406e875b01a6197c379867b07ee25d4184d235061103763ac867707ce2c841a240d3853a03c4017830309c616b43ae800b12e2259c276899904ee27044cd88cf11b2313c3bd875b0cba197c1e080d30cd60d148808053007e) (ReplayFast.packedGroup 6 0x16c41eb80410eea54ac30c8fbd039a4f8c46b8c630e9a21e4ab446198ece025c0e68a228b23053ca70853d1c410fb657c83ed0a72186445e83e509091546013848487131ab40058041012e05dc48680172a561dd404585a3022a30f43ae879f27c620ac41f8c3d0712164453a8c6316522ebc60d8ad701020c5449c82d323c22dba1c4cc3d14f22cc463c8bb718462b6c040831512720b4c8f08b7282ef1ab402087752a560d5404b8c3d07ae002c3ae87370efa106ca0180b11a560c44142802504da11bc99583dd0aa20d1419f852d0a7e04040bb8b030b121e7c46785cb101a21ec1c4855516de316453a8baf2aee31421aac27506a91cde005809704e631c402087752a5630f41eb87430e6e4f8a3a1c097187a4f8c3a1878f15191d0e04b8c3d1046213c0e68c931792203c5784737860221aa28ec6ad0a391b4e2e5875a8d3f09045a080bc8d131a9c50f45e58d4e31d22d1c57f1605165e54b8c490b56283a2bfc777121515a659e85a3165115963c780228a9f1bc4894454794ce151c2f785e318250f5e04b804114d21dd41eb869f0a9e17942f68a828a9f31542f48a728a8f1e543ce8a6711f21bf208ac54f022914ae81983bc8a3b1a9c544422b801608aa284c4590c422d0426643d787ae29d42f48c5887af17942f68a8482cb1a9c0b28c5e85db31ac4c842738eca1d9c598422b8d4e2d0a09dc41b164e19649a280b0822b306c2f78a74812f010409c813b012e1804091856507ea0f941a282690229025e09c8041045604ec09c88cb0dde0104a05851d07ae14ac194899f04e6466ca56950f003609a404b8856827704e4020813b04570e7c176413b845604e4020851d0a1204ec295c04105da04e20cfc387070a067ca6080bc827704ec1eb422b8272010411580ab015e147448242ed80161e0c96383c306e908ae09c86ef0082502c11542738dde0bb442d422b82720104005878307ae14ac13985190c4208ac2314273808209cc09c452b87ae1d0c139446386ea4b1a139c2731b86143c0138485035618121ebc6ef065616f439b43c384e609c40888344852f09bc08e83448353150c0a381a901fd0a4e32b883a84ff21440f780ab046a15a209cc041113e04e20abc06901d104e6375804101a614648a0940b106604e448c87ce82730104375940b01a6439428c83d709f20ed4310865081a71bac09c80d30082502c419800b0f0609fc28e87d501be055c1ba87cf0ef20cfc1a0941f04da044c49941579066010413f851d02721f5406c886f12261bac8c080d301be038c1e1859702ae1a9c4888393071a2a8a0abc00b0e02055a13fc13901a61bac020800b0f0609fc1ba833f0682507c136811312a109fe0208139224607bc375940b0232370c1a2941f0bee09b404c8951284216f4443413982720104375940b0a1e034c419800b2a7609fc005878306ea091c3ae8f3119d23bac49f86a705260a5c4f78a4d155a1b4c5cf413980821baca05850f02721bac3e58dc3068a1a2430241ab8a8e18a40d585d88273034c26c80410dd6502c2878a691066002c09c851d00d21f5407183c30e02165c0abc6a702ad0f0e3bc87ab08c615fc3e5818882af1d140ab93e28273010400580d303de20cc2cb870109b21baca05850f14d214ac39b85bd02720f7435383c28a57034c419905b11ae21e402086eb2816143c534881b065e16f485a87a90f5a13bc3aa860725e640dc1ee8945158e14aa434ce0d1b76372475847cb8dd60474088894b04da254209cd2f326e21d643aa865f04ea24cc3d5813902225602069c04101a64334363c7d70dd6507c2cd809904da1b1c4a885bd004e1f2a42fc3b90776089427c468f8cae11b418940d3808220cc06986eb2816143c3eb87a30d1e21a430286290f561d546e992f304ea09b419e83e712a2121435c468f8dd6502c28787d703de1e8c19f834110d216dc1dc83bb0c0a40b413a8127016e1d5c35987cf004e217a069c0410dd6502c069450f8dd6143c27683ef0d1e23bc849865d08e1246e12c87489153187445481ee92331cf485a881b2b750f5e48c87a107720c941eb49198a321cf447d84f881a70db406947018ec61c02363c6eb283e166c1368951004e15ec39a87370a120c9490d86c709f123f62a592f2821f043c84f846508b605f421a902a91674d0c2508460913f1bac9059493124a04da344c27504da0e1c0d7895082af1a240ab47e58a621f92434c24511f9217e9a385d91fea0eea423d1d306811896312853f165e4e4a41ec0530689202e02983408f970894363c26d09ae014ca0d46b9881a06aca2285d88d63065482745d797220cfa204c0b71ed10f5e28c91af166a1b1a17dd40f099102c63be82fa80bb3a8c48c40418082259c02e805b00ba1ac402087cb0042370c30085db2246211c05894610d4e1d9c0478abd08122d7a189c33b1079017635386b10bae202c02083d70f96211c05889e512b61f2c55e808110be17bc3b3808f0eba22e43cf81cd109220ac02e947525ba0c541cc82d323c22d7a02ec75d0f9627944ad8abd0dd601742d591d927dd01761d3808f13da01741b683bf067e0c4c13286d287af1a9c02086b128be02c4405895b13ca023c3e5800b0eba2af41eb86b91092235c7f189ed20ba51d4407c2192151202e3758fcb001601043e586b111961a9c1ebc3d7011e)))) (q (q (ReplayFast.packedGroup 6 0x52065c5f1019501fe29f877900fd0cae080811d02221cdc2ab41fb8bde178452540ef8c5a0caa01cc53125f212949fa846d0b7600e407781fb0ff51e6626b87958c6250e230ec233023207948f2861c807b08cc2fe811922d600f40f24783823e46e22a3c7990a8d1d960ca81428e9f09c41a2874d822219920d0c65903411d1e8c787ac807b00f49a04745815a4ae23a1cd671ade1ad46aa40979766025a39bc3dd02651a5e1fc821c8d13143c3024665805e135c2af461d846604642fe81eb031246e425b803c814309c41f980a08c3317c4991460b8cb255d22d5c2130b55107620e85808bd709b461940518262014417a45e980ca35aa2f3c27b1dad125631684948b371bcc2cd45bf8dd6370ca0f8603291d166ea0f859a819305448f294e10156081406445ab94a2086c54240a1a4f20284099459f8de6524c593895c8b171964491457d8eaa162a1a7c38d069d15ee1c6860a819b033491545758cca1a5a1e6c3cd1641154e2fa889a88a7009c40e402f8cba00ba1fac78f12510ebe3ac857c87470e341d743398b3e5452188c5e10b7d0bb62bd833e85cf53841a042c987b61d5c34d42a191fe121405c91d31201022e04591d684870cf400a422b8a7e19a208ac65301d5030ea908458812f030c5d3408b87ea0f9443980418996388201ac041012e00d4045811504861bcc963827106da19ec1ee83f323720404356822b125a1a243b385ab0745090ea958114834f0cf42a5932a822b022c01a809700161e0c08a85a3072e0e3c28e94350d5a1a248148021283e0224866892d0b56114a08ac08b006a025c020800b0cb21dd41aa86ad022a005ca1a836d08de0a841884115801601043c182e704860b9c00580970d5a01041aa808b006a008408a85b111b21d9c0d3826d26560d141ee810107462b5c1c78b6e834f19640d0800b008204bc04b85b1006a008446c876720b6235444188d710f21dd432c82c905da0f740d342c985923142173c6ad006a025c1d5831085430d041368387054204442a5802b099210bc20b83db08fa257c2e6806908bd090e0448242834f49f40d3802b0eee087a0d3c7750cb20f4c2ba411586aa1dd432c83f3210e25ec3d0826d09960054439833d082e0f6c173847d12be117c881954e811700d404b804101161bcca958271138219ec1ca83f7022a1472045c1a7006a025c020800b0aa60ce404589c10726168e3568984834f002c3c18375258e025c01a855300161e0c1ba80410d5a23dc6198341070e507c2bd8113034e18c42d189c1072626122d1c02f07ce13242bac41705ce0f6a19cc035012e154c35683388aa71ab445f42c9940e3164a0c8c4883db07b4164450d847217f4a4380f503cd087e3d0875b27ba087a003c4cd000d0e8e3ce89a487134d6c3ad4339804223da188c31114860e3c517431187220e5c55240358d5a00d2173c6592856121c00384e70d3109ce3048fb4839b0fcc995865906aa09b42658bea83431ddc03c417784da1d220b2c0ab034104be05894092805046e29d84d6822b2c9c0ae854b0265022e2fe8233023207948b583a30eea2434a95809923ca533a01ac00b012e022c08a8041006a08ac097811b0ad22cf43ba8b1d0bce09ca097c08b006a07340bb4115825e1d9c0458035012e010400587830c3250d449781150eea265c1398c3318e202c42ba9402822b022c04b81150f1e25c44c193e2825f022c01a81cd02ee1d7430c81150f1e025c28e808b062217a445c88d70ece043e4c1905a8117450400580970116010401a8619025e046411985fd125e07948b583a323ca4f1c08787752a560262087c0350082025c2f2892d022a1e3c93183d70a1a0fbcaad8817021e18c2097c035012e1d7430c81cd0712059428e892d022a416c2f6878f211100d601a833900820fcc9ef40898c02048c3b88e8d025e08e4a43874f0f460224173449b8aa6155a19cc097006a01042d187750bd616c44cb8273812e1864a95802110d64f8c04b886b0082002c3ae87470ece09cc5a38a9915f6126ca0142e185c20ce22f5c00b0082168c01a87830485154e2a985eb0a5e308a2d1c097125a08ac34481150b561d9c3c786190b4625c49f145a3822a1e3c04b822b0d121d9c2d5861927c617ac25b83d6899303f41e984d6848719643bb875b07a6090c1ba857b1865090e2fe8777227e08e42848fc504850f4e01483d309910e8e46e83a288a7025c22985a3068a044c1e245a384560f741a281010e5e181c30e8bbb0bc9114e2fe8239012e08ac8a085e508a63de43c68607108a1a9c6424453847254748b5833d23410f5e3538c3886231a9c6474035806a073602083f312f609b413a84cb07e6158c8bd865d10e5045604b86a7193100d630c8097008207340458035136e29d4546851d0b561e3c3ba811527c500d604b81cd011618641eb8311125a17b42d5810529ba00d482d4311839a186404b804100161dd422983110b2d114e04b81150116168c9f143d78c32025c020800b1446281c344878f0bda20b450783118162500c188828504ae1d220e6c619012e002c1eb85b1039a28e42298a8c839b186404b800b039a2cf45948b47139e1e3c08289688c33025c0208619133224ac13884ec8c331dd4a958c3c839b1d9c04b85b107ae073449686891f7a04149f18035806a235a0e6c767012e) (ReplayFast.packedGroup 6 0x1bac13a92f301a61d64abf863084871bac6e180d31ff212ac35e421780c61bac121818f0d3e000c10b92eb0b52018c39e873504ea48bc1ad85a7073e35c409c8b16873f4c4490883c90f6d090e03182430e660ee2121c00301ca063c34f821725d616a403187a301a63fe405b86bd23160ee425582750f6e556c917950d2916169c99682431625085e001818f00c60ca41cf826904de1bbc239932282b3056414a821682b3388c0ac8e7488e73fe47ba80d30b5e495c10192b881a73fe48464003877a018c196800301a6194c32887a10c4213aa069c00300c60ca40c783bb06de16a427e94cb08e64c040a78151004e02e4069841f1ae21612239c0030776018c194818f06de11cc3758735242235c425144739066018a001c3bb00c60ca427e832d0006063c1b794cb0e661cc489784730bae3fdc3d645d7aa1a1cc419683290b52175c9968699827216122ebc4ab0b2b3ca43d644a3827227ca239c7310e66128c239875525e513f619e83ba831f0db42ca846f031e213211fc36d0775063e1b680630222063c114823b047e07d41dc83250bae211c27c84fd0dd6370c26b8665235613ac302847d0bb113f6031836d07720c9439884fd0f59063e1b6806325e2063a251c73111421a62121d12f0e62090c78e82990e85090e251948280df090c03746b58eb6197421f44379aa23cf421b8f428bf70db42cac59500dd018e03192eb006a17ea0fcc1f918191aa644783b88d430e9c0b5468d87fe14841e48d708d03532c18f863f8fbe0e1a316c027003a049a1c4c101071116be05680b7048916561b6824280c700d403145918cca14820c7c173031e0eda2afc75f08050efe6bf8c1080df0d1c01f8fdb00de037c1df418f831e293c75c44af84da1902121c9f9247d07b66ab8d890d6a360209ec04d009e0d1a032c06325d607b42fc8595048641741b285910bf211d409e84af0b5e49e42af80648bd30ed4a8084df0c9904f63258d7109d204f22cac1ed0bf21e8c2ca91d70a7614f42e5c4d7067d0bee3ac875705f501962cf86af00c916be2fc86710f451676073868c848725ec1368275048501965138a9118fa2bd45a58c4100ca02040968cf68b2b19c419f41eda0ba07b4148c2910b5e16545084291943a16746394261a5120f441a341eda0ba11d40f6877715561c6c262826083db08b41488261242207b223ad28907a20d120f6c1ed0f5a478cabc8d708523543413080e100e509869968d710a4212b4894422d8d523272103c0bb015e4094934416d90e60d02031c26100c64bac2d44063840e4bac23a8bf314c230445f389f3020a49b436b88810fee08b41b28063162e04b4703816d09860cf47378291053639d48518e84845b2f9c4f98a61020a2fcc2978e312b3603d43e5838716c9018e0a894f5016e02ac05c822d077a194403183328b6f312c0968b2a8b3353d43d544758d5e4bac5138a9118fa319c082926d11021fdc2cc836508e916666338a271522041471892890bd111d65a5812d00ca05b2103c20706ca0dbc23a85858d022fcc5308be7180a27cc58b821524da04149b1447586de1abc3408c11192e289c5488c7d18ce019410a810526ce49b2103c68108ea16141dd902501c6091405b820708b21f122c3ca1d025a2cfa2c2c3bf1eb640941b8872b1f1111d63c58a2718fa09dc17391f71695098600b826088370a9456c43738bda177c540426186e609841b6881c87db0db42db426186da3cec042879d060205cc1308f8907da301464886a1192d0fb667383ed09ee2d945f98a6117ce302c8fc8b1684c30db429083710de24b1c05d84db09c209847c38f8b0d6a3d421f6cce7152232745a58c7d18ce47e45c6437194164c0c1df4237a0f214bc3af876d06760dc20b5c4750e8204a61f6914100ff1fec9758a8f07da01fc2cc8365144a325410a812906ca115c8da4129992a327c8908c3f09ea2a3c2f794a50a6e2d243bc87fd0b0e1614645841b0c0e18b464d8827297a18fc0da827b1716228c0ca8cb7093101fe97583ed00fe450464a407fa5d631943fd92eb144a2a3c10a85a5020a0fb43bc807f025205ac3fb88ad046e1eaa03fc779151e01fc64587f317164ff41c388270b96438234fc33f0682012c80446338d160d822ccc63307db1fec9758c7b144a327c1f685930b32319464a85f9101a129627d85090ca62cd434f43ed8ff64bac1f68a2518f609dc5a48a8f193e208c63284a51019208e096810524da411444086070fee05ac1078215192a116432885070f5a0ef4185c30b0e3d0fb65128c7b04ee2d2409682e71d1e164c2cc8c65192a0fb41a083bb02ce10ac1c343ed951e2e2c1f68c8b032a393447d8846903b1ddc2db48178efa16da252c3f306aa421c99587a1067a1292406c6a319351fee1b6863320ba1fec1b98c6518f6163440647fb8ff6203e1b686328ff70dcc3fd8c7a901b005c64a47fba0ba0dcc632852f151e0db43ce8a2920ba31943e5830117151f2e2f6879307221efa3ced2c727311d0623a92eb0bf7303c3578c9e891740949814475a5262f2a21dcf11067d09ae62885e314e900566ad83f90bfe1bc4a39933b008e00541358095015e036c245903881af17ec21d851308ea2cd406b41fb83f62e742f18a4888eb144c23a93648e6f11b40ca82a50e8116ee13d8ccc8aaf047c12744a584da)) (q (ReplayFast.packedGroup 6 0x3eac13a826d239203b4084413584ea09b4076c65901d9042638f915c81bf013c00d80df04ea214c3bc914e81db4b3c2a0802a81bf006c06dc5371291013e02780c9a282006a039c7590eaa19742c583450f0e19fa027c34506da0d941b7804f06d61d240b482fc809f0ef41b685af024a49e400d83650fce0a2c69d401b8036000c02781192511013e027801b00060d1c80083b704624822027c01b00060db4039823501be0ef200dd2eb0006433413b810900060324497801b01da013c0b685a90ce244ac3469031274a1904138814f01b600d40c3911909fa0c3c0bc81610e464832084c003019224bc00d80ed009e05b42d4867122561a34290903106ca0cf427e814f260204d41128235006a259c389818681db0324001892f206205b42d4801b298e3c140a780ed234204f4346803501b7148406d40ed8006032407685fd232a17a484d40ed81923c1400d852101da48ac6b8829081db000c0648345125e04844a04031874e08a46c18eab1e36390c01880ed02121f8c409888b05363bf41da8f6c819309dc429800327be05b42d4801b0192468417382ed004e00bc2c8808f006a036e09a89f28193000c866800303aa09d413893df02da16a40c888530036036c8ca84fd019200d409a41d58cee0d1432f865d00a5036e290872f09be149406d94870a1a06fe090833d0789064600d8003011e4cb4a8691172a564cac013802f2a3a0cf4a43859082db0db41188190826b2fcc58b80490fd9023e1cf84410892360a024cc1117b613d4602401b826a4bac00d922b07924c4420f84e9251d006e6e1813500061e8430085f70c0617f49d2801b04e20ca442d943f0e1621b48d182c28037000c30185fd0f42006c02487350e1a217a024c3b9065a1cc42ca401b800650d430081350c0640c417b814f274a16a42fe85f70f4205b419e86412346460400d9301011e35c402486bd037d006e2fe86030f420ed400d416d800618042df41359b86000c2fe86030c021e843db806504e209d4975885325e646ac79d80210cba206417b943505da24f426b932d019203fc04781d52601023e04789bb13a6278c4f989eb13ce0e3c21640658f4251ec33c865d1079006e11a93d48007000c82e84750036370c0b68135067a000c032801b06de41743d085f90bfe07741f5827109ae0fe4799835b1ae21cf439a83b50e06128c980813910ca29821adc00300ca15640b6813520ba0d9400d833d237a17e42ff87a107d6135c138826d0d7a3fac0a880ff036a468c49b8384826b006c09a8dc282d30d6c2d78284826b000c0b4806582da019419e801b026a000a032c00300ca006a1fcd11726221cd21edc387081210ba032c065054f1bac32f867880cb1bac33c865d089d006e1ed826d07fa0194001905d02da0d941ed836f068a1574012814f00362c9c1fc8f05013a07e425381dd078e1f6c3dd84af070e0a9c5b28b1714c22fcc5ed8ac3057e145a257c42b085e53f432944a7806a27cc5308bf317b62b0c04088151b710ff61ed826d004a006c1e242a790220a9c3568b1517b22b0452f851717e101961ed826d1e0a01921edc00302da0f6c1fe84a7009e132c1b7866f0eb61ddc9e644a7800649e449843fd80060f6c1fe83eb07f2132c43980651c4214846b89019262240ea032c03500c90f6e00183db12f511ce1a281250789113e439834487b705b4001833d077f09d41df4065874e01940b543bf8996158a114c229143613cc4fb4359a032484481d41f5897607d202bc05714da2dac5678c2d054a06547244325891e30fa14ac2bd058202b405b80bb0b990a4601a83be847f424c83a416d82da0cfa11dd387138e2b8c54d8aa715d22b743fa8a3083eb123c58f416d800608ec13689a702d907760fa81dc847709b41f5816c845313c427b89fa83eb4f3c14840d38eae0f6a001c0030bf611d2001c0d31e0a000a069c00301a64734371823b03ea0ed4453873d0e0a1924255885283eb08a42d380d303ea000c11f91cc84770ef400180d306520c94381823a847f214c40484a7288508ee371873504760e1c27f90e684774834a5a422981a62134088811d00061b8c11f823b04520d640c3c2c70cca519a069c0031e0a000c22784730d020e1c42980d3203248ac81d84c90d0d034e227857308e6169c001868125d618dc19e88c7076a1b943d183870406034c4298d71030e40c48c185850802259a0c3c4fd0b5206cc25785c5052a056479f8d5f1a4a35446be818702b50a5668c8e23052a38b22d3c341009618fa2b9c0030ae6406442988c5207515ce227847325d60eec19e85a9118e4c041de83850182039c6b884fda75e27ca275c75f10e911ce180844f800611cc275836d04da09c432d86e5089e0aec18785af0d96460c8e244eb88e6000c963865b0dca0ee4071c0e3293911ce001826d04e2113ca3283bc889f214c372865b22322bfc8e2418f858e1b32031c7112969000e001818f00c64a241a2406380c6063c00194c70e9211cc69d8003089e0ed419f447390660a22227c0632336063c0018615298e018c37594010cf6374c6e1922b0cba0d1458084b7095635c434c439f9f2e113c6bc435ba1460ef217ec2fd25c6351414a8f1285fb3c9c17e8f08848701341a442178cae0cec2b94003831e0f440318003042e0ed48e48217067a000c0c780630486) (q (ReplayFast.packedGroup 6 0x13ce37086df188111fe23f87170d950a6e057829a89e306546e043eb87d621ca1e7c4e907820aec38c87ac84fb0f3c13e44e98f4a2b4c36542e18906540c17042c7858e1c5401544dd8b861e9a196c6e30e060cb48c687390eaa519442c42df8a26141426a82df10b1135690680b7099318bc873432da31a3fac19642bf857e21ca257c2c700564a9436586d10e320aea256c7b1070e06bcacd426b84d617b42ef8a7e8687032c485834309531d5c8ac94e4894f14e42f981230415128e371870303c21cd4a3280291fd5123e2f9891c86df186c2f8836f0145122e10d8213150d0e7e55389c7069e2b7210ac21508ea086c543436586ca0e7c5594479858e23a21cfc365073d11d64f0821514a511460df806f15dd113ea8c81268897319456c8b71165624e45d84449842628c2222cfe72a660e5452243979e420e5a220cb7d16e221145ba43e587ca21ca21fc59722e110b618d909c883f0d6c513441797960e5454743f9882e0fe2045c12501150f661ec8b6a883b017c04c841b815606e220bc38f07262d4a1fecc67004631f21fdcc670bbe32320d6c387070a07640d643f9954e0e3455943d9974a2c7c5678939187d0f26632841b16e1034e33180d30d290ede0708526876b4acc6b842258cce0f6411242c98cc60b221cfc39514610e6e62d8c6709ea30721cbcdef1f223e3c4698d7286e75554175437186e6314c2f18a76865b1d5419640499f4e01221b7c5f126910aa61548c6086cb0e5c1c98a52842b08541098bc28117132c045435b969604b463e434794da2dac58f8c2d0c262e92196c6e3104a1b2a18fca7716e22b6460e8c530b6e02040ca8daa85cf4ddc3df42e18e2e1eb215fc48111fd0a6e213845c85271e443c98b7c84ff1e443c98b7a846329dc6298b71183a1454625422d98ce289c5488c8d20ae2e32032c33900c908a66338b4b152232342dc8b8c80af015c247812d1849089623c913883bb105c1e789150d3506fe5108c610b4a32420d4c96b144d01be5458a2118c2321c1cb839a80cb321c97c8c6080372a446338c8d171a289c3f98c96801b006c1b684750019006e037800d80ca006c00691a0827b0cfc134880a80370194006801b04fe019400682ed0cba0074013801b099e15b42a0875b0ee64f342c88665027905e6013877d0839032637c829280cb0324032801b0f0200340bc91a503231a7c1af408f857e13545224065801a0ee4047819100ca00340d481dd037e0d020eec4dd06e106fe00681bf0096472c0ee83c9084209b413885c9040d077600684bb04e208fa0c8c00d06820194006801b0cca133c08887790cfd05e6032800d0682057e08b866480cb006c0328781063e532ca63800d02be45440bc8191234a511c1a4869f201d064600d800d00ca531ca65831f02be05e43c0817306921a7c31941798f02454429b8117087d057e032831f2996003400d91a502be0194a63801b12fe532a032c00d00361e240068341032206a40328179001a006c0df804b03ba089409392c7004e4f1421041dd80960774112c1110f31077629086a503e64f320d4c01b001a205a0c8c00d068205e40c8800d035204740df81110f32006a0dfc00d067d06a6261828927090646006801b0322044408e84cf0cd1064600d877d02f21a9432c8349009606420bcc00d02f20d020c3c4d729261e84a394179801a0cfc08b801b0a6e1de435a406580ca023e19681ef0035019600683b8806306e4921400d80624334006403180360034018806503ba0d12032c1130246023a018c01b001a01940bc80730b3a4654018414782260484076c6310eb501ce138859a8063006c1b2836f06da003403283b502f201cc29093df06d606ec07681470f4207ac0f291df28b22374980803109f9051e1a2941f05c228542c5867281db214c010406580ca006c0ee80ec82731abc11640ed80ca003400d83451d1a40c4047c1210f2a2c02032c00d21360034032836f0036148409c827504da03b40478853052104e61a2800d00e7044c0df40658036370c2fe80650e1607bc19e8271046a05842c591c92a3a2852027cd37004e1222006c04f076a0db41b783650036061c0068147044a40e4332802f0de212dc47383fb02ee0dac3d180ed096a01cc19e8271045235c40d4920f046244640ef81390e0e297a0d4c543070a06a4a6193b90b122104360903a844b12a457f4147895a4c32006c187009e006c332802f11ce214ca8d955b0a86424c3aa858b27da051c25d800d22b9061e00d818703ba0892118d4592ac21622114c3c9220a108439a93c4844b061c1b68365003601cc335834527a61a920eec66f02c105b60b68a608273077c09c8a6080e719d498f8072830f061c047801b06ca0db40c8826d04ea03b4027885306de05e4148418780360d941b6819104da09d4076827110a6013c0c3859d22ca370c979850b0c8619742109312832319dc9958072830f013c073801b03de14820bcc32d03dd05b65ed8be713e61b6456140df824a1f9a027c0df009e0db41b7801b077a09d4136802f096e03b487785af204a10840b6848b1ae24f320b6d1c9123e12ac2808205201e556a0b4c1090521058699e9439118504f66b89115011f023c2288445089635da084d32d1b0a1a7206fc01b2282037a02ac055115d037e027836d0036037c1de85af204a) (ReplayFast.packedGroup 6 0x502c3e78151116605ac05b86290f5a240c2ec416b8b7a13e445341518e060cb203fc00106ea0d1400688e7081a061c0a8807f29d605ac22d846109b60eda0b5c3e70942121405792c280ff00041ba834502d610340c38151006a003403f85c328b603ac18584811bf615840f6400f801e2ba2240c205278a40941de421d843a1eb2185ca270d46288210ed5cf040a02bc27092c2840b1c7c18581b18b5e0ef20a8c345065a1b9438c87a3241a446424085c709ae272c0a880ab040a0ccc1de418791ce003430d85f1100a53942e886710dca53ac05c81b1004e4d1c3c6910308bd05ae1ba800d07e60872000c341068a061c0008375001a1f5c13a86eb1b8641f4a05816b06ea0034375940b0a321f3a344ca3105a22912118c23118c90a6e87c80470536025211dc657062505ae16f868880df2634251803480030d040c3800102d6006c075823b0dbe0a4c351806e8ac3437c81683bc82d70dd4006816b07de214c01a416b8c0a3afc01a4001830e0d041ba83a7068a12dc9ae85610b8600d4047816b092202e40da8001019326e451089d513a2285c06489c680030c7c36080010d8b1a8c57746c18d462a2a000c1050d46000435ec08118751a3e23686a318751a36047874b0cd21da43b58b32817302dc05c87c88ac30d041ba84b7068a09d4136800d0dca0cb438c920d0782009c4a844f193fa26e44ea89d1142e13c44e344f389e62b3c36e8af4865b1b94a5a920d241e02b43d68ff50779061e1a08375001a0d14196826d04ea482c265868f030d0cb62b085c3068a0cb434686bc8b8753d42e146bd84da09d426580ff030d1a360da95610b7d003e6488b810632003a309d00d0f5515861a08375001a0fcc42944d590da483216fc70304da196ca5a82df08fe1352196c26d04ea132c2b042df865a0b7c42c8685241912fe25f8a8f0eca322a2d5c57f06e2165c1fc88eb10fe16ac2cb83710892084a2efcb8b097e2894547861319150e361c68a5307222d4a1a3c34713f90fee21683fb0bbe2ce45be868d177d145e5d2851713f91aae3c887be869b06541a646a58432290a34ec2190745161e2c38c728d370e1c21780b92a421f1234cc06d01d623ac1738889165628246258c5b2832314a2dbc75f196616dc5044695990e2df45718c8b0636003a346cae32ada322a216cb7116562ec456c8c67079210b2308cb8d15ea01d464b9441193d17b657a841f193e0a9473e45d3852601b41734541948a178c5be413f8ef604fa009c013071a15045a9401385260214467879f002623aa2a0c0850a82294a29cc27d0cf1004e43d8895107e174c0a185ed002614e4308414394ee29ec83c8a86802717b43088013032a050c59f461198da41e464145ed9896314c8568c5a8ba72dc45ba9079170115565488b8d00ea2d2c3088c8c81930cec0ca80c8845b0a4c467879f10f620fc22593770aa9084e5e68a9122e2289c109822c8b57278434685ec873f0e7c55945a797962a3c5c58c8b18ca1aac51244f7a31a1652224c4d90c2a112447284f7105e169a2c2c4d90b0a185428685aa8407242c30d80cb0eae268c10185d28d1f1d542cc84fd01fd1a3652989e1020a2ec2343d13b0f9d028e2fb862301451a065bf8bc107322cf2105c20b090a503405c91d30ba5127e9be8a53174a2f0c5d8849f173519fe53b9373150119a63348b868cd72e1c5458c870e522d122fdc5fb163631ec5998add12722dd2334ca8b18ee321c61d883715dd08c663086570461199e63b8c610b1a3242331c6d10d961c6490642a185424a9447f45b9848e16e2329c77b06be194687687aa8c9b28d41cc8a408c930e34ab188e48c7f4d0c312463389860f6a30ac3f91f8e142c03a45c98b92278224dc75f0bd2282208ad0f11882327420f8af5191a319c64f849b08da195c43e8e6d10ce22d49fd40318bfa045432691c70c4200c22ffc29315662c145e38ba517622d4c04b8bbf17961dac3af868e8bf72cac6328ad912722dc22f6cbb9248e2ec2258c50b09621d7c56c45e98ebe314c63285b7183a11b46584533944e27f45108a11142e287451285330c122b522ebc2471566294c58285d7174916e62dc89e08baf2ee423a8081271d0e7e54d839f15d1073e1a3937d048e0d3c24581ce8b9b1e4c4ca45518aa252fa251d1a3231a128c3aa8858869f28ec53d8a45069e2a1a28bcc3516d62c7c1a78c2483f70d945598a53160a2e945dc8b5303f62efc28b8bca8b4f084c2d345c99566294c5d286d91761170e0a885bf8f5a02dc3b745b9a6fa271c4fe89b910862872282c24726fa0d9428245a7947629ec3fc8a448923327c6208b4b18fa2bd45488491191a145c5c645158df214522cec8710229165e3c9878f171516567ec87a88b0b28744dc84f7132915ce1b593008abb0a941d1455993aa289c4e389d113c255b45124541977e2ec429cc01317850e565c08399167d0e361ca838d14890fae1f586a48a0b1414559450d8a1a112672284491f8d149e5c68a27179a2d2c63e834f192d149615d87190f511436286850a8a271b143d444ff95222e3451384ff1799143624584f68a171e7c7e3884f09622a9c1cc8a9a8a0b294c5d28475039d14065598aa7138e2a6c518861315c513fe5a58613191908a603a822889fb4aac0da44f793aa0e644e844498892271a278c08109e1))))) (q (q (q (ReplayFast.packedGroup 6 0x31e2c68b3e813713cc5348331063a026c16b821701531a8c63b858d18c1026e198831d09e629a41d982d680df0c7466e40698d4e268200fc4d915362a9c5188ab3060a2ba2000c0a900de1bac82c800101520db42a885230b8601bc000801f01521544272852326fa1bac1b684d9013601a4a75935f0052009c00e83cb08fa02742e68f3b0a0e370c2e381df030a07cc70c8b1707322d9204dc59727522ec45598b05178e2ee45a98ba517862f2c3af82a506761dac13d86570a5e163404083130ea61ecc235846910561ef441f83e105aa0b4c0e483510706099c18b881e80d30004037801f01521394375809b1e760174a9d834504da09d42068dc30b9a1ae4063810302fa01a407f85bd2ac21eb2081c18922c221a414c8cfa818f00040c2824881370004037801f0152154427285230b2e4ea41b684d902aa026c788935d28b6370c14790df02fa077c0c995610b5e086477d8ee11db238747328cc91dfe0f2408181d3132a1344063834b17550a3e000836d00de007c05485510a46026c9ae85d1049302a46e18275000201bc00f855109ca0db4124849724360a3c0c99561297e1acc3d580270faa039481183ff03e6302c58b857b16c90a3e20685d9207e472204dd3a928f60a24160809b1ada06140ef81930b5e08647708ed91da63744664828f059a4e74553409b85fa206c78a809b0ba34d040ef45cd8c6223f22e1ca530b8328c418a85c08b5f2cfc648857b1701154601a85238e06196ca5a9469241a51ec15d45079276148c0ef80e1268113963758d0889930c5455240a980020db4037801f015200d49cc84e50aae10b404284c889cb0db401a939926fa0be421684c98ebe12641ca84c8893300d423dcbc70d462f321cac0350b2e4e6430a88f304320e5439340a980de196c37280a902f711ec3318f0481530004037801f06da136405482f914d205ec279849914a613264ee82d689330cc478282651e2212641d984a183ee1a8c333449997622acc5a98ba5179a1d7c18c879310e90ece27983b318ce01d45c68c970ebe17321d9c4f3063a085c10c880107660e6c27a88490ebe12645b5421795d22cfc6488461186905ee28e800100de0db410b80a90dca196c19886731e0a0f9c788866309ae1e8c2e389cb02f605f402a42178dca196c0378f050cc646f48e2401f803e085c25b83d58be2186c1e3890b019620d4325875707aa141c2a894e4842f1b9440241bd83c2517440d84c883371b8c381918d0eaa216436590e709ca2b4c3178029016e0aea037c1bd00020db426c806f0b5e00d42d6819b0aae143c79d84a1177e2ec45828bc717722d4c5e18b9b17961d7c10b44a1897e0c5425085c08a1f1baca05850e8b83291451d8797151d128618a85ad076e1d7c25086db0b824e746418b3f061632422e0cb7d16ea2e043048988894312845c5419b80de00040de85af03360efe3028dc283370db409b819b068a09b41df419b806a07ec25f83dd0b8617045408a8714da29ec530819b151d170601a85c08b872df45b58b7517162e040cd8b648b830c5425082a5213a2cfc58b8b1f1666066c59c44a189422d222d7c6eb05be3c12037c4b700dd163e2508b8a80df00040de806f06da07140fd8e13097e08a41b881ec8863163c78884308b1f1baca3d9453051210c22b0c293150229b453d8a45151628ec5478fb908da1da411d4431897e0c541db83790a9a0cec2508939086219a22a6cb17163e2ccc59c8b4909970f7c2c786b08943322c1858c9a86f32e1c57e8b7d16d62e2c13d846d01023c9404d8dd884531bac28c873d216a502c40d868283db07ec9d481ed062a0b5a0f6c1fb05264ea418a84d9076e1d7c9bb88d10f3e23ac7f38829107e21fc250866b07b21a3432b85fb010223245b2837905a50716381903b296a196c37590e72a0619e49068ff70d0906f6000836d09b20d1413281ed037a155c24e81c5191a08a49e48c96838b071455986df012d0716538831d097e1b7c0e282d794ee291451d875f2a69071636f829314e213641db875f0026234428581c505ad12fe54d8aef154e28c41858ae2893b01ec01a446795ce1a0496e407b80f6259a0dec36d04ca136425f8293270e13cc0de81fb09221a54171842d093a1d7c3cf8615107e01fc23683d885c709d413684cb05c60fcca6942e38d5e4f320dec4bf09e64e1c1b684d90cb61b9426d866308ce025c24e81bd0ac22a4204bc293177e2ec45298bb916a62f0c04b875f05c512762d781bd837a2a1c53b858d14f506f62799387052613641db875f0026234447286150a9a07140de8867209a086424e88f5184d16be2799387052613642b08a810dfa2a1c53d8fb909ea18248c9456185260edc3af937705ce239430a81bd209a08642e08c82897f09d413680350cb61b9433184db238a25444298027097d136e372865b0cc6214ca4984bfa55e51441e041ed868a09d4136826500020db426c84b703da00d42d6939903f6124434a8041085a0dc43af88d10f3e22d441f83d90cd6505c250c4bf171507b61a284b70cb61b9433191d9238a07b442944818632118613d80811bad0ede6298b2b18c22dc4185c1950af50b8653b8a3113ba1d7c7e841ed87ce0b8203fd2db192900061a08001068a01fc0a88374830f483490781b082a300343eb827511ce10343758dc320fa) (ReplayFast.packedGroup 6 0xd4a5289c90026165c05493750ebe057c064865702a22ccc57e817194762d2c58f85151671054632b838d01c60cec45d86a302a103261c68c3b019232720a8c8390aa9038e5c386a3171903760508034818f031c59940c9978e063433540a984062ec2050c001013709c47824015802a2e02034c0030001019610c817080af086423a40159786320c54381950b5d000e050878304e2000c1ba833e8027004c59987691689004e3b5876d18ed003e34b8014800303240328013001a0cfc007800107621bb416f850e8003003c00980c900020cfc0328057009600346e180dd0c0a04440a84057801e004c0648001067e012c006811701b9003e00780570002032400980650202239c034803501361d34075409b94e2023c011d3990b5a0b9c1fe86a318c1003e02b806514d2004c0648001067e0994080809b011e01a401181f7019602a400740cb98f632542c68c648047165c27983fd0d4631dc0118c6081370324009803500d3196c03440578a9e026c009806501924174103895f00020cfc065818729c2045c11f804b001a18c41f980690392015c44684a680af121c299832500ae07d2065c17f2a9d026e00980c9067e000408b804b0c6200d4034c6e50772038c1dd40138196004c03280c900020404034852301ee0ec404d40f7806a165c5e18b05178e2ee45a98bb1046e2f2a04dc0352752021426c810101ee170408e8111003e0c54318809b1e76374c06ec26d0b99007e01a859715b21d7c00f409b8b2e026c3af80231fce2ccc1cc8b748137316c5b88b2b07921a72034c0690136037423d8103810a10b42e0875f07290376378865b02f5026e0808069010a1364279809b17862ee45a98bb10ebe491483c409b80d213cca9680850662136406e81f701360c74037810281bb01a421d8085066213641d9809b152101be37281f1051101a601a865b0dca05ec38084d914d201a44e0833101ba1e4c66e806f0991037662793e280d31c0403481f7133a01a482d88d511be20bc427818121524b7423386e101b9032e00980650192000427280ca81ef0e7c12394e109b20404a9685170b72175c1a7848b0102372a06ec2190c99032e1988117023e032c01a85972732149c1cf80dd0aa6135c40140dd820254b4282937d0b0a0c6c66d40cb857e09b478240138196004c26c80650002040406e81bd006a143c79d815f03e61b6c07b415f806a2d245e5858f151d037603280cb077e004a065c01300ca000408f88cb09b20404a96819b006a07ec28093a9039e16e2009c0cb00ca0324000810101ba04440af8185006a1e740094185844a172a0afc0cb00ca0004080815f09e6004e00980970ebe080a0afc00101ba044408e80cb019200d432d86e5067e09b4331812992a2471207bc5d30406025a06ec0cb00ca1364000810129c203ac06e839f0a4e0a4c2db86df0d31037600080c90196130c316849d020254b40c283c1057602ec38c84832075032e000815f0002032403280cb07e6047c080952d10a60612065c117023e040494493cd0a9e16446b8952d06b20612045c0cb0952242a032c0c900020374006833f009609b404580170fbe049c03280f729c9019600081b701ba0034064833f04da022c11f84b70d520404a70862d03da12240948c3d006a023c4e4849b0922019435041ed8cb61b94196829d0cc5037625b800101ba047c06481ed0416032c1a19159081a5392105c0351392165c9d484d903f612fc101875f0ac2082c24886eb04524d64218420b91ca4084351866a84070edc53b41f3897e2aca0f6c0dd0002032419f826d0cb61b9433181110c82214a0c0cab1154a2bb48d38a9881bb12dc0648001020254b40c081d30dd6201401a834703f614049ac85df062a07b478b946d01ba0a941bc8a4481bb377c06e8f4e83db3d646f180dd88da03720e9d52d020206142f88202830b0cc401a8597275213641a381fb0922140418e8de319b603742f0844883031b9440286e50cb60324000833f0096198c8ec862d06920f042748c570f5905ae812900d0f59050678b81b105150376540808118590326000833d01920504006846f01ba06043758dc30fae13b46e9940b0c0a05ac3aa89168303130c07594e303020b0401a808f0b2e4e640c281c48393474c6b285be838b17b45c6418581d61a8c3608c77055228820c0c33d1e090376000833d02820374006414180020cf41ba811f01920504088811d028718c46e9414189b204047828035010a10b42cb93990ebe23ac43f8143072a1262064c001067a12dc0c0800d08de061431681c5019204a637587d70a32253a064c4c3051218b4006952d29c6040461e80b923a607242a38489006a126c04781290922019634680c9063e01942b08a3080cb01945778aa715ba2b8c56786570a2901969bb80c9011e16b418c8379054a050443e926d00ca2ccc912823a828320a445a82d302821af20e4c61b0be2082c21c85d50eae139c10841c5898618b425b865b0dca027c40283cf04850616006833d24f204948ec808b07e618c437291d70eae1654131934f0f51060600084b706ea060408f80cb0a8e06140e2803503f612fc11481ec830b000425b83750302032c08f85470222047426c833d02023c1401a9399085a18c43af822d07ba19da000c001068105f61d68b3882070b5c07fccdb0729)) (q (ReplayFast.packedGroup 6 0x1960068537236a049408b80ec804b02840128fbb0002032c5a58b8d15222f348a08c9700ca064c0ca84b31919028601280c7014203245e640a1804a3eec0638001016a00d42cb94a500ea2d2c5c68a910142325c4ca80650ebe064c0ca8c6729b63232012c0cb018e040c012877501ff1abc5cd4025819603fc0818bcb0dae294c2cb838d018e00045d280a1178613d40be849f176204bc09d83550ebe00941368ab30fd60f120bec0c70c1600020bbc3191565040e06580ff018e0004050952b0c16040a0b7c5971fce1d7c21640ff816a031a065c0c9018f000407f838d018e01d464e8b4b171a2f3413d876b06764504479860e818f031c065810f8e9e118a065c0ff018e00043798271021e45042cf80cb02ad043e04d80c681ff031c04d8034818f00040639141006a03fc57a8b4b171a2f344798c9f062a157207fc0c7006a05fc00080c7228200d4198831d02061704087930b091e0dd49c380fe82af1a8c5a2410f818e00d4000914126fa0c7419881030b8203fc1ba811f05c60d12063c4d90142043c0638075193a2d2c5c68bcd11e61832063c10f02fe0284087800102fa05bc0f98319270e055c063817705ad05f6087817d02ff1a8c5e3417d8142043c18e800102ae4df406382d7121205de00a80a9052608643af861482af13cc36f816f03e5043e05086ad018e26d426c810f16862a642b48a39167a1d8c18a934c821f1d9c08788d511be20bc427818108ce4b7485483990d49031e06d8000802f1ab400b40a1a282000200bc5a30dc20f5a000c0012a56005a034c0691502178453640698bde178c616401f95f20f948de4017800220cc03480010eee007c0ab801f00021ddc27e80a1018e4e642cb808f002e003403486590eea0d54248809d0eb60f4c24490130a920d041a280fb06da0bec075849b0832184c0ef8a81150e29ec1398a6c82af003432c83550eb601e42068084802f000400f800d0afe031c3bb84fd002e166427d80690cb212dc1aa8aab02ee02741a4871d08b20a1431084f1017a0c7c12083bd2b764c042c9959119f629ea042c46f02ed019ea5a903b29e24fc200fc001106601a400080670192028400f81031799007e9cc8597010a136400f842d02060c643af8a53160a2d4c5dc8bcb17861e7c19d82a50a5e1634415883f07060b4c0e187ca82833cec6078b65054a3d2a06ec6610eee238429282b52a0a00942a440c9816a00d2033c06900021ddc48580dd016a0cc403380350eee165427e817106e24e642cb842d0ebe0504555871d0dee00d43bb859509fa05c49cc859709f60c6406486151042116410784ef0c4216cc02e81570179019e19880b5006a1ddc2ca84fd00ce05c657a8b8d1522327c5e68c8d054a065418a8ebc80cf00d4216875f06e24e642cb806702832acc54d8aa7063a0e642224067806a10b43af83712732165c19884d90632032416b886311a223943578849105240840fc8b1716ca019c16840c994a62d4c5e580c9177d037605a8035273210b43af85aa80d30004419800100d20734006406980d2028406380dd05f20cc41ba82470a4e0e7c2ac8319042a3b8a06ec0690142031c000939901ba047c1988597011e155c0fd8491063a03dc8d887a1210d03de9c385210092338447286af209a2d945fe8c0514c242b45f940dda70e0cc49cc8597011e0dd41238527073e0c6466d8ee30a1a11d2034c0010bf201a40008aab000217e427d871d01ba047c41a85670f6a1bfc11e80bc81bb031c05080010eee1654485833106ea166406e877503a6559206ec0f701ba1abc58b40dd81ee15649cc8597011e03740a08399063a336c7f386af07521f6a0a0cab317960c647a340f7811e124427f8101001d03765ba8b8d16a615040968caf0891032615281951d79031e01a80a1816a0002034c4a50019000600080c700d24c8c19486ef001a09c43eb898700fb2b4433d40698192037405080c700d200047e680170d42038ca5289c90b2e1bcc1388177100a52849ba807d01ee05048b886a30671050600981410cae05f40b88b3282fb195c19d94130f6505065458a21190e0e441a640f7a94a318463386f9046103260638069014200043798271258e4bbc1b680eb028205dca5090f905fa0c841938ad113521fc2063c0690142000401a80c902fe03dc5958b3315fa2cfc51d8b05018e061442e817c81ef00040508069019205fc01a93230bb6061442e80a90dde0e3413884630a1e46e49638f3b020204740888183065603dc0998877110248ac25584b52042213c4c393510cd63c5c5b2827b086d0616138846328f60c8c1e182891ada3cec17e80452aa505fe7e68619006a004c9ba80a902be1bbc2cb827108c651eca2983c3051205fc57e854d147505fe0bd817f030a2a2c63b8c870996302a0c2c33b0ebe195c2da88bb106222448d38bbf0fca294a0bfcb8716ea2df45b2827b08da0f7c2038f3524563ce20bdcb6b14da30ec5d2830b1859032605080690002032401a838d0b2e1bcc13884630e9e52940658b2b167e28ec5a58b05163e031c3af82190805032e01a94a5010a165c1c680e301961d7c0a8cc610d46319a065c8b911ca21248109351093101fea528bcb18ca30fc64a80cb193e01fc2af40c980d202840008fcd0192186c2f883d506ea0cfc1a0826f089d022e04583408193) (q (ReplayFast.packedGroup 6 0x5c126803480631d6c497912b2282087c2a44017802e00d2014c6c70019005e0148001003a24bc60a806f0062128c01c80170d5a01b42d18793071e1a9c1ce8b4280db31c440785b08073128c35386ad170900c632d800d02ba09c404f82b10a9500760008073000200c46e186010dd644ac419912300da00d42d693a9003a2f1c5df8b53160a2e945d88ab31796008e32b853108da1dac3af8312803b00c43758001224644ac0369359003a20cc01a8dc30c02176c08c815503760d14132945b00461d7c6298c1d18ca0f242368cd880470fe49d485ad1172234447288311052408422583d9004600e42198aef234e2a6a01cc5ad11ca4134467887b154e00e49b4406d8816066a02ecb8d16960cec3084031810200c402e877500da03fc5e6406d800200740188081125e01743ba84b7023246e430180a9273201b4149842d0ebe185410787cd03ca3ff41048188815302d4040405d800202044978031003a01749c580a9179a2f0c5d8875f2a562e9427a86dd177e0a4c1fc8ab31172239418c88c1209a1cb435786f7049a2e6ca018bcb24be2ee2054c0812a5600c41fc84f30002007402e938b125e0a4c054807518ce2bd43af9378815300c41fc84f300020074040805d271624bc149811902aa06ec18e824d085a05bc3af88e511d6234430a904d204221fc41483d900720e6454d8b49214a0b4201cc75f17022df45c585311fba18d401c4081803a02040188293096e155c036847b0aae1d3c0544081806211ec0408001003a04648dc8031011e4e2c14980a9818e1a8c054402380462e2a054cb87168a31840548aee818f2e345a58075193a2bd496e90630fc102a61cc875f1c89023e49780008103000400e805d8bfa450430e4031806a02d424e8035016a2704000801d006a026c1988029006230540378017010201743c8879304fe2a8418c8b770b762bda040c6ad11ed01763ae86ad117220c442481810d4e4b745c28399168500c6746878309b500a6012803480472d248d38c9a803b00041ba80230ada1bac895883305da10ec0148027003a17341b5826106ea041a011c05d006a008c01880010ee20dd425b8080810b0f4c3ad40318002008c3b8805d006a0dd4018808185da0204a9580648103133c0bc40318002017401a80230ee252943bb85ad0bfa44ac27d91410b324bbc243842d0ab231342f48101022604841fc90f111720b9c424843f13b200c410784b08047000402e80350b5a0dd42b692c707f610b49cc85590ebe008c25b84990c2a086c027c0c9192d008e02e800106ea15b401a92c7085a1d7c2ac939907f610ec2d680230ef24504267884b009e12640818615043603b2011c375258e00042b6805d006a008c032c0eb0101008e00083750ada0174963912b189a04040898121006a4e642ff842d0ebe0fe41fd85ad0c2a008c107803080bb000402e87710ef20dd432d84cf0dca4b1c176806504f200a4013801d025101761ba800100ba448c8e686e30e0617f40cd813d004e0074619818f05b2078202ec0b500021dc41ba802501d6017496380818a4e0dd4198839f06323d6a032c09b044a0bb202ec00106ea1b941768029004e007402bc95112cd009600080158dca44aa000c001004a015c02e89090029017642881ef06da02ac0784015804a20cc012808f00ba143c047800100ae0174985802511521de400a90050dda214496391b904e204740888457026612d406682f101de162200ac03501521d7c00a9387071a16b40af81f3020a1b6c0328081160a4ecc10c890681031d7c8c382a50db64e1c1c68649290a0fd2032c6db0ebe2d4c10c936880bb009400088a9011e00d400a93870b5a1de427e8851090e019405486050ebe4c8c27b93a902be0414065803503e6057c9d4838d0dd654ec02e8085054a02045a28b1f1672195c23691ac810305ec0408dbd1baa065406340cb83e6465c8c380ca820b00d42e140cb81961d7c0828b0527662292082c2a502f604145df8219062a0e8a082c1950621032e5b58b7d089a2d92032c00100ae047c8d983450cde4f4a02bc0010ef210140128833004a015c00081ef0fae003202bc065004a00043bc808f006a02a48a08247002a032c231803506e20dd427e84f700ae170a065c37516a6275452280cb0432041414484c31c2d04be48d836882072dac5c38afd16fa2e2c13d846d1e5d023e012840b00010196000848f004a20cc000877900ca023a076cb3f192230d46418c9515d209ec23682a51e3d023e01288cb011d015e12380571d663b74662819506f60df4645837f15c5032e5a98b8715fa291410c85e6811f00048a083750a6e1de4a5e80250816013c9638035002a0e342d6837509fa13dc9d480850b86091c02b8eb31dba33140ca837b132a2efa042c03516a62a9c522831506f10096012800d011e1dd404240c784f6321a047c02500021de41f68025000202144849141001a4484276808f04e200d42d6801b273202863518450811f0094006808507de000432d8161013d0216012800d00021de48a08085025e0a2403280a112120da430284fd0f464bbc36a80c7011e327464f8c8d15ea2d2c5c68a9104f6065475d408f811e4df407186a30d8230ec6438c9b0e6e2bba064c6a31921021613680650109031e000802522821de4032803501431de437284c70f45) (ReplayFast.packedGroup 6 0x12600b810f0092000400b84b70de201d401a93bd273201fc33983850eaa144a03fd37506ca29c41ee83ef1e7648f433f8ad918ce2ec462d8be70632259203ac0170cb6556c00b83ef00f60172024c34106ea155c00bc0170eee012403a80038de609c432c800327ba14e203ad1b90091019620b807e8093005c02480258eee000432c80250eb607041e689c5013e0f6a024c01700830d14012c0010c6e1ddc32c826d0eb610041c384091f81005e00b8041004a0a5c08886f304e218c433a4041a372009600b80250082047c1df804100020e14012804907b60964a3d404980020e1401286e30e06078440d945d00921512020c0251b86010403a8604808300041a28025002e0104032826d27720e12040caef04f62a6a032c00100820d14371870300c901060f08385068a096415e80ad0e1e1bac11487d90e723fe4020407580020e1400b8025033201d41a28259037a4ee203ac001070a005c0128199068a09640f082bd015a02ec38786eb026e515a032c385014e012628f873480830e1c9828188804b005c0008331004a0e1408f952d054653c4032836500e6010413280488083005c0128001070a53c4198804080e7294c5d28bc7179a2c142408ab280cb0e1408e8111006a0ae4372805680830cfc0c18d3a804b0cc400b8001068a0994788935d283a00941c3803503260d9424c804123c20122020c36504da01041718af5152231046468c7d11e6072c64b40258dca009403286050f4501b60ef851c80cb1b9432d867307e6259c02ec1392799009600086e523b2196c33983dd068a4d74788826506620e1401282a306ca11ec024c04915ea2a446208b4b193a0c5423040498d460c746438c6115de2c8c61d40258a3a1ab449682ff0bc9005e1ba833f04e200041ba833f06820e1412c83db002e262c067401784b20fac429401386624e12000c00111ce004a000c025002600048288425002600040128623165e005c29f87790232088c2fb804904b6028c46e822f00461eba024c001002e50d461940258002005ca1a8025023246e2012c065004a00d40368de107f24ea40098001002e0464111802902a617dc6e185eb06624f1c02e80731e7601245e68af500ea0c540b740498a4201247b6831d02ed017601a8de1275204646198275013207ac107803507f2165c216875f00ba142c0bf407386aa0682036c01300021f1c00b406788864fda032c001002e046400982330f1a45aca8e8c32804b023c0008013005217ac01240298bee069405240258cb61b9400080130bee005c08c822302a64f1c01193c120760b1c26b91c507ee027a011c7190e2e02f200bc001002617dc97780130002005c011862300c201b2011c001002617dc01280170eee370c32c892f003a30f401485970afe03ac0118de1001a05945a083550b2a01e43ad81c504da14b40ea834507ba0404032806700e62b3c56c8ae9138e2b744668a9b06761db409687b30d6e39f2039c319054a3d2c78693c52b760a7c6ab406795e631941c784d280cb03ac4ea8afd16e22a9c5ba812d09a639f41658e6e8053005c01a801d8eee1c440334017803a019400080130bee1e8c0b28017005224bc372845300da052c07580e3010201cc64d8a21193a31dc0968aef054a0c64742946d1cf901ce351827b144e0d6c2f694f11ce901b63bc90510c4618fa032c017003a008e00083750ada004c2fb82ed1b8601943bc86230c4a10542c1401d8002004c0598034802f004c000861b002e01bc006401780260dd4045401380020074a1a8001219a0004039801700da000400e8013125e00a401187770cb21d6c29680a9051a2b3c5748ae315e626f42369193275a181c9fe8adc8153000400e8017002624bc036802900461ddc55585110b2a02a464f81a918822e3464682a508da3d5a054c01d002e004c000892f00da00a4011865915561ddc3ad852d0dee4ea49c58293063202e41c780a90192032c44288c10e5a0e6caa684f50b4a1efc58f8101283200c461240cb916222e43af873f18ca0f2435d40c9985a314c27a875f1c1d02a61c7938b186a320c62d8c9508da02a205cd38b16d627545c08b7116fa2e2c27a846d2b324eb43968b75118200c443c838881531d7c8db4023804602060ab8b4a80474ea401186c515e9008e1498081193e319c64e8c41171a008c6464081a7161a8c18c8b87190e326c61d8c61037e0e3c34782a50ebe4dcc8d68fd307ba1954a02406d8026007400688531e0a0f9c26a83c0806305841a24025a3ca02940a74013803a00340008013004a2d0427d85090ade18847bc4025803a000489586e912fa08e40364013803a000489586d5007200348a085fd0472005c037860700262bf458f8b2b16722a6c5998725071e00945a482a508da226444e8893112e040445a883f03ca1afc0c987508027000400e800d00de188430f80130ec213e49b740138002005c00e82390bfa00348a0803900de181c04094f505260094a17849b00261ddc32c83550eb60f4c018401386764dd48788013011202a405c80c70cae452c23686a31881031e63b8845144102e6512884518f502a664686a3190d02266298c6718c2307456a8c64810311044ea406f84723de4284851b0a3214ac84d87ad0e320cca00bc001002e180c867803480db02e485082e5213500e682e8088802f)))) (q (q (ReplayFast.packedGroup 6 0xe3bd801e800300540068119237200540008003001a450408c80170041007e289875a801b00041c2801f002a00040018779001a0484157843d00a645440898580803f003400a80030002450401081ad22b900360018001002a41b4874877906820d141ba800d22820e141c393fd10da1fbc12c81a322ba18ac24a864f0c7615ac9d393b7243a56ec2bb845c802b000c3bc8405002a0004001952304a500568dc8014802f196c018401580061de4000838727fa54e48ae40038002000c0068385002e43a400a82f3055a0abc31d85a1015e104c00f83012586003200fc4e109be1eb200ac017219a00040018017230a43a41c2800d002a530437380210eee076c00f83bd278a4874341401fa30a43a4373838700421ddc006823503a200cc0cf8023068a1eb486f84df0d0d00560008003070e005c0d1918521d247941c2800d060217f48958039047201bc84d91a10df61b5418382db0b3a521c0808121067a0054a1793b90c6227143bb801f006a19dc1ee8114803f000400b90e90006426c37d8015007246141c293b9138a1ddc006806f0c0e08e42fe8301006a4dd404486a3190e031c5a24015802a005e0008003070e47941c294f10602005c00f885d1f9a1ffc0758043008210ac8cd40439f9a0e14156885d05660b14246800d08520c041c383a706ee0d041a282dd05b20ef4a5690df204a05ac80686b30366140c22c8205017e4ce40138721072e109c024804311b6021c10083a11bcd007e1808385003e232c4c683b103b621b4319918b0689007e1d58301070e00342a7801f068a1f7c31683f1007e440200fc3ab06020e1c1c2800d096e007c027804b2316501c0d8404b82c60adc1f7804a809f02aca5680c10779012e0d98503004e0a6c25d401f84aa49da00bc01704e2007a024cd5d1a4a07f41d040439e7e056468c8d7d1aba34946c3815b02560e8200fc01700060d1400f919b0846215a00fc001068a000c1c28017055e0acc1c394f10602003402081671e06007c3ef80eb0c5a00fc02186270bba0bf2021c459043901061c282ad05660e1c21780c30d35005e000800306020e1c1c2801704b20104025833d0fbe0eec14a86e51a1210aa020c017000600041d5838506020034020902d280e010c0ed93c5243a1f3a021c00100060e1400b8041280e010c87395210df5010e0b38385060e501c1c3800d01824f140558df30d9206cc7e087a10cb6009c274875a808300041a0801700060eac0068301077a52b486f8043204a01041224043a95a0eac00682410086191c343404380da008c3d6404181ca1f3a00bc00100060034180834507560e1c00b87df0c5a00fc0269100802f00041a28003001a0e1c07a83f308e5000e0008003230a005a01ec8e308c9005e0018001002e09c413a8387035e135c01e85f50de211dc1f48042807b0004001801704ea09c40208387035e135c01a826d034218dc04e93a900920174375833100ae12840398385006a034419893a906ca462c4b68497061e013c01e87ad0c0e01d410c8cc329b101d63608a9080bb0004001801704e201041c3805d1b861714036c7470709017600b8041006a000c0008387035e09d413681a112a2017202bc271066209d404e83650be651cc080833d023e16e4282824701a2122c7714049802e09d4000800304da0684206861b01a9010600181630002000c00b827504da0dbc0ed8001002e09d4136800306de1b9468483850342010431b827104ea02742508a69054609942798365066201cc0688ce51e4e338c7e880808083005c000827504da000c37281a10082259c024811112a101263728d090c5a18e2020c001002e09d413680030342259c1a0827104ea027413686e5081a196c3ad8d0906de068402081af292a0e04627806c808309d413686e512a1005e19f834506ea044408e86312a520d1419f8375023a04443188dd3002d00be5798add0aca2b62012c0d1003a2f3200bc001068a0cfc1ba81830c6e005a00ec0d102ed005e1988d3a800700040018c3304e2005c6e186eb0bfa06f48c040178002000c2f58017283e00bc2d040178006507c2f580170226014c318801d0eee021200ec0010006507c00b81130c6217ac0298c33067a048c08c82710c6e43a400e80210dca11fc01281ad2969009601086e501d6446c19894c1017a015c85d8e8f01c2435c20f93d70b0d007600080031866005c19e811904e20cc4a0f85eb0c6e44ac3728385057a02b483e9384802f00040018c3304e2005c010801d070a00040018c3304e217aca0f8017004a0084372805d12a2009c2d0403d8ebe0e6c67040258546000c619827104ca1d744e085a30d4e1ab41c98315190a3f4c61c4017800630cc1388341007a0dd2001c017021e0004001801711962634020838529e2009428783db0c663cec12c833f03060bf440d8252804b000c00b898d0379000e02080490eee000c0124049802e000425b8041070a0404087804904b20f6c96b8a7100ea4dd41b2807b179a2acc5dc8bbf17622f0c36f858d0d5501ee00b810f00ea00040208385009209641ed92d7067a12dc3a6833101d603447ad4075802e00040878041070a012412c807b07b5012619f874d06e90106024834106ea005c3a780408093000400b8049131a0d041ba83450e9e09b40de8409070a462c05d870f110d) (ReplayFast.packedGroup 6 0x474c42884850072370c91b8604807f005c08b803f00350116000890f0037006c13880170092130c022801b0002000c3bd86f3121206dc025805500ba013402b82ee80bb261c02bc091128e18c2025c6f30986012c085804d860e4ae2025c4c3130e01c43a284108093167c00dc017000600043bd801b067a0d840a4869f0a6e1ad200dc0031212011400b804900020bdc001914100360cc49448d3a8093000400b800312f24a3200dc4ed0b5a30f401a80a10035011600b800300021dec06d806080771dec2bc83628073450400140318ef6101200bc001068a000c493877b128d000e000877b0006005c2718535070e518c1b1828110e60d7c19e83850506003403682bc802f000c000877b002e0cf40c8833d022e194a00bc001002e26c40018049098600c441982868063005c4198031002e000c024803900021bbc99184c30ef60184191808d00f900e6000877b231a1bbc097804506e500c60258049002e00c427686ed0002531c12389b100061dec944840f0072206c19780e7224e17d40198d71074a002c602403180021dec1ae80170dd6012402580010ef6000c261803b298e18b44d88dc30c0a00c49af867b0fa601348a78057024e06ac471404b802e00043bd95870556012c02e87a113621c2439d929080bb1c2494886430f45012e00b80010ef6561c4d882ab0092000c01b8361131a012c05e851f0dd619ec02bd14f239244343e7404b8dd6013433d4049802e20cc00180010ef6005c4d88049050e41c42ad82a680930004001811700ad00fe3758934802f000c000877b002e012c000877b0006005c01f80490de20192024c001007e000c00b877b00da01bc00094c7007e005c00181010ef61364198952d1fae012461e805d000200fc0378003002e18b4403901310c22aaa024c66100921d6a037c00100061dec1b180f30ca101b637980658cb2090c33c405d81d6017201dc03b057500fe00b800300021dec01f804b867a064201fc003002e130c000877b298e019401f86f50612026c02a806f0eb225cc02540658006005c261803f00ca0a1c17480ad08210196000803f0006005c261877b00ca01bc03640718de60baa037c2c3007700ec1b1406d8de6042a032c00100061dec030c65b0486027a01fc0010006005c26180c5000600043bd8973007d017653482cf006a00ba01fc0010006005c093804d007e531c198862d001e00e4155802280af1dec328836280971bd43bd833f21d60bbc49080d9066e02dc94b403b816e00da016c33d06b9005600a9100802f00040018117005a005c29a84d70006045c000802d002e2f3c2ad932a805b549c08d8802802f000c092811700021dec00b84790541005e001811700021dec00b875b0a760f340078065004705344e6401792f2000a007c4d7013d000e00183852372003c4198001002e1d6400789b1068a4884086877b005a0834941400f8046015c00180170eb2012c19a800f0002532c1a282750eea0f441b582470ef6017407e80fb0ae601840ef8095007602bc26283b5001627ca030c9af0d5e26da02ec6650095008e02580170eb2015420680170eb2012c02a827500ae017407580010ef6018433280fd01f601b404a80ad015e008c38f87a680db1bc400086732996091c0ef83ef293e15cc00589b880cb1dec05b87f080c3005c3ac804b00aa09d413686f100021dec1288493095d0176127804a80af12dc02540558de219d2025d1b9009620cc00b8345081a012c02a80570002532c1a2935d04ca000c00b8049187a03ac534824709b21d643bd85ad00ba07742a480fd03be002c03285c9148a28c415282e080bb000c00b804b009216b402a80570002532c198834526ba30f426c80350426172406880f680ab0004a6584d90006005c02580490eb21dec40382ab168213ec41985ad005a0cc461e8055068a09949ae805d13b216a421f89bf063602f42668035139201b40308a09137213ac4fe406d8b5249f423287a122061672030c67108aa1e8c07494a70c8a42a494788490dee032a02ed35d04ca000c00b804b009230f400094cb0662201c2d6877b09fa136402e89c90426169c00e8e2d19c6379c762879f038620ac344405d8006005c02580490069015600b853b0a7a135cab280010efe012e8dc8017009610341a2404b80aa015c3028dc30006005c025805700aa0004a658c3d066203ac12380350a66025c068848b1dd1015e00b853d0a76135c1a240558002005c3bd805513621d64155802d0fba0d1202ac0010ef6005c3ac82ab005a201c001804b1399013e000877b229e103c03881688097071c88c404980c2062c92d4043828a0d8a020d0ed06c500e607582fc8067008c197863c80631c0c26e86ce804702ac9e5401f90c2509200bc0010ef61d6c5e7865f018a005c00094cb0ef61d6c01191b90cba196c5e783450cde19b413a80312202103c0848291136200cca2e832f01b2039c238801e8067091c39e92cb00760154476403187a2005683e80af01c20052011c5630cde0d1200bc0010ef61d6c5e78e210cb60004403877b299646e432e83450cde19b413a80172202103c084829101ae4d7400fc03502d9005e1e8907d015e146c00aca1308b5000e8dc80010ef6000c271838728c60d8c695800d8cc21b4c03040039fae00043bd80030eb20d1490680b703fd)) (q (ReplayFast.packedGroup 6 0x249c000800905024aec3cd9360801b002c00a80128017001400480010006409c3bd800b001a044c09084c100ee19f4140835d067a4aec3cd83e300821ee2006c0010006409c002800b000e09dc00486030f0a10d4007400b8006001400581130cc9002e0018001204e001c002860304ee0d14891833100121dec4978bcf0eea09b41e8800d004e03f47e281e927864f6c47880b701ba131415e8d71001600940a08ac2801b1dd4378892f0c06409c00d84d7001a14a402c84b8800b0024a958003000200140148009001f1deca0f8bcf0cb2005c20687c30f3615d2002c005001e005600080090a862f3a007c001001200146408003125e00542608053050232043bd84d701621f0c9f0800f0b29005600280138002249c1a24005801220cc001892f001200140898121098219f4296825d0a9200043bd915100120164001892f022609f4069810100020bdc1988007000624bc81380eb182a0024388950f0b5a30f401a83f9004a1efc1e48f4a800b00040048003204e0d1400a8bcf01fa1f440f1800300021dec0048019179e196410f892f000e1c6c00286910f56065c8d5400580121c6c000877b05ee000c81383450cb2006410f8bcf01fa008c61e85ad01f614b4497800701d600cc317800524fa48e41ee957300160fe40094005804e122419890310a424c440028035004900560018001068a00743d0877b125e007c00440078012000400190270bfa2d04003914115561c44977838a800f0024001912b0bfa00043bd941f125e196437984b7043e00b4136867100560cf40d0885510661bcc27d8b4105561dec36180150cb21a4c003402d800644ac37280010ef61bcc2ca84b7283e002432c821f067e0d143e181a700060004895877b0de6002432c84b7283e087c41984fb168200561e387c1044e01ac22340098002000c8138009002a0e1c27181a3124d005600a90cd0005005600480010ef600544d89221005a000c0008009002a26c49109027005e00cc01893f30292214433780bd006e0f4481687d4806f00f42c540338ef6010a018c0010ef6000c00480150dd6016c6e185f704e2532c4d88033250500be0008009002a000c136877b283e24ca00dc1b92785005600480010006409c00a8113067a09b43bd89270d6a1b0c110802e802b000400d80310f4200dc00a8149139900560008003204e1dec49780310f4200dc01c80270036507c00a804e8073000c00083410012006c813866f27e60d5c4e640378002000c004826d0ef6507c318864f0ce500c60018001001209c417b803104da1deca0f902700ce00ac0ce80f9007200dc04c40398ef607ac1258037815a1f72018c00904da09c400180010ef6507c81385fd22560aac336875b043e00ac19e9141005f00dc9da402b802e007200dc0010006409c00d838509c60acc91a877b0f5200ec9db401b8006000400d800880471d6c0e38662803b019c02f80470839006e3bd941f04e209b4372865b00620944249875a801300040019027068a00241c3838509c607640e881d72282006c010932300021dec001834500120e1c0e881d903ae0e1481384e32282006ca6087f080370ae425e88aa801300242cd80028027378491e8a090736316c5d88cf126d500260048003068a0484089814280130004a63833100123c1400183450242044c0808e8d204e1dec00981470c6214b429f805501d630f401a83f90b2e378401783fd0f7e00745048c5b28622ec2009c003068a048408986311e0a000400480031d1a409c02a8013006a06a435181be8027000c0008e8d001230547828c3d0ef61d6c29685ad298e0d14080803507f21efc0a84009a2820004001912b0dd61b9415583450226409c011400380021dec001836700120e1c19f83410f620e141ae81af04ae047403b9234801300244198001001226c400183670ef600ac910835c80130004009800300122f3c1d78302801300ac00d800100260a0400482750341006e000877b00060d9c1ae4009805609c4000800306ce04fc0da802b002605cc3bd84d9066200e41408fd70506002400d811f02222f3c0418063003e003480985ad0daa1e84378915101a654b437b871b017a00fc022800b02e2007406580f71182117c277872c808b16b419887e9047a03a4277800b02e21abc5f38b9b15861d7c410403f84d61ab403440398026000c000877b0036047c5e79013079a01648a882c8803f196400686728027004c000877b005609b400f401380021dec001836706c2006c0ba8173258e004a018c6e5095d00ae00083030005006e00092850005005e3188078801b19bc13e4003802e00041c38003001a03d401580df095a006c1a980c3036651ac311857c8037005c000838700061dec00d402b870a0e1c3bd92350037006c1b1400d8002005c0018387070a1dec1a2825900620d8c91a830d1902003415e826f0c2e00ac345949a80630e1c00dc0312609005e00d8017026a000a00dc0030002005c30586590ef60d14121932a802f005c00d922104ae000c000942521fe188c3bd80b7036a249c2b881492192270a00dc0010036005c3bd83450986007ea1287a88037005c00180010ef64a3429b825f003e1ea200bc0010ef6005c0168017007e18b400080030036214401c84ed0842374c9b8949b116d00e600b803f0c5a0114001801b2a46) (q (ReplayFast.packedGroup 2 0x1c000952b016a0082000c003000a180c891800900021dec13b800b0126003408981210cfa0044028813105ea003c0f38307066e08ac20d4011822609a4029864f00b229f2007c0930c06014409882f503ce0c1c972912d0022173c1e6400da372002e00180010012002c6408015001a048426080530cfa) (ReplayFast.packedGroup 0 0x94980030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34696 : (runProg 6 (evenMask 217) (s34696,get4 s34696 0) p34696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h69 h84 h89 h90 h94 h95 h108 h114 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u50 := (R u114 Z2560 114)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34696 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3449,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z725 7),Z4861,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,Z5689,Z1765,Z1765⟩,⟨(R u126 Z2393 126),(R Z7044 u95 95),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z267,Z3715,Z267,Z267⟩,⟨Z958,Z5034,Z958,Z958⟩,⟨Z1914,Z5820,Z1914,Z1914⟩,⟨(R u52 Z2620 52),Z7242,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z440,Z4010,Z440,Z440⟩,⟨(R u7 Z1145 7),Z5439,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2056,(R Z6721 u28 28),Z2056,Z2056⟩,⟨Z2852,Z7490,Z2852,Z2852⟩⟩,⟨⟨Z584,Z4571,Z584,Z584⟩,⟨Z1470,Z5570,Z1470,Z1470⟩,⟨(R Z2236 u108 108),(R Z6870 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 Z3060 121),(R Z7749 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3522,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z783,Z4896,Z783,Z783⟩,⟨Z1814,Z5720,Z1814,Z1814⟩,⟨(R u127 Z2437 127),Z7100,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3758,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u52 (R u20 Z989 20) 52),Z5227,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1951,Z5971,Z1951,Z1951⟩,⟨(R u52 Z2672 52),(R Z7268 u108 108),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u90 Z483 90),Z4114,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1210,Z5464,Z1210,Z1210⟩,⟨Z2077,(R Z6754 u28 28),Z2077,Z2077⟩,⟨Z2878,(R Z7578 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z629,Z4666,Z629,Z629⟩,⟨(R Z1577 u63 63),Z5604,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2253,Z6895,Z2253,Z2253⟩,⟨(R u126 Z3207 126),(R Z7837 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3606,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z804,Z4968,Z804,Z804⟩,⟨(R u52 Z1830 52),Z5750,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2480 u64 64),(R Z7159 u108 108),(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z3827,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1074 u69 69),Z5255,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1975,Z6305,Z1975,Z1975⟩,⟨Z2749,(R Z7339 u108 108),Z2749,Z2749⟩⟩,⟨⟨Z526,Z4358,Z526,Z526⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5499,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 Z2123 121),Z6799,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2936 57),Z7622,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z655,Z4777,Z655,Z655⟩,⟨Z1659,Z5635,Z1659,Z1659⟩,⟨Z2320,(R Z6923 u95 95),Z2320,Z2320⟩,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3663,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z856 65),Z5000,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5781,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2544 121),Z7196,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z367 71),Z3866,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1114,Z5289,Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z6513,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2792 62),(R Z7430 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z555,Z4483,Z555,Z555⟩,⟨(R Z1391 u89 89),Z5528,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z6839 u28 28) u95 95),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3018,(R Z7708 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z693,Z4836,Z693,Z693⟩,⟨Z1730,Z5667,Z1730,Z1730⟩,⟨(R u62 Z2356 62),(R Z6978 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3455,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z742 71),Z4866,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,Z5699,Z1787,Z1787⟩,⟨Z2402,Z7050,Z2402,Z2402⟩⟩,⟨⟨Z287,Z3722,Z287,Z287⟩,⟨(R Z967 u84 84),Z5048,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1922 u69 69),Z5832,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2652,(R (R Z7248 u28 28) u95 95),Z2652,Z2652⟩⟩,⟨⟨(R Z461 u26 26),Z4030,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u71 Z1161 71),Z5444,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2062,Z6732,Z2062,Z2062⟩,⟨(R u127 Z2856 127),(R Z7497 u108 108),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R Z594 u108 108),Z4594,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5581,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R Z2240 u108 108),(R Z6880 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z7759 u28 28) u108 108),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3531,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z790,Z4923,Z790,Z790⟩,⟨Z1818,Z5728,Z1818,Z1818⟩,⟨(R u127 Z2443 127),(R Z7119 u95 95),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z319 71),Z3762,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1046,Z5235,Z1046,Z1046⟩,⟨Z1956,Z6043,Z1956,Z1956⟩,⟨(R u52 (R u20 Z2676 20) 52),(R Z7279 u108 108),(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨Z493,Z4235,Z493,Z493⟩,⟨Z1223,Z5470,Z1223,Z1223⟩,⟨Z2081,Z6764,Z2081,Z2081⟩,⟨(R u52 Z2890 52),Z7585,(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨Z637,Z4703,Z637,Z637⟩,⟨Z1614,Z5609,Z1614,Z1614⟩,⟨Z2257,Z6900,Z2257,Z2257⟩,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z808,Z4980,Z808,Z808⟩,⟨(R u52 Z1834 52),Z5758,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2495,Z7176,Z2495,Z2495⟩⟩,⟨⟨(R u7 Z339 7),Z3833,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1079,Z5263,Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R Z6333 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2764,Z7377,Z2764,Z2764⟩⟩,⟨⟨Z535,Z4403,Z535,Z535⟩,⟨Z1341,Z5504,Z1341,Z1341⟩,⟨Z2131,Z6807,Z2131,Z2131⟩,⟨(R u57 Z2940 57),Z7637,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z675,Z4803,Z675,Z675⟩,⟨(R u65 Z1689 65),Z5647,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2332,Z6933,Z2332,Z2332⟩,Z3372⟩⟩,⟨⟨⟨Z185,Z3677,Z185,Z185⟩,⟨(R u90 Z895 90),Z5005,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1874,Z5791,Z1874,Z1874⟩,⟨(R u121 Z2551 121),Z7202,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z386,Z3875,Z386,Z386⟩,⟨(R Z1123 u94 94),Z5296,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2021 71),(R (R Z6555 u28 28) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2807 126),(R Z7440 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z564,Z4495,Z564,Z564⟩,⟨Z1426,Z5539,Z1426,Z1426⟩,⟨Z2189,(R Z6843 u28 28),Z2189,Z2189⟩,⟨(R u57 Z3032 57),Z7718,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4841,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u114 Z1744 114),Z5672,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u62 Z2364 62),(R Z6993 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3470,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z761,Z4874,Z761,Z761⟩,⟨Z1791,Z5705,Z1791,Z1791⟩,⟨Z2423,Z7063,Z2423,Z2423⟩⟩,⟨⟨Z292,Z3737,Z292,Z292⟩,⟨(R u20 Z973 20),Z5054,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1927,Z5845,Z1927,Z1927⟩,⟨Z2658,(R Z7254 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u90 Z469 90),Z4062,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u71 Z1174 71),Z5449,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2069,(R Z6738 u28 28),Z2069,Z2069⟩,⟨(R u127 Z2862 127),Z7515,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z598 u108 108),Z4614,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u62 Z1510 62),Z5589,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2245,Z6887,Z2245,Z2245⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7787 u95 95) u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z796,Z4935,Z796,Z796⟩,⟨Z1822,Z5734,Z1822,Z1822⟩,⟨Z2454,(R (R Z7133 u28 28) u108 108),Z2454,Z2454⟩⟩,⟨⟨(R u71 Z327 71),Z3803,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1056,Z5244,Z1056,Z1056⟩,⟨Z1965,Z6209,Z1965,Z1965⟩,⟨(R u52 (R u20 Z2686 20) 52),Z7294,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨Z515,Z4326,Z515,Z515⟩,⟨(R Z1230 u84 84),Z5478,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u57 Z2089 57),Z6780,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2914,(R (R Z7593 u28 28) u108 108),Z2914,Z2914⟩⟩,⟨⟨(R Z646 u69 69),Z4742,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5615,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2261,(R Z6908 u95 95),Z2261,Z2261⟩,Z3319⟩⟩,⟨⟨⟨Z88,Z3620,Z88,Z88⟩,⟨(R u1 Z814 1),Z4988,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1838 52),Z5765,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R Z2505 u108 108) u128 128),Z7182,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z3841,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1098,Z5268,Z1098,Z1098⟩,⟨(R u7 Z1992 7),Z6423,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2770 u125 125),Z7400,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z544,Z4451,Z544,Z544⟩,⟨(R Z1365 u28 28),Z5518,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2159,(R Z6814 u108 108),Z2159,Z2159⟩,⟨(R u57 Z2946 57),(R (R Z7648 u28 28) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z679,Z4811,Z679,Z679⟩,⟨(R u65 Z1698 65),Z5655,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2342 u125 125),(R Z6942 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3378⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3692,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u114 (R u90 Z908 90) 114),Z5014,(R u114 (R u90 Z908 90) 114),(R u114 (R u90 Z908 90) 114)⟩,⟨Z1894,Z5799,Z1894,Z1894⟩,⟨(R u114 Z2605 114),Z7216,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u1 Z398 1),Z3879,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1128 u94 94),Z5307,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2041,(R Z6673 u108 108),Z2041,Z2041⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z7464 u108 108),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R Z572 u28 28),Z4514,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u90 Z1436 90),Z5549,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2207,(R Z6849 u95 95),Z2207,Z2207⟩,⟨(R u121 Z3046 121),(R Z7729 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4846,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1751,Z5677,Z1751,Z1751⟩,⟨(R u126 Z2377 126),Z7016,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z774,Z4884,Z774,Z774⟩,⟨Z1797,Z5713,Z1797,Z1797⟩,⟨Z2429,(R Z7073 u95 95),Z2429,Z2429⟩⟩,⟨⟨(R Z296 u69 69),Z3750,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u52 (R u20 Z980 20) 52),Z5219,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z1945,Z5863,Z1945,Z1945⟩,⟨(R Z2662 u116 116),(R (R Z7261 u95 95) u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u90 Z478 90),Z4090,(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R u20 Z1195 20),Z5459,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2073,(R Z6744 u108 108),Z2073,Z2073⟩,⟨(R u127 Z2866 127),(R Z7548 u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z621,Z4642,Z621,Z621⟩,⟨Z1554,Z5595,Z1554,Z1554⟩,⟨Z2249,(R Z6891 u28 28),Z2249,Z2249⟩,⟨(R u62 Z3191 62),(R Z7819 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z800,Z4963,Z800,Z800⟩,⟨(R u52 Z1826 52),Z5744,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2472,Z7152,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z331 71),Z3818,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1067,Z5250,Z1067,Z1067⟩,⟨Z1971,Z6269,Z1971,Z1971⟩,⟨Z2740,(R Z7303 u108 108),Z2740,Z2740⟩⟩,⟨⟨Z520,Z4342,Z520,Z520⟩,⟨(R Z1234 u84 84),Z5486,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2115 121),(R Z6789 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2928 u128 128),Z7612,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z651 u69 69),Z4749,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5623,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2310,(R Z6913 u108 108),Z2310,Z2310⟩,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3645,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z843 65),Z4994,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1857,Z5771,Z1857,Z1857⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7191,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3860,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1103,Z5275,Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z6469,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2780 62),(R Z7419 u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z548,Z4474,Z548,Z548⟩,⟨Z1387,Z5523,Z1387,Z1387⟩,⟨Z2167,(R Z6829 u28 28),Z2167,Z2167⟩,⟨(R u121 Z2961 121),(R Z7691 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z685,Z4828,Z685,Z685⟩,⟨(R u65 Z1704 65),Z5660,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2347 u125 125),Z6965,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3708,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z924 20),Z5026,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1903,Z5811,Z1903,Z1903⟩,⟨(R (R u114 Z2611 114) u122 122),Z7227,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z3990,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1137 7),Z5427,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,Z6715,Z2052,Z2052⟩,⟨Z2826,Z7474,Z2826,Z2826⟩⟩,⟨⟨Z577,Z4554,Z577,Z577⟩,⟨Z1458,Z5562,Z1458,Z1458⟩,⟨Z2228,(R Z6859 u108 108),Z2228,Z2228⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7741 u28 28),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4855,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 Z1755 114),Z5683,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u126 Z2386 126),Z7040,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z733 71),Z4863,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1770,Z5690,Z1770,Z1770⟩,⟨(R u126 Z2394 126),Z7047,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z268,Z3716,Z268,Z268⟩,⟨Z961,Z5037,Z961,Z961⟩,⟨(R Z1919 u69 69),Z5821,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u52 Z2623 52),Z7243,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z447,Z4014,Z447,Z447⟩,⟨(R u7 Z1146 7),Z5440,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2057,Z6724,Z2057,Z2057⟩,⟨(R u127 Z2853 127),(R Z7491 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z586,Z4578,Z586,Z586⟩,⟨Z1472,Z5577,Z1472,Z1472⟩,⟨(R Z2237 u108 108),(R Z6874 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3071,(R (R Z7750 u28 28) u108 108),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3524,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z785,Z4898,Z785,Z785⟩,⟨Z1815,Z5722,Z1815,Z1815⟩,⟨(R u127 Z2439 127),(R Z7103 u108 108),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 Z309 7),Z3759,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1023,Z5230,Z1023,Z1023⟩,⟨Z1952,Z5987,Z1952,Z1952⟩,⟨(R u52 (R u20 Z2673 20) 52),(R Z7274 u108 108),(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩⟩,⟨⟨(R u90 Z485 90),Z4194,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1212,Z5466,Z1212,Z1212⟩,⟨Z2078,Z6757,Z2078,Z2078⟩,⟨(R u52 Z2884 52),Z7581,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z631,Z4695,Z631,Z631⟩,⟨(R Z1578 u63 63),Z5605,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2254,Z6896,Z2254,Z2254⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7843 u108 108),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3611,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z805,Z4976,Z805,Z805⟩,⟨Z1831,Z5754,Z1831,Z1831⟩,⟨Z2482,(R Z7163 u108 108),Z2482,Z2482⟩⟩,⟨⟨(R u7 Z336 7),Z3829,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1075 u69 69),Z5256,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1976,Z6307,Z1976,Z1976⟩,⟨Z2757,Z7347,Z2757,Z2757⟩⟩,⟨⟨Z529,Z4362,Z529,Z529⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z5500,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u121 Z2125 121),Z6801,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2937 57),(R Z7623 u108 108),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z657,Z4780,Z657,Z657⟩,⟨(R u1 Z1663 1),Z5636,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2323,Z6926,Z2323,Z2323⟩,Z3353⟩⟩,⟨⟨⟨Z141,Z3670,Z141,Z141⟩,⟨(R Z859 u89 89),Z5002,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5783,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2547 121),Z7197,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3868,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1115,Z5290,Z1115,Z1115⟩,⟨(R u71 Z2016 71),(R Z6517 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2800 126),(R Z7434 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z557,Z4486,Z557,Z557⟩,⟨(R (R Z1393 u89 89) u95 95),Z5529,(R (R Z1393 u89 89) u95 95),(R (R Z1393 u89 89) u95 95)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6840 u28 28),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u57 Z3020 57),Z7712,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4838,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1735 u50 50),Z5668,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u62 Z2358 62),(R Z6982 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3456,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z746 71),Z4869,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,Z5700,Z1788,Z1788⟩,⟨Z2403,Z7052,Z2403,Z2403⟩⟩,⟨⟨Z288,Z3732,Z288,Z288⟩,⟨(R Z968 u84 84),Z5049,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1923 u69 69),Z5833,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2655,(R Z7250 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z462,Z4031,Z462,Z462⟩,⟨(R u71 Z1165 71),Z5445,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2064,Z6733,Z2064,Z2064⟩,⟨Z2857,Z7498,Z2857,Z2857⟩⟩,⟨⟨(R Z595 u108 108),Z4602,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R (R Z1499 u89 89) u95 95) u125 125),Z5582,(R (R (R Z1499 u89 89) u95 95) u125 125),(R (R (R Z1499 u89 89) u95 95) u125 125)⟩,⟨Z2241,Z6884,Z2241,Z2241⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z7765 u28 28) u108 108),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3534,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z791,Z4924,Z791,Z791⟩,⟨Z1819,Z5729,Z1819,Z1819⟩,⟨(R u127 Z2444 127),Z7121,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 Z320 71),Z3763,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1049,Z5237,Z1049,Z1049⟩,⟨Z1961,Z6051,Z1961,Z1961⟩,⟨(R u52 Z2683 52),(R Z7283 u108 108),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z499,Z4242,Z499,Z499⟩,⟨Z1224,Z5471,Z1224,Z1224⟩,⟨Z2082,Z6772,Z2082,Z2082⟩,⟨(R u52 Z2897 52),(R (R Z7588 u28 28) u95 95),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z638,Z4714,Z638,Z638⟩,⟨(R (R Z1628 u28 28) u64 64),Z5610,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2258,Z6901,Z2258,Z2258⟩,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z809,Z4983,Z809,Z809⟩,⟨(R u52 Z1835 52),Z5759,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R (R Z2501 u108 108) u128 128),Z7177,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z3835,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1081,Z5264,Z1081,Z1081⟩,⟨(R u7 Z1986 7),(R Z6335 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2766 u125 125),(R Z7379 u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z540,Z4414,Z540,Z540⟩,⟨Z1358,Z5506,Z1358,Z1358⟩,⟨Z2136,(R Z6808 u28 28),Z2136,Z2136⟩,⟨(R u57 Z2941 57),(R Z7639 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z676,Z4804,Z676,Z676⟩,⟨(R u65 Z1692 65),Z5648,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2334,(R Z6936 u28 28),Z2334,Z2334⟩,Z3373⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3689,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u114 Z897 114),Z5009,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1877,Z5793,Z1877,Z1877⟩,⟨(R u114 Z2592 114),Z7204,(R u114 Z2592 114),(R u114 Z2592 114)⟩⟩,⟨⟨Z387,Z3876,Z387,Z387⟩,⟨(R Z1124 u94 94),Z5303,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2022 71),(R (R Z6587 u95 95) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u114 Z2809 114) 126),(R (R Z7449 u28 28) u108 108),(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R Z569 u28 28),Z4498,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1430,Z5540,Z1430,Z1430⟩,⟨Z2194,(R (R Z6844 u28 28) u108 108),Z2194,Z2194⟩,⟨(R u57 Z3033 57),(R Z7719 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z704 u94 94),Z4842,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u114 Z1746 114),Z5673,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u62 Z2365 62),(R Z6995 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3471,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z770,Z4879,Z770,Z770⟩,⟨Z1792,Z5709,Z1792,Z1792⟩,⟨(R Z2426 u63 63),(R Z7064 u108 108),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z293,Z3738,Z293,Z293⟩,⟨(R u52 (R u20 Z974 20) 52),Z5210,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1928,Z5847,Z1928,Z1928⟩,⟨Z2659,(R Z7258 u95 95),Z2659,Z2659⟩⟩,⟨⟨(R u90 Z472 90),Z4074,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1182,Z5450,Z1182,Z1182⟩,⟨Z2070,Z6740,Z2070,Z2070⟩,⟨Z2863,(R Z7518 u108 108),Z2863,Z2863⟩⟩,⟨⟨Z599,Z4630,Z599,Z599⟩,⟨(R u62 Z1515 62),Z5590,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2246,Z6888,Z2246,Z2246⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7798,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z797,Z4954,Z797,Z797⟩,⟨Z1823,Z5735,Z1823,Z1823⟩,⟨Z2459,(R (R Z7141 u95 95) u108 108),Z2459,Z2459⟩⟩,⟨⟨(R u71 Z328 71),Z3805,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1058,Z5245,Z1058,Z1058⟩,⟨Z1966,(R Z6217 u108 108),Z1966,Z1966⟩,⟨Z2719,(R Z7297 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z517,Z4330,Z517,Z517⟩,⟨(R Z1231 u84 84),Z5479,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2095 57),Z6782,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2920,(R Z7596 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R Z647 u69 69),Z4746,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5617,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2262,Z6909,Z2262,Z2262⟩,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3635,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z817 1),Z4989,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1845,Z5766,Z1845,Z1845⟩,⟨(R (R Z2506 u108 108) u128 128),Z7183,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z3854,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1100,Z5270,Z1100,Z1100⟩,⟨(R u7 Z1993 7),Z6431,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2771 u125 125),(R Z7407 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z545,Z4458,Z545,Z545⟩,⟨Z1375,Z5519,Z1375,Z1375⟩,⟨Z2160,Z6815,Z2160,Z2160⟩,⟨(R u57 Z2948 57),(R (R Z7656 u95 95) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z680,Z4814,Z680,Z680⟩,⟨(R u65 Z1700 65),Z5656,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2344 u125 125),(R Z6955 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3382⟩⟩,⟨⟨⟨(R Z192 u84 84),Z3694,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u114 Z909 114),Z5016,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1897,Z5800,Z1897,Z1897⟩,⟨(R (R (R u114 Z2607 114) u116 116) u122 122),Z7222,(R (R (R u114 Z2607 114) u116 116) u122 122),(R (R (R u114 Z2607 114) u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z415 65),Z3881,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1129,Z5308,Z1129,Z1129⟩,⟨Z2042,(R Z6691 u108 108),Z2042,Z2042⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7468,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z573,Z4518,Z573,Z573⟩,⟨Z1439,Z5556,Z1439,Z1439⟩,⟨Z2210,(R (R Z6852 u95 95) u108 108),Z2210,Z2210⟩,⟨(R u121 Z3047 121),(R (R Z7734 u28 28) u95 95),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4847,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u114 Z1752 114),Z5678,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u126 Z2380 126),(R Z7018 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z777,Z4886,Z777,Z777⟩,⟨Z1799,Z5714,Z1799,Z1799⟩,⟨(R u127 Z2430 127),Z7077,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R Z297 u69 69),Z3754,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u20 Z982 20),Z5220,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1948,Z5864,Z1948,Z1948⟩,⟨(R Z2663 u116 116),(R Z7262 u95 95),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z479,Z4102,Z479,Z479⟩,⟨Z1197,Z5460,Z1197,Z1197⟩,⟨Z2074,Z6750,Z2074,Z2074⟩,⟨(R u127 Z2868 127),(R Z7557 u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z625,Z4654,Z625,Z625⟩,⟨Z1559,Z5596,Z1559,Z1559⟩,⟨Z2250,(R Z6892 u95 95),Z2250,Z2250⟩,⟨(R u62 Z3192 62),Z7822,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3594,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z801,Z4964,Z801,Z801⟩,⟨Z1827,Z5745,Z1827,Z1827⟩,⟨(R Z2475 u64 64),Z7153,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z3823,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1070 u69 69),Z5251,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1972,Z6271,Z1972,Z1972⟩,⟨Z2741,Z7320,Z2741,Z2741⟩⟩,⟨⟨Z522,Z4350,Z522,Z522⟩,⟨(R u57 Z1248 57),Z5489,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),Z6793,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7613,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z652,Z4772,Z652,Z652⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z5628,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨Z2316,Z6919,Z2316,Z2316⟩,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3647,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z847 65),Z4995,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5772,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z7192 u28 28),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3861,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1105,Z5282,Z1105,Z1105⟩,⟨(R u71 Z2007 71),(R Z6493 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2781 62),Z7423,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z550,Z4478,Z550,Z550⟩,⟨(R (R Z1388 u89 89) u95 95),Z5524,(R (R Z1388 u89 89) u95 95),(R (R Z1388 u89 89) u95 95)⟩,⟨Z2171,Z6832,Z2171,Z2171⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z7693 u28 28) u108 108),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z687,Z4829,Z687,Z687⟩,⟨Z1706,Z5661,Z1706,Z1706⟩,⟨Z2348,(R Z6967 u108 108),Z2348,Z2348⟩,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3710,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z926 20),Z5027,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1905,Z5812,Z1905,Z1905⟩,⟨(R (R (R u114 Z2612 114) u116 116) u122 122),Z7232,(R (R (R u114 Z2612 114) u116 116) u122 122),(R (R (R u114 Z2612 114) u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z428 65),Z3994,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1139 7),Z5428,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2053,Z6716,Z2053,Z2053⟩,⟨Z2848,(R Z7475 u108 108),Z2848,Z2848⟩⟩,⟨⟨Z578,Z4558,Z578,Z578⟩,⟨Z1461,Z5563,Z1461,Z1461⟩,⟨Z2230,Z6864,Z2230,Z2230⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7742 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4856,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u114 Z1757 114),Z5684,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u126 Z2388 126),Z7041,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3452,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z736 71),Z4864,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1771,Z5691,Z1771,Z1771⟩,⟨Z2396,Z7048,Z2396,Z2396⟩⟩,⟨⟨Z269,Z3718,Z269,Z269⟩,⟨(R Z964 u84 84),Z5039,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1920 u69 69),Z5829,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2632,(R Z7244 u108 108),Z2632,Z2632⟩⟩,⟨⟨Z453,Z4018,Z453,Z453⟩,⟨(R u7 Z1149 7),Z5441,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2059,(R Z6727 u108 108),Z2059,Z2059⟩,⟨Z2854,Z7494,Z2854,Z2854⟩⟩,⟨⟨Z589,Z4582,Z589,Z589⟩,⟨(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),Z5578,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125)⟩,⟨(R Z2238 u108 108),Z6875,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7754 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3527,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z787,Z4899,Z787,Z787⟩,⟨Z1816,Z5723,Z1816,Z1816⟩,⟨Z2440,Z7107,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z315 7),Z3760,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1032,Z5232,Z1032,Z1032⟩,⟨Z1954,(R Z6015 u108 108),Z1954,Z1954⟩,⟨(R u52 Z2674 52),Z7275,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u90 Z486 90),Z4206,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1217,Z5468,Z1217,Z1217⟩,⟨Z2079,(R Z6760 u108 108),Z2079,Z2079⟩,⟨(R u52 Z2885 52),Z7582,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z632,Z4699,Z632,Z632⟩,⟨(R Z1579 u63 63),Z5606,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2255,(R Z6897 u108 108),Z2255,Z2255⟩,⟨(R u127 Z3254 127),(R Z7845 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z806,Z4977,Z806,Z806⟩,⟨(R u52 Z1832 52),Z5756,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2484,(R Z7169 u108 108),Z2484,Z2484⟩⟩,⟨⟨(R u7 Z337 7),Z3830,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1076,Z5258,Z1076,Z1076⟩,⟨Z1977,(R Z6309 u28 28),Z1977,Z1977⟩,⟨Z2758,(R Z7349 u108 108),Z2758,Z2758⟩⟩,⟨⟨Z531,Z4382,Z531,Z531⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z5501,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 Z2126 121),(R Z6802 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2938 57),(R Z7627 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z663,Z4781,Z663,Z663⟩,⟨(R u1 Z1666 1),Z5644,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2325,Z6927,Z2325,Z2325⟩,Z3355⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3672,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z864,Z5003,Z864,Z864⟩,⟨(R (R Z1870 u108 108) u116 116),Z5784,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z2548 121),(R Z7198 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z369 71),Z3873,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1118,Z5294,Z1118,Z1118⟩,⟨(R u71 Z2018 71),(R Z6519 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u114 Z2803 114) 126),Z7438,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨Z559,Z4487,Z559,Z559⟩,⟨(R u90 Z1421 90),Z5530,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2187 u122 122),(R Z6841 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3021 57),Z7713,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z701 u94 94),Z4839,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1740,Z5669,Z1740,Z1740⟩,⟨(R u62 Z2360 62),(R Z6983 u95 95),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3458,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z749 71),Z4871,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1789,Z5702,Z1789,Z1789⟩,⟨Z2405,Z7055,Z2405,Z2405⟩⟩,⟨⟨Z289,Z3733,Z289,Z289⟩,⟨Z969,Z5051,Z969,Z969⟩,⟨Z1924,Z5835,Z1924,Z1924⟩,⟨Z2656,(R Z7251 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R Z466 u26 26),Z4038,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u71 Z1167 71),Z5446,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2067,Z6735,Z2067,Z2067⟩,⟨(R u127 Z2859 127),(R Z7508 u108 108),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R Z596 u108 108),Z4603,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u62 Z1504 62),Z5584,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2243,Z6885,Z2243,Z2243⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R Z7777 u95 95),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z794,Z4925,Z794,Z794⟩,⟨Z1820,Z5730,Z1820,Z1820⟩,⟨(R u127 Z2446 127),(R Z7124 u108 108),(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z321 71),Z3764,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1051,Z5242,Z1051,Z1051⟩,⟨Z1962,Z6111,Z1962,Z1962⟩,⟨(R u52 (R u20 Z2684 20) 52),(R Z7287 u108 108),(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨Z503,Z4246,Z503,Z503⟩,⟨Z1228,Z5476,Z1228,Z1228⟩,⟨Z2083,(R Z6775 u108 108),Z2083,Z2083⟩,⟨(R Z2902 u64 64),(R Z7590 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z641,Z4722,Z641,Z641⟩,⟨(R (R Z1629 u28 28) u64 64),Z5613,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2259,Z6902,Z2259,Z2259⟩,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z810,Z4986,Z810,Z810⟩,⟨Z1836,Z5761,Z1836,Z1836⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z7178 u28 28),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z3837,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1082,Z5265,Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z6407,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2767 u125 125),(R Z7384 u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z541,Z4434,Z541,Z541⟩,⟨(R Z1363 u28 28),Z5509,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2151,Z6811,Z2151,Z2151⟩,⟨(R u57 Z2943 57),(R (R Z7643 u28 28) u95 95),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z677,Z4809,Z677,Z677⟩,⟨(R u65 Z1694 65),Z5650,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2336,(R Z6937 u95 95),Z2336,Z2336⟩,Z3375⟩⟩,⟨⟨⟨Z189,Z3690,Z189,Z189⟩,⟨(R u114 (R u90 Z899 90) 114),Z5010,(R u114 (R u90 Z899 90) 114),(R u114 (R u90 Z899 90) 114)⟩,⟨Z1879,Z5794,Z1879,Z1879⟩,⟨(R u114 Z2593 114),Z7209,(R u114 Z2593 114),(R u114 Z2593 114)⟩⟩,⟨⟨(R u1 Z389 1),Z3877,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1126 u94 94),Z5304,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2023 71),(R Z6639 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2812 126),(R Z7456 u95 95),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z570 u28 28),Z4502,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u90 Z1432 90),Z5544,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2196,(R Z6845 u28 28),Z2196,Z2196⟩,⟨(R u57 Z3034 57),(R Z7723 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z705,Z4844,Z705,Z705⟩,⟨Z1749,Z5675,Z1749,Z1749⟩,⟨(R u62 Z2367 62),(R Z6996 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3472,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z771,Z4880,Z771,Z771⟩,⟨Z1793,Z5710,Z1793,Z1793⟩,⟨(R Z2427 u63 63),Z7069,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R Z294 u69 69),Z3739,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u20 Z976 20),Z5211,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1931,Z5848,Z1931,Z1931⟩,⟨(R Z2660 u116 116),(R Z7259 u95 95),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z473,Z4082,Z473,Z473⟩,⟨(R u20 Z1193 20),Z5451,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2071,Z6741,Z2071,Z2071⟩,⟨Z2864,(R Z7542 u108 108),Z2864,Z2864⟩⟩,⟨⟨Z609,Z4631,Z609,Z609⟩,⟨(R u62 Z1516 62),Z5591,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2247,Z6889,Z2247,Z2247⟩,⟨(R u62 Z3182 62),(R Z7799 u108 108),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z798,Z4955,Z798,Z798⟩,⟨(R u52 Z1824 52),Z5736,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2461,Z7145,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z329 71),Z3806,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1062,Z5247,Z1062,Z1062⟩,⟨Z1968,(R Z6219 u108 108),Z1968,Z1968⟩,⟨Z2735,(R Z7298 u95 95),Z2735,Z2735⟩⟩,⟨⟨Z518,Z4334,Z518,Z518⟩,⟨Z1232,Z5484,Z1232,Z1232⟩,⟨(R u57 Z2099 57),(R Z6783 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7606,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R Z649 u69 69),Z4747,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1649,Z5621,Z1649,Z1649⟩,⟨Z2267,Z6911,Z2267,Z2267⟩,Z3326⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3642,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z823 1),Z4991,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1848,Z5769,Z1848,Z1848⟩,⟨Z2507,(R Z7184 u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z361 71),Z3858,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1101,Z5273,Z1101,Z1101⟩,⟨(R u7 Z1995 7),(R Z6435 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2772,Z7412,Z2772,Z2772⟩⟩,⟨⟨Z546,Z4462,Z546,Z546⟩,⟨Z1376,Z5521,Z1376,Z1376⟩,⟨Z2161,(R Z6819 u28 28),Z2161,Z2161⟩,⟨(R u121 Z2955 121),Z7667,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z682,Z4824,Z682,Z682⟩,⟨(R u65 Z1701 65),Z5658,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2345 u125 125),Z6959,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3696,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u114 (R u90 Z910 90) 114),Z5018,(R u114 (R u90 Z910 90) 114),(R u114 (R u90 Z910 90) 114)⟩,⟨Z1898,Z5808,Z1898,Z1898⟩,⟨(R (R (R u114 Z2608 114) u116 116) u122 122),(R Z7223 u108 108),(R (R (R u114 Z2608 114) u116 116) u122 122),(R (R (R u114 Z2608 114) u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z3955,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),Z5310,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2044,Z6713,Z2044,Z2044⟩,⟨(R u126 Z2818 126),Z7469,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z574,Z4535,Z574,Z574⟩,⟨(R Z1445 u84 84),Z5557,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2212,Z6856,Z2212,Z2212⟩,⟨(R u121 Z3048 121),(R (R Z7735 u28 28) u95 95),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4849,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1753,Z5680,Z1753,Z1753⟩,⟨(R u126 Z2382 126),(R Z7031 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z779,Z4887,Z779,Z779⟩,⟨Z1805,Z5715,Z1805,Z1805⟩,⟨(R u127 Z2433 127),(R Z7078 u108 108),(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R Z298 u69 69),Z3756,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u52 (R u20 Z983 20) 52),Z5222,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1949,Z5866,Z1949,Z1949⟩,⟨(R Z2664 u116 116),Z7266,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u90 Z480 90),Z4103,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u20 Z1200 20),Z5461,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2075,Z6751,Z2075,Z2075⟩,⟨(R u127 Z2869 127),(R Z7568 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z626,Z4655,Z626,Z626⟩,⟨Z1564,Z5600,Z1564,Z1564⟩,⟨Z2251,Z6893,Z2251,Z2251⟩,⟨(R u62 Z3193 62),(R Z7823 u108 108),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z802,Z4966,Z802,Z802⟩,⟨(R u52 Z1828 52),Z5747,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2477 u64 64),(R Z7154 u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3824,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1072 u69 69),Z5253,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1973,Z6295,Z1973,Z1973⟩,⟨Z2743,Z7332,Z2743,Z2743⟩⟩,⟨⟨Z523,Z4351,Z523,Z523⟩,⟨(R u90 Z1328 90),Z5491,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u121 Z2119 121),Z6795,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7614 u108 108),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z653,Z4774,Z653,Z653⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5629,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2318,Z6920,Z2318,Z2318⟩,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3649,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z849 65),Z4997,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1866 u108 108),Z5779,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7193 u95 95),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3863,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1108,Z5283,Z1108,Z1108⟩,⟨(R u71 Z2010 71),(R Z6495 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2786 62),(R Z7424 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z551,Z4481,Z551,Z551⟩,⟨(R (R Z1389 u89 89) u95 95),Z5525,(R (R Z1389 u89 89) u95 95),(R (R Z1389 u89 89) u95 95)⟩,⟨Z2180,(R Z6835 u108 108),Z2180,Z2180⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7698 u95 95),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z689,Z4834,Z689,Z689⟩,⟨Z1712,Z5663,Z1712,Z1712⟩,⟨(R u62 Z2351 62),Z6971,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3390⟩⟩,⟨⟨⟨Z247,Z3712,Z247,Z247⟩,⟨Z928,Z5029,Z928,Z928⟩,⟨Z1908,Z5814,Z1908,Z1908⟩,⟨Z2613,(R Z7234 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z431 65),Z4002,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1141 7),Z5429,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2054,Z6718,Z2054,Z2054⟩,⟨(R Z2850 u63 63),(R Z7479 u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z580,Z4562,Z580,Z580⟩,⟨Z1464,Z5564,Z1464,Z1464⟩,⟨Z2232,(R Z6865 u108 108),Z2232,Z2232⟩,⟨(R u121 Z3058 121),(R Z7743 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4857,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 Z1758 114),Z5685,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u126 Z2390 126),Z7042,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3454,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z740 71),Z4865,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1773,Z5698,Z1773,Z1773⟩,⟨Z2401,(R Z7049 u108 108),Z2401,Z2401⟩⟩,⟨⟨Z270,Z3719,Z270,Z270⟩,⟨(R Z966 u84 84),Z5040,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1921 u69 69),Z5830,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2651,Z7245,Z2651,Z2651⟩⟩,⟨⟨Z458,Z4022,Z458,Z458⟩,⟨(R u71 Z1158 71),Z5443,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2061,Z6731,Z2061,Z2061⟩,⟨Z2855,Z7496,Z2855,Z2855⟩⟩,⟨⟨Z593,Z4590,Z593,Z593⟩,⟨(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),Z5579,(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125)⟩,⟨(R Z2239 u108 108),(R Z6878 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R Z7755 u28 28) u108 108),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3528,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z788,Z4901,Z788,Z788⟩,⟨Z1817,Z5725,Z1817,Z1817⟩,⟨(R u127 Z2441 127),(R Z7114 u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z317 7),Z3761,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1044,Z5233,Z1044,Z1044⟩,⟨Z1955,Z6041,Z1955,Z1955⟩,⟨(R u52 (R u20 Z2675 20) 52),Z7278,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨Z488,Z4214,Z488,Z488⟩,⟨Z1222,Z5469,Z1222,Z1222⟩,⟨Z2080,Z6761,Z2080,Z2080⟩,⟨Z2888,(R Z7584 u108 108),Z2888,Z2888⟩⟩,⟨⟨Z635,Z4702,Z635,Z635⟩,⟨Z1606,Z5608,Z1606,Z1606⟩,⟨Z2256,Z6898,Z2256,Z2256⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z807,Z4979,Z807,Z807⟩,⟨Z1833,Z5757,Z1833,Z1833⟩,⟨Z2489,Z7173,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z338 7),Z3831,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1077,Z5261,Z1077,Z1077⟩,⟨(R u7 Z1981 7),(R Z6311 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2761,(R (R Z7366 u95 95) u108 108),Z2761,Z2761⟩⟩,⟨⟨Z532,Z4386,Z532,Z532⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5503,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u121 Z2128 121),Z6803,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2939 57),(R Z7633 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z664,Z4782,Z664,Z664⟩,⟨(R u1 Z1672 1),Z5645,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2330,(R Z6928 u108 108),Z2330,Z2330⟩,Z3359⟩⟩,⟨⟨⟨Z163,Z3675,Z163,Z163⟩,⟨(R u20 Z865 20),Z5004,(R u20 Z865 20),(R u20 Z865 20)⟩,⟨Z1871,Z5786,Z1871,Z1871⟩,⟨(R u121 Z2550 121),Z7199,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z370 71),Z3874,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1121,Z5295,Z1121,Z1121⟩,⟨(R u71 Z2019 71),(R (R Z6553 u28 28) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2806 126),Z7439,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z561,Z4494,Z561,Z561⟩,⟨(R u90 Z1423 90),Z5537,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6842 u28 28),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u57 Z3022 57),(R Z7714 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4840,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u114 Z1741 114),Z5670,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u62 Z2362 62),(R Z6988 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3469,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z758,Z4873,Z758,Z758⟩,⟨Z1790,Z5703,Z1790,Z1790⟩,⟨(R Z2422 u63 63),(R Z7059 u95 95),(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨Z291,Z3735,Z291,Z291⟩,⟨(R u20 Z971 20),Z5052,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1925,Z5844,Z1925,Z1925⟩,⟨Z2657,(R (R Z7253 u28 28) u108 108),Z2657,Z2657⟩⟩,⟨⟨Z467,Z4042,Z467,Z467⟩,⟨(R u71 Z1171 71),Z5447,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2068,Z6737,Z2068,Z2068⟩,⟨(R u127 Z2860 127),(R Z7512 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R Z597 u108 108),Z4610,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u62 Z1509 62),Z5588,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2244,Z6886,Z2244,Z2244⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7783 u95 95) u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z795,Z4934,Z795,Z795⟩,⟨(R u52 Z1821 52),Z5733,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2449,(R Z7132 u28 28),Z2449,Z2449⟩⟩,⟨⟨(R u71 Z322 71),Z3801,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1054,Z5243,Z1054,Z1054⟩,⟨Z1963,(R Z6193 u28 28),Z1963,Z1963⟩,⟨(R u52 (R u20 Z2685 20) 52),(R Z7289 u108 108),(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩⟩,⟨⟨Z514,Z4322,Z514,Z514⟩,⟨(R Z1229 u84 84),Z5477,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2086 57),Z6779,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2908,(R Z7591 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z644,Z4739,Z644,Z644⟩,⟨(R Z1630 u64 64),Z5614,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2260,Z6906,Z2260,Z2260⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z811,Z4987,Z811,Z811⟩,⟨(R u52 Z1837 52),Z5764,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2504 u128 128),(R Z7179 u95 95),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z3840,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1088,Z5266,Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z6415 u95 95),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2769 u125 125),Z7398,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z543,Z4450,Z543,Z543⟩,⟨(R Z1364 u28 28),Z5516,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2157,Z6813,Z2157,Z2157⟩,⟨(R u57 Z2945 57),(R Z7646 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z678,Z4810,Z678,Z678⟩,⟨(R u65 Z1695 65),Z5653,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2339,Z6941,Z2339,Z2339⟩,Z3376⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3691,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u90 Z907 90),Z5013,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1893,Z5797,Z1893,Z1893⟩,⟨(R u114 Z2596 114),(R Z7211 u108 108),(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u1 Z392 1),Z3878,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1127 u94 94),Z5305,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,(R Z6659 u108 108),Z2030,Z2030⟩,⟨(R u126 Z2813 126),(R (R Z7457 u95 95) u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z571 u28 28),Z4506,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u90 Z1433 90),Z5548,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2198,(R Z6847 u28 28),Z2198,Z2198⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7727 u108 108),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z707 7),Z4845,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u114 Z1750 114),Z5676,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u62 Z2368 62),(R (R Z7005 u95 95) u108 108),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3475,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z772,Z4881,Z772,Z772⟩,⟨Z1794,Z5712,Z1794,Z1794⟩,⟨Z2428,(R Z7072 u28 28),Z2428,Z2428⟩⟩,⟨⟨(R Z295 u69 69),Z3741,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u52 (R u20 Z977 20) 52),Z5218,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z1937,Z5850,Z1937,Z1937⟩,⟨(R Z2661 u116 116),(R Z7260 u95 95),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u90 Z476 90),Z4086,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u20 Z1194 20),Z5452,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2072,Z6743,Z2072,Z2072⟩,⟨(R u127 Z2865 127),Z7547,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z620,Z4638,Z620,Z620⟩,⟨(R u62 Z1520 62),Z5593,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2248,Z6890,Z2248,Z2248⟩,⟨(R u62 Z3183 62),(R Z7808 u108 108),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z799,Z4962,Z799,Z799⟩,⟨Z1825,Z5743,Z1825,Z1825⟩,⟨Z2463,(R Z7148 u108 108),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z330 71),Z3808,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1064,Z5248,Z1064,Z1064⟩,⟨Z1969,Z6241,Z1969,Z1969⟩,⟨Z2738,Z7302,Z2738,Z2738⟩⟩,⟨⟨Z519,Z4338,Z519,Z519⟩,⟨(R Z1233 u84 84),Z5485,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2112 121),Z6786,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7608 u108 108),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R Z650 u69 69),Z4748,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1653 u94 94) u95 95),Z5622,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2295,Z6912,Z2295,Z2295⟩,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3644,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z840 65),Z4992,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1851,Z5770,Z1851,Z1851⟩,⟨(R u57 Z2518 57),Z7190,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z362 71),Z3859,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1102,Z5274,Z1102,Z1102⟩,⟨(R u7 Z1996 7),Z6447,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2774 62),(R Z7413 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z547,Z4470,Z547,Z547⟩,⟨Z1377,Z5522,Z1377,Z1377⟩,⟨Z2162,(R Z6825 u108 108),Z2162,Z2162⟩,⟨(R u121 Z2956 121),(R Z7674 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z683,Z4826,Z683,Z683⟩,⟨(R u65 Z1703 65),Z5659,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2346 u125 125),Z6960,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3707,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z922 20),Z5019,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1902,Z5809,Z1902,Z1902⟩,⟨(R (R (R u114 Z2610 114) u116 116) u122 122),Z7224,(R (R (R u114 Z2610 114) u116 116) u122 122),(R (R (R u114 Z2610 114) u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z422 65),Z3974,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),Z5423,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2047,Z6714,Z2047,Z2047⟩,⟨Z2825,(R Z7470 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z575,Z4546,Z575,Z575⟩,⟨Z1447,Z5561,Z1447,Z1447⟩,⟨Z2226,Z6858,Z2226,Z2226⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R (R Z7737 u28 28) u95 95) u108 108),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4852,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u114 Z1754 114),Z5682,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u126 Z2384 126),Z7038,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z780,Z4895,Z780,Z780⟩,⟨Z1813,Z5717,Z1813,Z1813⟩,⟨(R u127 Z2435 127),Z7096,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3757,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u52 (R u20 Z986 20) 52),Z5223,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1950,Z5869,Z1950,Z1950⟩,⟨(R u52 Z2671 52),Z7267,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u90 Z482 90),Z4110,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1206,Z5462,Z1206,Z1206⟩,⟨Z2076,Z6753,Z2076,Z2076⟩,⟨Z2874,Z7572,Z2874,Z2874⟩⟩,⟨⟨Z628,Z4662,Z628,Z628⟩,⟨Z1574,Z5603,Z1574,Z1574⟩,⟨Z2252,Z6894,Z2252,Z2252⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7827 u108 108),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z803,Z4967,Z803,Z803⟩,⟨Z1829,Z5748,Z1829,Z1829⟩,⟨(R Z2478 u64 64),Z7158,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨Z334,Z3825,Z334,Z334⟩,⟨(R Z1073 u69 69),Z5254,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1974,Z6299,Z1974,Z1974⟩,⟨Z2744,Z7337,Z2744,Z2744⟩⟩,⟨⟨Z525,Z4354,Z525,Z525⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5492,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 Z2121 121),(R Z6796 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2935 57),(R Z7619 u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z654,Z4775,Z654,Z654⟩,⟨(R (R Z1658 u94 94) u128 128),Z5630,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2319,Z6921,Z2319,Z2319⟩,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3651,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z853 65),Z4999,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1867 u116 116),Z5780,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7195,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3864,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1109,Z5288,Z1109,Z1109⟩,⟨(R u71 Z2012 71),Z6509,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2787 62),Z7429,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z553,Z4482,Z553,Z553⟩,⟨(R (R Z1390 u89 89) u95 95),Z5527,(R (R Z1390 u89 89) u95 95),(R (R Z1390 u89 89) u95 95)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6836,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7701 u95 95) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z691,Z4835,Z691,Z691⟩,⟨Z1723,Z5665,Z1723,Z1723⟩,⟨(R u62 Z2354 62),(R Z6972 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3412⟩⟩,⟨⟨⟨Z263,Z3713,Z263,Z263⟩,⟨Z943,Z5033,Z943,Z943⟩,⟨Z1909,Z5819,Z1909,Z1909⟩,⟨(R u52 Z2619 52),Z7241,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R Z436 u89 89),Z4006,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u7 Z1143 7),Z5431,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2055,Z6720,Z2055,Z2055⟩,⟨(R Z2851 u63 63),(R Z7483 u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z583,Z4570,Z583,Z583⟩,⟨Z1469,Z5569,Z1469,Z1469⟩,⟨Z2233,Z6866,Z2233,Z2233⟩,⟨(R u121 Z3059 121),(R (R Z7744 u28 28) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4859,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1760,Z5688,Z1760,Z1760⟩,⟨(R u126 Z2391 126),(R Z7043 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3447⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34696 ok34696)
