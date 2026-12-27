import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s37472 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195163) (lf 57349) (lf 57349)) (node (lf 35736342732825) (lf 819754091852234776) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575583) (lf 1026932871938015304) (lf 12953575583) (lf 12953575583)) (node (lf 105784551419033653416149022) (lf 5682263784414951669772) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1400971) (lf 3424585) (lf 1400971) (lf 1400971)) (node (lf 88859811120685952352403462) (lf 774704904928591900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182403) (lf 14630600794) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099004218327990436) (lf 828750302298767380) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 5570207763) (lf 3416479) (lf 5570207763) (lf 5570207763)) (node (lf 3288719399) (lf 7527091331768779194412) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 1103503964563554326) (lf 5436465227) (lf 5436465227)) (node (lf 139654017433774) (lf 882806692101259286) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 10537361555) (lf 963875879145439243) (lf 10537361555) (lf 10537361555)) (node (lf 105015777091763) (lf 9150611980239078457396) (lf 105015777091763) (lf 105015777091763)) (node (lf 12618104422856248672278) (lf 8781280757807751200776) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2089087) (lf 8191291208715307974694) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 123708011454609) (lf 954868679756480536) (lf 123708011454609) (lf 123708011454609)) (node (lf 175926223028272) (lf 15435874376) (lf 175926223028272) (lf 175926223028272)) (node (lf 9371954918371161194702) (lf 6272568601973985820684) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 7527046280383705464964) (lf 3473749) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15637880999) (lf 8264961085922410414108) (lf 15637880999) (lf 15637880999)) (node (lf 15436726466) (lf 15435907174) (lf 15436726466) (lf 15436726466)) (node (lf 15504007335) (lf 6494019607249497178132) (lf 15504007335) (lf 15504007335))) (node (node (lf 29139004497941) (lf 119852807421963) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 8412670155297269645356) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 1103496268921569316) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 6494001596149522546714) (lf 1859763) (lf 1859763))) (node (node (lf 1279038238836817932) (lf 14362001419) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9076653869361651925142) (lf 918834386655871030) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101255893) (lf 7674521149379438624776) (lf 15101255893) (lf 15101255893)) (node (lf 17249067201) (lf 936859785516154954) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2483200005) (lf 3211569) (lf 2483200005) (lf 2483200005)) (node (lf 15235080355) (lf 112157300195352) (lf 15235080355) (lf 15235080355)) (node (lf 141300197630113) (lf 1117004865827848268) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025113761) (lf 7231844329804901122060) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1302667) (lf 3318163) (lf 1302667) (lf 1302667)) (node (lf 1044936280432230536) (lf 8043735265026314502172) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 113813212455107) (lf 1103489669972656136) (lf 113813212455107) (lf 113813212455107)) (node (lf 15638257893) (lf 7453367392674450538516) (lf 15638257893) (lf 15638257893))) (node (node (lf 954862087049461892) (lf 1008892084880637963) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 864788446912544912) (lf 11543593004) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 1103489672657010736) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 8191291202118238208026) (lf 7986798647) (lf 7986798647))) (node (node (lf 103914386137229) (lf 15435874311) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819341467) (lf 9371981917422762115126) (lf 12819341467) (lf 12819341467)) (node (lf 12765570287405265141786) (lf 8560009900915381501960) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3547567) (lf 8560226109981379395658) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3244351) (lf 1122313) (lf 1122313)) (node (lf 15369347237) (lf 123152416636952) (lf 15369347237) (lf 15369347237)) (node (lf 1728707) (lf 139652204838996) (lf 1728707) (lf 1728707)) (node (lf 15369789603) (lf 8191264172823892541452) (lf 15369789603) (lf 15369789603))) (node (node (lf 5436088337) (lf 3309935) (lf 5436088337) (lf 5436088337)) (node (lf 3288702989) (lf 125354795368476) (lf 3288702989) (lf 3288702989)) (node (lf 12248998395249496195084) (lf 1103512759985618956) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 61030076833871) (lf 8560009908611962896406) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 117659959222418) (lf 918833289358835764) (lf 117659959222418) (lf 117659959222418)) (node (lf 169328347856916) (lf 1144013269854912564) (lf 169328347856916) (lf 169328347856916)) (node (lf 46734814781461) (lf 1103503968053215306) (lf 46734814781461) (lf 46734814781461)) (node (lf 25233924214) (lf 8191291205416773091360) (lf 25233924214) (lf 25233924214))) (node (node (lf 4228112407) (lf 1026906483658555416) (lf 4228112407) (lf 4228112407)) (node (lf 12953559213) (lf 9371927879724791709760) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 882806691161735176) (lf 15101305037) (lf 15101305037)) (lf 3244303)))) (node (node (node (node (lf 548869) (lf 3326235) (lf 548869) (lf 548869)) (node (lf 53330676293657) (lf 1026919677798285336) (lf 53330676293657) (lf 53330676293657)) (node (lf 140200686117039) (lf 981902372551442504) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025195735) (lf 6272559594774731063308) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 81000833945388945089052676) (lf 3244363) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15503581351) (lf 810733699665920028) (lf 15503581351) (lf 15503581351)) (node (lf 125908377182341) (lf 125359358771296) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808365607) (lf 7674566191972782178324) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 10403094675) (lf 3441023) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 100067101294636) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 1103473178908606496) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 1071957876451164182) (lf 974899) (lf 974899))) (node (node (lf 14698143899) (lf 1144019866924613643) (lf 14698143899) (lf 14698143899)) (node (lf 105015777091735) (lf 12080463924) (lf 105015777091735) (lf 105015777091735)) (node (lf 1761491) (lf 6272559592575707807752) (lf 1761491) (lf 1761491)) (node (lf 1720444884563509310) (lf 8560289142783976652842) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1335443) (lf 3162407) (lf 1335443) (lf 1335443)) (node (lf 1008911880453079184) (lf 12885426200) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691421873) (lf 8412670172889455689804) (lf 106115691421873) (lf 106115691421873)) (node (lf 9371954918370892693662) (lf 8191029985643268849676) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 647185) (lf 3408215) (lf 647185) (lf 647185)) (node (lf 15637815461) (lf 100066027552796) (lf 15637815461) (lf 15637815461)) (node (lf 57729796874309) (lf 16643981418) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 7231916391796985692180) (lf 16577781927) (lf 16577781927))) (node (node (lf 83418980732527781374738436) (lf 139646432641035) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416622125) (lf 9371900847131911159852) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553310987325458780586000) (lf 1103478676869480486) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007269) (lf 6494019610548032061466) (lf 2007269) (lf 2007269))) (node (node (lf 103914654638235) (lf 14630469643) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115288719541) (lf 9371900852629469298742) (lf 106115288719541) (lf 106115288719541)) (node (lf 136354475983060) (lf 6125012661583527231496) (lf 136354475983060) (lf 136354475983060)) (node (lf 1157564758855778496) (lf 1044957171689521246) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 10000343173) (lf 3375413) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 116555346771992) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595480224) (lf 117661971955796) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123709890896033) (lf 828753600296828940) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1695903) (lf 3440993) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616842) (lf 9150539909450900865052) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 927853687049044106) (lf 1103509461182251016) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449960523) (lf 8560199058696801173524) (lf 7449960523) (lf 7449960523))) (node (node (lf 47830433718291) (lf 810742494416699403) (lf 47830433718291) (lf 47830433718291)) (node (lf 3557187603) (lf 7084369478396991160372) (lf 3557187603) (lf 3557187603)) (node (lf 5839151171) (lf 1103512762401538096) (lf 5839151171) (lf 5839151171)) (node (lf 16712130775) (lf 828753601639006240) (lf 16712130775) (lf 16712130775))) (node (node (lf 8117414157133615939732) (lf 1138794) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819194011) (lf 12885491776) (lf 12819194011) (lf 12819194011)) (node (lf 122610245066907) (lf 6494001586253917896712) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 8781695128555888640080) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 99517413499013) (lf 15301640216) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 1026938369899003990) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 6493929535256949604372) (lf 1876069) (lf 1876069))) (node (node (lf 11879456909) (lf 3391859) (lf 11879456909) (lf 11879456909)) (node (lf 95119232770189) (lf 10469851164) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 134702523645972) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291535) (lf 6494001593950499291158) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13745439023113) (lf 981883680853491723) (lf 13745439023113) (lf 13745439023113)) (node (lf 99517816152213) (lf 9371864822732938641460) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531270608053633044) (lf 1103512764549021776) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249018089) (lf 999900283352629284) (lf 17249018089) (lf 17249018089))) (node (node (lf 10805829783) (lf 1116978477548142616) (lf 10805829783) (lf 10805829783)) (node (lf 12684992669) (lf 9371954901322555981888) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 1044936277747367944) (lf 14832738461) (lf 14832738461)) (lf 3195157)))) (node (node (node (node (lf 286731) (lf 3473693) (lf 286731) (lf 286731)) (node (lf 87046201075363972919820304) (lf 1144013269854748696) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 17114325175) (lf 1008926169741606984) (lf 17114325175) (lf 17114325175)) (node (lf 140202833862871) (lf 7231790286609372577804) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 112710479126669) (lf 3178833) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879637157) (lf 8412526031313100505116) (lf 11879637157) (lf 11879637157)) (node (lf 1026937276495052932) (lf 136354475212896) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608643239) (lf 6272631656766815633428) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 12013723795) (lf 85771235328024) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 94565114118188) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 1103503965234642976) (lf 14966989007) (lf 14966989007)) (node (lf 1666396739890462770) (lf 7674755344256643710998) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143888236565) (lf 13690830859) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802102669463) (lf 8486367065097252634678) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967038103) (lf 7674512142180183867400) (lf 14967038103) (lf 14967038103)) (node (lf 140203773386943) (lf 7674701315354766327856) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1089541) (lf 3309863) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 125351037042712) (lf 2885984291) (lf 2885984291)) (node (lf 141300197744825) (lf 119860458373196) (lf 141300197744825) (lf 141300197744825)) (node (lf 193520556818512) (lf 6493947545257412608012) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 385055) (lf 3359067) (lf 385055) (lf 385055)) (node (lf 12416589961) (lf 105563585773596) (lf 12416589961) (lf 12416589961)) (node (lf 1477237857751474244) (lf 1103463281693196296) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 57731273498697) (lf 8560081965106489327636) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 117110136283283) (lf 819740897712504843) (lf 117110136283283) (lf 117110136283283)) (node (lf 1369129474381430800) (lf 8412724198492798189612) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123709085573325) (lf 1103503965637296166) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523817079) (lf 7674638252865355120666) (lf 8523817079) (lf 8523817079))) (node (node (lf 121506572230805) (lf 15033171979) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711622839) (lf 8265123229802647207990) (lf 16711622839) (lf 16711622839)) (node (lf 16644833492) (lf 7231817306008113594376) (lf 16644833492) (lf 16644833492)) (node (lf 3227907) (lf 7674755366246876266558) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074117765) (lf 3506485) (lf 11074117765) (lf 11074117765)) (node (lf 10773348927598900822020) (lf 981902372551442456) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5033730115) (lf 8486529211176512684116) (lf 5033730115) (lf 5033730115)) (node (lf 141302345375905) (lf 7674638245168773726220) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1140957193) (lf 3457383) (lf 1140957193) (lf 1140957193)) (node (lf 11745452195) (lf 117658213859356) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921925) (lf 1103472078054785036) (lf 44535388921925) (lf 44535388921925)) (node (lf 876645) (lf 8560289130689348747284) (lf 876645) (lf 876645))) (node (node (lf 84022336846697872777953286) (lf 1008900880973791243) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 8043600170231632674868) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 134705074077790) (lf 14295916691) (lf 14295916691)) (node (lf 17114783927) (lf 936849888300892192) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302559) (lf 16644137080) (lf 1302559) (lf 1302559)) (node (lf 104466222497946) (lf 8412670166292385923136) (lf 104466222497946) (lf 104466222497946)) (node (lf 999920078253801626) (lf 7453250292487068925960) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178765))) (node (node (node (lf 9664798852) (lf 3506497) (lf 9664798852) (lf 9664798852)) (node (lf 8412526040113556504708) (lf 868376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55530505183301) (lf 14362165334) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778560549) (lf 5903651739295679725588) (lf 6778560549) (lf 6778560549))) (node (node (lf 14026940553) (lf 3408249) (lf 14026940553) (lf 14026940553)) (node (lf 103915460010125) (lf 7084360466799689891884) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301325) (lf 1103509461987557396) (lf 121510062301325) (lf 121510062301325)) (node (lf 13503516619794991923246) (lf 6494019608349008805910) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1261025489527685128) (lf 1144013269854748683) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9002839869819446395028) (lf 9150539922645040398388) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916693) (lf 5460866824533992112136) (lf 14295916693) (lf 14295916693)) (node (lf 9445854497302812360888) (lf 855785095410728998) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12819095707) (lf 954857684640038936) (lf 12819095707) (lf 12819095707)) (node (lf 69823350956087) (lf 9371972915721065496640) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690034719) (lf 7674728314962298044424) (lf 53332690034719) (lf 53332690034719)) (lf 3227927)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 1035927976698888216) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200551833759) (lf 1144037459110920264) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202699612375) (lf 8559955859918876213260) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 112711552835717) (lf 3342673) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416589991) (lf 9150395794262824747036) (lf 12416589991) (lf 12416589991)) (node (lf 15503843523) (lf 1144039658134257764) (lf 15503843523) (lf 15503843523)) (node (lf 135805324288167) (lf 8560027921910960783380) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7748434236364146507923) (lf 112155286503435) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 918828889097732140) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 1103478676735262756) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 8560289131788860375062) (lf 2023651) (lf 2023651))) (node (node (lf 10477894764999764770828) (lf 14227767307) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015642742935) (lf 12214403126) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631447) (lf 6272568599774962565128) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153061708313116862) (lf 909834889216999492) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 4630585349) (lf 4630585349)) (node (lf 12013838499) (lf 963882476215304216) (lf 12013838499) (lf 12013838499)) (node (lf 106115557171361) (lf 1026932872340865100) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101321437) (lf 7674539165976971395084) (lf 15101321437) (lf 15101321437))) (node (node (lf 1187979) (lf 3539291) (lf 1187979) (lf 1187979)) (node (lf 828759099600830600) (lf 10469572636) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829979623499) (lf 1103473177297993736) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621353597059760200) (lf 999900282278887444) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117110136283269) (lf 954848888546885643) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953460909) (lf 1026915280154820652) (lf 12953460909) (lf 12953460909)) (node (lf 114912791199888) (lf 134702523826218) (lf 114912791199888) (lf 114912791199888)) (node (lf 8523800679) (lf 936849887898239002) (lf 8523800679) (lf 8523800679))) (node (node (lf 103914654638229) (lf 15301640199) (lf 103914654638229) (lf 103914654638229)) (node (lf 16711688377) (lf 125356540198966) (lf 16711688377) (lf 16711688377)) (node (lf 1558297154224275530) (lf 6493974564656153624584) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3318163) (lf 7674755369545411149892) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565667) (lf 1008926169741606936) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 126458065109076) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 1044936278015803404) (lf 7181492323) (lf 7181492323))) (node (node (lf 2214731785) (lf 3457387) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131661) (lf 8412724189696705167388) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167996941) (lf 134702523580428) (lf 5167996941) (lf 5167996941)) (node (lf 827437) (lf 6493974572352735019030) (lf 827437) (lf 827437))) (node (node (lf 118209782145171) (lf 11543863340) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466531) (lf 105565196386356) (lf 1466531) (lf 1466531)) (node (lf 14698569923) (lf 1103496271069052996) (lf 14698569923) (lf 14698569923)) (node (lf 9372063017957162926262) (lf 7674701306558673305632) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 6375612447) (lf 819740897712504856) (lf 6375612447) (lf 6375612447)) (node (lf 1548469) (lf 963875880487796800) (lf 1548469) (lf 1548469)) (node (lf 14832853205) (lf 7453277314084833198088) (lf 14832853205) (lf 14832853205)) (lf 3293453))) (node (node (node (lf 352267) (lf 3178821) (lf 352267) (lf 352267)) (node (lf 10846928735012479320070) (lf 6641602571436743295004) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681079912863791333380) (lf 123159932829786) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474179749) (lf 8559982885914686996500) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7674638256168252833928) (lf 3506553) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 846771849111306380) (lf 810742498040643628) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990906280989769868) (lf 1103478675795738646) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203773452463) (lf 7453277321781414592534) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 85232590831888008332066826) (lf 1008906378532012043) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638307581975) (lf 1008905279691817012) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 6272523563778688778248) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 999900283486847014) (lf 2007261) (lf 2007261))) (node (node (lf 14966841503) (lf 94565113888792) (lf 14966841503) (lf 14966841503)) (node (lf 11732696719620923834398) (lf 12885770304) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 69825498701855) (lf 8191291192222633558024) (lf 69825498701855) (lf 69825498701855)) (lf 3408153))))) (node (node (node (node (node (lf 90117) (lf 3244315) (lf 90117) (lf 90117)) (node (lf 53328528777241) (lf 98960878764056) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114341567) (lf 13690830920) (lf 17114341567) (lf 17114341567)) (node (lf 105785658228184424664121374) (lf 5903624713299868942348) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1663115) (lf 3457353) (lf 1663115) (lf 1663115)) (node (lf 12282290339) (lf 94568469331996) (lf 12282290339) (lf 12282290339)) (node (lf 125908377247941) (lf 136354072559706) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099005867796758692) (lf 7010483405318030360596) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1812127763) (lf 3359103) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 8043600165833586163756) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 1103509462121775126) (lf 6376005711) (lf 6376005711)) (node (lf 1144045712428351662) (lf 936849887629803542) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 120407060603027) (lf 981890277923356683) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107957927) (lf 9371972909123995729972) (lf 101717107957927) (lf 101717107957927)) (node (lf 1540295949585891350) (lf 5534689829625983565832) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 69826438225983) (lf 8560289140584953397286) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1204363) (lf 3195173) (lf 1204363) (lf 1204363)) (node (lf 864779649745649808) (lf 1026926274868150296) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 175926223028256) (lf 868424) (lf 175926223028256) (lf 175926223028256)) (node (lf 8265145767599913156766) (lf 6493929530858903093260) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 139271) (lf 3490133) (lf 139271) (lf 139271)) (node (lf 15637733513) (lf 8412535038512355262492) (lf 15637733513) (lf 15637733513)) (node (lf 15436792002) (lf 136354877866086) (lf 15436792002) (lf 15436792002)) (node (lf 16577847527) (lf 7674611227969055965204) (lf 16577847527) (lf 16577847527))) (node (node (lf 46731190542357) (lf 123151744958475) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 954857686116761644) (lf 16040452263) (lf 16040452263)) (node (lf 53331750412361) (lf 1103503965503078436) (lf 53331750412361) (lf 53331750412361)) (node (lf 1728691) (lf 828753601236353050) (lf 1728691) (lf 1728691))) (node (node (lf 1279039888305586188) (lf 14362435670) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 9076626847213796245654) (lf 112162400469046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711868629) (lf 8559964864919107715080) (lf 16711868629) (lf 16711868629)) (node (lf 17249018081) (lf 999913478834339920) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630683653) (lf 3244337) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 13690830872) (lf 12013887651) (lf 12013887651)) (node (lf 7121298999747529801888) (lf 136353133035596) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141302345490593) (lf 7453205258689818394636) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1433739) (lf 3342687) (lf 1433739) (lf 1433739)) (node (lf 1044936280432214152) (lf 8412670146501176623132) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 120410416455883) (lf 1103492968507588616) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712016103) (lf 7674728321559367811092) (lf 16712016103) (lf 16712016103))) (node (node (lf 7822230220957683957892) (lf 10469212171) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466419) (lf 1116987273641803820) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 1103496269726875696) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 8560226083593100328986) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506572181645) (lf 15435874315) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685041819) (lf 12214681654) (lf 12685041819) (lf 12685041819)) (node (lf 122610379350219) (lf 6272631650169745866760) (lf 122610379350219) (lf 122610379350219)) (node (lf 3383707) (lf 8560289160376162697290) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40133852209157) (lf 3277119) (lf 40133852209157) (lf 40133852209157)) (node (lf 12148056197) (lf 15033171992) (lf 12148056197) (lf 12148056197)) (node (lf 1859779) (lf 9372062998708729348180) (lf 1859779) (lf 1859779)) (node (lf 15504007363) (lf 8781559983183671934988) (lf 15504007363) (lf 15504007363))) (node (node (lf 5436219409) (lf 3342703) (lf 5436219409) (lf 5436219409)) (node (lf 3020201997) (lf 9150611967044938924060) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082885) (lf 1103472078591655956) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030076833839) (lf 6272631657866327261206) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 117659959279767) (lf 954862082686615563) (lf 117659959279767) (lf 117659959279767)) (node (lf 1387137825643986964) (lf 8412634130898297126964) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 186922681647172) (lf 1103509465611436106) (lf 186922681647172) (lf 186922681647172)) (node (lf 25233924200) (lf 8560226086891635212320) (lf 25233924200) (lf 25233924200))) (node (node (lf 6375596055) (lf 1035913683047514136) (lf 6375596055) (lf 6375596055)) (node (lf 12953559197) (lf 8412724209487914467392) (lf 12953559197) (lf 12953559197)) (node (lf 15101304989) (lf 909828288926007304) (lf 15101304989) (lf 15101304989)) (lf 3260687)))) (node (node (node (node (lf 286727) (lf 3375389) (lf 286727) (lf 286727)) (node (lf 53330676293649) (lf 98963160465432) (lf 53330676293649) (lf 53330676293649)) (node (lf 140200686117023) (lf 1008923970718318664) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025195727) (lf 6493920523659648335884) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 81000834017446539126980612) (lf 3260747) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15503646887) (lf 7822230220953321111580) (lf 15503646887) (lf 15503646887)) (node (lf 1026937276964839618) (lf 126458870415456) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13208400242012188368994) (lf 8191075026037589147668) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 12013707411) (lf 3506559) (lf 12013707411) (lf 12013707411)) (node (lf 7449468971) (lf 8412580083304722071596) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 1103478676466827296) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 7674701301061115166742) (lf 811091) (lf 811091))) (node (node (lf 14698111123) (lf 119852807815179) (lf 14698111123) (lf 14698111123)) (node (lf 135802505339063) (lf 136351522422836) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430134423) (lf 6493920521460625080328) (lf 14430134423) (lf 14430134423)) (node (lf 141304358953183) (lf 882806693846089776) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1597587) (lf 3211559) (lf 1597587) (lf 1597587)) (node (lf 1008911880453062800) (lf 112155286896664) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691421857) (lf 954875278302806092) (lf 106115691421857) (lf 106115691421857)) (node (lf 9371950412022486253726) (lf 8559964867118130970636) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 385035) (lf 3424599) (lf 385035) (lf 385035)) (node (lf 12416491657) (lf 7822284264148849655836) (lf 12416491657) (lf 12416491657)) (node (lf 44535120437257) (lf 17046683754) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266394278) (lf 7453277320681902964756) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 83418980840616371454885892) (lf 774704900767711243) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737416605713) (lf 8412679162496524402732) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396576851988690042896) (lf 134702523793446) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007253) (lf 7231889373497756303386) (lf 2007253) (lf 2007253))) (node (node (lf 121506840682651) (lf 14630871130) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416639157) (lf 8043744286519220420662) (lf 12416639157) (lf 12416639157)) (node (lf 15034138836) (lf 6272586614173472079880) (lf 15034138836) (lf 15034138836)) (node (lf 3162371) (lf 1071978769453793374) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 14227767320) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933327044768) (lf 119860995244116) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 17248821457) (lf 7453232280287582666764) (lf 17248821457) (lf 17248821457))) (node (node (lf 1695919) (lf 3490145) (lf 1695919) (lf 1695919)) (node (lf 10994736874783047434250) (lf 9371900838335818137628) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 981897982156300426) (lf 1103512759717183496) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7449960491) (lf 8191291198819703324692) (lf 7449960491) (lf 7449960491))) (node (node (lf 30238650343447) (lf 819749693805658123) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282405043) (lf 7527091336166825705524) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 134702926594110) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 8560036935707285307424) (lf 16712130743) (lf 16712130743))) (node (node (lf 8117414157133615939724) (lf 136348770959466) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12013887643) (lf 7822338327135587500096) (lf 12013887643) (lf 12013887643)) (node (lf 122610245001371) (lf 828753600028393480) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 8781695136252470034526) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9740205138888510980100) (lf 3375425) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125906229502117) (lf 1117018059967332376) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734143692867) (lf 125358687682646) (lf 46734143692867) (lf 46734143692867)) (node (lf 55531981545509) (lf 828744804740546580) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 14026940557) (lf 3506547) (lf 14026940557) (lf 14026940557)) (node (lf 103915460059277) (lf 1144000075715657756) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849485) (lf 1103489670777962516) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438291503) (lf 828753600967917590) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 18143619768329) (lf 12080021511) (lf 18143619768329) (lf 18143619768329)) (node (lf 101716973625493) (lf 8412670159695316156468) (lf 101716973625493) (lf 101716973625493)) (node (lf 186922681532436) (lf 1103509466953613406) (lf 186922681532436) (lf 186922681532436)) (node (lf 141303956185273) (lf 7674701308757696561188) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12819112095) (lf 1144000075715018776) (lf 12819112095) (lf 12819112095)) (node (lf 1564735) (lf 1026926275271098432) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1071957875511640072) (lf 1826911) (lf 1826911)) (lf 3227925)))) (node (node (node (node (lf 286739) (lf 3490077) (lf 286739) (lf 286739)) (node (lf 87046201075363972919787536) (lf 954863182198259736) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 17114325167) (lf 14630469704) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862863) (lf 7453151215494289850380) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 112711552868493) (lf 3244369) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416508069) (lf 8486313007608072929308) (lf 12416508069) (lf 12416508069)) (node (lf 8412670172895966150788) (lf 139653010145376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 6493992585651732906004) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161207443) (lf 94560952975371) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 11543314476) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 1103509462792863776) (lf 16040730831) (lf 16040730831)) (node (lf 2023669) (lf 8560199059796312801302) (lf 2023669) (lf 2023669))) (node (node (lf 18143888236557) (lf 963886874261880843) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015642841255) (lf 864791191127326774) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023639) (lf 8559955857719852957704) (lf 2023639) (lf 2023639)) (node (lf 1153061708850118878) (lf 8191291214212866113584) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 872488965) (lf 3326247) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 589848) (lf 2886000675) (lf 2886000675)) (node (lf 106115691323553) (lf 8412724216084984234060) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556818464) (lf 828747003226963980) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 647199) (lf 3391835) (lf 647199) (lf 647199)) (node (lf 15637881009) (lf 9371810766343270563868) (lf 15637881009) (lf 15637881009)) (node (lf 1477237857281671176) (lf 1103464381204840456) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 66527500755017) (lf 855785094202769428) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 99516339626117) (lf 864776894657298443) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702701) (lf 1008900881645305900) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556881) (lf 1103509463195516966) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147495) (lf 8191147086930162090010) (lf 8121147495) (lf 8121147495))) (node (node (lf 103914386186381) (lf 15033524320) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526453) (lf 119858981978166) (lf 12953526453) (lf 12953526453)) (node (lf 1794139) (lf 7453178234893030866952) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 8191291221909447508030) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3522869) (lf 13221601413) (lf 13221601413)) (node (lf 11611185315) (lf 1008923970718318616) (lf 11611185315) (lf 11611185315)) (node (lf 5570601027) (lf 1026937270387376212) (lf 5570601027) (lf 5570601027)) (node (lf 9445746397716005126304) (lf 882806691430170636) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 2214731789) (lf 3309929) (lf 2214731789) (lf 2214731789)) (node (lf 783720904639398026) (lf 8265123215508996046876) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921869) (lf 1103473177566429196) (lf 44535388921869) (lf 44535388921869)) (node (lf 876621) (lf 8781695095570539806740) (lf 876621) (lf 876621))) (node (node (lf 84023517438318590189256710) (lf 1008900883859898412) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499315) (lf 8412535051706494795828) (lf 1499315) (lf 1499315)) (node (lf 14698602707) (lf 134705745166440) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 999900283084193824) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214846491) (lf 17046683659) (lf 2214846491) (lf 2214846491)) (node (lf 103366039781530) (lf 116561118134336) (lf 103366039781530) (lf 103366039781530)) (node (lf 990912328639266970) (lf 7674611221371986198536) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195149))) (node (node (node (lf 1138699) (lf 3522881) (lf 1138699) (lf 1138699)) (node (lf 1368103) (lf 139646433312792) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 136353804124246) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474425541) (lf 828747003763834900) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 11879587985) (lf 3424633) (lf 11879587985) (lf 11879587985)) (node (lf 846773498580123812) (lf 7527082324569524437036) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121509793800333) (lf 1103469879702585366) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503584176538449985582) (lf 7231889371298733047830) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1261025489527668744) (lf 954863182198259723) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9002857884217955877012) (lf 9371900851529957670964) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832804037) (lf 5534653800828964536328) (lf 14832804037) (lf 14832804037)) (node (lf 2105589) (lf 882806693175001126) (lf 2105589) (lf 2105589))) (node (node (lf 14966579355) (lf 981879282806915096) (lf 14966579355) (lf 14966579355)) (node (lf 69823350956079) (lf 1035933474525855808) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690001999) (lf 8191237149027105013768) (lf 53332690001999) (lf 53332690001999)) (lf 3277079)))) (node (node (node (node (lf 1138821) (lf 3244321) (lf 1138821) (lf 1138821)) (node (lf 106113677893777) (lf 100062672109592) (lf 106113677893777) (lf 106113677893777)) (node (lf 9371810785588483047582) (lf 1035953265466703944) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 122610245099679) (lf 8781316788803793485836) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 112711552966797) (lf 3375445) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879637129) (lf 9371756723147742019612) (lf 11879637129) (lf 11879637129)) (node (lf 15503909059) (lf 136354743648356) (lf 15503909059) (lf 15503909059)) (node (lf 15638257831) (lf 828753600833699860) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220629) (lf 116553869885451) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 112161729380396) (lf 11745452199) (lf 11745452199)) (node (lf 1827023) (lf 134702523777060) (lf 1827023) (lf 1827023)) (node (lf 2023635) (lf 828750302701420570) (lf 2023635) (lf 2023635))) (node (node (lf 10477894764999764770828) (lf 1144030862041055243) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 135801968320663) (lf 1144014369366540342) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134423) (lf 6493929528659879837704) (lf 14430134423) (lf 14430134423)) (node (lf 1148553160883421374) (lf 936856486981271620) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 1409392645) (lf 1409392645)) (node (lf 15235063971) (lf 981896874993221656) (lf 15235063971) (lf 15235063971)) (node (lf 106115557105825) (lf 125358016593996) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321425) (lf 8191048000041778364428) (lf 15101321425) (lf 15101321425))) (node (node (lf 1302673) (lf 3162463) (lf 1302673) (lf 1302673)) (node (lf 1044936280432230564) (lf 8412634117704157593628) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 99739700883462732043010058) (lf 1103478674856214536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1621361843598311496) (lf 1044936278552674324) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 810733704834072708) (lf 954848892238331932) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11879686289) (lf 125355869110316) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229322190992) (lf 1103503965905731626) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800663) (lf 7674701303260138422298) (lf 8523800663) (lf 8523800663))) (node (node (lf 121506840682645) (lf 15301640203) (lf 121506840682645) (lf 121506840682645)) (node (lf 1116998273120780468) (lf 9371972910223507357750) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1558297154224275482) (lf 828750301493461000) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 8560199085085080240196) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3473719) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 14630469656) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 14227947604) (lf 14161584323) (lf 14161584323)) (node (lf 7181459523) (lf 7453340366678639755276) (lf 7181459523) (lf 7181459523))) (node (node (lf 3288473609) (lf 3506539) (lf 3288473609) (lf 3288473609)) (node (lf 24741897609229) (lf 1008892085552283676) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448837) (lf 1103496267310956556) (lf 5436448837) (lf 5436448837)) (node (lf 630829) (lf 828750302432985110) (lf 630829) (lf 630829))) (node (node (lf 118209782210711) (lf 864790088797028363) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466515) (lf 9371810779537410097204) (lf 1466515) (lf 1466515)) (node (lf 14698569875) (lf 1103503967650562116) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 8560145022098342395936) (lf 2039929) (lf 2039929))) (node (node (lf 2080595991) (lf 864776894657298456) (lf 2080595991) (lf 2080595991)) (node (lf 1548461) (lf 117660629778496) (lf 1548461) (lf 1548461)) (node (lf 14832853197) (lf 7674638242969750470664) (lf 14832853197) (lf 14832853197)) (lf 3326221))) (node (node (node (lf 614411) (lf 3195205) (lf 614411) (lf 614411)) (node (lf 10847144907794593103878) (lf 7527046286976412385308) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115943860034904068) (lf 1026940568922259546) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1099005867797004484) (lf 6051252713483388846100) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1204243) (lf 3539321) (lf 1204243) (lf 1204243)) (node (lf 846773498580074636) (lf 98967589650476) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990904631520952460) (lf 134702523662358) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139654017630414) (lf 7674638250666331865110) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10404368996933625331722) (lf 12214255627) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 11437512784544503578662) (lf 123157382692916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761367) (lf 6493884492663606050824) (lf 1761367) (lf 1761367)) (node (lf 2007229) (lf 1044936279760633894) (lf 2007229) (lf 2007229))) (node (node (lf 8191210140627843104918) (lf 11543085080) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11732696719070564040734) (lf 1144019866924957760) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 52232909938767) (lf 8560226073697495678984) (lf 52232909938767) (lf 52232909938767)) (lf 3490073))))) (node (node (node (node (node (lf 155653) (lf 3277083) (lf 155653) (lf 155653)) (node (lf 53330676293661) (lf 918833285130780696) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691372719) (lf 14227767368) (lf 106115691372719) (lf 106115691372719)) (node (lf 105785658228184424395685918) (lf 6051198665889813790732) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 1155085) (lf 3162443) (lf 1155085) (lf 1155085)) (node (lf 15503515811) (lf 6715425576528734748700) (lf 15503515811) (lf 15503515811)) (node (lf 117111747289221) (lf 139652607492186) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 7231844334202947633172) (lf 1892455) (lf 1892455))) (node (node (lf 5570224147) (lf 3383707) (lf 5570224147) (lf 5570224147)) (node (lf 7449485359) (lf 8412535047308448284716) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 134702523695130) (lf 7449747535) (lf 7449747535)) (node (lf 1144045712428351662) (lf 999900282413105174) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14698127515) (lf 1008911876090232843) (lf 14698127515) (lf 14698127515)) (node (lf 101717107957911) (lf 126455917625396) (lf 101717107957911) (lf 101717107957911)) (node (lf 1540295950055694358) (lf 5682263782215928414216) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 1720444884563640414) (lf 8781505956480817807402) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1335435) (lf 3227941) (lf 1335435) (lf 1335435)) (node (lf 1008894837821505680) (lf 1035933474257109016) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 175926222913568) (lf 16643981384) (lf 175926222913568) (lf 175926222913568)) (node (lf 9371954918371161194654) (lf 7453160222693544607756) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 253969) (lf 3539285) (lf 253969) (lf 253969)) (node (lf 12416589989) (lf 8486322014807327686684) (lf 12416589989) (lf 12416589989)) (node (lf 15436792014) (lf 139653412798566) (lf 15436792014) (lf 15436792014)) (node (lf 135805726941351) (lf 8560054943508725055508) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 46732801155093) (lf 196615) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 116559775957036) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395977) (lf 1103509463061299236) (lf 53331750395977) (lf 53331750395977)) (node (lf 1108019663920054450) (lf 7674593216869081333786) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 88521223397525) (lf 1144031961552699403) (lf 88521223397525) (lf 88521223397525)) (node (lf 9076653869361651826838) (lf 8043735279319965663286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950551) (lf 5903651732698609958920) (lf 16711950551) (lf 16711950551)) (node (lf 17249018049) (lf 1044949475108126800) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630814725) (lf 3260721) (lf 4630814725) (lf 4630814725)) (node (lf 15235113123) (lf 1144026463994478616) (lf 15235113123) (lf 15235113123)) (node (lf 9445602264933595545776) (lf 139651667968076) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101305041) (lf 7674566187574735667212) (lf 15101305041) (lf 15101305041))) (node (node (lf 1695883) (lf 3375457) (lf 1695883) (lf 1695883)) (node (lf 10994466657705893576714) (lf 954848890023739420) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410282221763) (lf 1103496267042521096) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712016101) (lf 8560172037099036901396) (lf 16712016101) (lf 16712016101))) (node (node (lf 954862087519248516) (lf 1116978478823964700) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3691421747) (lf 136350985551916) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 1103503966308384816) (lf 6107603027) (lf 6107603027)) (node (lf 17114800375) (lf 8560289133987883630618) (lf 17114800375) (lf 17114800375))) (node (node (lf 6936696433977169445004) (lf 868359) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819259563) (lf 136351656640566) (lf 12819259563) (lf 12819259563)) (node (lf 122610379350171) (lf 6493992579054663139336) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178761) (lf 8560289163674697580624) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133852274697) (lf 3309887) (lf 40133852274697) (lf 40133852274697)) (node (lf 15369412773) (lf 1144037459110920216) (lf 15369412773) (lf 15369412773)) (node (lf 14161633475) (lf 119861129461846) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 8560289126291302236172) (lf 15504007331) (lf 15504007331))) (node (node (lf 9731940489) (lf 3482023) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292645) (lf 1035913683316555804) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 1103473178103300116) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324303) (lf 6493992586751244533782) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 963870386419851410) (lf 954862086377865268) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 169328347742228) (lf 918833287144243252) (lf 169328347742228) (lf 169328347742228)) (node (lf 186922681647124) (lf 1103512764146368586) (lf 186922681647124) (lf 186922681647124)) (node (lf 16712130793) (lf 828753601907441700) (lf 16712130793) (lf 16712130793))) (node (node (lf 6375858207) (lf 85769020735512) (lf 6375858207) (lf 6375858207)) (node (lf 12685058221) (lf 1008911876761583680) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 936849886690279432) (lf 14832804045) (lf 14832804045)) (lf 3293455)))) (node (node (node (node (lf 548871) (lf 3391773) (lf 548871) (lf 548871)) (node (lf 87045020344130017658339344) (lf 12080021528) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12819292335) (lf 14362001480) (lf 12819292335) (lf 12819292335)) (node (lf 140202833862875) (lf 828743704692031500) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 81000834017453136398098442) (lf 3342667) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 127005875298467) (lf 7896017197248293535772) (lf 127005875298467) (lf 127005875298467)) (node (lf 954875284410613892) (lf 15033253984) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13208400238713586335782) (lf 8560009907512451268628) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 14161191059) (lf 3539327) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 864785693569187884) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 134702523744288) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 7674728322658879438870) (lf 811059) (lf 811059))) (node (node (lf 8043492070650799079562) (lf 1138760) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 101717107859607) (lf 139650057355316) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 828743704423596040) (lf 1827031) (lf 1827031)) (node (lf 141304358887615) (lf 936849889374634032) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597603) (lf 3227943) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 116553870278680) (lf 1335331) (lf 1335331)) (node (lf 106115691389105) (lf 116561923440716) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 6125012663782550487052) (lf 1843297) (lf 1843297))) (node (node (lf 647179) (lf 3490135) (lf 647179) (lf 647179)) (node (lf 15637880997) (lf 8412580074508629049372) (lf 15637880997) (lf 15637880997)) (node (lf 57729259970569) (lf 139654620758136) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 7674638249566820237332) (lf 1908841) (lf 1908841))) (node (node (lf 99516339626131) (lf 810733698323546123) (lf 99516339626131) (lf 99516339626131)) (node (lf 11215908654132681342992) (lf 117659287601196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644407632502292496) (lf 1103489671985922086) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007221) (lf 7674611231267590848538) (lf 2007221) (lf 2007221))) (node (node (lf 86322065875085) (lf 1144034160575987723) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526455) (lf 8486466144289054965814) (lf 12953526455) (lf 12953526455)) (node (lf 16644751572) (lf 6493947543058389352456) (lf 16644751572) (lf 16644751572)) (node (lf 3195139) (lf 1071984267011932264) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275589) (lf 1117009263874179096) (lf 55528894275589) (lf 55528894275589)) (node (lf 9445602263833815416992) (lf 8412724220483030745172) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15101206689) (lf 7453250294686092181516) (lf 15101206689) (lf 15101206689))) (node (node (lf 927837191354318986) (lf 3514795) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11745468587) (lf 8486466129995403804700) (lf 11745468587) (lf 11745468587)) (node (lf 981897982089117834) (lf 1103463281961631756) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030076604459) (lf 8560226080294565445652) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 47830836387863) (lf 954857684640038923) (lf 47830836387863) (lf 47830836387863)) (node (lf 1482931) (lf 7822239241346715402292) (lf 1482931) (lf 1482931)) (node (lf 14698586323) (lf 134703329247300) (lf 14698586323) (lf 14698586323)) (node (lf 17114783975) (lf 855785095008075808) (lf 17114783975) (lf 17114783975))) (node (node (lf 8117414155484147122316) (lf 16643981319) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 104466222563498) (lf 8412634137495366893632) (lf 104466222563498) (lf 104466222563498)) (node (lf 999920078253867210) (lf 6494019600652427411464) (lf 999920078253867210) (lf 999920078253867210)) (lf 3293449))) (node (node (node (lf 9740205143286557491204) (lf 3408193) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 125905692565637) (lf 1144039658134208536) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042021443) (lf 126458199326806) (lf 55531042021443) (lf 55531042021443)) (node (lf 7047258149) (lf 7674521155976508391444) (lf 7047258149) (lf 7047258149))) (node (node (lf 10805715081) (lf 3252619) (lf 10805715081) (lf 10805715081)) (node (lf 97318390243469) (lf 136349911810076) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301381) (lf 1103496267847827476) (lf 121510062301381) (lf 121510062301381)) (node (lf 13503584176538450182222) (lf 7674593214670058078230) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 18143619751945) (lf 12080021515) (lf 18143619751945) (lf 18143619751945)) (node (lf 9002857885867424759972) (lf 954862084163272756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832804051) (lf 1103512765488545886) (lf 14832804051) (lf 14832804051)) (node (lf 17249018041) (lf 828755801064947750) (lf 17249018041) (lf 17249018041))) (node (node (lf 14966595743) (lf 810742494416699416) (lf 14966595743) (lf 14966595743)) (node (lf 35738356211759) (lf 125357211287616) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034775) (lf 7674701293364533772296) (lf 53332690034775) (lf 53332690034775)) (lf 3162391)))) (node (node (node (node (lf 548883) (lf 3522845) (lf 548883) (lf 548883)) (node (lf 106113677910173) (lf 981884780365135896) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325151) (lf 1144034160575987784) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862815) (lf 7674512144379207122956) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 95118293049477) (lf 3260753) (lf 95118293049477) (lf 95118293049477)) (node (lf 11208532105) (lf 810733701947621404) (lf 11208532105) (lf 11208532105)) (node (lf 1026937276964839556) (lf 126459138850916) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407277777063) (lf 828752501322055700) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 12013756563) (lf 98965375057944) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 7822338316140471222316) (lf 11879702695) (lf 11879702695)) (node (lf 1695947) (lf 1103473179177041956) (lf 1695947) (lf 1695947)) (node (lf 2007267) (lf 8191291199919214952470) (lf 2007267) (lf 2007267))) (node (node (lf 15944730714125) (lf 981901273039798283) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015642841239) (lf 105565330604086) (lf 105015642841239) (lf 105015642841239)) (node (lf 1761431) (lf 6051207670890045292552) (lf 1761431) (lf 1761431)) (node (lf 1153061708850118846) (lf 882809992917844030) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 139646433034264) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744817) (lf 1008918473831350348) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457250336) (lf 7231817308207136849932) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 647215) (lf 3440987) (lf 647215) (lf 647215)) (node (lf 15637815433) (lf 954848888547246108) (lf 15637815433) (lf 15637815433)) (node (lf 1477237857751474184) (lf 1103469878763061256) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 66527500738633) (lf 882806691967041556) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 117108525670533) (lf 85766739034123) (lf 117108525670533) (lf 117108525670533)) (node (lf 106114751783085) (lf 123156845821996) (lf 106114751783085) (lf 106114751783085)) (node (lf 123159329751244) (lf 1103512761730449446) (lf 123159329751244) (lf 123159329751244)) (node (lf 8121147479) (lf 8560081968405024210970) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506572230797) (lf 1117015860944044043) (lf 121506572230797) (lf 121506572230797)) (node (lf 136902151184565) (lf 123157516910646) (lf 136902151184565) (lf 136902151184565)) (node (lf 52232909840411) (lf 7674539163777948139528) (lf 52232909840411) (lf 52232909840411)) (node (lf 3285391) (lf 8560226103384309628990) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 11074183301) (lf 11074183301)) (node (lf 12148056227) (lf 14362001432) (lf 12148056227) (lf 12148056227)) (node (lf 11880144581317376901187) (lf 125358553464916) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 1859683) (lf 909828289194442764) (lf 1859683) (lf 1859683))) (node (node (lf 3288473613) (lf 3342697) (lf 3288473613) (lf 3288473613)) (node (lf 1417261) (lf 981870487788011548) (lf 1417261) (lf 1417261)) (node (lf 5167996997) (lf 1103475376589717516) (lf 5167996997) (lf 5167996997)) (node (lf 876589) (lf 6493947550754970746902) (lf 876589) (lf 876589))) (node (node (lf 84023517546408279848181766) (lf 1026915279751708683) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282388643) (lf 8486322028001467220020) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 134706147819630) (lf 14430134467) (lf 14430134467)) (node (lf 16577781943) (lf 1044936279357980704) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214846487) (lf 774704900767711256) (lf 2214846487) (lf 2214846487)) (node (lf 104465551409306) (lf 9150539929242110165056) (lf 104465551409306) (lf 104465551409306)) (node (lf 999919527894007962) (lf 828759097586614280) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244301))) (node (node (node (lf 106507) (lf 3547567) (lf 106507) (lf 106507)) (node (lf 56628540137507) (lf 16643981336) (lf 56628540137507) (lf 56628540137507)) (node (lf 55531042086981) (lf 139652339056726) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474425509) (lf 7231817312605183361044) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 14027071633) (lf 3449251) (lf 14027071633) (lf 14027071633)) (node (lf 792728653582860428) (lf 7822230229749414133804) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280989769924) (lf 1103472078725873686) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13503584176538181550126) (lf 7674611229068567592982) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1269787) (lf 963870381587218443) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424645268) (lf 117659824472116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832803989) (lf 5682227753418909384712) (lf 14832803989) (lf 14832803989)) (node (lf 2105565) (lf 909828290939273254) (lf 2105565) (lf 2105565))) (node (node (lf 12819095703) (lf 1008900880973791256) (lf 12819095703) (lf 12819095703)) (node (lf 69823350956063) (lf 126456722931776) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701911) (lf 7674755336560062316552) (lf 69825498701911) (lf 69825498701911)) (lf 3293463)))) (node (node (node (node (lf 1204357) (lf 3277089) (lf 1204357) (lf 1204357)) (node (lf 123705863938193) (lf 12214255640) (lf 123705863938193) (lf 123705863938193)) (node (lf 1581121) (lf 15301640264) (lf 1581121) (lf 1581121)) (node (lf 140202699579599) (lf 5682272791614206427148) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 6346382602072256233604) (lf 3391829) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15637815463) (lf 7822239228152575868956) (lf 15637815463) (lf 15637815463)) (node (lf 15503909071) (lf 139653278580836) (lf 15503909071) (lf 15503909071)) (node (lf 16040911075) (lf 7674593213570546450452) (lf 16040911075) (lf 16040911075))) (node (node (lf 29138736029715) (lf 116557561364504) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226795) (lf 9150503889449974857772) (lf 12819226795) (lf 12819226795)) (node (lf 1958095) (lf 1103486373316771876) (lf 1958095) (lf 1958095)) (node (lf 2023603) (lf 7231844337501482516506) (lf 2023603) (lf 2023603))) (node (node (lf 1279039888305635348) (lf 981902372551442443) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 7010591510958326464662) (lf 8412634131997808754742) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577716439) (lf 828744803935240200) (lf 16577716439) (lf 16577716439)) (node (lf 17249067257) (lf 999906881764573252) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 1008918473160097816) (lf 11476983971) (lf 11476983971)) (node (lf 106115288670369) (lf 126457528238156) (lf 106115288670369) (lf 106115288670369)) (node (lf 17248821471) (lf 8559982881516640485388) (lf 17248821471) (lf 17248821471))) (node (node (lf 1433745) (lf 3211615) (lf 1433745) (lf 1433745)) (node (lf 1044931881714614408) (lf 918820093004709916) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 99740291179273090748661770) (lf 134702523547656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1621361843598295112) (lf 1071957876316946452) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 954848892909928580) (lf 963856087935844363) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106114751766673) (lf 9150611975841031946284) (lf 106114751766673) (lf 106114751766673)) (node (lf 123159329751184) (lf 1103509463463952426) (lf 123159329751184) (lf 123159329751184)) (node (lf 8523800631) (lf 7674728324857902694426) (lf 8523800631) (lf 8523800631))) (node (node (lf 103914654638221) (lf 15301959780) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819341491) (lf 1035927976967716918) (lf 12819341491) (lf 12819341491)) (node (lf 1558297154224209946) (lf 7231844327605877866504) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3449251) (lf 8191291225207982391364) (lf 3449251) (lf 3449251)))) (node (node (node (lf 188423) (lf 3522871) (lf 188423) (lf 188423)) (node (lf 12148121765) (lf 1144034160575987736) (lf 12148121765) (lf 12148121765)) (node (lf 15235326147) (lf 1144030862041235540) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 7674701295563557027852) (lf 15504023779) (lf 15504023779))) (node (node (lf 5435957257) (lf 3162479) (lf 5435957257) (lf 5435957257)) (node (lf 26941055082509) (lf 123155772080156) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1103503963892465676) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 7231844335302459260950) (lf 1957999) (lf 1957999))) (node (node (lf 100066162565266) (lf 98960878764043) (lf 100066162565266) (lf 100066162565266)) (node (lf 1482805) (lf 954862082686779444) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 1103509465208782916) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 206716307161192) (lf 7674728328156437577760) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 4228112411) (lf 85766739034136) (lf 4228112411) (lf 4228112411)) (node (lf 1548445) (lf 9371909865326282195008) (lf 1548445) (lf 1548445)) (node (lf 14832853149) (lf 8781442887394336833544) (lf 14832853149) (lf 14832853149)) (lf 3162383))) (node (node (node (lf 1155211) (lf 3227973) (lf 1155211) (lf 1155211)) (node (lf 10847144912192639614982) (lf 7822194192156302082076) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747289283) (lf 125358956118106) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099005867797004452) (lf 6125039689778361270292) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 9150395803058917769260) (lf 1433647) (lf 1433647)) (node (lf 990906280989720716) (lf 1103489670912180246) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 139654017630382) (lf 8191147084731138834454) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10404368998033136959498) (lf 12214951990) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11437512784544503578646) (lf 1026919678201331764) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641470487) (lf 7674476113383164837896) (lf 52232641470487) (lf 52232641470487)) (node (lf 1810621) (lf 1071957877524906022) (lf 1810621) (lf 1810621))) (node (node (lf 1318945) (lf 1116987273641295896) (lf 1318945) (lf 1318945)) (node (lf 12953575607) (lf 136352327729216) (lf 12953575607) (lf 12953575607)) (node (lf 69825364451415) (lf 8560289124092278980616) (lf 69825364451415) (lf 69825364451415)) (lf 3522841))))) (node (node (node (node (node (lf 286725) (lf 3293467) (lf 286725) (lf 286725)) (node (lf 35736342700049) (lf 1008905279020367896) (lf 35736342700049) (lf 35736342700049)) (node (lf 140200686117047) (lf 1144030862041055304) (lf 140200686117047) (lf 140200686117047)) (node (lf 105785658223678075989245982) (lf 6124985642184786214924) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 80999653353768227677749252) (lf 3195211) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282355879) (lf 7084360458003596869660) (lf 12282355879) (lf 12282355879)) (node (lf 125907840311429) (lf 1026943867457142880) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616103) (lf 7453205263087864905748) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 819749697295401004) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 1103472079396962336) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 1044936278686892054) (lf 974931) (lf 974931))) (node (node (lf 10671579283) (lf 12885426187) (lf 10671579283) (lf 10671579283)) (node (lf 105015777091751) (lf 9150620987438333214772) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967038163) (lf 5903624711100845686792) (lf 14967038163) (lf 14967038163)) (node (lf 1720444884563640382) (lf 8191291210914331230250) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1597579) (lf 3309861) (lf 1597579) (lf 1597579)) (node (lf 1008911880453079196) (lf 105560230330392) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691421881) (lf 17046683720) (lf 106115691421881) (lf 106115691421881)) (node (lf 9371954918371161129118) (lf 7674521151578461880332) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 385041) (lf 3359063) (lf 385041) (lf 385041)) (node (lf 11879620745) (lf 819740901202378780) (lf 11879620745) (lf 11879620745)) (node (lf 126458200178882) (lf 9372063008604333998182) (lf 126458200178882) (lf 126458200178882)) (node (lf 16040911015) (lf 828759098391920660) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801187861) (lf 196619) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 9150539918246993887276) (lf 1450033) (lf 1450033)) (node (lf 53331750363153) (lf 1103512761596231716) (lf 53331750363153) (lf 53331750363153)) (node (lf 2040053) (lf 8560036932408750424090) (lf 2040053) (lf 2040053))) (node (node (lf 88521223397517) (lf 1008926169741606923) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653868811560468630) (lf 116560447045686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950549) (lf 6051225685288554807304) (lf 16711950549) (lf 16711950549)) (node (lf 17248821441) (lf 1071971072872398928) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9463472261) (lf 3309873) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 1026937269984591896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9445602264933595545760) (lf 8043744303011894837332) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15101304993) (lf 6272640659568023879692) (lf 15101304993) (lf 15101304993))) (node (node (lf 1433759) (lf 3408225) (lf 1433759) (lf 1433759)) (node (lf 90068884478223274941366282) (lf 116558702215196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 1103503963624030216) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355080093924) (lf 7674755343157132083220) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1237015) (lf 1144000075715018763) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 139649520484396) (lf 3557187619) (lf 3557187619)) (node (lf 6107619411) (lf 1103509463866605616) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 828752502127362080) (lf 16712130791) (lf 16712130791))) (node (node (lf 8117288054694580748428) (lf 868363) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819259547) (lf 139650191573046) (lf 12819259547) (lf 12819259547)) (node (lf 122610245066955) (lf 828752500516749320) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 8781650092559614853200) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9739988966106397196292) (lf 3326271) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369281669) (lf 125351439925272) (lf 15369281669) (lf 15369281669)) (node (lf 15235375299) (lf 123159664394326) (lf 15235375299) (lf 15235375299)) (node (lf 1035953273856082082) (lf 5903633724897170210836) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 10805715085) (lf 3359091) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292621) (lf 126454307012636) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849541) (lf 1103478675661520916) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826438324271) (lf 828752501456273430) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 18143619768341) (lf 963869282075574283) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973740181) (lf 112162266251316) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531270608053633044) (lf 1103509466014089296) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130745) (lf 936849888569327652) (lf 16712130745) (lf 16712130745))) (node (node (lf 10805829787) (lf 10469212184) (lf 10805829787) (lf 10805829787)) (node (lf 12685058205) (lf 123158187999296) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 999900281473581064) (lf 14832803997) (lf 14832803997)) (lf 3326223)))) (node (node (node (node (lf 155659) (lf 3440925) (lf 155659) (lf 155659)) (node (lf 87046200935750735069642768) (lf 1116991671687872536) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12819292319) (lf 1144031961552699464) (lf 12819292319) (lf 12819292319)) (node (lf 123710025195679) (lf 7010429357724455305228) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 95118293082253) (lf 3457357) (lf 95118293082253) (lf 95118293082253)) (node (lf 1035927981531652258) (lf 8264952078723155656732) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026932878448541828) (lf 1117015860944126048) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257891) (lf 8781370836397368541204) (lf 15638257891) (lf 15638257891))) (node (node (lf 10403111059) (lf 85763786211339) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 105564659515436) (lf 7449468967) (lf 7449468967)) (node (lf 1712335) (lf 1103496268653133856) (lf 1712335) (lf 1712335)) (node (lf 679987) (lf 8560172038198548529174) (lf 679987) (lf 679987))) (node (node (lf 1286173) (lf 981896874993221643) (lf 1286173) (lf 1286173)) (node (lf 135802102669479) (lf 8043645207327418089526) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577716439) (lf 7231790284410349322248) (lf 16577716439) (lf 16577716439)) (node (lf 140204310257855) (lf 1044936280431722544) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 873787397950750852) (lf 3260711) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 2617548835) (lf 119852807815192) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389089) (lf 117661435084876) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332689952801) (lf 6272586616372495335436) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 385031) (lf 3539287) (lf 385031) (lf 385031)) (node (lf 15637717129) (lf 864776897476165660) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874249) (lf 1103458883646619656) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755045) (lf 8191147083631627206676) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117108525670547) (lf 810733704162213916) (lf 117108525670547) (lf 117108525670547)) (node (lf 1369121227842879504) (lf 119858310889516) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12396644407632502259728) (lf 1103496269055787046) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023543) (lf 8560054946807259938842) (lf 2023543) (lf 2023543))) (node (node (lf 103914386186389) (lf 1026943869671735392) (lf 103914386186389) (lf 103914386186389)) (node (lf 136902151184567) (lf 117659958689846) (lf 136902151184567) (lf 136902151184567)) (node (lf 16644833494) (lf 828747002958528520) (lf 16644833494) (lf 16644833494)) (node (lf 3219847) (lf 7674728344649111994430) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3473717) (lf 10000375941) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 1144030862041055256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1597507) (lf 123159530176596) (lf 1597507) (lf 1597507)) (node (lf 17248821409) (lf 8191120057635816423436) (lf 17248821409) (lf 17248821409))) (node (node (lf 1187857) (lf 3539297) (lf 1187857) (lf 1187857)) (node (lf 11611234467) (lf 963856089278496796) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 1103464381473275916) (lf 1679437) (lf 1679437)) (node (lf 13355938164155175485482) (lf 8781587009179482718228) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 47832447000599) (lf 963864884028997643) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170915) (lf 7896026217641687826484) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 134704134553680) (lf 14295916739) (lf 14295916739)) (node (lf 17114783959) (lf 882806692772347936) (lf 17114783959) (lf 17114783959))) (node (node (lf 8117414157133615890572) (lf 16643981323) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 104466222563482) (lf 112163071557696) (lf 104466222563482) (lf 104466222563482)) (node (lf 999920078253867162) (lf 7231889363602151653384) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326217))) (node (node (node (lf 9740205143287027277830) (lf 3440961) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 125906229436549) (lf 15435874328) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412161093) (lf 9371981935014948159574) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139018789) (lf 8559964871516177481748) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11879456905) (lf 3375481) (lf 11879456905) (lf 11879456905)) (node (lf 103915728511117) (lf 139648446742556) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724033677) (lf 1103503964429336596) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503584176538450182190) (lf 8560036930209727168534) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1261025489527685140) (lf 12080734260) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9002857885867424759956) (lf 116560312827956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916741) (lf 1103512766159634536) (lf 14295916741) (lf 14295916741)) (node (lf 16712016057) (lf 828759099599880230) (lf 16712016057) (lf 16712016057))) (node (node (lf 10671579287) (lf 918828887084204056) (lf 10671579287) (lf 10671579287)) (node (lf 35738356211743) (lf 9150611986836148224064) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825498701915) (lf 7453367386077380771848) (lf 69825498701915) (lf 69825498701915)) (lf 3211543)))) (node (node (node (node (lf 548899) (lf 3178785) (lf 548899) (lf 548899)) (node (lf 123705863954589) (lf 1026920777309929496) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200551833775) (lf 15033172040) (lf 140200551833775) (lf 140200551833775)) (node (lf 122610245099727) (lf 8191020978444014092300) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 112710479093893) (lf 3293521) (lf 112710479093893) (lf 112710479093893)) (node (lf 15637733541) (lf 98966515908636) (lf 15637733541) (lf 15637733541)) (node (lf 14430101699) (lf 15301689444) (lf 14430101699) (lf 14430101699)) (node (lf 16577798375) (lf 7674584206371291693076) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161240211) (lf 105557411430411) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 8412634126500250615852) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 1103475378200330276) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 8560226081394077073430) (lf 2007219) (lf 2007219))) (node (node (lf 18143888187405) (lf 14227767303) (lf 18143888187405) (lf 18143888187405)) (node (lf 100617327796375) (lf 9371810780636921724982) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967038163) (lf 6124994647185017716744) (lf 14967038163) (lf 14967038163)) (node (lf 1153061708849987774) (lf 936853188446388286) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 954875276826345496) (lf 11476967587) (lf 11476967587)) (node (lf 141300197744801) (lf 123158993305676) (lf 141300197744801) (lf 141300197744801)) (node (lf 193520556703776) (lf 7453178237092054122508) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 81605370723245044590002182) (lf 3490139) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15637880969) (lf 85769021095964) (lf 15637880969) (lf 15637880969)) (node (lf 1663051) (lf 1103472077786349576) (lf 1663051) (lf 1663051)) (node (lf 1621361843598311524) (lf 936849887495585812) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 117110136348821) (lf 918820090991050763) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460911) (lf 8486529189186280128556) (lf 12953460911) (lf 12953460911)) (node (lf 1008921229322190992) (lf 1103478677137915946) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147447) (lf 882806692369694746) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521223348365) (lf 1144037459110920203) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622837) (lf 1026920777712959542) (lf 16711622837) (lf 16711622837)) (node (lf 50033349713947) (lf 8559982879317617229832) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293443) (lf 8781587032269226901566) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3408183) (lf 13221666949) (lf 13221666949)) (node (lf 15369281699) (lf 1144031961552699416) (lf 15369281699) (lf 15369281699)) (node (lf 1614019) (lf 9371972926716181774420) (lf 1614019) (lf 1614019)) (node (lf 6913040483) (lf 936849886958714892) (lf 6913040483) (lf 6913040483))) (node (node (lf 5435957261) (lf 3441003) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131685) (lf 119857237147676) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 1103478675124649996) (lf 42336231399437) (lf 42336231399437)) (node (lf 827469) (lf 8559982887014198624278) (lf 827469) (lf 827469))) (node (node (lf 84023517546408279781031942) (lf 11543085067) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 100067638165556) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1103509464806129726) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 1071957877122252832) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228128799) (lf 810733698323546136) (lf 4228128799) (lf 4228128799)) (node (lf 1581245) (lf 8486466149786613104704) (lf 1581245) (lf 1581245)) (node (lf 15101305051) (lf 7231916385199915925512) (lf 15101305051) (lf 15101305051)) (lf 3260685))) (node (node (node (lf 221195) (lf 3359043) (lf 221195) (lf 221195)) (node (lf 56628540203047) (lf 17046683672) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926090784102505085681668) (lf 8412724223781565628506) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 125909316706469) (lf 7674539170375017906196) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14027202705) (lf 3473785) (lf 14027202705) (lf 14027202705)) (node (lf 846773498580123788) (lf 8412526040109193527340) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 936861435992506508) (lf 1103473178237517846) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203773452495) (lf 8560054944608236683286) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10404098780955983101962) (lf 981884780365135883) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1499191) (lf 119858847760436) (lf 1499191) (lf 1499191)) (node (lf 14295802005) (lf 5903588682303826657288) (lf 14295802005) (lf 14295802005)) (node (lf 2105533) (lf 936849888703545382) (lf 2105533) (lf 2105533))) (node (node (lf 14966579351) (lf 1026915279751708696) (lf 14966579351) (lf 14966579351)) (node (lf 11732417495893667069982) (lf 9371981922920320254016) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690001951) (lf 8560199052099731406856) (lf 53332690001951) (lf 53332690001951)) (lf 3326231)))) (node (node (node (node (lf 1335429) (lf 3326241) (lf 1335429) (lf 1335429)) (node (lf 123708011454621) (lf 918839882200645656) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356162593) (lf 1117018059967332424) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699579551) (lf 6051207673089068548108) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 7526974222789667537028) (lf 3424597) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416508041) (lf 8043600157037493141532) (lf 12416508041) (lf 12416508041)) (node (lf 14362984642) (lf 9372063007504822370404) (lf 14362984642) (lf 14362984642)) (node (lf 131407143526567) (lf 8560036929110215540756) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 29139004465171) (lf 117653515730955) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 7896161321232462676012) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 1103489671851704356) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 7674566195271317061658) (lf 1859795) (lf 1859795))) (node (node (lf 1279039888305635340) (lf 1008923970718318603) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9076653869361651925158) (lf 8486421108292781178934) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967038103) (lf 7453160220494521352200) (lf 14967038103) (lf 14967038103)) (node (lf 17249067233) (lf 1044942878038360132) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4630618117) (lf 3178801) (lf 4630618117) (lf 4630618117)) (node (lf 12013854883) (lf 1026932871938015256) (lf 12013854883) (lf 12013854883)) (node (lf 141300197695649) (lf 13691076684) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101321377) (lf 828750301761896460) (lf 15101321377) (lf 15101321377))) (node (node (lf 1695889) (lf 3277151) (lf 1695889) (lf 1695889)) (node (lf 1044936279761125512) (lf 112160655638556) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 99740291233317385788735498) (lf 1103486371437723656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835916005) (lf 7674701299961603538964) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 954862087519248530) (lf 981870486713761803) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953460881) (lf 126455380754476) (lf 12953460881) (lf 12953460881)) (node (lf 123159329734800) (lf 134702523875376) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986798679) (lf 8560172040397571784730) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506840682637) (lf 1117018061242564708) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819341483) (lf 126456051843126) (lf 12819341483) (lf 12819341483)) (node (lf 1558295504352788506) (lf 7674566185375712411656) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3514795) (lf 8560289157077627813956) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 3162431) (lf 319495) (lf 319495)) (node (lf 11611185285) (lf 1026943867054456856) (lf 11611185285) (lf 11611185285)) (node (lf 1663171) (lf 136353669906516) (lf 1663171) (lf 1663171)) (node (lf 15369789635) (lf 7674755338759085572108) (lf 15369789635) (lf 15369789635))) (node (node (lf 3288604689) (lf 3285391) (lf 3288604689) (lf 3288604689)) (node (lf 3288703013) (lf 1026906484061798428) (lf 3288703013) (lf 3288703013)) (node (lf 5436448781) (lf 1103509461450686476) (lf 5436448781) (lf 5436448781)) (node (lf 69826438324327) (lf 7674566193072293806102) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117658348609682) (lf 918833285130780683) (lf 117658348609682) (lf 117658348609682)) (node (lf 169328347856932) (lf 12080185396) (lf 169328347856932) (lf 169328347856932)) (node (lf 1744981) (lf 1103512763743715396) (lf 1744981) (lf 1744981)) (node (lf 206716307161192) (lf 7674755349754201849888) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 6375596059) (lf 1008892084880637976) (lf 6375596059) (lf 6375596059)) (node (lf 12953559221) (lf 119859653066816) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 855785093397463048) (lf 15101305045) (lf 15101305045)) (lf 3211535))) (node (node (node (lf 1269899) (lf 3342661) (lf 1269899) (lf 1269899)) (node (lf 10847144912193109417990) (lf 8412490002516081475612) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840311491) (lf 126458467762266) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003056068993060733092) (lf 6493974571253223391252) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 9371756731943835041836) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 1103496267982045206) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 855785094336987158) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10671595675) (lf 954868679756480523) (lf 10671595675) (lf 10671595675)) (node (lf 11437512780695877238806) (lf 125356405981236) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1540295950055694418) (lf 8190984947447971807240) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 140753864720572) (lf 7674701309857208188966) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 53330676293663) (lf 1144008871808172056) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575599) (lf 139650862661696) (lf 12953575599) (lf 12953575599)) (node (lf 69825364418639) (lf 5534689831825006821388) (lf 69825364418639) (lf 69825364418639)) (lf 3162395))))))
set_option maxRecDepth 524288 in
private def p37472 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f140358007216d459e0798224a19b02dc8668152899b020c2665165862a03328b1c4ab0a5145760ee807722b945862bd90f4a2bf0de4861515d82060de487a515b8066022a41cc7c910714566448852aa2af00cc16c90e3010d45561928700a2a70c7c3805151819202ec8a047e78fce02da8a7c78307f5453605b87dd11fa1f14035514b8aee16c28a4c05b02d6054a25fc6cd097d451e3e48892a28b1f7405b50b7a16e09ea897d12f016d450e063870091d324044748710a283193429e513b80b644ea89fc7c9108544f606c806f80b601ba89dc03700cd44e60b580d90602430a89bc05b216144d602d8039095a01a2899c41f066144c6317852ea187016c86b88c1106209e400980072185435e02d87cd0fea435a865d0cb04fd44be3f1886391be218a896c7f1100520f6460883ca257032c29e512983ee16440af487d91da21f2893c23705ed449608390faa1c7438c05b51238fbe02da7fec0b70a5e3ff43ee5121952a109288fd0f7041944763e487d4a237040c0a851198a8e17b42dd42c580f20b1288bc8df107543b644c88690fb52db641e88c10fb12b1603e80e905da43b254ac8f310dd1eee3dd8898941729245058b6d02462a52524ca49024204945624a499492049c4f247b791821eda88ac54521591efe3df88a2a22714fc31951118e621d7a887c9071167240445948f391ea23ca3f2c7e5016d443645688cd12152276480889ca2170a441cf5109a13e0d7a883c73b0bea1e22882c8fb1fa9440e429887511f61d82857c0e7215d440619290ff8a261c02481c9051206428287ec5130199437e07290dea1f707d41c4815c906b23f441a50f9883a0cc2416c8ed105943de40d87c991da1f2287ac05d016e43340ab50f3a13e1d7a878c83710820cba877c049200d1f4e47f87d2a16742cc19750ed80a2027286ec07900be08cc86e82c7105643ae47f8836a197432c41650e9843e1132873c05f21b943960e98193016e0224871c7dd11fa1f42870c0d505ba0cba86fc07d008e02723ddc0b70f761f9a3f0c7e1016d4376119827aa1b703d43268228a1b329bc53b86df14e1435e033800502a14356043832d21a71f4c420c8ff1081434604190cf8a1a0332423c847016d1fc647687f0a19b1fc4865c8ed0fc1211e3f1902302a11ee63dc8846a15f01f40db90ae8fdb23f43f650c980ba00dc06c816b2163019c05b90b10f8942fe46f8804905342fc414488b83b60542400c8fd10511ed647f88008f5f02dc40088ff0fbd00360bc8801100a1ebc3da87df111602dc00684baa18f205c10750c5820e05723f9c7f311be20ba861c15100ce43063f690bf91fa1f1285ec8190fd323fc3f450bb808e01c280bc083202d42e63dc8830a16f20c405b87b90fc942d61198278a16702dc41f90b191fa1f72857c04f013940ce7ee875c9fc30994819485d8e623f823e0c7c110b908fe11f82410e4942b62b290ab91461d843dfc7bf11f142a639890a10f871f0c48150a7840618ca852c09109f9428e39986b30eb942863988788a13f23c4425c901109542764788760a12f1cb484b48a7914e1f0e3e188ef0ec1426e2a18564a1331cfc2bf509786960dba84ac11b06c1424e3878360a1231cc43b0508f847600ba846c2050c65422e1048632a11318cc2a188c9210f227c2b2508591961efc841c8710845420639e8788a0ff08242114855920a215283ec63120f7227448088c6909b081421147bd909a108c3de886ea0f3240c4828848a0ef0d141b05075829e0df2839c80f113f23d444f48b19162241440550718e8a1e523fdc7bf0ff541be44d906d920a22c2835c7bd10b20df2834c89b20cf24144535065879e0f441ac82d2a0bf417c3925063901e418647a884ca0bf00a40158666a0bb17a4048821d0395416e122831f05a541663a19057829e160282ac3e30efd414e18d82d2a0a3179424184f4a09f18c429fc8f311ea232229ac535017e14fa33dc7290cf541363ce8770a0971cf41f8837aa093150c2b15047803a00ac2465045847208dc1e95043879e0f4c0408237063a0b4a81bc51b206d410620183cea07f167c2cb8118a07b1dd43be85e1044e08940f58444a0770da4085813aa073117c32850378b1a402a81ac0830a2a117c26650338e5a0ecc1ef836ca0630cbc41488fd107d40be1ed83d2a05b146c0fb859f0c45217e47e885ea0571e84814c3e10efd409e05f80c9044940962508753093d408e46f87f2a043128480fc68f0d2e1c9280ec3d9069a0db280dc0c5005d08ee11c823b0e49406628a849ea02f145c26650158ede16c2809c0f500e1404607681e90445403e28f80cca01b178427c500b83da188a804c5010a59401e0768070917723f445d5005820e04f2115c5e109f9089e11580bb044d400e32090018a2214f27ffc0f306813ff647e88908ca3020c28a84c68c931944324877e9ff7144429e80bb0c4d3fe639682650d053fde287862588ae1282310c625019218827fac50f0a793fce28784a09fe303c40384fef8a1e127a7f6c26f04b600ba7f5c5e907d21dfa7f4c5e90efd3f9e2f0877e9fcb12e42df4fe38d4e3f3a7f0c75f1fbf1e1c7eec8ef1fb724144814fd98e6a1d827ebc11703193f5639b87609fa7153c2a8802e9fa33f4436a826517113f46130826515f53f3e11e831b051d3f362f685470b71) (ReplayFast.packedGroup 6 0x115c24f524180a6027a91fc4cb099a116411545978a36079c2cb92250b920874311523d83da03d48b9523b8fda1f421fbc303083e0fda91cc03901b648de256806aa46b0c0c20f87e510ca0fda919c0d509ae00fc48252318bc6073a917c047013d48b618c922b8a261bfa914c617244f154c2e652258b923f5a911c41f03ae447a910c1e106f2054290fc679091d48562a985d70c1217328e2c4570b3e4712163c2d704620b1a236c1bb0372467a095c7eb104a1ec4236812a85db485485781b7009e0bbc176822723aa1cac324521d83d608a290dc1bd0efd0e462ca816107223fba90cc69d0d461c9290bc6670e49485621d843d01e642bc0db804f05da027c8ea85e50e564812909c5e70efd484606386fea41f0c5c1a04391870a0e44906c46308c21c92905c3e706d948262f084f4905320a413d511b86f2446c3f98278a40f11742465205888210ec3bf52038282179c0e552018b2a05828ffc22f227620a413c51fd8e321dc28fdc34b06d947e628d84a6a3ef140c46651f588ae16547f751f383ea03328f8c641045147be3a7879f0c221e5a8f6c03309561374034911d011147ae18c8340a18f1fb486351db88360f748ed51e9860e08cc03c805f0fca20f416551e7818e088a8f2c0d10066019a8f1c5b302f947863d08794a3bf17943bf51dd8836476e1a983d2a3b3100406651d7862e07e48ba500f83f2403a8eac13d028a042c1b651d380b212328c7c1f5231d47460af802b093d473e10780890fa620628e6c45d0921470e28f91c2a3970c0434386f0a01f0c94807446d88da09428e4c7eb0fa943de87b820ea38f16348e2c51b093d470e3c891aea28b00cc0689144a383137404451bf82a6408c00c51bd8a1e14da8ddc2f10efd46e6218877ea36f163424f51b588ae12328d9c02d091d40c61808687206209ea8d8c8cd218d45664669158a35f0c9438151ad805209c28d5c12d04aa00ba8d4c457094d20160bb88050595469e11d8270a34b1f2403551a38a3a18928d0c72d0e4e0eea8cfc64f0efd46763a78792a33707d48625199864a465e28e80cca1e307ac11142c785fe43c416351958f220c9420d5171805204441b78270a2c722b4388515d800e456e3e48066a293115c2485145810e2db41635139a182019a898c8730845117622e845b0e49439603390c111151e36192878d08354376321877ea1ab1e7c3a786110f25432e42a8848a193232c318503d8602035401e82dd2079404606a8301007a08bc16e8279105620043e9883f010e0cb40c7841d202142de0b5888a874b165424f439d873a1c741d2400d80f6003281ec07521a9241603a91709203017c85b48ff80be432a47ec0d321c923d60ea90c891db03748b148eb8a0644c2473c303226512fe03d84be91cb0c348ae48e38bd240f2470c1d52291237e0ea913891bb01d48ad48d9860e4372035c05b00d5019e02d806680db016c036406980b601a20bbc07702ed09e602f8278811701d404542c780f20b1a0bcc07702f105f603b817c810f01d404344bd80f612f213ec05f04f90a0602f828084ff017c13f415780ba055a0a9c05d02a5055602e815482a301740a844bb80f612ea044c0750111023603a808c859701e416542c980f20b220bdc07702f522ae47a88aa910323d4440485991ea2162406c90110191ec647687b0904b23b441247eb91da1faa466c8fd22891eae47e87aa910b23f446e487591fa2212439c87510e5214e43a8852902b21d440a47fd90ea1ff2465c8cd119522de46688b6915b233445648a3919a228a409c8cd1025235647288d891a32394468488f91ca223a441c8e511051ece48287b288ab241422a486990d2238a469c86911a9230e43488c2913321a444c487f90d221fa460c8c111c122fe46088d2904f2304413487b91be22fa40ec8df10391eb647f87ac90ef23fc43d482391fe208a388c8eb0e211ece473871088ab21dc22a40198f6600623d8c7b100311eb63d680188f571eac00c511f81b2016c88f50b580be42d2445c10300ba222a8c6c1d32319416e040905aa0a70204829504d8e4e413281bc63f206d40ee02a903aa00703d480144c78106131a050c07d014119f6394867c86e31cb41b843738e5a0dca264c08309910b4e04082d2813f01f404f409d80fa0272341c7290d0519fe394867e8d031ca434045798e5615e21b7c72d06dd0dd6396837486db1cb41b647718e4e1dc27ebc07f1fad063603f818ca03b1cb480e501988be40628c9c04d200d46463cf877ea31f0c9487e511fa23e019a8c6c07701fe06440bb518b8f521dfa0e3c1e902b907160e3877d038946261f282f290830c0c06f841f065920de4208836a237077402f8379223544be89783faa30f07b431f8224a30b193411351838fe2218288bc6270c52154c2e94805a22e2012446c0f50a712196460886488971dd43be84448887112c3bb8442906321a444647ff91fa1ffa3dbc0190f6e20c28c0c1e9019945fe0268ff0a2fb0c7c382517b808e0394038427b80be09ea8a1c0c922851f8e3268224816f1f8c05b517980be0de4865517781ee143c066517581ee45ce28880cca2e3438c045516f866e03323efc0b7110e1f7a865d0cb016d42d618390b4a2db03dc8b5488791fe221a8b5c08106260332265c083099545a62ca815e8fbb016c05b87dd11fa)) (q (ReplayFast.packedGroup 6 0x106c6bd81770b1a1eba6bcc03309a602223d7c79d00ee15ec3c985a50b461dbc11382bd031e1af40e685e90bba40e437f8685093600bc02c8d790f5e3bc47748ef91dfa0c1c119850103be24023d7cd990f5e20247058ea91d563abc41884dd08a214046bec5b5097535e67288efb1af23ab26bdc41b0f3a1c74147858d0d4e1e4a0bbc58d02ed2db636682ca8f5f03fc3d74177885e0eec0f580bd08361e7407380f5019e02fc05c81c710761d6c2bd87930b4a168c3b78227057a063c35e81cd0bd2177481c86ff0d0a126c017805916da05dc6bd8e2b1b521ebc70c4d7b80b635f46bc8f191e263bbc77b8f0f03be140c1808d7a9afb3b247378ea51d8a14040ed82ff1af52db602d8b6d1afa36646bc88031d463a7441682ff21cd35f67768f151e223bd4786830103be141c6bdc2d9246535e60b492f096db389c6d48e150f5f05a497446bd80aa05020bbc07700b612bc35e87af05fe2db471481df0a06233489187c50f6a01ac002817696db01dc02d81db020636649748803217e05a43e480b700d6140c01881411c2d1ebe03b8e4f1c42391c0ef85031b320c043d746bd895e00cc03587c50f8e1f343ff87d3117e366404480870d7a133c26e82d90cd2122c779417b811a0ddc217871d069a0eec1ad81c710761d6c1ac83c7078a15ec0f5817b0452089c05e80cf01ea039c0c7841b0f021e742c687930b461dbc6c18d7916da38b47928d7b1e4d2db602d830116da35f47a28e3d1dae3cbc0f1850300ea455a5b6c3011c723cb401982d90466021c5b682c49afb0c0402d84af1af638747178e3b00f208cc0f18503120247a43f391590d0a230c9588607097238da6bdc4af006601ac3e387cd0fa622fc04480870d7a133c26e82d90cd2122c7954d7980b638c47988f291daa3cd47998f2100ea00cc25781e30a060c1c8a6417b86ee4bf2046c377085e0d341dd835b038e20ec1e383bd26021c5c0f5808d02f635d407382230452178c6b9c7a30efd20ee0f580f305931694114417b80ee4c0421781eb078a0d340bd8229044e033c07a80e7031e35cc6bd8d791afa01740ed8d9905fe42fc05b85030a0a35fc8ca8d8082f710bc97c408d885e0ddc97d83771b4e4c0421781eb0452089c05c80cf01ea03cc0c783c5077a0d341ad83590776071c0bd82c91b1202346cd8dd71b3200fc85f87d70111023606782d905fe023441d82c525ca1f4411987ff1b3236541498d969b1302e4067818f06ee0eec0bd82c91b1200c402c80890fa220d43ff8d991b36365417f92e49b33076c08181769b1302e4263c457005d0b266cc8dcd03b6040c0bb90bf0fae023404482d505ba00c401d803f1b8600bc1388d891b9e12040a0417b831e02fc05c8175010a133c0bd8dd309a613746e88dcf08b200bc263805725d505ee05e82c902f60bfc183830b1b9237746c1c6a7051d0b2626782d905b6376c6e284d309ba37646eb845900b2168c246417b899e033c05f883b058a0b240098007010e1f443ff817b02ee16cc25c81db0996367a41dc0cf107620f485f87d9010e00c4002803b02ee076c6c185a30281369e980842f03d64bfc97e8229044e02e406780f501e6063c1e283c706b60d646d58db51b5a134c26e82d905fe36cc6d88da708b220f401787d90062021a980c42f03d603b497d8228a5ff10bc97d842f03d608a411380cf01e6063c1e283c71b5636b416c82ff011a2db46d352fd885e4bee1a692f98b4a0eea97bd1470a554bd68ad87d4a5e7447404352f18066034408181db2272054a977c6cd0de54bb6040831d01994bae2ee81cc9b5303f40818e009b4f4b941628da704660a4c6d450cd80ba4332974c1db02ee44b40a9483990720b12973c059005d4b9611882db05894b8e3cf8792a5c3198c96fc7550e494b7605f80bd0f221c0241bc2ff065a20dc16252dba1a60cba96cc59503de043c0b252d78b1a4b5628d84a4a563145495852d386960f9c1b752d18b421232967d06110dd4b3622381bb0efd4b2e1fe835307994b262f4809b039d4b1e7ed8784a58b07f431952c38c664b06465890aa57f0ce422652bd84ba0db295dc7a50efd4ae62ef877e828b154c2e7413f828a007409f52b78e3e19ea95ac31d08354ace362867aa563117c250449581360bea245c48b00421252957c6c50d054ab607580a0a557014c27492a988b21232953c7210d014a962f78632a5470d341e945c18bfa1702950c54d0af14a7e1358372a53b176c04d929b830a073294cc4830af14a5e3ab83a0a52b0f7c1328374a5270d141f8837ca5231c7c33e867b00b2116c246528f87be1dfa1b8c34b06e14a362418680a51717ac2e75289843e111a943c3eb079d4a162ee9280a50722742fa88c70c614a060c285cea4ff1984017527d8bde16f293dc07700f6493493cc545210f421c45a52778bb649a293ac2090c6d49be9378360a4e704d42bc52718cc2197c017526f8e121d82936c54d0b9949ae38d85cca4d31ca43bf526787b61dfa932ca950845085e10e82170199498e09b8372a4c30c9437f525f824e068292ec3eb0845496e11b82d2a4b30ce42225251a4a2203a3c7c78f079d495e03b8075040a067a92ad11924a722d4928c8f30ec1493e28c86fea49b15142df479b8e9e1e6a925c07b0a122332924c07d01ce0332923c77d09e949162ed85d2a487) (q (ReplayFast.packedGroup 6 0x4e1639b9383a1e641da9c0c18506a60f3a9bfc75726714df6478884b20ed4dee44e856aa6f31d743d988eea6ef197433e48fd80ee23f28afc30d22bd4dd64258364a6e7380c0ea8dfea6e300cc858536f9e0205ac7a7536d861e492a9b5d2f501113cbe0cb8f2e8f7f1efc82453698e1e1c242bf536781fa44e447052998a96179494c53658e621e128e4c09b09f9377611793329b4b444c3b14d8583b637726bbc72b25e135d66ba8d871ae2064c6c24d759aea35dc0ca8da49aeb065c0c88d749e5f02248e481288acf1d0c2a18f2f0acd41363a2904ca68b0f749a25363807201a423c88770f8d4d863a583af1e894d7e092856aa6bb44ec3e2827711994d6e89f832ea6b30fac1d34d9d82ce36729abd35702d605b473553579d0205a476d535585021fcc0ab53539b42059c6c8535182d63d4a9a7cde71e0a05a475c52c7a58e23129a6c78921934324485534b87e242049a4c421268f21cc48652c987d24b229a2c5dd030a07229a1c84b06c13d6e1bc8f5aa68305ac0b68e6ca67f100c99ec3d708914cee2ee877ea6730d4c1d3533784d64a9e953836ca0d3150c99a906920b14cd6092909a87ef075c1fb533386022402998c71f0e46091a997c2d3265b0d4c995c3db079d4ca60f79168a64f08bc187827aa34b46944495325a0361282991c51d09414c8606480bf04514c7e07f819502f14c763a88794a6370f747f453198b6a05f28a7c1e50622453a98bc1db0206055a98ac05d03c61f92989c4670e494c462e59038a61f0c1c140530d847a0b4a985c1e102ad49962ed84c32451268e104897da4ca1d8a383c9a323de43541928737082225f420a8733177e1bdc066861126161e7c3838aa9042e194c986853317451c1e4d187370e6647bc86a861108064c2c2d08411174e1e7c192897d082a2efc37b80cd172a0fac383930d174614cc32981fd143a048c2118565113e21ba986c6d317854c2e2f0841126132f0c983c6d317454c1661f86db16814c0e11085330ca530f63698c3ca6031b4c58d52ff8da630b297ec6d3157d4b2e28c84670991268e3cf87330e6a1cdc3978baf134631b49658c650c1a1e5c3c9841708321bdc0668c710bae1cd43ad86d5165a1b443698c6b185e14cc04984fd090616b2965c7350e6e2ebc20892caa5f7085c95f52cb8e6a1cbc3998c6d13461e7c3cb87950c2a184c37c80cd18e21b4c617853318e216cc36a8b2d012648fc8064a9187ae4b2a504ca09152227840928ac2952304840938a4694132824548812316d54be62dd88b19162067a978c3d70efd4bae3a68792a5d3152c972c7570e4940a63d390289deb1c1c3848ef4a57f178c3294ed58ea2101c76a52ad8aa64ac42e652a983d64bb2947c3b91e894a060e581c9009e0282919c67d0cf6016495452038c9608aa8f4c35102620dca8abc5ef0b71440e1f4809b05ed43761f88422a0eb3db47ba86cd1ef941ae3a38f458f4a1dc2799cf3312b13cd603e808104d60be2799c07d01020ce412e82f49e6309741ba4829905201aa797c89b20ce1602796c12321353cae1ef836c9c9f031405c808300fa393a794c7111146158a793c6d9135d3c962f484f89ce73a0473981931c1925962eb89649e43049478cd10306c13c4e13082f49e230d14090836092770f8c03e807f12753bf637a88c10fc93ba62eb822492cb020c03f860d0ba124ee2f1821f039524be356867c923b15142b24915810601fc2ec8ee8922324444978915024e2472497c12302422592488c911125e049449d4efb8e8641d277cc743029e048c2c090690ac93bde2a281251deb1594779c3611ddf214c4524eed80fa008c00d807f24060712774c54d0ba53b5e03e808105f13b563d087969d570f9475549c9810601fc2a986190ba925664e486d512b13abe19c82f6937b26f436889c89d57097417c4ea9a0d62422752c37d0f8223ea728c72d251d393e29e84f89c8f17bc2dd4e39832e064471c4e3d87c24afa71dc77d089938c6860815085c7212c17183648487090c12287249c571ddc3b983590e4a09141e94e2980f20bfc3f24e27a55a0fa404f4e1d8c7e18a23d5c05f045e1eaa6eec1032199376e26484cd1bb3176c0a24dd780f6141c4664dd3861a07943f04dd1809e373e07482e70141373639c87869b9303cc6e2c1eb019936ce0798da783da03326cfceb709563ad26cac51d0949360628785389af7012c0384bf59af607ac11482231b0236546cf8bf50e9e4b8a5fac1eb07760d341f383eb03fa106c0618321063a0f4c0d2818106e6098c12a825d04ca00bc6d38dab1b6632945fa8c951b871ad46104bf5a22223ec439842317e936ce6d687330ebe23ec4398db308462fb26d9c6d908462c3a6d6c6b30d5e30726d5cc9b0db22d126d3c7530cc61aaa6cfc3bb07ce1cb42f190dc9207240c4774d978aa64a026cac1eb1af60eec11182290bc60f9c39681eb0f1a1dfa6c4c4d309a238426c0cd7b07760d340f5822307ce1cb411485e3055a0dcc0d283d3063a464420d4d7fa4ca3f526bdc1eb044608a441dc5e30e4e1e8c1ee877e859314743c9417b81ea039c70a41778b1a118c3c9869d0941023621781eb06ee0d341dd808d02f605dc16442c585ae0b123d7c6cd058d05de217871d069a0eec1ad81c710760d641e383bd078a4c040f580b9017a02fc06780f501ce) (ReplayFast.packedGroup 6 0x53c638e9040a9df143426454ed810a0beaa75c4110ea21e5a849d0930ad142262fa9088a9cb53945be86d716c953a622f85150991539e36886d31575539636986d116c544268849110a26344c448654e384c20bca8eec18d23b95036a068796a9c3203443654df868a4422a6ec12724f5536e4e386d1137553663a78724a9af143429e54d5840a080452f54d3867201c415e546b87c251aaa68d47f0ec1533e097802ea903520442e509fa13e1d8aa66c6b516bd532e266850d09f9288e5118aaca993032420d54c7840a2792a62c2011afd49ce2f2848524e5530e1d6839ca9830f8495d54bf8af252f6084813aa977308c3688c1ca8cb519465454b98f3a51026bfc3f11afd52de0158021028152d63688c7ca9671b4464e54b1868a0d8aa57c3e9013651326b9c7271ae544868908760a95b049488a54ab83fa4b22a54c73d07e21e1aa53c4670999529607a81caa6f31e7c97552538cb21ccc9bc4245848a08dc33e51578e62494c8ab54a3a0f21e1aa50c3a1293f07bc087818ca93b1d84a4dc8f110962274a1854998e1e1592a4bc0f50a7952568848762a4a34944a2254938f7a41daa48c6c10cf54fce20193f2a91f23cc3b1548d88d215a2a45c205034551463629450a4f349e48ab54898d7e4e52a26c33928993a2e09382051d15521e36f8c20a90b1b7c64554838dbe31624f5c127024a27aaa40c6df170951fe9ba88f0a2af15148ab547d805e0d6ca3dc5570e4941be2a2906f249951e68ab906fa0de158a4edc127024a276a8acc0e322b151de2128a950ebd51a62a1946897a31b445e84be38da22f8a462d06d118951d60919114a8e71c4c3bf50ad8a8642b2855d0ab0ad551c619e82faa7e71e849f952bb8e4e4aeaa37c0c7045114fe29f87628d9f196436f86cea8db08dc340546b86720bea9e1c127040a4f0c84d5469824e42b2a33c6c10cf951963688c9aa15b1cd4856546380b213f29bed37d1fa951864299076a8bf121ca2ec26d0d01516e7598ebd0f063ae2a2ccaed024e317aa2bd06106c151560f380cca8a7418483b49df824a049c4ef545184c21a0aa27c2610cf9513613082fa9447080c511544b9d6e3a043178eb8a8934e3c2b55447824e5114839856aa88b08140ce49d78412275aa1cd43915d1510ea1e8bf8a7e71e643cb874d27e551063a28796a87f08145fe543d8da22fb2482c50b120950ee19d82faa8731b4457054378da23222a1ac6d118a950ce5c286df171950c68498564a85f23cc407542d96fe1b445c441778b2605da90fc059243d46ae13191aaa2e3041c8b8542b8a32376a9d8c0df2761473e06991ce9ba7017c6e9511b861a446a774c1e71dd14e5e01e9396a853077c98c52e98e564ba26e1c6af1b85470606b91c09b930c5c6e44ef98a863be270ec1ed1c3917062a385c0a53b0f7494e51ed81ae47b2a13c0e111d5239e06f88e6897f142425f54198bba5062a04c5d928114f6e28093daa7af07cc9eb53bf83e64efa9e8c0e927a14eae01d93aaa39317a48e4542583d2057a994c10f2651360e1918d82a8470fc4840519583f24652713c0eb1c4d365e2ee8d96a52b0ecc94a48dd81a22372820c3d7208150063d09400a7ff0d349ff4f3587ca3cd2912c1f3244941c63ce9070a8435054a0e80a0a83f0144138541d803e0084a0dc2d301961322a0cc1850ba1505e0c285cf0e460f4aa0ac0bd017e0b4c01684c8a827147c18f80cca823146c2c69242a81f418c1b0540d8e3a0f32a05c21f257d50260c293e4a8071b14a01540786a60e7aa02c6c32099500e1dc904ca803101c98e53ff87b20f328f0c74f23c14ff60ea93fb82d6457a9fcd0c100d12fd62178bf4a7ef0d341ec83cea7eb0b5c42053f38a320c7c37f53f18a3e07e43c88626a61f08cc98753ef8c3205129f6c79f0f2d4fae02a8142a7d336b464b86d7187d36b636986d11875329e39f87350e76329a60fc3d305ca410a60dcc1f1b5a306a979c03325e54f9e117830d04f148be072922ea7cb15342e753e381ae141448253e18e4a11749efc665005d40ce39890330f094f7622b8feea7b7114426884baa7b31a4c9915053847a414a979c0d125e6019a23cc045095219bc23c53d78a2e172c31353d5821e43ea99bc3e5266d3ba60d58ee903194f4e0fa841a8dfb08d414746fb8df6032c37e512da25a05f27fec30301c63ff29e8c2e700a60272095c04302554f3e0268070a79b08948148222a797008424f53b1832e4ec29e4c7d5104a093a9e3c5e50af14f162a28562a78722744638636a7734ee447c47c38f861e128e7c03b239d4f062d98622a75b0acc9d653bf8b9606329ded39d0a794eee39490289c9701d403d8e4aa773232c31b53b78c9a14da9dac43725e14ece16f824ea7630b7404353af83c605429cfc5af0bce4e7a9d6c2a50cf9447e0ea911e914f1cd4453857ea1ef075406c90f6a73b19149ce53ab832e034c04453a98fd6200a8e7c197239d3cbe01d80d31e5d4e9e33d93a58e3e15e29d1c5b10b5e4e862f2939f8a9615e29cec64b0efd4e6e1bc88dea1ef05ac87b8066a7331f14033539785ba022a9cac65d0cf51fde30088c30fed4e4e1ec83728f771eec2965391845e09e29c7c8a510a60d929c6c2050c6d4e2e06d8301119a43343e2800500cd4e261198900a70f1a1c99350e7860e439a481c9032221)))) (q (q (ReplayFast.packedGroup 6 0x83aa8ec7a108061e5a168d46105a215342f381850ba6502428b95530af20f7448a90950c52163ca87811b0b462d0caa283432a39554e241954788b21322a8ec7311e31543e39483590cc21c92168c2d128c332ac36a8b46a60b0a4c3b842d185a22c6e24184cba60a1b4c36a8b1a85a30b442658b42a567320436a8b2e8997179c39483dd0efe4adc09a895909952d0e65486d516892c7658e8b4289974f5c95942d1a88e132c2f383dd0e521d6c3bf87a928c20b44a4ed30529231b4c61842d18bce0b4427d54798daa2c22a36c21b089144263aa828b0cba1b0435542d1812e01f416893d722122ecaa30c5e707ba17bc398876111e223bc42588b31fb61e241f586510b7605d41e787230e42555a328c5410e1e1942a23cb3519194d269a48786a7af179c38f86610cbe533c2bc53018cf6543c34142d180fa179c61c8a91035a51b42bc82d11fa54ade2bc8769256d49e632e9490a49f1aac8c5c51d093d132e1ee80830996145c9eb8627212b031c0fc906489970d742654c8f8e524c6a273d4a907e24d22265c4e7281242542658c8f2601132e84a8b47212a139ca0485e707ba1ca45a2918b09962c249279300a12b1b542734c8f8bce0f74394848320d61dfc3b4867a8ca342542bc44cb9522323c265951d0ca1493e884906b8e3e5562647c48318722a440c0946d017a032c16884cd08ca14f4aa34b358daa2cd2620c74b06a60f741e683cf20a605fc0c0955296fb0ff4548875716f930d6361877096671b0c8354b1986a610441e74a4986a610441e644e7aab62ccc61a8b1909ce11a462d8a49191e1e742b594eb114a51845e144e7a60a2c6461a8469166612dc2738c8d18b632ac9278a4915d249e46548c41040a511c8448175028a31c293cc75b191d493e62d8cab19021514a3c4e8b90da109261acb33163230d49278c5b191f2ba4a7b8ca8986b4c146468c3516322ccc2ed8c5b1956323c7455083844e3a3a745cca929121beca0e8ae914922fe4102908918e205140ba813f044e51147458e8f10261e0c8414c8f98b62924a4e4c41a83a2fe261acb19166612dc6468cab18b6292493c8c8096332ccc81a85dd282e2c646204b33aab640d45998c8d191e17642a693f32812173c0ba924f15d232a42bc811b186a2fe2599cb332ab552fe090836496672ccc647c48326092cce65590350a9a17642bc811b2812173cab18b3302ea32a45748c8f0b4620546388a71119e4abe2fa90a6991f2ba40ce820314e12cce2ec854d191e2ccc24194bf2a5e4abaab1d55b206a50242ec94f3260a32342ec854d090615e46558ae90e6204eca97804f0d0613f453886ad0a42080c9dc875eaac3212c454555f916a22ac82c524fa912493aaaec8ab116953e63ce94f8a49f1e743a294410f26104c9275517992e1ad461153f387ae4fcc3d09516aab7325c36c8b40aab3179424185790e4219842339545099a0424064850d2a8e0632aabc5790d0219ec08d82490d5a427e84f83649c5738ac017550b809e0272884c34509064a3433d82490d5a4422a2bc8f11096542ca2b86d92aab2c1c78889f8a8af2edc7888a66a4a3080c0ce4c35a88a4944a2b880e966730d436d8b32961b1b64586542fa85e0672aa9c15f074d55461f89106a92704841009492aa9f1d543328724aa9b414c1e6554b8bca025caa4c48509f9551e2f2808324e600bc22c84fd035a15e2aa2c3d3079e550e18e82d2aa830d1478c553f8a4a18c2a9ec35325d151de1029476a81f0d14090940f034154ee33082570cf9515e3849456aa731d84124947eaa6f1d4c392553586a610341e6553381be37725cec6d3173954c610290dcaa5f17642a6952d80b24a1e02a8578a14342840ba9286aa571c9c1a9874b0e4951b6a3682d2963f151c58f552988360f32a93c35307a954061939500a14b17a485241b5836a0be2a92c1250ac951b6330946caa470164248490b92161e1636f87390f0954861a288e921392ce61458b38aa3f0494a4e551d819600b4169551b80520b4aa8cc0e7013928460918a10a3bb06348ee83d0aa2f100ca0655159de615aaa88c5f50f0949fe3a583af073d4976359876111ee23443454b8783fa49723a0c3450e821eca5c0cb810d622e1a629c6830cfa121c93f4b219642544436c8c52aa231b54590cb210da22c8a456c8ad0e765442a89d42105be1082a88c5430bea15fa58cc3dd0bb653cc2618185282e173c38f872320860f3c34084e9090e072c58c92a8aa1f1c84821550d86a654263aa83a294ff29fc368950894ff29fc56f49dd824a2772a85ca810db22b7aa6fd4df1fa9542636c8a80aa0f1b4453fc6d514fd2c660488b1896fb414c5be5505810a068aa81cef3266953ee0ba819c96fb0eb4a034af9a9f62be436c8b7caa0307f421254ff829e22943fe816e940f08141008a06a9fb0ec43b854fb8da21b5457b54f98e8a1e4aa10c34506bd505e2ee83dd282d4c4e2329312963b1b4c36a8b1ca83b0f5c95d541b8daa1b4c5794c41a8365074a1083dd030a2c660a081cc962f2c5c58c4c3987ae0d4c1fe83ce96731d54a034b1996721b6436b8b1896732ce436d8c3896872d0c36d8c40962f1b4c36886d5162d506e014802b28352d9657c86db16c953de093949c98531b4c3688c28a93b3bd4a4e549387e2524aa7ac4670ccd53ce2ad818b0b9d) (q (ReplayFast.packedGroup 6 0x512282ec3dd212a09140c2905d019a130c3059418ab7b20ec12255bb8bc635ca58fc545163d38ae2098e2b079956e62998531019956de2a7924ea7bf1d4c39293598cc64f7a2c0d0671fb6151c2fe85810f12051c9ac55b5830a0f3aad9c5fd0b7556c623e8578a21b1cec0a79423214344342c045bb91e223bc4598fdb214216eaad7c3dd030a365c30d92b4ab5b0954131802eab57155497055a98daa2faa5a0c6d90da22d02ad3c8750fa1569607183052165548639b9520a8931d0ca2445699dde15a2a24c14f28911c463a183450e21568623a847318055126a2485baaac30d84ab08580ab1f02dc43d8600aa8b1e74a2095450c455216a428c92ab0f0d140928360ab0705d40e452c3a5861e22ac0c05523592cce1dc8b32848b0914aadd55b0daa1b4459d52c7a58e18caabfc5ef0bea3192ab6d42320f25082aafc73b0e7a2d3a528c5ef0bea2942aaec3b9088d4b3e83f92cf06c1553642587f8aa8b1e74838851f2881523600f802902815126aae8580a603146498984cc8abb00b42ae5283830a55e292ac11b0ad548ce2a385ed2abe4462821d20d094d2cd60e481cb009e05023b5c1252891163e092951485a302fc3144245848a0614ac3956d0b1e132c122818507ba0d34821901d166a323c168876b16853f7e7ef8760848b09142658c8f0f3a561a8f0c73524a9443e2a283730d02046ca46458f8b1e2d92835c0cb063e412282cc51f0c4541263d091e10c461e6277bc11302c114ee064853a9de755747e64b358eb6561a122c2452b0d158e2aa872485a30f741a6958f030230ac84a95810cf619f423f8fec848b1b142c78ef30bd25614727954d08fe091459a82d12b123bcc2f48e4f2a9a11a495985450ac6226c83694611c8e05d49804245848a0f741a683d303023fb46294ef38b1e2d9416885ab07ba0d3461582d1221e060484a95831de612347f6867e9de7155439487492b061c92615c13304de0dca485d283209116663b887490b55163eac385990f4a163a2ccc2d1121616642ee818527de16aa588c3eb297127e602981cc93df151c2f690588b33561c48582d10e5216643ce8c8f13f252745918ba10da61b541a28ef713dd27e6485958705a21ca42cc879d191e2e841a28b23293a30ac36d8b1108de4f14452885306c204944fc4c2b868a29040928ef3185615142b281251481242e16883dd2b42242c2ee8185260248ca485d5a120d6242c265510faafe5514821801f005a123433f490ba21e5684a2382d1260205d4485554dab0a560433d510fab42443ca23506b899619742f495850cf6393c835510fab4a132c168930102ea5624a3092b30bde391c887954cab4b132c1ee83532b1e05d4ac2909505a25624a3092b31c8e22d4ac0889f0cf611a49e252b587a64ad41e7490bab12518495986d51c8e17bc59f88b7121555365e1942317f1540e362928e98830494a8145998f3a0f741a984112a9a2924a7590711882416c2cc94d8ab470cac19480b6a46755fc91955a18d8a561aab6c6c5260317a41ee9301090e393cab6559f86260f32832c40320c9567628b84c8ab3711bc82452918aa6493a919d2332522174aaccc1251239556611b9558ab2f17ac3cb541b841210925bcc74f2a3922862dc8b790b7d223e44788a097432e8436d86d3160d2e865d086d51601413e82787609647506c36d86d31645506e61586d516292d96a0d8b64ab2b07240e680e701413f962a28fe4ab27007c016848cab23013415e558faafe410c33e52df8e52197496f51578972455a723c5451c8d563630c8d96a0d711fc835556d87ba55fc33d867d08fe4114ab6558b88fe1a02835c6c120d619f2ac4cc5b0daa2c92ac3c2d10b6156162f48021012e121ca65558380fe5606330865f2ad955fe39086612a8955f628b8628aaf7133427c557580fe55da122c2452ad94f5eab583cca0d317d4834509580fe0094aa2506b84ae55b25e0c0f521492c6e39887370e662f023c5c66104ae1a02168cb1b05a1163e64784ca85a3179c2c7878b05a2132a5bcc1752ae90b461ee8b7920d60b425bcc5e720a213ec0488ff485a34a341688fd08b1f179c1ee8b790a9a2454a0481850af2174c84a81350a2e18a42c7950f0996551495bc4c52ad52de65bc84cb0bce323c95b81350ed24f5c33d4b7989962d0c2f385af0a9615e464787a92afa55ec33d86ad251a0b4409b86c116f155f6857821b09f613f4a6584c10a7955ee2f3854b0af204d49eb4b7985520ab422183eb171252045c64b35966a2de2abcc3dd2ace0f3c0f581c8aaef0f3c1e880812ad555d62f594f0aae701fc04083d0aae3147c805556f817203041148eecaadb0f74ab5802f03025512168cb1b05a155ae1ac835b005d55a603f807d03995256330824685a3179c16894950f17153448a9409030a15e42e9812f026a1e2c26555658452072a832c3d1079e020438e9064a7af179c32f93d700fa532aa4ad495099553c6a78951ca92b179cab2857905a20f74647879d0b5e1d3ca8795692a8a0d0c390928d0cf609243569495168555a60d6903509f5559e0e481cd01ce08a2ab2c4cb05a2152c647879d0b5d532ea6584faaac703ac29e555986260b4a832c7a1080641941e88e2b863e1e523c5c185191e13143c58e2aaa9b0d4c20887512a9a0e9aaabc3cd20b61c9285ec129217a) (ReplayFast.packedGroup 6 0xf8c0e5554789c6551ab82c5b3031944fe89f832cae070f5c22357018a1a14e2b7fc30d11995bf60198068adf71b4461156f98176032429c55478a1a551ab7ac7a725e139a600e96f49b3707dc0b14d8b9cd2366c6c556f78f6a206241bc23105ae20dab7ac02b091d35de3d385df1aed5bce0b38e0cade31a14117827aaddf138c29c56ed90fe1f6ab75c0ed03d208a2b74c65d0d7e19f2ab3d56703d20722b1cc10f2c715b9e0248140adcb03b411456e382c6058405d96e1803a01c2b6fc51508be129ab6ec687264e20cc46986b8adb71164ace54678cba519ab6cc05d00be0dfab6bd17b05715b562eb860d0b9d5b4e0838160ada307d40b156cf824a4d0ab66c3d70b9e174c28b8459202e55dab65c5d927dd5b2606d935b00d55b1e280852aaa7354e434156c580b209c28fec3b704ca5b141b6877723fa19f2b62c7210cf95b0e091856aad8304dc96944678e3e173c2e984672b3922f630081790f6a22f2b5ec3df2d795afe1ef82652d79425e1d49096ad7b0ea48fd56bb80b2219a588c5eb1622108a3dfc7bf2121432e39e90ca9d531cf47549080ad730f741e787172635433e0f3807f01ea433a90dc1bf24350116071852a803311440228018a29b016c8a656b78d361892b5ac03501fe064406c81792cae01a2b59c4d108f145ce07881f922e55ac6040831b01995abe07f81d302f15ab608793beac1b03c431d960c9cd305b40b58e68a7cb17649f256ab8f425aa61f196a78e56484aacbc3eb2b2d444e8898fd8ad4b1cec7549106ad471c8c1e7478f8e3a1c6c0c2928507ba1e3a9a8cf0526a2379a941c5dd25055a860c2969f87ba0f3ab4ec75b0b5d5a6e1f590a8ad33049c83b5697868a59dab4ac5430afd428e88990a2ad27049c2b5569182ce108a6e0c16902ce3702b47c7210e320e8ab46c5d90efd5a2e9d286808f6f08bc3db93e6a89b0f84a2653b180764ec2b43c1672d0d57be04d95eeabb31774aec4c2b87ce30aaa05c7a728154e5e06a9396a8831e74a2053578bae4d5aaf4c5dd2bd158d61ec9634ad13041ca12535d80be4d72423c05d108d4b361f192cca46b075c91a568783aa58cab42c4ab007201a2745c82f0f96019c003827a9b0b01dc6c242e185c20b8c7454335867a0cd406656718f3e175cb3856838cc6127aa20c7450f260c94a205681809201c295ec3e5257959fe3a686f90f2959f61f2877eacf7015c246509d8e6a4272b3cc795063e38ac1e88115031959de0908f18aceb1e7c95c4db3863236cab39c40b08120332b38c60d0ca559be65486d3188551c60479470acdb014c02b81c4aacb01fc03e9564acd701f404184faacd301fc04185d2accf4ac47f984f4accb05641d1561bac1e586aabac4830cf5476e1ee807f0102030406191db2ae9598e3aa828b249d598607280a0acbf197c240867aacbb1a0c33e865f0919366e0b681671b35596e330825705060d5412356598506091ab2bc7b50f8d1a963528724acab0f8c10f9230aaf355acabc565381e20b02b05c4892c1555e62f39579005d594633082590cf9593e08681ccac9b02f4a37564b839e072c08486bcac93015c0a0564783d607129f1c02f030255da653c03f27c5158e3ab856298df329c63745bb8bde16ea7f6c26f1fd94d5e30481449b3b4d5c6dd8d9d1b19591624096438a9e15e2a3dc75328f5590603f808107a558fe3bb81ceaacb02e4060956490cf020c433563d83f20f3ab1dc5110c514a4638d9290abd3060caf452e58aa64b9288bd1170ba114ee05d853aac7307bc0af563780b219ea8e0c03f238158d61a6836e90cf116401746f38de621a4433563381fa054ab18c3a3073e58be0fa815e8f7b1ef41af4fed87ce3fb2b16d57d0ba558ae28d84a0a5271cf49495629898a13d2b11d59d0ba5432ea1090cb252555e609781812af13a963988ea521213fb67f696132c45589e3aa960f0e49589618a86aaac4704b41b7562188ae584ab0fc3a32c3b044c392561b8eae51eab0cc67d0e420db2b0bc67d0e42197c33083732c2b04b40175613869e0d44017560b87ce1204b05560f86aa583ab08c0bd017e1c12b07c357005d583628885369fbf1cc47ef47c38e621f0a9c5c05f2715582e09b9606ac1308245f055f1abe2559a5f0c5250c6d2f765ee85ed17c1581e8f48373069e00bab02c13706e9580e3ab855706ae1c92b00c09b1e4929465288a590bfa294a52eca5d14af17b452b55ff984e149462255fd90b22422afdc74b2be957e6085810d0e4957de0929088abeb0d5c1cf55f383da18a2af8c1ed039157be2f484faabdb17742e655eb811e072aaf4c55b0b9d31be3998c6eabcf2d9c2928b5ea81b0fa404d826105f147660ba83c70b7a17aca06501787fe4762260d00d247e130480b55c580465712af2c7530d554ade3919273030a4adaaf1cb93144e053c5ec55e185161602aefc7310e6a31d2aeec7310e6e2f1aaedc6af170957660c285d2abaf02f405d841aa56f1c8c48a92b70ba557562f183dd2321574e22b84a2aba30b046bd82baab9f1ac465145818e76160282bc5fd20ad573658d875c9ca31e9c72855cb862e106aae4d5ad06d9571e1f88420a0af151c82b55c580360504ab455c38c1a4a126cbc6091b2d5706876852cab7f2d141258b8aa8930a5c1d1513187e244c4a54505d881a103c82e50958a8e))) (q (ReplayFast.packedGroup 6 0x140428185051c16384c70b8e1b2f6a5b7a973c45d25cd5f46666913b00ce38140188235007200bc22e8e10af9f38341c68dfeaf9b07dc0af57cb9c463862be4c0372f895f1e15a8e0aaf8b037403557c39c165f061588e0caf7f0b5c19757ad871a38329c4c1e71c0545ce1c38e0c91b302fc18e82e506811bbe03c93888b970b5c46c45c38b9640d2052c0a50d0e439c41988690dde1b3470985c320691bbe1f586871e260c048e586ef0a0a142c3c08e151c2e07e4bd680070466382418e91731ae25efc035827f0f9a0ddc3dc90f908355eb63438301206209ec41988d32f595efe41988d321521aeabdec6872a865eee03c80772e7f3824b13c3c91c01550e180805f120242cc116823305aa550c70445c78d0e20a4b9f45c383a2170c29094e902f6380c0e981d90b8d53a628a868725da382411990e72062200416b87c51c0a53a42718e11247235c49eac2ab1c19170e81a93d50b86383a9eac1e503ba171e70b85cb1c01170e70a845f0d0e02cc0e88f13060233349ea8e0103b6077c6ff8e170b3e171c2e196df02be058c00e83772c4e09fc41984671132133c02253d58b96385c0f18dff27aa3832bdcce150d0a0c044148f1300c20c9c3ee85050a06386c70b97b51c0603e48078e0f273637fc2cf90189053000c0088828af6b1a140f6851b0d4e1a4c7038e1906023c4cbda923d019a38540768d71095e5eccbdbc07b0a021f72bdac6a71c0e0c04342831f1c1201e411989012006385428097b3ae6e384abd8c4cf29d15ebe0f08dff0b3e58e2bd6c6d90d715c461498e0c9dcb0a847064e7383a239cc70181c7021e058c70081df0b22385a739c1d325b23802711c2b71c192116420841f03ae211270fd7111ce52bd62c985890e4929f637e82c294230f6c5084a7994f20b6c16b8e2294f3387c16c8ee493db27ac52749d593aa27b453e812514f127b6090812315e927564f889d5024e27b2bd5c5e909e95ea69b78de0af4f362476157a5af4a3b1c26b8e14af4b13742688e12a34b03748d296c6af471de43b987270e56194c2d8449380a61ca439584928287015c0a1449388b2124ab63c4d12d8d5cfe18787dca5df19342d84f5b80a65cfa54dc30b25dd284681781f1079927ae4f58a1115353d2e7708f5b1e9544c61049130a10f151484385b8a22f189c88b80ccaf4303c4b40579f803e00b4248579d8a9654dabccc1372f315e6e14582c0af330f9c2f39568af2f0994a3357958106020403f83d107aa1df439185d29d5701f40408eaaaf271794241966aaf23178c8c84f1d9e3a508a88bc0c50182020c03f9116aacb1dd43bb9564af1f12bc2568ec2af1b01f4040877705f1422610490889d270b6c16c8e929dff3d340b58efeaf170d4cb205789810201fc1a9902eaf0f030c05c83409e2702e406197871e263abc1a05787937a020403f86ad289e1c848174f13937a256403e80811e255e1616b8e0aaf0738143378e10af0318a4bbfc5d70ba55df627b84caaef7020403f84112a4d5de60c9820eaeef15dc2484eaf80fa02044ac83e11d5d49661f09258aeeb020403f83db07a15dce040807f2ee30f5c1e852a38c7640024e5c08100fe0f6495149bf93961b444df576fa5623fcc27c53a58bca120c9d2928caa93024c1ed82f905f60b3c07b9549005d5db61ed9707059e4f5abb5c47d0c9658a2b83c02f031655da95bc72b030a4adcb8393b5079d182e261860b0b995176244945caed30be4074809eaecf198412c928ca94f120c8e495ef0a1a5d9ca53826125195d9e24191c901360f6ca0481852006072a8cec6192339047e1a4811f06c1447688e88dcaeb303b46bd4a1389565d62500c273057127665008a13024e2762bb2c7290e4e0a2c36357638e4e1cac2d655dbabb62dfabb0c0fd03c6054abafc0dd01b6350abaed1650d5509f6117827ca1e71cdc8799420ae0313940759700aeb7038c19650119a8e349466f90111a655d666ae975780b25cfabaac30f06023522ba9c22f2ea30c0413d574f855a32f2249c4e909255d362779240ae97195c3a057498fa60222ba3c0dd2d095d1611b96baae871c5c3bd9640ae8301348a4573f8e521cac8a4573d8d6a3152564c3ad073d2a6656481251531297607481ce94a3294452e8a64ae771d541d3516783ce459ab9cc1ed03ce53c2909c72b07d2484ab9bc58d20315cd6afc802eae671e841f0840724b15cc612182d2ae5f0b3c81751b3803e46cab96c0db22755cae0768224ac37586c0174db38a3e36caa7ec74b29f958f60f9963cae4f036cb935729868e0d82b93c0df01c636fa108c62f04215c963b7914aae470f741e9836706b60502b90c02d004a007c1ee93d6a27f44fc89d568d8e565a328ebd4f923ae41c29b2c5ef26c9428639d90a10f1142f607e81d521795c6e2eb85e303195c4e3be82f6acc3011cb305711ae365c44b89571f821204342e7571d8bce15e28fdc3ab23f55c6e0cb97129c5b065c0c88e2cae33034403557178df61bfc28f8796ae2b143c25253478f4259cc3cb437d90b222ac1be90dd8e1e160a78ed34721b939061d684429c6b38d40ca81911c8138d671a81971e3939d673a81931d095c4e71f81911c655c460ca8f1aa79300f416e93c9272d4db69b68816908b084440e8844ae1f00a409d570d8066021ab85c10302a55c260818178ae0f) (q (ReplayFast.packedGroup 6 0xc492184571fee1d4c2c4869d261b55ac39251e380f60cb470381d10f8a1f243ff8dd31c1e07d40f88dff1c0236a498c484188be3ff40649019206a06246ed453b819202ec0548ffd1c2e141c709853b095a5bbc708453b81523ff470b88410f8a141c709845f00d600c401c8e112032138c968853a9ffb0cb470381d103ee07e40f68dff1ffa383a420c8010ffe1fb405a832d1c0e2104342827b04fe004c8f18dff06f2383c0f581f91c06385c47085070af6406470951e383a203240f781f71c02385c2838e1308be23968f184cc90831fb4054832d1c0e07444728e0f1082385c0fb81ed1bfe3ff69fd8e0291cb07ac0fa81f103f2380c6ff8da91c2e2384283857b2dbe384a420c5072562384a196c1d1065a2104701931703ce07b40f58d711c02385c70785c700ee386c70682a105320a4c70c8e0b1c0a036c181803711ca38547fe914d0a0e384c35392b09ffb12b470886a71fed239625798049083602c19681d102d6171c6ff8e1b1c1a07d40f781f705420a647078e011c2e386470580771082239470a86a70b2a5c52472c05b095e140c7fe4841865a05ac6ff81f71c2e032405d862d0c5e14f470a432da7320cb437ec0df01b617ee70193171ae10cb60638e0d053e0a4c6b88e050dfa1f343dc98011c1e0cb46ff81e91c064fd44208e0905aa4c32196ce0d053e600470783031ae21bf43e687b911ca385c3e4805b27120a4c702980f0ffe1fb499398091c36380c2fd832d05ae3f8c7045801b01e1fb49c481d103ea07c46ff8da9264e054c70d98011b0517ee0e881e903ce07ac4458dff1c0236a470783ed02a601dc0be85fb0fc1603e3e286fd3015603618283308dfb1bf470c829d052e382cb968e048dfb4e649c480c9018e036c91c913b1c22381437e86a72486386c2ca93271bfd4e26b888e0527124e62445c1e903ce37fc4458e00a713234c6b8803706ee036c03387c50fda42dc706838d1bfe4394c0493891c0142de0f581f503e2380c85b8dfeb00b140c8a657c7af8e3862472c1f903da602470145c7af66171c70c805b300a380c0f481e703da07ac6ff8e011c2e383c9938e0d1c0e0accc0688e4b00b0324bd985c71c3205ac6ff98039c1a1dbc2ca9243093e16bc2d6846129d3177c2bc48e586221e0c03b81d101921f9c47288690af61bd4899c6850949171e0e880c9017644cc703830f0d0e171c6ff816b1c06079c0f58e011c1e01dc1bc88ff01ba60122e3c30f03a207a470180d9301e171a899c05b00c2074499394e9300637fc70781ef03d23804701807701b22334706883f22655ece28585092f66385ac07c4ad095e38448fa8e14b00b450470a5327b00a07ac701932702d6602e4698d70b00b234c6b8980500ee38040f38e0302d66022c02cd711c1e0c440e8980502d63834701829905420a4c0f68e0b1c32381470b80db006e142c3c19315229a230425684af0dea384470a86851fed60166b88e0f0622602470181e703da380470b850b301600dc7028291300a603606d8e0ab01707b470b850b062201740e890b101b64e66c038e0aa64f234c0fc8e170a1607c470081d1019235c406c9399060a53a49935809b00e602285bd0b71c0160260638e0b227f35c4707841f06060364b888e05227e0b5416b930d1c11601e14c8e0ca2670a648998e0ab00b01dc0e89785af0a44dac01c1d1019207ac0fa81f11c0637fc70080d902d64e62a74c0c90176031c3568d71014e0c2c18883051c12383c705823d255207d40f88e031bfe38046d4816b0522381401b806721ca1f141bb87ed051e23842bd86a12486384433f9783095a28c29ccc0771b0a44dc2bd80392397490c708519980b60c3c3438901119a001c9cc40a59e26033497682fd06420c5c7048e071c1601e4119919904f6036c9998833014a21a425791cb1c2a1b34a748e128bf30c3c27f851b0a1e145437a8e171c2a384c25780dd2f6e17e429758018d4e15ec01684a78a3a129abffc1f502c95e1601b97e2aeb303cc8c056dd8a02114425e53279c320a7470553178d6e234e14f8e0c8d6f388c70c80ed1c0e1adc8c99317200e35ec704802100623814bc1823326461a14873882b1046383412782b12f091ade8c98e1b1c22388c70c8e070d0e03b4bac8e052f065b7499384a910663854469850f0c9a1adc29b875b27455b7670297832db95ff61598e0caff712b4bf0c4a108ae384270ec58d1c394c5e28e80ed01024aa418f8e0f019a460418681e71bfe38041bc93170fea42e49c897e0a62f4c5c2bd90070042462a8cccf130d0e466470d43a59c361414071868505fa032c2bd83a51bfe01740f082811c0e0c6c7048e2911821bd43c197f98b1a385a140c1e100ba0de49aa87e121ea20b40098280a6ab003c0089354874b126c1d257f780f208cc99957f586f20a043f99316afe7386c05e85050a16142470a8e171c2640d43049000afe35fa410957ef83aa075c1cccdff0732383ab0ec1112c395fb6118830704f55fae2169194afd305acbf3c15d1bfd0b1617f82c4afcb141470a5781af0218aabf1ce0d05263812bf0d3d51c095f7e009827aafbb03bc06657db83ae0c0c46657d980f20c243f057d7815202cc28085030a0a384c70b8e1b01065b7c6d997b51c1545b618083071c1645b470457d58a261e4431d8628afa702a4059817b01e6) (ReplayFast.packedGroup 6 0x8c0558e73019a033c3828e0700be043c700807702220efc2bd903f1c2e077c2da80b710f6181a8bcd1b71c36142401180ab1ce6033406787051c0e017c0878e0100ee04441df80fb23fe40fc8bc8e16a3ff46dc70d8509096e008c0558e73019a033c3828e07021e380408983bf01f647fcbc08e16a36f46dc7398700a3ff017c03b917983be45e28dbc023015639cc06680cf22a2383c3828e0700be043c700807702260efc07d802b0f22385c0ef84c91c26141c8bcc0b7217e50a2739ce730bf646da739d1511c1e45e470683891ce545e628a810f1c0201dc1df84ff0e0a381c02f80b7217e03ec70994290a36385a8a8c10f1c0203ec8bc9151217e47fc28f85190d4947fe8bc81130222333490c86ff22f1132626684c90bb6173a8a8c11122f2043c70081dd00ee0efc3828e0700be47fc05b84ff105e0fac01486ff0d0a439c8a851ff804602ac06785fb019a144c70a5179804602ac8bc91e3819e17ec06691b78a1e38528a8d1511c1145e68bc8595233300ac25151798d0a386c0878e0103ba0fac3828e0702220efc01491511c121bbc8b6c111021e00ac28585051c2e385481f8feea2a34cac1694705af5a044c0888029199a0a3c34fc6a10d521c921dfc3bf0d3e386c18293988d4b385ca148e128d3f147401182fd077e00ac00e8ccd2ad61c1437f869f0d491c161df82fd0052045c353870487ab4cac82983d48e0b0a3c3828411265e549a1dfc0a705fa03ec015801d004602ac703830f061a0c041838e1b1c1e382c70491511b920334bee8e031ae255ac1e483bf1c02307c70292dd0dfe385c8b681130ab637fc266816b1c2644ecb2b9428a2db333490c51618af6490a8a8ce07061e147470d4869861e386c055851322d920ce0f28e730712383a2fcc687061e09ec419889910d217e287ec02901565f9c34290fd050a381a87ed0fd0bf608b401280ab061e454403c807b1c12384c18982370a2a3814bee80cd1ae203cc701827b02d620043e2913aa2a30c3c28285fb045a240287ec02503c607540f08e171c06383c28d8dc89ffb14142848e151c26020c8bb48798a0a0c443f047f586024c5c70180df0a3a075402f86010d0a128495892d7089e115c7098e171c22375c6c482b710f211e470c46018602037c0ea822f04f620ac41790b910ee21ec3fa8e170a064c54317807b1c26406481a857b0b6618023fac51d0b1a4b5cb9b9411093e1a4c7098e11089e5acc70c46b7863243f22e3ce090a7701e416b90b2865b5f2c8e3845f08ae38441968e1509ee5e942548a2a865b471c22b80ab08be146c2c6863b2c1a188c2ed84fa815702ac70b85c71ae2032405d8071004246da055c5c71ae21adc29d8e150bf60cb470381d1019202ec2818d7b00e23814010804d0942384434284a901563774be345c78d6e14ec70a85fb065a381c06484ab095e384470c86252486504434286930af6165470b8e1b1bfe45442e3830f0502361470781f11c011ade29d8e150d6e1f762808e130a065cdc70b46b78fba35c429d8e150d6e380c7fe8e0f03f2385c31785fb0fea02ac1968e0703a2032405d8d7b00e23814010804d045e377424f8e111202382c18782b51c3638648f191609ffb14ec70a85fb0fea1f746b880c901763ff46ff8595216f210424f4ffd865a381c29d8e150bf602ac0e8830d22f102ae29d8e150bf60cb470380c900f601dc0558e131c02117c0f781f11bfe383c140857b093d1f7635b8e030a7638542fd832d1c0e1f7403b8003001e38040f781f11bfe383c0b593f924411f7635b8e030a7638542fd87f5065a381c0e88ffd0fba385c1868e0f233201bc3e78899284d1ade29d8e150bf61fd41968e0703a21adc0f381eb1ae238047078077061a1f722fdc0dd01c217ea3fac6850fea42dc6b851e388be0cb4703830d1c1e07c40fc942aa2c314ec70a832d1c0e017c0e880c71c265e9422885291126224443e88cd2d660c1c1808e051c12382c11b82e505a542de06480bb0942210601080708feb1a140e880c91082128495884571c26384403d87f490830cb4703830d04ee383c8cc8841216d1fd601c914c8a771fd4705853b2f8235c289ac37927cd1fd605d832d1c0e0c043fa8e190a7635c4063917f00e235ecbc1801f004200c4702822f226a09ec4158823049e0b5416b82d31c1144d63428ff28feb14ec7118d708a770cb4703805f03a214ec70c87f51c1e07ac0fa81f103f246647018dff1c0236a470b80d900ee454489a902311c238342bd82b327ba382c7088301007242c289ac53b1c321fd470781f91c2e46640f881eb1c0603648a88e0100ee0cb4703805f03a21f2c89d8e05226a02da8a8c50b0a0e386c8a88e12a26b0cb470383012269454622f93d88feb1fd46ff853b1c320324c0147f5819202ec3fa816b1117450470147f5865a381c1bc830d0a7638643fa888b1c0603649cd91ff22a11fd63fa90b9065a381c1bc853b1c3207448af93e701b6454670291358552382a29dc53b01b245447014841a18201ba29dc32d1c0e3ff470b853b03a233344208e1300f644d42e38e1b2332383c6e9882d22c237fc2ca918b00560e447065161861a0de447f82790d0a004c8b08d94a33307ac0fa8e0302d637fa89ac8411c2601ec1968e071ffa385c29d81d10192030466691991c36478c89a80671c22))))) (q (q (q (ReplayFast.packedGroup 6 0x12bc2fd97c50f9a1f3c45f88990d7614bc3ad862d0b5d1c168a888d31c3602b405585f922d6382421e90e710021f140568d712ff602b46b8870500d517e61878f13015a35c405580cb11b245dc28d85151c2a385c70984af2f6e17e40ef81e5046638043f38e0e91b302b421e48d39e2602ac41bc319232d1fd622b845f1c22384c25496c68d3b0c143f040adaf864f547118e190fea386c78980ad1c2a03c4055850f019a381434e8e231c320bf437e93171c061a1c117827b206220b416b88431c12239c18e8e0e8feb388c70c8f13015a385407880ab0a1e033437e93171c060c7c1928e091c1e107c9ea88371c091f961bb87dd86f25f9a056c69d02a602ac05691691bfd02b698b8e0303aa0c0402f8e231c321bf405687dd0fca1ee44738e0f1c1a5ef41558e1b0fea3812056c07b1c2601dc70080791c1202b418086fd20324ac42bd8685050221861e48e0e8733382c37e851d0a2a386c7098399046a08f470287af1c110e6628a8e130a36385c28e8e1b0dfa054c1478399301620a625788288733078c0f283989053016c03d830509fe45648a68d890062115c80d43f79c1645cc70783f700fe549a1fbc8292fde0ddc37e815306a60fdc43088650f92435cbe8839b1bfd20a60b597ce8d6f148418086fd00b61a14bdb88291c262334bdc85051c321a4c70d46a99c32383415685130ede1a4c31293d90d8e1a9623186808d47115c9ec4607affa386221ec43d1ae118060a980ab02be05742cf8377229e385a21ec0d91c061bf470585fb1c2a02ac706843d21b510e605596b11c121f343dc87c5110a016c78980cd22ca0c8c1908e0b1c36383c37e8509249660341fa8a9a886307646eb427f81ee1ada05ad15f1c0d02a605a80ab01520c648ba40b582a6009400d80271e26386434993248153380c6b88e0b0152381c05a8d71077e09fa05ace031ae202a470384ff0f221a9c8d740a982d602a405980b502a602ac46f939b1c1a0ddc7079195083a10c421c8da91c02180431697f1238620743428e8a8c031e4405984ff0c524fc42bd85b3225a238221ccccd078e10e49f885c525e110e6b2a91c3244a48621dfc323064a381c9cd8e0e865b460c1fb427f82d644fa0a9c6071bfe01740a98ccd087209fc703832d1c02076c1df80770c021f9446091230f6a1a9c70d86a90d421a1407d802b003a008c01480ab2ad651f434f855b02fa1bd481f90350f0218ac3524601887209fc7038289004602ac8f1432d822a045c34f427f8c0e37fc015827f03c6471c70b427f8056008c00e86071bfe09fc1bc8e0f077e10e43428153065a02ac70686011c1610b4ab591771c2a17ec3778e090792380408c80770aae24041178e0511b2127a300c3bf0dfa054c21c86850dde38243038dff04fe0de4707954300ee589a196c317063a382c70486fd0ddd054e0a98d7104fe181c6ff8601065a383c1bc869d91a6381a196c1531ae213fc015802301560cb406683252fe6386c7f797e4865b03c41968e150a06385a300c1531ae24c5c70184390d0a181c6ff801d2de601c4158829f055603c4bd98e0b1c0e381470a86011c35054e27f843904fe0ddc3038dff005600740118029015633340a9816b2f66380c70d8d830d461a7470383791c1e0c94066947d2fa5054e05480b309fe10e434286071bfe0efc07d802b093e15ec0a990231d16381c35397b31c35361670792ed1c1110e60158439094101b681187cb00d91fce01c85fb234a14ac70984cf26211f9e1e48e08887309fc1bb86071bfe0efc07d802b003a00a406580bf09fe146c28a850f051e385c7098e151c0e078c03d85fb06f2383c7068439219a128c0388bf51ae205ac7014439805615ec251427f8c0e37fc1df80fb005610e427f851b0a2a143c70b8e131c2a078c03d85fb21ea15ec25184390a36385c3038dff09fe078c2878e150bf603ec1df85151c2601ec87a805d0fce22643f288c12172147470d80bf003a1a140388d710fe6386434d827f1c0d1fce257852f0bea1bd221cc01d22f2385421c8ff11ae110e63f98e0b22f23854015849f0aae15ec25086071bfe03ec0558ccd0b1a385c0f18157204636140b58e0d1c0605ec32690db0a6e089421c843f1fd1361637e86850c0e37fc1df8ccd1d16381c34f86a7022a386c700850b1b091fce8bc8e150056127c01180ab0fe603dc8bb86b72fe545e6015849f2ff217ec01584a10d0a127c2ab857b0c0e37fc1df80fb199a078c28190f500ee4d547008e07022a1a7a8b6d6b71c31211e41488fe8fe7181c6ff80fb0056211c18a83170626381c7078e09093e12842bd868526161fcc98748478c0e37fc1df80fb0056008c0558ccd019a45dcbee80cf01e638546b88e0302d607540a88847204601dc00187cb1c0201a408a8117095e408470c5151b00e381a861c0f31c0605ac861503f8a36145470b85b51c2539ce1bc82788c0f181c06580ab11cb16548e8470580725f82303c10f1c0200ac739860703be385c2cf849e8c0f008c0558e73019a181c701817b236e386cbac8e0b0a0a033c8a88e0f0e0a381c0878e0100ee40fcaa14607a36e386c8b6810f1c02074c3038e13004602ac73980cd019e1c14703805f00ee0efc07d802b016e42fc472503f8c0e384c34285952dbd21ee2d984cc8c0f39cc015849f22f21e048db8e1b0a12) (ReplayFast.packedGroup 6 0xdc7028235014a02e40a984c6802308f421c8dff1c1e07840568d7100b602940678003119a1f140078e1102a602ac85897e91c060e940bd400f815a35c401c82ca800708f470784391bfe054c03c807b000600447048e13001e381411b96bb1c220b2c3e288011ce65c4470342cb814a033c0568d7102a602ac25e806702f617e2007c07b1c26003c21c8dff1c1e0b2c703837927ce20bc811930b0af64062165c0a51c1e08f41658e0302f602b46b880791c12000c0678fcf0d0a38341508e19095e01ac3e287cd110a1ee445f86a706621aec70d86f51afe25ea165c0ad1ae201dc700807b1c26003c00184391bfe078405280cf02a602ac0b5841f244644ec0c787c50f964efc42f87ed103a385c47097f10bea0fe211ec4391bfe383c0f080a5019e02b46b8815306ee0b2c703838300f201ec0078e091c2608f41968e112d7638141df817b1c0605ac1c743bf814a003c0018377087237fc05f83a50f8a1fb48b0930a874b02b46b880a5019e02fc1df806a871f0544860913a865b0e0c007800306ee10e46ff81e1014a033c0568d71065a382c07b80f31c2a380c255816b1c6201a2196c38300f6384c03c8e09001e0ddc21c8dff03c202940568d71071e05ec701816b065a05421c7c0a5019e02b46b884ab071e1f343e787b9113214ac19784cf05aa50521c7c0ad097a35c21c1c377087237fc0f080a5019e02b46b8805b119a1f141c78383097a38421c7c0a5019e02b46b8805b1c2a05ec07b8e03246a382a1c1c4391bfe07840568d71014a033c05f80b902a633347068383071e0e947028037229a0efe257916c874b08d497342cb887237fc70781e1014a033c0568d7122be0ddc21c8dff1c1e078405280cf017e02b46b8816b1c0605ec16591cb007212f4255914d0f8a00444008278859710e4139937e858f18bc30240a5874a029428d85fb1c2d02960568d71087a0b1c70383a5087237fc0f08e0f077e02ac0ed8e0100fe078c70b900f1c36029470c92ed1c120c0437e82cb0f9a1ee4bdf8e0d055a3812165c4bf059638540568d71097a472a25fc3a50b2a37fc0f197f8874b0b2c70a83bf087a0b1c7038301015a35c437e8153015612fc70483a51c2200e425584bd229a1f1403d80111002384c13c851506ee4bb43ee8e0e874b115c25f8e0901020b2c70a843d0156167c25092ed019a127c707831f0749167e1df843d058e381c37e85151c2601ec2cf84a30d0a1f94aa18e0e8b3f10f41638e0706021bf40568d7100b60efc28a8e1300f642cc16a80cb097e382466685890b265cc225fc2cb1c2a0efc21e82c71c0e0c040568d710dfa016c03c82330dde38a43f08685107a1f2425e8e1108ae4ac49918e1316da386a25ec03909565f12165c3bf087a0b1c7038301015a35c437e805b0156143c16586a91e26033418f8e0900f212f43f086ef0f921a1491c8ff71c2112f6165850f01561aa478980cd064a383c0f281dd1c2e5ebc70042cb8a1e02b46b8843d058e381c37e80ab0c021adc9768e0905961a147fb8e11007212f444487c9105a019c1cc90b4897b143c16586850942113cb8a86071c26386c05586010d6e4bb470486cd077e054c66684bf097a16cc26791bd0b3e385c0ec81df1c06380432481a90319167e2cf864126e50b2e3038e131c36143c05586010d6e4bb470486cd058e381c119843d0602439c41590eb059518063038e1300f6143c1df843d058e381c18086fd0156180437787e51b09180621e82c71c0e0c0437e86071c2601ec0568d7100b60efc70d924b107e02ac3428ff72e2a384401c8595216237fc0b586011c051f961df843d058e381c18086fd02a602ac3f288fe8d6f383c0f281d71c2e400c7014607a5621a14163843d0c0e383c1df8e0706021bf480c857b050216546ff460788be143c1df843d058e381c37e80ab25da38247f792b10d0a5fdc2ca97371bfe078c70b43bf887237fc27f843d015a35c405597b31c36181c70b85030a0e385470990d1077e222a303d7b31c3610e46ff80b3087a1bf405694110b1a38443038e1501525ed46ca4607815a35c401c80b3087a0b1c703850109565f1470987c50d6e5b7a21cc153015645a21ccc37702a602ac0a597e686371434b7742c79dca0e6421e82c71c2a0c6c70482fd0dfa02b46b88e19095e181c1448e05256210e2303c03705ae08c441c806a858f0e6418d8e090646386c21e86fd015a35c47728e192e22381416386070d9a210c70987c92a8e48e47084439846a10f40568d7107320bf406580c302a6384c21c92391c220164263439987323854055850f019a009c7898e190d363fca300c30521f2436a2fdc6011c190e6621e832701563b9470c8f13019a0e640568d711c3210f437e815301561a9c28d8515093a386c70b8e1305160a140b285fb10511c1616a90528c0f0bfcbdf4601906617ee0f18dfe887b382c21e86068bf35fa4701452f845e00dcbe2824f104e1f3221ed151087a3c4c0558687106e386a21ec8d31c363c4c0568d71015614bc703830f0bf245ac0668e09087a0c5c03c90e71c1e20bc41688630bf618046ff81e106f25ecc42345fb815a35c42568e1128225ecc6e98e168a5f1c144698e1b1e2602ac8b284ff062a3c4c0a980ab22ee126424e8e150a5e00c480d828d21f914be0568d71062a3c4c05591771c2a)) (q (ReplayFast.packedGroup 6 0x1c4c81447f39baa3e342558f8a8cff49c433f47e7ae364642134c13304d11f9609980108fbb0ff461c810f075a0e823dfd42120f252a2382c3e52c260dca37ec485278d1bd63ba84fc8ddf0f7cb5e8055212d1ade100897c8d530fa40e4469d8ec605bc3fd88f88c0318043988c848c830f9494f460787ca09748fd43a987be0d2cb5e83a922161112134c2690021181620391ee8c031c1c63c45fb8056008409d45f98bf2048c0928a968bf32b1c0908b6e8a2f020c28b8da68b8f2bb40908b8a8b3f3c0c75b81691bc916762f78c668b2f17b463a453b98f255fc642452b83ce5caa263c77d088d12fe3d383e3251110f63d2936124fe0a74222443983ce08921fcc07505fe0b6485943f7860e1bba1dfc3e506a204b494f43a58bb60e66396967c847b0d4c11e4383a1220cc62a395b2865b0f9c931423d87ba08f2165c0df21650b160a78ea484fb11a43df423da50a08f4aec4279868a5b3c84e423dac7a55f20e1c26902720dca0bdc02f1fa611f4b8e417981d602720aac3dd2d4d054e3908719073d02d63be8f2b06ea042c02781c3013e179409e40b384c2519a058c3251b8902b609f8d9c8157037c34e40a581fa0de43db408d87c61122004c50301ae134c2da8179101242fc41887d709760024044406b8eea58fa009c1f12c8d003e07091f6800f0f7c84b40059836370c61240038006381cc03800480073834001830d1c1e0c3c70d80a510d238541808e0b087237fc0568d71000e380c0b580cf001e381489d87cf11320acc70c84af00265faca138e168027000c21c8dff015a35c40038e0302d60294067800f1c0a44ec3e288010fda0c3470780b1017e33341bb838b0702055413e857b0d0a410a007c00306020a947054007814a03cc002ce0b00060c0c70782ff1c120c1470d83011c0e45cc7f14003814a000c002817b2fae140cbfc4005800602b400980a501f2001c7098e03087237fc6b8806b1c0e00143e287ed10024064958857b0d0a5f7c4704007887237fc05685090a0e001a002ce0300d6381c21c8dff015a35c40b58013014a03e404680cf00ce003c0028e111fee4f74342857b1d16408c470406bafc610e46ff80ad1ae205ac0098e0b014a033c89d87c5106a02ac0358e0881571f343dc80131c1602940678705065d004e0468003016610e46ff80a5019e02f40568d71015603dc0798ffd1c2a380c70d8503002605ac70b8e071c1a5fac8af8e0e811b000c05984391bfe029406780ad1ae20ddc0468e072186000c1bb808d1c0e02d42818e170a42029405680f90b1a5f5a05ac4391bfe02940568d711c2a05ec07b8e0311be382a046c377016610e46ff80a5019e02b46b897111c0a004c70a817b01ee380c0b5838f21ae0fdc6d487b9011902a63538d94811b02940098e1501ee382c0bd8e0311ce2182009c5030a0a385c70d86a725ad001e70d80a91c2d000e0038e071c1a0a4c0018011869a4e4a001c08d0006001c70380110026029421c8dff015a35c40b58e0301e6382c7068387085e575c1498e05019e016c1dd94f91fc6171a046c003000e381c0088013014a10e46ff80ad1ae205ac70180f31c16383421782931c0a033c02d863f044e14ec70483c5250640da009c0ad1ae210e46ff816b1c06076c70083c7014a10e46ff81e31c2e076c7008ccd25ae165c34f4011802608f43e28835087237fc0ed8e010006001c70397bb0022382c1e48e092fc601ae11882c48027000c0038e072f76029406780ad2f0a35c2003c0ad1ae2001c702822f014a033c001806b0f8a200413c808d106a004c70582c51c1209ec21c8dff2f760f249ae81db1c0102360038e05045e01ac3e2880104f2000c05280cf015a35c402d83992f762332035c0071c0a08bc0568d71006e000c21c8dff014a033c05f8ccd00ce01ac0b58e0d1c0605ec07984bd095e382c7088e19016a490c22b86250af616243429021266602349aa4007887237fc05280ad1ae2054c003816b1c0605ec16587c5097a384419690b9066201e403d8e092e8a384a198c0ad1ae2029421c8dff02d6380c0bd84bd1c22033c98a94111c2d0cb605284391bfe02b46b8800702d6380c0bd82cb0f8a12f47088059065a22440798e0b00063834067827b04f21a141cc82ad1c325ef43fa93231c350cb60568d71097a384405280b902a608b426342cb800602b46b884391bfe001c05280cf00b62004bdd88cd0732076c85a973e800f000cbdd8007047a1f143e788011132029421c8dff03aa380c0bd81e31c2e076c70080bf017202b46b88153199a165c05a82cb0fe63842165c05908ae00bc116823b04f6167434291a8816b029421c8dff03aa380c0bd81e31c2e02b46b884ab016908f605284391bfe0754701817b03c6385c06780ad1ae25a1405ad4111c21001e0098e0b087237fc05280cf017e02b46b8805b0fc242c49c5882d000e15ec899827a8027000cbdd8011887237fc05280f31c06075406780bf015a35c402d90b1000a00e486691611c21000e21c8dff014a033c0568d711c1e07840018e0b01e6380c0b580b52732000e05280cf015a35c402d84391bfe383c0f080030fc220b43f888cd0f8a08f405f800f1c220044703837911fe39cc3428013261615ec8d44011847a10e46ff8e0f03c202b46b8805b014a033c00188cd0f8a003c70880110062) (q (ReplayFast.packedGroup 6 0x4e9aa1fc02b25a646ac8fd542b8bd213f2722ce45032a064c7444e45800606447225209a41248baa13d5171951505603f9454a8271dcc3bd844ca7f70f6c17d53f9a6ee124271bc07500f638da9fac3db079943b628084d30a5243b404550878972421a9f8cfd30af14fae2b1961aa7cf1e7cb3f53e38ab615640174e678402399a97ed2fd15d14f56079843306814efe9f581430d014e6e36294fca73313cc9205393991231ac2fa8c9ca71746bcb2b9318a71318ec29a4f3187ca3cc29bfd485191938660b48e18a6b70204a09523981b64d6c91c53738176032429e4c0f8bde17b460751df8e56477a9b8c40307ae0f327eecfd51fba52a29aec0492e694d5630d8144a68717e44f3812714193a4e7498002a65f55ac95a53278f2a36cc3cb5319806a03640b680668fc301e417f87e0a62f03dc29e4e299c5232b2988c7a108060232969c3ab25a54c3e391854f0aa256b4196530b8e3a1c843555305882e59fa777ceef123943863a7845705921282869d39721a64382981c425224221b4384934289bf18dc26f93c8a5bb1e5c46592db8bd64232555c6d316c528865558a20a58f4bfc62d526f918e21b4104926f20fd4b0632e8680a4df565c3194b7195622d640908a2893db1b4c5b349eb93d627b4565812116e52a6612493768233056408c422b813208aa526c0590cf24522507c25304be00ba479c42310da21bc42588f324dd27a64f48a99024604845b849e9949a27a40938a0e8b8f171c53a4ee79e0e3b9c3378f009dc33a346e08ee097cb1d6c2d84be397c62f9294fc7fb119605cc2578636a523514c407528ba96632aa944cbb90da22f0a941ca690da229c2184c30d06123db2853c301045e20b47394a61a14e2f9456d820114c149fe5318a29040a279a936cc91287e2bb2931cae116fe3154a7b8c9aa4b705d494542c98c3a0b2292ac1112ffd492e2a385fd0afd48d6a5a8c80a23f074c88f4ee581ea3b923eec3570fb936160e98d84a44707e4bea4e73861a39ca910c73b2a2147fe395979ca3fb0f8ca3651f183da47c2022c505008947de1f19470a3d75e64ab7516d8e3e45b2835c0c720d5479e26896dca3c712bcbe450f58e2a43d270bc0f71c2d1fd62f087f49c3b146c70e41c387ca070a8edc0f723d547660f490daa39b1794ad8460b8bae182a8e5c3ad2e65471e06896fca38700ccb8c51b78a32454a8d7c1912d5d4546013915098df1d6c6374c158bc230526b8c79f1ae146a62ec926c907306dc41c51a58d8a47f28cbc0eb2e990f0e1e191d88827104cb3c518387ce585a8bcc3dd27c545d61ab961ea2e71414ad251718e6a49728b6c5592521458610e8bf4a0af1cec82b515fab1a56ba835c40920d5456600e9170a2a3006c8ed513f8bb658a2637c73118dd41961eb9064a2670d54aa74c158f4e4c0a608c4572c852236287888c9813302460a85f518211fde3fb963289f340649ee84f894fb29f4160512381ce4902847c055211d447e06997788737076cb854397805600b41cb815d02c2031c24d828e872f0e5c1cd920ca2170b64b8650fd83e24bb221ac429086a1dfa87cc31f24b5021e06a92db010d3bf60f287831df943d638c8721106943ae09a812f26b1429e853820304122aba853d4c7144d14fe29f90a6952b2a5484850e78bea4d3286bc48328a1434642c837aa1870aac34150c18bea5544960908ca16b0fac77d45c98e461c6ca8e85c9208142c61d68c1a8d3b053c34e50ad87c60cfc10d844ca13b17a41f192baa12f17bc9a64f639ec61dbc7a85079851a091a821c2cf07a540fe143828b0dfd40de2f09190a0371d4458c835308225282801c11b2b053ff680c84f49fe319749464fe388d249527c5c28b29853c263a3865d0d7e5ba4982924e9dff1ca47f34ef18bc2499a772c51301613b8e09190ac8cff095c33f44c181261302752c3e10672538a745ce011f9e0f32718c48b0922014c8064e2999461b7c6544e239dfe377a710cf571e1205ac6f54e1b8bb6131423f84fa9c3301d402d80d126e1385e289853c905b20b442190e0961b1b445864e158aee30025b6c0572eed29e65b68a791c41384e1d5813e9c231974a9b4e0f81e608a2706c273064e0aea705c2031c13053c41b4e0780ae15dc82381409c0b3d24775816b1b95380e15c8e0186420a3a6ffc4031837306ca8e4dd7807e11dcb76808882e3017402d81709bab054c3554dd38bce37161ee81ce91cf12a44734dc3ab4230142388c2c9b530cfc2264da783aa083a6c4c16b223d36160b696b49afb16446cd4aab824204945554d718e9a184c666c6f70f25306e3d08447088a36cc3ca4c0180ae52dc2484b6d810a29e477182dd1de12a6e906849e91ff02f48f348e789ba19bc60048d9805200b4ac98c530921234e02b91cc918b0dac35e488b8e8e1e8c39397a122f643bc02486c300e216943b885a7017e0a7c1db813f296e5b9c2f1924f0216042432e91cd0396222c1f484ca91231b0ca7e488b89fa176c26684f6910b1d343cb48698a0e35f2431c1cb009e0722430c05b060242c242fc3b72579211e938826b0d0120fe1f2826b2c0d20f6084818c9073039c04fc04f013d20de090816f2a9a41da41ad20d094520ce3698c4490531cb4b098724904f17bc96345b98c6623142dc4005800a209c35a86b31929209eae78c9a8feb) (ReplayFast.packedGroup 6 0x9948fd57af89be5ee4b0197bb0d66308c5af86072f5d5eee5c28607167d5ee626f97b909be580c356868308d25eec359873314661d84478889d26be3012bddcc592a3e29babdcc2612f6f5624a8f97b594e21b544fd44b996ce2e2425c8b76af5f1b5458956038e52197424d96032f5d5ece1338257005d5ebe78986ad28ce54ec133802eaf5b1ab4341579d8cbe19849694b3f99421b5459f51b98eaa450c8aa95612e7524be32e892e884f109c8dc5785ac7e194abc1d2d3107d5d36ba695918d5a597c3948f130cf61c7c38c9590aeef115cbbb5781840a2f82bbcc4570cf55dde33d91d30cf95d662b78724ae9b3c4c35686830cfa5d162449270ae7f2754b9ac6d514155cce23f867a98a71a0c23f8c52ae631d4420c86150f2d45361009120966f1b5459b457f8da628fa1fac2011fb223ec439842307ea0fcc47c87fb11de419c39981212cee05cc10394d10e1e00dc8a685ff0afd2e1e5c393809bb305d46ec57298bae1dfa0fdc15b03f50b4605d82d0ae331cac2a68724ae2f01242bc5711881a103c06652d382724b4ab79c45723155a6e31481f30ba55a0e781816b1bc958be1a9940707420f52ad4c6ab0a365a0a827c7310bde413aac8d08f0af153ee02c9590980f1ad46134b6196c21ad45c14b0d980e1ad462b4a3594da1ad451a4b0b961a2c2aa50c843065d50fe3688c5aa4c71c1caef44df89be456635a94ba970f2e1c9a250919daa147ca00458186a60ff4a508c3889bf1d6c002858109be42443ad85a12e22498a848c58109be45642d08b7f18aa29a409295d9193a1cc488a8d9718f916062c09090a85f1cd4833924a8b032a545348bed0b022b841008c6b1fb223ec439842307d623e43fd875506a60a2c59c83a70756051c5bf812102dd4b4e098802e9bab1d5418b83191ba916063ad80050b021d5414592d2a2db1e7c30694ea8b030a2c64e8c6b0eaa1ab47ec88ef0b0231f48b69285270217acb4d4581993a0d4c2c052d386a60f7458c8411247358e41d351ab88224e0226fd71109bd45663aa83e706963c4c969943f075647ec14591ab073e0e8c24d962e89bf137c848c75b0009137e5bf8a9509be3c4c534969d0936547c62a872b0a9644cc9f492732af12cee93994ce961756a458544df89be322254ac3fd075a2ce226fd71115c2137c64a873306a62dfc54a83ad17da29a4102812122421d8447994d105be23c41f58b3b101a53ec9954a9595c22dfc7898a9507ae30e47df8175193a29a40908203285e424254acae109be2dfcb798c950e662fb41028a69044e048489087611d0223cca6888f90aee0c0c16f87fb1e9e48e40b944df89be2dfc1d5915889bf0a2c1a98a95075a2fb4534820502424c0c47983eb2e76051c0b787f90ffa203442588cf03465ca426f8364952b2ce41f583fd08222fb464e8a951099456680e860707b21cb41a98f130eaa0a2c1d19159241a5722b88c6072ab55c362f284f4ae1745d4b1856fd8bea1f0ab79cae118aa53dc5bf45558aaa4f7a6d4c2211b515bbe04a848ea8e30d341d992bca19f17a486750bd82ce42f2a0bc18507ba0d34a38941703f24ad2605cc090bde17f4605530faf324c3ab76c3e92dbb026c2f481caad4b053cb5256c786725ade3d3821f01195ad601b90f6ad670d4c0fb81f307aa0e9ab58d49f074d5abe1008836ad4f484c12248b1916216fab42c3b91bfd59f63d08f30acf35c5c3ca56758e9a37fab2bc54b27bd593e199833b0199591e2d38226ac8707a40b1563f817e032411156298c3a0332b13d6271ca758a426984d11ca558a67cc84dd1ca9589e72b8fa109ae3e6ab0fc9592ce533363a7861d199958761f18fbeaae31e5cab88794ac37537c39b82492c2a4482b0cd42120ee092408d9500ac2f1944a9054b5869a52d29f3c41727cd54463a19510aa034b24a808494ac2b0c9c24a560d850a4cc27ddc3e91f750aee15f9557057557ae35382bcaacf0afc15d804d2aaf03bc03853f3ac72559a4eeca0313b9416620187a12a3a41643ca45c98b924fcc2e6516f867e45ba912d225031a0d6caab47e78c1a1f9a704c2011c11576620891eeab9f4e3c99a4a03824e048c5014a2b88ea28aa1d0d639074156d62ed93eea4d749ac97155b382ea4fbaad8cb130daa308aad7c3892da1433e04d92c9239257bc86781cc9f7f1d447df50b1849251aa7dfc40721613cc61d983df067209747984fbb81360be2798cf31058643bc226455d8052157279fcfbf1f7616d479f55a581d20d02ad0c11b00214a6e1ee929aa9e30d6c1a6813aa5c71834971541784d2505a3f3d51d0e260f5ca78818b03121f9a956d2ad0b594216842863688cb0b3c2f4809b2b42116c23284faab430f748bc802f0792593aa0bd417250a0b3c9f1438f81b60e3aac1c1332c2955f6083815eaac358740af55518bc63942aa7c26b2c31553613582faa98f178472850e98f4e0f8c8744373a98e0dcaaa1c137065a1c8cb8e55379b76379c3178de4996305ac0b38cb0aa2f1cacb3a5511829e0d14ab052a18bb24a829c0c3dd2701538ebc885b0a98f1c8c2bc46098c124ab2a5ac25d065952ce1a28c40a90b1e74909449587d21252a38c34d2b6951b609b83e72e3a1c8c1b75455843657aa4fcc05713f1514e2a68fd69bff0f5c20195731bfd081e103912101b605ca9d3c4830bca)))) (q (q (ReplayFast.packedGroup 6 0x509e3b0912111e20c9c406950505f5091e1678246a307460c7e9538b98621b4c640537b8166132a95bc2030c6d49868f7926121a9482e61786d318e146761ed92b4a3070b3cb0650ab81664fa23c6c1f10f193cc62da938a9dfb0f94aa7418787b600ac00e93d72aee0b340c380cc975b1ccc5d64c3b8266098c12a8c3a82670f9c90583750266584a61dc3e72b06584c1b74b078a163bf2162c2c5160a1b4458342c58daa1b645db42798eb63c4c3568279233a001461d82c50e6e3cc4b28944f1ff21c8432f84690c82046c96990ab180930ee13c875b000a467413e8f130d5a1acc5df8c3b2ca2513c7fc87210cbe11a43208fd502364b4c478937b18b130ae8c1867d0e4230aa5d6c7350e6e2eb28cec2790d5a467495b94bb284e0984a9c8682886f0fa40c09179039a40bc0e4808f0c9e10dc99092a8a84f4adcad853a789064e9a95bc2790d661ad464a919d0d5a30ec1308683090630f28cec2790d5a3cc495b94bb285e3014130868308d2509c55c919d064e0ce45e4827929760984356868308d2509c55c82c50e6e44849be81fd02364b24a2d519d87d24672a13c2c528130d1498852b79e6209e435686b50d6632545c282610d0611a495b5311824e545295bc27d177e1cdc62c876111e222749af8a6ea33b125417d80952cb93cc6ad88c3b8d6609e459f42c584fa2e6213cd19d016609e4a5d425b84b63f4a13cd19d0166467413c8c3b0bbe1ad4395827d192e0b144dccbed177226e44dd82d5161a137c64e42c584fa2ee438386ad0f4e0ce45348f3116fe0d14b4b8ae1043e5adc1f585a118d60b149888c9ca53f183494f47078e0e577294fc3c727d946768ce84caa44b07cc912519d8d5a09e4aad91598cba55d261dcc3b01661ab461d8279209f1974aba84ca98771ad413e8bb91912556c8278bed1faa23e4534820918762dfc12e801102364a7a61dcfd511f2232c5f08c3b05aa26e44dd83ef2c362b8288ad50127d10fbe7ea88fb10e623e44658737109a08141f683ef224218dc29385232165413e35a827d17721cdc3568279209e3274b3e8b7f0f4229a4b4b921315c1413e35a833907c209f45dc873714d23f5447888f91096232ca388b7f2d2e2b842f3904f1876125404d8249256e52c463e811b29564a92827c5252a7e413c2f5940918f942a639596568aff45ec15e43a58e6e5a5c2bf427984f202cc1d250878e5240da7e8c0532ca936b609f8002946b47bc3088c152ce50e961d2824904f209f47e8892fa9be51e45e143a5925e09e613e875b074a52ec35a942718d631545dc827917da3f54478889d2ab6301c5bf825d2b42426a13cca3529761ad413e8bb918aa0e9463586ad2ab659f413c4b0d87e23f7458690a884f32dfc13c8a68874b28d4a5d86b504fa556c62a8bb90e6e36b412e872d17ca1e7c1a680110236445463e85530bae0e948ce94d89b5b2ee439b8b7f14d253dca568ae12b1a31f2603c3450e6e3f54a7b94df1e3223ec5708249023621cca808dac973704948434a35980e456451a955b05aa09f43ad9427177226ec4dc8fd511de3f6ca388bed1fba508c586c6e716192d8635a8c9c961b3f5447d88731fba142c6bf95c703b20b2a51ad527161a2d8451a8b9b04fa3c845dd4b9b84fa1ad45cd8f218e6e3c82a93c73104fa4564a93577988de30ea603cc071939549e5bf8bb918aa3c845345339843e0912790c3451e41489e2ef84df8f3e499a13ec27d082209f4bbc879f09be489c3a896790f2a0a1c18f93392a4d5de6913969caeb31ca433b9758a67358e499c571f87d249a29cac75b0b5947e605f8340894f129c8fc879289bf09f426f86ad0ea20a2c913960327295bf6afc813cacc7014402a81ceac07197422b924eabbf07dc1d35591805e49c42b152cb93da2e221c3c2c3070e0af2913c4df244e5ebc96595398906516eac88c3d987a3282965c4df244e5ebc965826109961ab42f2965f2ccd4b2ebd684dea33b0dc4965919ca44f580c26f43f58c22194a1b8c619244d09f6a2d827d09be1ab41b883f5285d0dc61d5826506e215dc13297aca72b137c3569394a8b709f426f95390906516cac8c6b32f7d516ea9c827d28b63284bbc84deaa735ee413e84df2a721acc6118c0d184e1b7cb7e87c3182e17ac2fe85df18264a84b8f974caa735ee4aef966328b609f426f86ad194254e45738c3d274f179c35693a70d0604bcac857b9acc609f426f97bb0d661ccc61197b909065ef2bdfd7bd18455ee613e854b09be3c4c35695392f722ae2bddd45b04fa137c65097792cc6516c652873104fa152c26f8f130d5a54e457397b9ae3a04bc09a92712a7954e60909538acc7516cb315779890630f2b31ca6f0d6628caa2dc27d09be1ab41fac65d2c06597cb31427d89be5ee426f97af04fa0fd4a17cb850d662d7a8dcc6d515f50fd6356865d2ef2598a13ed7bb23721bec13e835d2f5e3164630899918b6520c6248fd90d665bf44778c4f1fbe1f0ca1783eb0bd6312ca2d8bd307ea4e04563545b875a12fc09f85f928b55eeea8f827ca0ab178c82a427da3725ebc13e8c590d66301213eca772f761acc606827d18455ef63698c0284fb137c35686d504fa2c4abddcc6d09be1ab459f827d84c209f434150558f4e41528dcd7af09be1ca432e828b221214741a991b8af730eac132901ca3f7) (q (ReplayFast.packedGroup 6 0x19ac4f18659155e120c54b8a9391e2212c47786510e81278e4e18a93159a278c567d4df023a4df2557c20709952a961238bad04f21d74477866b040e541a335c75b156e19ac2d746e1a51a5e4c3704a19840e137c13286e392b2132c94686e1af3a4e92335d06710aa2abc4f28ae5159e053c2c285830cb617ac38583eb07e245c457586dd0f3e1e6226fd55b040f1d6c10385ae86e72ac41048adc840f0dcc3358247175a09e43ae88f90ff623bc8338adf09be286432c8b99172a2d5c5548baf143a25ec92e86b7040259dc09093690dc2453c371816f040e219498a4a198eb60eec1308b5514322a945c8812104021b4cb3b817326062e7c1a18061064e0f6cbb38e8b0571137e2ef82790eba23bc42a88f110961cac5f583452db231a492984df1e221b4c32891f18906290a26fc2d51562250c58684df15dd31a65378a9915cd2fae16a896d16b225ac58684df17192b7e5c48a67978629c454c8ae89483290454c8abc86e719ac3ad83730b5d070e1f291e9108e1a0439081c286e709842ef8373107f12042448577107d0dce1f291e9108e04e41b949b99e6a597cb28868309125e0a335c247175a09e43ae88f110961cac3ad8beb0b5e177c3358bb913722b7c5338f11171119ae3ad82470d8e2fac1dd8bad251209e43ae88f110961b443ad82790b5e177c5c4866b2ba63e7a335d4df08d219acb0b4beba5121d6c2d7825d07ca1cac2ef8beb0da24a0c8c88bf915d253149454beb937209e456f8a6717d631a410095a10d3947762f394a682ef0b240bb47ad8e461eb28e6c9652a09061e011818687eb1e7c1fa4dd5862a37528cec40f2d65460e1f09454a1c34384ae9510b8e76492a46cc0d12215119601288d8858f140c163421181c2084212dc46504b5453638e929e84b75e6412d50dd8bba4a6a855c31727a90b263a782c8a13f03d48f8504f8f3e5cc27f6c65f2e6538de03b8e3697c70e5492a454f8a9e473256cc1bb0aea04fa56ac301105910f61d7843c814b017c0524aad817255223dbc05f0f6d2a9eb3496cc87870f2c1e143f981aa0fe2430c0db10c10df63a1837c8827031c20948bd83be22f241fcf35107d2a6639b969691b3007c46c4a8f81be5f6a007c1d9001d0b1e0ec82c685030c34140484581be2112004c1df0011284e2578a1295035e54b83421183b2084200cc07b0031211e79a884694175dd4bb646c1aae64f5a099cfed0265091e12392890d8202cc8274247825a2a041238a0b2a812a06a168b8913da288e360915894171b0454c94de84a7179c1f495010136097c12981cd030205ea08ec04110aa0d14b6c811c848f091c9ca49e19412275e3688a0a9397272ca6a8a2317c5272e55689e104122b6248ac9d7151d1a6613c94570ec5091e123955b0d82413a1acd5551501091e3ad85af0e56177c1ed919106b21cac2ef83db016604b413c876311e2212c48a824704921a643688b7f213e508450b812115451a6613c875b0ec623c442583bb17121a64a108a1b02422a9a48ac08100460304061891523b9091e39585df0166091c36889b8848f09e4096875b0e56177c3b188ef20ce0d6405983bb17121a644e593e90a9a177c1ed872b18f6499c31e93e50312182c37e80cd00e2091a4e5cad502424a0a34cd37d1726286c55382011d02193c933435987b60d6400d94f12c810d6609685fb016638541ac903b141e042481782e921564fa21acc5df0e56137c1ac469185861a4415c435981661d6ca5d8571025a385439583bb04f20d6434c914d139643728a6c2790ec623c4425811b06860d84a1650ab8bbe1cac85550dd8ae21cac392869121b91a66059812d1c2a1c7434c89cb21bb04b43ad85df07b602cc39583bb048e0ae486e939d05ce13f49f450dd87b64372855d20324cd1f965c4937d1726286c8a68aa686b317ec7cf87e50e3a1c841ac935d1bd212ac7f78fa48fcb1f944e5c04900e204ec05d810923391f9634f82be88cb5e64b05424785120ccc15c412dacba0974396875b13960d3400890ab048e04dc3f28fbb025a11949ef85ac98f7024ca1d4247acba097412394710c0e02cc63d4c998042026402b94ca98f70f94a1a4247acba42ac12e8011069a272c1f280b30e5a47a409c90a923064d6439282470e5e1d34969825d04f20f948ef875f0c0e00442f2811b28e20d34396875b0f525dac941952913723264634833118f554a613c86d128722f0cb0d8bf895ab2bac4f28aa7159e415c56a50dd942254a21b3c72306ce437294fc723253e5b52bd6c47308e228dab3ed17b05f542ae855965daf2e556ab2bc3f10d6d586e35b820107e21a7463a560587ce5812ad5c34b0eaa0eac14583a30e5a0564ad595acac1b098c02b8374a1bb47343d64c07a5a656b41ba47ad869e4b4c37e96128cb7053c86e8efa8a93100cb3c4247850a091a1bfcc9717da31546038b7e823b047442a814f1df60dfc117830d04f620ac3d6865b0a921ecaaa0d55b27d2026c39b876129be550447d8249023621cca359501288555d619c84caaa871ddc179426f8da62f3a12dc1372a865c74137825aaa9f061495a5539992e325464e95278dbe3f72a82c60d1ae21e7c9bc86f925f550cea198b88a963053c94954ad82c65b440f48446a9571e84a2dd1df27d150d69419443287208049448737284e048ca17d43518b5) (ReplayFast.packedGroup 6 0xcb413c87370eba23c4425825b04a609841ed87410e6e23fc83b8a970ca2283247fd3430bf2292a3a0c27904a6096c196811d04c216841ed87370eba23c442586d307ca2a5c12389ed284e046c94c43e5a0ee046c94c8abf0242290a196c2790e6e1d74478884b04b62d645b8907684b7047412982790e6e1d74478889d065a1d0409683e511fe096c1328915048a00446cb811b123a3214a938c7e91ff09e408e8253065a1d0409683e504ca0914373c5e323de435447f926087cb096c13287370eba23ec43988ef1fb623c444e875b1d560f941df82d507ce24541658955069a09a4938910e8597508c7ee95271afe571c37286e703b2270c4e082ca92ab505c6424741823a1d0413c87370eba23c442583a510652456630952718b120ce36a95892f6a561c57d47418eb60eec19682790e6e1d7447d887311de3f6c478884b04a6047413080b307b60d9c1938741122a5864ae38832922b50cca548b8c8e831d6c1ed87292f2216c41ed87292f2255bc162c74f05890cb613c8253023a0cb43a0837e91ff144c1fa916120391d0612d826507ce1cdc3ae88f1113a1d6c3a0869117a623fc15992a71fc60dd247fc3bf04b60f9caa68095108e11a495593c5242a2f7a348c25b0b610f9612d83e70e52538a196c32d06ff1b54587432d865a2f4c5148f2116b10cb6129826124265e341ea848304dd0b162a583d52a1e1224240957884a7556ca1e86d1058a04b4a9c82c5025a094c2af811d0eb616c486a851d24c10b1636882530abe0dfa129c2c516420b14129832d0d221b4412e83e50e6e291c561820100221a6608d94268d230b145e8432d84a609741f282c5025a1cb45e88fd511f621cc3688a4718a20cb462697912a4e315a196c209084a0c9c34c42c584a6556c39b811d04f21d7447d8873287a1b4416285a1025a1d6c363825d07ca272c212832723120bec7e7857e858b0974b029799058a0cb21f7caef2a4e2b9a129c2531642094c08e8b0b074a1b44a5d8af904f21cdc3ae88ef10aa0d14b6c85a10daa29fc4aa83ef16610e962d0824484a709e439b875d11f621cc478884b04a62f443688b6b284241dc124811b141254046144253823a09e439b875d11f621cc478884b0eb60eeca1e82530da20e94a16854b0e560f6c13c875b284241dc124811b18f6153c37e85a100e2089c4e58f55084a477c36383272f1a1d4c1798691048651f21d2caab074a539a129d43d023a09e439b875d11f621cc478884b0da24fa42d083db2ade2dfc83b811b04a51f9630f96288eb33f3c15c47419e6a30aa385ca0313ba2a2208ec11d27291a7647f92488d331254614466b862a0a3a32dc1230ca30804a1344dfa84241dc124811b2229091e5038914840f0b3c998411d823a2e6408e82470ca2081c94494790cb2179c3ad83e9175e45c436f8bc709be49a2328c11d1785091e08e8247177d0f5613083598bce1a04b45878b0cbe04d4a67411d8cb61d6c328835907aa196408e82070bce091c5d682790eba23bc478884b0e5646e483b87411526046c2a084890906120412283dd2ad25654ab5818124e21c948c887588cb70474aad4651840e091c98781372ba65c721eac359023a081c1238bad07aa270c13c875d11de31b45c28acf14dd0f5612d86d1166d0d6608e8207048e0d645c4937d1682046c2f38c972c8a128a1acd55b04b7099412d411d86b204745e4435984f2091c5d6875d040e04741ac83d511de419c5ac83450ca2494c2a08bdb0a8e28a45ef814f0b0a17ac80c95ec8ca3091c5d682790eba081c08e835907aa2d6447789c3144a2b3c5eb43d584ba096ca1e4359975a09e43ae88ef20ce21543ad8a272bc62f645f9865b0b0616141f5870b0bd6497436e878317f6137c3cc411d8eb609e41238bad0eba23bc42a820706b252d41f482d50bce1cac08e8a0d068a5b6449385af161a464453b411d823a1d6c123820706b252d41dd85e7175a09e43ae875b0ca219ac0a783d523ba1b1a335c65916ea1b44549848318d5194613c875d11de419c905814f0b0616142a085470bd61b4c9428c3087ab3c1cb698c11094504761238a6f07aa091c4e18279175a1d741038359296a04745c244df8f3e16ba08ec8f1109623bca10811d20ed0f561238c6c86cf0bcc17d8fcf2dad0d661038247175a09e43ae94b5171231c41ac814f14e10d662f388ef20ce23c442585832ba61942162c36727d1081e1ac8b95048e2eb413c875d040e28643ad83bb06b22aa447884df0da6212c5ab8bbf0cb20b145d085e5090619444748343068e28743348bad04f21d7447d887311f21fec478884b101a080435b8121084a0fac1b28173064e4f24124806103320ae40ba83d489bf1d6c1dd8bad04f21d7447c87fb11ee2344478884b17122ef450d8b93024259dc10083650fca05cc386868d04920c9c0308a0086b3081c50c8247175a09e43ae88f1109619ac1ac86d309be1a6434e86d515e11a76a6f937d1532092408d93a5143d1a663ad85af0bbe137c33582071432091c5d682790eba23c4425835904f21d743698699167e196450691f115251a663ae88ef20ce23c44258f1104021a642418b75029e1a7408d85830a824f1a34cc8f110963c445b3435997120d6434c94df26fa092408d93a50db62902335c75b0b5e177c5528247175a09e43ae88ef1432))) (q (ReplayFast.packedGroup 6 0xa3a09cc36d02723cccb09849b0f590db609881391e660ecc3d683df06da3f8485482550d8e2ac257cd60d2c412bae9ce853495cb1a3c57a4adf8b6a37da56dcee102da05ac7374ab7956e368a2aad47b0aaa00ba56ad7a52f4e3b02567d2b109e92b3601584909587179c2f4848a957b37046d14ab79e2e12ac7874ab18582286453e8e010f4e2aaa552d639073920ce5528a628f5b1eb44198aaf8bbe3942419c5af10661eb2555ca21088526e64dc8c2293b7584c4ed4aa58a4a290a551c83f29752a4e2f284fa9513177c8144a7f9f4a3e7c26e8e58940f1e945998a06876b0f7c1da87a5089929ce02b96fc9483015c2484a279e560d3c5034915922a3d42183c307061e0c347c247ad8f5a16b2512d1a52ab5288605e80c704490b961729558943f302c6048c0f1831286e01a8033000528661608e010889285e06c8212940f380c2224a038a36490a500c293249d27967e58f890d9a3f0a41fc83f13ca12bc2548de093cb37a42558f9e93c71e9c6d444df8aee11f426f4597845e2b54ba8453b8b2e14ea4eec5752575198e39086630cca276e969836e93834b546ca94f89373521c61349558a4a310a29dcc67192617f429d4597aafe165c29d491589563d3a433c36d06de0154802484780ae2db4015813c90670ed43d283df106520fe7d28de5095a3e6a419d45b1066477c2654833907e4cda3d6d1a50f3751c4aad4741a4e2583c9744051a74a5e4c24185e52c8a532c02893f12ece027405f80eb099a41421f7c54d07de11642e9437186e24fbc2628183005d1c1624a91032392580411b808100b211648bc46e786461e52371d3a509065d9c13693f08d3324745bb45618caa1584a904691a11a496ca22465b8c1a4de2328c48325411906bd9946689bf1eb41b743ef8a9a588c9f243e58da22e721dfc47f227d0d9e32e91fe865b26c492b8942859708041b942c5a8da5e64240813284df276c5104269826a04bc93842538e364fb20e1d1c910ce5802008c25300222f0a08ec0b304c20d9a008c25328f20474008825307b6070c12e8269172a1b4c50e8aa90e0e2e8c10086e1284e048c5d341c3823a0f6c13482610022094c5ca8b57143a2aa438381210ca1047608e825328f10476129801107b60474096825d04d22e540e18aa9143a2ed45df8ba704121ccc13741c39e6a09741ed91e91372070c24484812c265724b928704823b094c08e80b32511047613c801107b6094c3b188f1109604745ca8b57143a2aa45da8bbf02420824399942684b71b1c7aa411d849209843688aa316a652fc50b401184a651e408e825b058a04b4129827904ba1b9cae688f1113a4a2412e85a100222e9a162c25304b61d6c348928884b7094ca3c825304b62d5c50e951f174d096e12d85a10239096e3ad85b107b655bc13c825304b61d8c47c88cb04d20f542418b99143a2e8cb048bb484d3094c944425b972a094e08e82790e6e094c3ae88f110960b2c134825b058a2e2409683bf065a435493086110f3e144cb1f86530bc2132a196c3e504f21cdc3ae88f1113a316c19685410aca29c40918ae887cb152c2d0832c877f09e45388ae92cae32aa196c2790e6e1d7447d887311f2232c5308d7f08460fac3968c8d15d232ac846834d27fe17aca6c905b0f35096e13482cb04a61cdc1ed832d04ba096c62d8a710cb62ba212dc11d0b420cb412e83db04d20b2c12982790e6e1d7447c88cb14c20efc37081c31e6a1204244825b0d321c121dfc253059609a41968a61044e04b413c87370eba23ec439875b08460fac9fb93ff25b23f3c3638f4a865b09a412982790e6e1d74478884b17120b165388f1115d109a6129811d058a09a41d2955b04ca091462d82790e6e1d74478889d07c909a6162825304f21cdc3ae88f1109604745c483a518b6561c5384011877e09a40088fe3108d0b16196825d058a047412982790e6e1d74478889d17ca316c1f2c0111b2e046c48e8c80865b0b141ed82cb04a609e439b875d11f621cc478884b0eb60eec5c4942104920cb439480b306ce0c9cae385b12f223174ac38a72865b09e439b82530eba23c442582cb171223ec43984de858b52d42f3811d07b60b2c12982790e6e1d7447d887311e2212c3ad8b892c3241dc08d85a12ad24fa490982c50f510b2e1298bf884df048ca13425b956e279456d96091579094e39b811d04f2096c196812d0eba23c447788fb101a3f6c439826f04a60f9439b86d52b125ed42658a83059651d4100812328c24acc0ce85db2b650f96137837e84a7094c19682650dc609be13c87370eba23ec4398253065a099408e83db04de23c412d83e505aa23bc7ed889d025a1b4c165883317ca0fbc99b868105661c84aa68641009e046c423810926ae1d0448e8c85210e30c23a0c915210e4b1a1f7c11d04a60cb409682790e6e1d74478889d07ca0f6c12d826f11f621cc4198be511de3f6c16a82cb08d21d041f789152d8629da419c265289e3fe439084690c82046c2b58a4b0ca22b1a1f7c12d0e820fba137c3e5023a1cdc196812d04b62f941378ab114522f4c2f094750c122f7a3a0c3db04ca1ca49309191017e4e64aa682b320390f96129832d1d560f6c13281c3091212042bb9606865b096c129811d065a09e439b875d11e2212c41982790e6e1d74478884b0daa1b4c1f28afa865b) (q (ReplayFast.packedGroup 6 0x2cc4150844487030f641328729208e2dac87496b707020e2cb248fd1240d2dae3d383d916d6132a4acc35307ae5bd461c89592e3507de0fb93e496d70eb41f082fb224611322b0c4070ea2306a1f7c3e9067204721ecd30907b2132c00883ef0ac22a9e909978d06b212042448737059e3a9239bd56b0bce00bc2bb84368ac31cdc13282790ebe23c444e92cb2706099496592c716d611a42b0868087df132c1ec80110bba47dc1f4818508ce1a044fc83ef091a116c5534743999a1d0a5b5d2c7278a4e2a5aac6d319552d4e7f290031239299e0938ef529361d7234cc61916f115a609385692d310f663ad83d90d3216c2383c7a108061124813973924911a661ec801109960f8413282790e522be447f87070eba23c4425889d0d3241dc1b09499174d1a6634c8b6e87b30044265946b245e0ce40598ea51f9e0ae4132827916a62d541ec95dd14ce4c1c3698345157e59dc52143d9867202cc75283e10e5240ac3d085d920d60f625aaca9716ce2dec5af8a0d0ec6149410193b887b3100cb3c84490e9e0f625a9c72915112d1e88e91e4967f1df417d4b37845e4f22598d6b126552c363b188f1113a15ac9634af98f4e5ca23fbc1e30fed023e04794a48abb157411f4aab8c7656e420b93ec87b35ce43d08a892d1a409c1ec90590e9a1bfa508ca110319289611d92168e871f949a346518e861942204c7a1081259fa328d16313dd0146328805090bf177cb224607923a56221ecc7a1085e409c8058798869b041cb18426584ca0d3442f8a24875756e4806426587b209948fd860715f1099613283ab28c91b864f183b7a0e63cb2132c3b707b22aac13290870b61099613286e083f703343f2841903f52c2e19394ec95f30eac6d54adba8821bfa55ec0b900e12ac62e781f704b9095612a8c42955f14643c94aaba7d20eac8d2966e954b38d473a800295474d049a946e7851e38043734a2ba366117433343ab800e0eac303801093e7362c73f8db902d23b62419c83314650eaeaad826513e60eac80e4a278e9e16b250cce931d21272655283ce86e327241b84a078ffe05f24f9c007002127c64f9891d13e1278e100819c89ab13548e749bf87a6211c41e4959818e0b4c4234555841242121dbc9bf12b209942aa83b7000e00445fe8cad178a0fc453a8e29295224344398b432cde108421183270402125457649bfaf2e256600380110aaa0edca324915a5b24ad40fa83ce91a71b645a3486780225192423c3cd03e20f4a3d6c0cb051d1e6e2bb88468ea71d4c2d6475981ee483cacf83408ddf0fc464f46b595b62af46c946a1a3522942335ca2d145628c21b6cd9d06d9198ea6b84fa8aab4074132834d257a556a098cdc30261137e0f596e488eb032ca6443df98c2520c62d43b5802259ba1d9c73d0f0e434448443a9aed20bca1bad22f0eb10dbe161866b057d02d605a89fa86a30d4453a436d94861b5c53443698bc235ca1a8c6b514d10d3e06591f8869703bc17d42c5922a36ea148c0c701760d0212ed62d0b9d095623a8c5e827337a47aa816b1e0d02d636c8a68800f02d400383df0766278c6bd807100920dd205ac3b3016a407412e8244816b1e6c003872d1e663f8413292950e3a1c841a7935d00925bf42408680800f0f7c39680b5000e178c3d3877e800f04e43d68757016a0eccb60872d000e5af42d887a526c20ea415483b503764ed209cc0b52aa23ccc12a80b507660f7c61d825d067200b4b02813884ab556c8d280b50766556c16285b08273281c2d84131aef23152096c47108e62c5205ac12d2d7e04b4b5e87ad0eae0ecc1a580b5026204e41d183df0f4e001c226872d052e1684469864d154504e61ef87ad069616844334131825a02d43d383b30f5a0f7c39692b90eae0d2cb5e83df10ce0a441d1412d825a097409680b507660f7c4ac813104aa0dbc1a8834f0f4e0ecc3d685a507be0994ad6849b0271095605a813112b204b41ef83b30f4e1eb42d2826504aa0da409cc6c7143104c609883b32c6904c609680b504ca2abc09894c7091504c61d98959025a04e4154833704ca1004098413985520cdc1ef80b50766099402a87a70f5a111c10c85a1027a00ac2488131a97645dc41f412d816a0ecc3d68131067204b2098cf3307be0dd43d38369027104b61d980b5155e0f7c1ba8f2b0e421c743968a730d02556a05ac131234a0ecc098812d2ab60f7ca60825d28d631ec05a41318262181c09883df23f6556a1b4c72d04c601541b482550aaa1a3c35082c084c70b0c34d82b882730f7c51341318b6204b43d6854b07660f7c3968f3309be164c9d181310272098c84783692419098e1d983df1e561b841a786c715620cdc555413989360db2096c3b30f5a0f7c09c96bd06961d5c09685a326c2219ca24412d82720d2c3d687570e5a483437780072d7a09540969325026216c2096c3df23f65af43d695ab025a26fa09cc1390cc61eb41d987491e8a168c59982a904c60ed481384a1005604f4b1a49db9e063e5c1bc8f768cc70ecc80e41398b6204e479983df0766198c12a826313b6115c13282a90a6a2a8a331c66302720cdc79983b307be3cac555872115f21a043634aab9e560afc1a7828e8cc73ccc1d987ad07be126c2d8836d8cc647fc1a8834f180d04e62d883b32c6a0ecc1b6834f06d20ae409c8e011556) (ReplayFast.packedGroup 6 0x3f2e167949487170b3c1c54fc38f52484a722d5ef06a64c4a56dcadb29f138e67228f1f1c8a38e473b4f85aca200bc1368c529e971c7ca2e8fd29e6b17bc83e891c9e433c8495247dda89a026439487570fba49c41a992e50b013cce0f38e0e9e57472463d86629e4341ec48e4dc18eae3702770c7271dc13c3e60591c89dc31e747f5411986ae046276cd2d52dbe128c23085cc9d831e8c9cd4eab8e724b0a728c4c51ca13a8614e8c3a9d2743d4ae9867a84d35d141344e918ce609a21bfc37f17f139fe3a586bf29124ddc32e8727051645d422b97b287430d4c1d083ce9ceb1d2c2d183551b5209c4b6292869cdf11fc243960e9ca3156489f85db2c7617321a6c755069938d61ed8b189c07418c0d1456187c21582331c6630a6937de0018e9305ba3a82608c5fb1821370e3a5828b0d860e74afd81530d5616548a1815e9b170a2c1328d8b0d7a5b9c15f4dc186ae599221ec35307fa0f5c21e4db98bf6153a311d0910c463b524fcc5e7026a27e4b8e4d97867236aa12ed63904b92ac61458d972c722ac46d4c74b0e4e368e38f87232e1507deb1c81f7193d365e145950c9b170d5c0838c6e9aff0d4c1ed8e2b082259e227cd01909f213ea61dc7511875327e2ec8c9e898f1dd42634955992225546124cab84860ea20c3d711030d327e2a6825c98df0a2ca844c698ea21044b17434d869a542252ec3411ffe297208cc557023131761679720979730445074aaba09e1d44555447188e611c45e54c5180665b22626c01b004e1244b354c3f8cd2510a61ec5e12cd2182c0664c3b8822501a615c3fd280d0d560148355050658c2037d14700dd30a602684909837575c9544c198bd2025ca314c0b81360fa42f492c91816072a607d0192f550f4e0c083d2981300445fdc265151309e45fd872b16822a245cf8beb0bd22fec3b188f1181e306423e84851c9e1b445cf8beb0bd22fec3958b4101360f8c60481cd240a440c24a8237030200ba604c11b181130665cf8c0f17d62d04af791c90a1a525a607cbeb173e2d043b188f12592046c3688c0981362e248589374955f302403845178a2e2aba605c1092c912fee3ad8bfb0b61302607890a4980f598c1384bfb973e2fac2f48b410136087c1f1964b28d52fae33493e8973f2e7c0084ba3a8ea28325cfc27904ca1b445cf8ba317d62fec2f2872b205619a49454bfb971219a4a1c94f718b52fae5f58b9f11a62e8c3d0872b0bca4bc25f5cbeb0db22fce5928a6715052fae36c8afa973f1b441328b89222223c44258b9e97c32a5c5bb8b6f16f62474723819125492e8e334826517452f66015818c9747539436b8a470492537c5d14bd780aa46b409d4bd18516199a5dec12706ca19c48494bad90ae212c3369420948f0d649f44a3f86722c5a518ca3f148e11bc518466baf5a19aa5d0c3ad05163e2cafa97cc973f29c45748b9d9e222f0a5c8c33f066e3abc0664b55824a573a33fc3e9219d199600f867e871719941c54437805210da5a9c265234d2c1e1888b06814b01040524aad8bca2ab233fc0250cfd2c3639d90e6847b46ac11e4707a1223b543a883e12f122a448ce82cd066a1c1c17d4aa7860a1eea233c32508910f661f1933a86b34dec17cc3d90702119c55382f909962c341f491eb24260d64244848107d229241678736954f0be4233838107b22c342f38aa704892c363ad85b105f30be423385e30f3e5c7c2654af98f3e1e4c91592be85f30f6423382f90702178c2658aa78e520d4c8a8926706b2122424087370cc20b3cb2c4a6186a648e41e7445d81ae43b217cc27905f20994637875f11e2227496592c724164cd4521959b14650be62338d9709960f741ec87570bc609e43b188f1113a22cc22e8a6105f232ac6228c8516a63182530c5e314c10be6340865f0cc20e0413c876311e22274233915107b2178c553811b05f245e41f5885d07be26e4586891d08de30c217cc68307ba025443182f905f60f241598af8954f0f7435481cf03020254938445d88ce178cb8f83dd07b20d4c394845d240e59ec04a864f039d2986327971e88cf119c530969c88cf132c2338b910e52489a530c2790ec623e44658b910b420e0413284cb259630f453083db0e664bf461b8bcf14860814090942688cf119c1c0827917221ca45538c45187a132c3ad87a90ec623bc7ed8b550bb2499a5aacc3f0dbe30dc9b28c30954f119c1c082790ec623e44658a618da6308c6468a6117c1119e2338c4508ce2e442d08c3d187e196436f920b22e2300a233cb5517220e0413c876311e223bc833880d0b42177c26586d317f22ba4905910b19022a9c340968b08ce046c0ba89e314e12a9e2a683db0bbe12242408aa707520f245054b9387b61044540901a9723099413c8b7da58e4b2c53392fc96e30afc18a8ffe84d31c7c134971c93931d5c4e44b6b891212043a04381aaea0e0257cc6810d060a740a94aa7aefe5b6c2e7438b86aa41e21c0c38107162a9c265438b87020f6426583e105f60ff41d6844b0886448c41c968a87030f641c083e309960bec1d683fd0886069c61c438187021d6c1c585a892b357d4be6839c87170e041ec83d707fa30e45be82fb075a110c073843887030f641c083ad21d10e061c083d90e521a0c34087210e3219841c546098bae18221c5c7a707ae0ff43ee895915f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x309ca5d87292f220e0c61387dd15720e841328b5f184a09248798b992356304c1ee8a49046e2c640c0817506a652ec4c68c1723c2303413385bb8e5256421c0c383184e52ec39483a104ca2d7c3ee8ab9184a1e841f18fe9070209246f08383184e1f7455c898d2c390e0ea5d838317921f7455c872920aa16ec3ee8ab904c209122ddc3a1184a0e0c5e4911111ee2344478889d0e621e042dd86550cba30844dc868a8b770e846128359000e2d7c9468681180a11a42b5812514650e0e1d08c250fba2ae44c685bb29762c4c1f583f117320d4c1ee9381079a5a7c0c0817f07060d645c395b0980749c4ac59178970f0b3416795852b72070a1c1c7dd15720fac1f88b9906a65a7c0c0938118260f741e68729074230944c682372b6209b493893eb07063032589d4bb0742309442e8c230742309436e841d290e442400845bb874210743c087a9182e309488888fb10e623c442587dd157252ec1328b5f1626300c1af83650e1e0d0c08d83dd170e16ec6094c03874230943ee8ab90492323c1ac4b13883a0e840088c248fbb370c1d08c250fba291c60186d70db630741308b128fbb0e8461287dd180a299c1d08c250fba09f46e38b988fbb0e846128279031e5bec60e87dd07d6179439483a1184a56c4028811b270a2e643b188f106a6499c995880d02ea28cc4f1925117921e9c60b47ddadf630740c783a1184a2634ad882791c8a014408d9385173228cc35b8bc9075a1f746bb4e458742309413c8a67180937868798b989b8f301409383a126fa30921d0d4bb074228ca3b5c7471fa10e866e18de1184e3ae460b8dc7087a2f2410483a107d641fc4358fdb220e3034722865d184226e46e643a19d72305c6e3843d179208241a9835d0ed6378461383a1180a04947908c132d4204fc799c2271d010e863a5939b0eee168c1d04dc79d72305c6f08c2717323ccc6e383f117921e942d18c0d1c165aa455c4dc7868a378461396a51b8d3cce5cc8de1184e3ae460b876b180a04948348c0d0e923b645e486c51e893b9e39e837b2bfa420276cc34507e24b3a75cc7a30b4e30143b585a5181a37846138eb927362e6275cc125068a053cb6787f910ae05bc77d929303fa0facb818bc89ceb0824afb476b87621daa722c3531bc2309c393953d25ca301460981251e411dae6f08c2717321dac7228c0d14660ee42d289b9179244c460b4e458ed637846138b9904ca2d7c519814f07722f2494987c1121a26e4a54476b8d7e1dac9bb4a018cba1afc3a38a008ed709243a386bf0cba09945af948908d2115c50085a314661dac6024de19b861d146f09685179137867228c051bc22e641a287450f3a28cc7109587024a305c42485a510aa303477d85432b2e5442722cde117321e7451985a70b46305c6068e0b02aa2ae2710c12524de36fe425889d1b7d37866d794ba9b8f168c6064dc384ca2d7a5dec89d10962ef26dfc3610e1e54926d7c79d27352ce61d88b389b5335c482793e701992af600d8abc987709b45054be784da09640174a1b81fa4eba1b9ca1b00cd0b2e0e781cb02125b9a146c37304060b2c5f34207a2660a341034bdda1d65c725e5cde31bce16d46d74b3ba0325c54ae984f4959b026c70d854d0dc65d9c59d4ab18f4e3bfa528c6931b29287e28084d111d9239e43a93da908b07ac0f694b88e074c84b08946f0e0518aeaa7862a894f483425347f3839e3ccc0e6479b803a2b321cbd321292d0e4e18b907086db3a246df81691dbd0d5e25284a3017e2102162c6c7000a3d52143cc11094507de14381f718750a1e0fb85af0b561d2c14388911b861b0c3ba8ab1058a0d34390930b249e12648aa42c591221ddc3ba86c31b5215e4ab38e75179600ac1ab8e692a1258e460f82c12ba245ec8bf80bf2af50a1e0fb85af1b5243d4a954283a5aa36543c941f7851616bcaad89c10b5e1d2c14187710eee3d3c14582830b560a1c29a8d7703ee0b1470a8571107e08f47d542c58b5e16ac3a587710eee1dd49f98ff90a9a08f20fbc5af0b561d2c29a8d770e4e0b142fd879b107e28cc1b681f707263d1c5074393844e04e4161833b013e239c4e58ee702d6371c3378de086db089c3108f53143e272c7d48f9d26a219bc0838a0f1ed10b1611382c503ee0db2162c5351fc23ae2141c5ab1aee0a2c14382a31c8a3b6414181351fa608f41418d77051616bc14382a3053a0a5c7228ed9025e04d4017818f0a6a0b543a587270c4229448028e150df63eac16287f3241a0e5c1c98e231c424d4420f88450f062f72802c3e910720bea76cc5ab07d2179c9f98ed91ff31884528853b269d3916151828b1c8a17ec2514f478a9a3fe2722c5ab044e16bc39396df25aa128c1cb91a91b3a2942143c287050635dc7228f469e9f0a6c14a967c9c8b16ac2d7874b0e4e3d3c09a812f1c2a39140174f4f8b5619fc2a784852af13d1e2d58db90516128a75cc2270c423d4c50f8de71d7205b451948e79e8e38fc7a788e71ea1400e3bb877500d607340f396e49ea714ec7a94fff8a2653e2528c6210a6a20cc5288fa29ff30d5c82f49598ea2101c4ac8ed485f30be47f2c4830d053f8e9d282f89fbb5ad467d4da38e36368a71dc7751c7535de21e85ad1aee3f727f0d5d3107d3f7621e85ae9f57188437d89b9143e3eaa7eac071279e5c5a7e8c6bf0ee1) (ReplayFast.packedGroup 6 0x13dc228847704ca157c011801b12c205040928e9a8863372c26e80d7069a3d2412892f70979075e00b8dcb1c9221fc3f04045802e372c7b78e4903ae13743ea889311ba4e5c02282d505b23d947be90f91ed90c7e18f82d28097407c25140179c9210c400d8021009601247b28e9b0fb63dec33784dd007e0d347a4800f2ba20944294882510fa11e400b847a8a53137406b834d1e921f5444991c10a52063c0ca862d0a563c8a5a3d4251dd51f6e26e82b51ede4e5c3ed8899008a4f647be4431801e01c2128c5050a063df46d98f78802f005c0928250869b003c1a68dcb08623bac0b396811d3529ce26e8dd688634ca41a68dcb001e10c45394ae5801e29ceb7091291ef23a6c00793cf1ee6010c791819122f601c4724802101a62e1c7ba91291a5616540af81610192368c2644431869a372c0079680869b07f4030816d1c0a3a6c08384310b2a48040af834d0192129247ec265027d23965c38f7491b3133c52348bba0323dd23f0c7cf2385170e390871d0aee29ca218c06103fa05b474d8e05020e0d4c90043f985ce0b4a194c05b03b2140c3f087c922790b1e7b883c51ed9083608885952849003e007838083af1f248e1400f83ae3ddc05f8d2b001e3dec25784a91b963dcc07780e501da115c92194111ede39247a484a10af616542c48f790c5e0764775805d041a0c0c18282ff1ee23df47b683c5243108360eb8f770a0601d406787bb2b1e133c26985b320723dd2007c1d71eee02fc10686a314a21a4c2bd85950b1a30849588eeb1ef203bc07280ed1ca6392c02e8f6f1c923d2419487d11176003c16382ff0f0245f47b6420d83ae3ddc06780bf1a563df42188f790b863dcc312845724861a14572857b0b2a3bac02e81e3041a0fe47b780e901e639247a48e050c5e239474d805711b123960cb90c72d0d236605c956a87f302e41fc8e4900a655aa1fcc1d71eee3df47bc81e300ba14140678075160e3dc41e283f91ed908360eb8f770a0a033c07780e501da3dbc7248f49060a01d4871820c8b8710c47bc81d71eee141406784ab1b9603bc07280ed1ede39247a484dd065218bcae0443183ae3ddc28280cf017e02eca0897370b1a3dcc7ba849f095601ec268802b0042372c80380ef01ca45a47a48f6f1c923bac194830500ba0754871420d809a0ca426784d31eea1164106848d0aee3a6a194d397055e3d92106cc25276219e47b241d781d603c47248dcb11b247942e18f7d01e203dc1068f7503ae3de42c68a510581083607b80f10b863df422f93d90581075e07a8f490b863df40eb80cf01ee3dbc0758e4901e2372c46c87cb103a1f1402d843106060bfc7b88f6d065208340c983c91e450ca607b8f6f11b203c46e580eb1c920ca426c8b4683af07640eb81d51ef23dc477585912445170e4728f7918463dcc07b8f6f060a03c46e5805b01d6392401980f51e92163446c90191eea142426b88fd1e46170c8f248e581ee3dbc18280f11b9603ac724803300ea03d47a480cf0a16076489b88d981e203d405f80bb11ca38122e1c7c70fa61f146118f7301ee3dbc18280f11b96016c0758e49006601d407a8f49019e170c54788cd1ee207547758c2b09ae3dd4b56818f11b2309a615c08b05b2309e1e48f6c8b8714242e18f74984b123c5b684cf27563a6a611c0f71ede0c140788dcb01d63924019807501ea3d2406793dd282216547bc8e050a16076489b4c219b963ddc25586251ee53076678877e982f1c9c3ce931a96730fac59c4b5d8e523fa2566c26106b12ad64228228945b0924b0a47539fda5ecc629470b8e8e1d4a297c70b145a2ad40908b5c899b0f6c3948261159a1a0c2668487289e1c847f29651030602cc16a86690efe3bfc63d84ed00e214bc9cd85b08a5f099409f82271d1623fc297828d851a49fa297ce7b1d1239f46c38e8d095e14ba266c3e106721332566c6c507b63bfc8ef85b0899b1dfc27982fa83075034566818325920fa4b6e810900fe1ca42668be708fe57bc1e59312899b060c96483e92dba042403f8c172b0a49c42664c1787d2060c0c296dc959b50341f481832dba01fc96481090e32517c13084cd8d0211fc0e1c2cf005d060e0c1872907d2193c7f44183a95e17a47279321182e060c77081c3099a2b342d841c3813617a4016802b004211fc0e18bc10cc5060ea57872903061ea498d4183a95e4c8460b86c51fda060a60bd60101ea305a0c1c5e91c9e3074a5793210306133260ec6c51f09060ea579321013617a41f487290306156caf481cd2be6427c0f6810b0e92472470787250cee125260bc53d2c012c2e1028873102a1094585948a9827048478882031c05301606c91b09807282460489e8979317d48649220973309945c44b8788a2135c43495a701112d7e2bb9648962746e45c44ab98ade124250ccdf714312a2600f970e94671d6c13e8bfb077527265e28a89177126e62d98620931b03fc45ec5b5117910ae3d3877d0856194a379c3110a16453c3c186f28fbb0ff41eb8353139230aa1c7c0fd071d0fbe2e2862086eb02cc752944d067209841f783748cab0f8c39487a11fd10e861248e0c870707e4976438187020e8413c8c2487030e041c18c2729761f7455c83a1184a263432a835900220f748438411163229248d581812b0a300c16782448cab1f7455c83dd0706)) (q (ReplayFast.packedGroup 6 0x3de409f850303763dcc02b914904d64752086c1c11eee0b54007801702665a046e5809f1c9200cc316850108ba06ec2578f731ef6015c2bb834d021a45220e0c0171a5619143259266813f003c00b81332d02372c0048d2b2a16027c0e08f65006e09747bb864d0c7613949ce8f491ef23dd417782eb01b20764283807b1ede3db417f913684bb005c0078133013e1784290825d0b4215dc7fe425d802e003c099809f0bc2542cb408dcb04ba3dcc0dd85031ef218f41cc813e84bb0704099804f08ae0d3424880fb020e04247758f2305da04349fc41c1802e003c099809f0bc2542cb408dcb001234ac56282e905e207048dd8f6f1eda4e747bc864f2e4e3ddc2818f4903760ca47b984af0aee29347bd41c18c7218f48dd41bb8266005c316800908625d1c8a388ec8267005c3168009001e063c0998e49036e06b47a48f2303a609747b981c11eee0384107881b0f925d1c0dd41c1826639240e0847a84bb04cc72481c1002e11e4007825d07cf4f3c6e5425d826639240db8f49035a3c8c0e980170c5a00240c78f7701c2083c40d87c9227a04cc72481b71e9206b479181d3002e18b4004818f1eee0384107881d095e3dec2bb8a4d04b904ce2368f7307ce3c8c03f810908ae2db40998b5e88f7005c23ccd2b27390f9e23d8f4908f2372c01980d108da3dcc04280170bc6063c316800902ea447c0e5881907ce1f4c04484cf1c0d11ee23c846d1ee6015c0c78017034a3c8c23d8eeb0b2a5a2223dc64d08f63ddc6e5803301a21f446bc80891eea133c22c92d1203111ee3ff8d9888f311b47b98477801e4f3a236c47701ae03442368f7688ef005c00784791dd65a0401f818f0c5a00240078dcb23da3ddc3268f4908ee369a23cc03f002e063c3168009001e041c8948f792d02372c8f68f770c9a3d240ec820f08ef20643e98089099e3602236d7a11b9501be070800900dd110691d839a8863003c26784dd013e392200bc0171ee600347bb81bd837a0e02197c4cf237908a64198f76802f015c00b8d2b229208a4791832f069a03ec08581071dd60bb432e947b2bf21d1c2d442ed83b6115c00492b1094658ac7ba857b1ef20e6c2da912c821b043408584571a5619cc80f82ed2bf10d361328142865f005c02b914908ae12340c1824485db164c251425d8f960364004913b1ec908a600b8057229201fc084927108ae123411485e9035a1904bb7422980ae452413293be83bf29a43578a74802f00347bb8017001a3ddc2bb8f73037a157c004800f2d02372c01c97470f8e21dcb7d847a837b003c25581bbad02372a00bc57709b63dca006c00f1fe900261a68f49001e00247bb864d002e063c1a68f4900123ddc32681bd034a06e40dd8f2304523dcc0068e4903be372c01980d100123ddc00790010a7a3de428688e4845319342bb85b125760e5a0dec34d1e9200247bb864d03be372c74d81691dd647640de83e303be372c74d81691dd600340048f77045207343ee92d8845313b429a41bd869a3d240048f771a5619340de41df80123ddc1a681dd9e92003c695917f2f42193402581bd837a4e7c2d841bd8c9a0e5c29a87a52635012e3268017a6e60892006c0091eee0d347a481dd03be025c00690131b9500360048f7703be13947ba84cf037a0d347a481dd034e3c8c0db8e9b01fe06fc0c78d2b02d23bac8ec804b002e4ed49028f791ee23dbc28385b50606036c00641df837a002429a8f76837b0d347a481dd037a00247bb8d2b0c9107760048f77069a3d2400787e322f6372c02d80091eee465c7b9834d1e9207440f381ed03d607a47918f791ee23bac03b81691d360bb441c8f6f099e139406d83031eea114428387df10d1005e0f491290b2235f40898959002d012e1a68f49001e07a411481df03ba3de47b891290b2235f42038113002f09743104009801245ec0048521069a3d240078d2b1b96005c0258e9b107206dc8579187065e117c80c84eb0a2a4f340f38dda865f013c0db8839248e13d42ba88e3158a4752025cdcb002e3dcc1a68f4902d23bac0f48595041a5094015804a83af3724160404b9a56058c6d184ab09464b7ca5d401780120d347a4800f1a56005c74d81691dd607a42ca820d02c6368cae9901f1ef601162578380802f115c41c81b7215e13cc9e680c9248615dc2e18a410b1204fc8108efc801334ac00b8f7300123bac02280c10192012c6e581691d36015c2bb84572486290481284a10b12197441495f916bd012e1a68f49002e464c7b94045802e3dcc02280091dd60d347a4800f1a564f3c6e581691d36012c111846d1c1d012e695800f069a3d2400b8f73008a00240258eeb279e372c0b48e9b03ae15dc19784bf11f90cbe022834d1e9211040048eeb1a56003c00b8f7300964f3c6e581691d36075c966822483af0c5c219841b04465754707404b873a003c1a68f490866088c1ee8e0f0bc634ac8cf4009869a3d242ca96891d363924b1c8f23032a07a40af80fb002e3dcc8e290191ef200247ba4045802e3dcc1a68f492326005c7b982c1057219e402c8dcb04ca0d347a48d2b1c2a3a6c0b48eeb08ae08342ca8ab90095005e72480d7001e137400b84ab0952372c7bd82af00e20ad47b280211ede0b749cb93d90fb23df43dc8305065d005e72484dd007e11a42908017008a075c21880831eea) (q (ReplayFast.packedGroup 6 0x3dd4114850703b201ec004800f1a5603f485e825d219a063c724857b1fde0084057d2670139029e0d990de81034ea48d740198102372c00c800f0af621047f74081803215ec0238f731a5602042568f7b0a1e129434986971efa2a6c188830b058d020602380190af6029c00b8e9b1ee6010c004800f00d21f2c40e850f1fde118404081c129d2063c132852e810314dc2a785aa8033011c7b980d31dd600646e582fd001e143c2ca8fef094a303401384ad23e63dec7b8869306223df200cc0d31dd6005c74d801901fe3c8c0f783988033034c77581931ede0a9c7b280af014e011c7b9822903b2012c7ba80171d36002400780811eda0c2418582311ee23df400c918f1c2e207403f807d0c5a38b4107408181a63bac0c98f6f05fa02040cb8f7d06223dc40fa9176832f012c7ba82290a0e005c74d827f1c2e07bc3168f23032222f20c9c00f06060bfc1828f711eda3df4040918e81a702bc17e804b1eea011c7b98451002e3a6c021822903b201ec00480fd2d0e46fc0698dcb04d639240cb81931edd065e11682a71eca08c41fc8f6c8327012c7ba800f06060bfc1828f711eda3df40c985130c5a14f2069d0230f9606f2023c2eb1dd6005c74d83e72d0e1fc440d81970012011c0538da70c5a012c7ba826b1c9213bc29a404784520bac77583e7002e3a6c07e804b1eea141c0ec807b001234ac86680d301b239246e5804709de389c57543e78af64f72175c04b1eea08a428381d900f6005c74d800922fe372c01a80d905d63c8c0f79137073301fc00782fd019a144c7be83110616309c7b842eb9b96005c74d804b1eea3cc41144197802e3a6c0c78197232e392212ec4d71e5d08a60378f7883773de400792a28267005c74d8197002901be007801725461634a08851b093e118403794e9013d01be2c6851b093e118496b804b026601bca02969b0c4104ce2c685ae80df1dd4099404b80de39240258f49002e3a6c0cb80150a1a06ec12e406f80de13947bb82291ee6002480c83990f8a5d1c128d17b1b9501beb9b804b1e9209747bb80e104523dcc0048f7903b218bc128820f031e48bc6e584ab00de23aa128c81707324062025c00f00963924128850d09ca4eda128cf7705d640620ebc0c71eee372c06e805b001e075c7b881e1058209448b597d91ed903ee00b8e9b01f603f45a342eb84523dcc00483990f8a5d1c1758dca87331fb42c683291ef10bae025917b1c91012e02580d707323dda025c00f20321654775858d1ef214542bd82291ee6005c74d82eb031e06540258f231eee137428182ec85d7005480c80171d3608a47b98043111a16342678f79011248ec194422984520bac7244229845240621ccc00f07323d2406c80d31b9642ec72443998a2a1934a4b408781a24daa01dc2dd060a021a00acf7701ae005c74d803b00120e646e580151eea4bd46bc4015802a0bae1759018873311dc00a434d8a4a0e0200acf7700123dcc8f691c11b961f4443a801509523dec1a68a5120323df47ba86c923cd00567bb8f73001247b46e580171d3600542af834d013e16aa00ad1c10faa1fac06b803b14e60054094434d81ae005c74d803b001216342ca8f791dd60ca407e87ef0fa61fa48e0808902523dcc267855f009a46d2194c0171d3600242bd85952ec23baa0e0c64d03823d22114c4e900a6116400492d12e0208a2175c57b002e3a6c004800f05d65cdc2ca8f791dd6078cb1990230f96471c1f342ebae6e003c7bc8329279e0baa194c5152032003c19490390b660d3418d8f76869b15ec00b8e9b0012003c28185951dd61fdc293862f0a4a0bb47a48e49034e4902194d0190af6145426784e309d23ddc72480d70a060bb4178c5951dd50bb603a80171d36002400780fd03c64334b1982fd0fde50543e993ab1e910bae6e59737203215ec00b8e9b006a002479182eb099e138c2748f770b2a392406b8eeb032a110404442eba562116480c800f20724d5c9f291bd091a122c7bb80592dd20d644aa426b802e3a6cb4387ef0fa613649d541bb802e3a6c00784e5037639243eb80d3032e20740e0853c84bb1434007853883830024316863b041e07647bc41bd802e4c6474d41bb802e3a6c26784e5275639220c9c00f0102403c7bc80171d36002477285131e9243f406f81d91e4606442da820f2dee46ba09ec5b5263d027e007809f279e3ddc04f845720323dd40868dcb01ba005c74d80350c5a0024804915b1125043626784d3091a014c724409f9ee618b47bb809f0c7e193c7bc8503021a372c2d6835702671d1c61a410d80125d1c02a87cf1eea2264bd888ec813f3dcc3168f7700123d2404f8dcb00aa22ea04fc0172032027c775932915c9027e7b98f771eea134428080e10c5a005c74d800903aa473c7249209031e369c40f88990a590156ba39147143d00ce09f813d00aa407200bc133002e34ac04f80331ee6015c2bb8457069a4524b3d810b0bc213e4bb7865d28f500ce086800f002e5a046e5809f1c9200cc068862d001206f47bb864d0c763d247bc81d903763dd4283845109ae064c791825d142e09ac0e0888884d710747ba8133097616cc41e81f11ee2107c1488f6e84bb002440d81c18f9247920c9c193170d06ee00b81332032168447e410d821a3dd40e08f77001e005c09996811b964064b9b83db0b42) (ReplayFast.packedGroup 6 0x4f94a65409f96b216849318a970ebe23c44068b89002246e42f2896f0dc6046c50689e30d6e05d41f5932c810314841df406992d625b43c0879f0f422dec5ac809f06ee09f43b188f911f6232c4398069152e0814846897d0c6e10940f283030a06038c8974069810201a4050cb89285a060c8dc40698f3e2dbc3d08b5916f625ac4b68a97040a02845ba87351dc63f642a19113224223c447788f911f617cc2fb889d20ce232c4398565271a108c0718303016e0044811837700d102863c087750f421e7c5bd80a1152e2d642a982790ec623c447c880d119623fc34840a196b22a5c102896b12da2ddc008837704fa1d8c4be88f911f6232c439938d211a109428180e30be20c0c897409f8f420042040c79d17160204a6693a716fd02063ce8b8b0f3e2dec3d08b59141a08243b188f9119618dc29088fb10e6268c21283eb064e2e2438291b880df08144be876307d64b7447c406d809e04240d6813a80d3286c2c14055805a0084138404babb62e2a021d4892dd201648da401983d65caa00ac217001f1834971832527d9003605e83192eb9002600a8dcb001a3d2400780191ee600242558f77002f143c8a0400980de3de402180171d3600546e58035001201b4194404380963ddc021800d1e92003c8a0404b80963dd400c8f7308a200546e5800901ba12ac26896fb26c5010e00c8f73002a372c0258f750012143c28d8f771ef212acba38055181a1f142f688e68033115c00c857b093e146c7bc93dd1eee462cae980151b9600347a4804b1eea002469580fb00860834b1c96431b463c8c80f85d50b6a3dec2578a2e8087146c7bc857b27ba3ddc27f86851dd6010c00a8dcb01ba3df40258f7500f63db483a830b262a230437840438a363de477581e3002a372c06e8f7d00b6012c7ba807b00861f143e487ff10f23dc41e494291e45010e00a8dcb01ba005c74d80350012019a00cc0171d3600546e580350012010c7bb80dd003250447bc91390651006603480192ba61b0c2d740698086006422b8d2b00d20204ae9809f093e1a5c34784850ade0314986408180d2010c025900d002e168403485e10c5a012c7ba80190d463df4284800d1e923a6c6958053229202040c7921b034e190c791898d1ef102060068f492a320f6c327926880d301a400c86a31efa002452a86a30b42169486a849d149a122c1ac8e2880d3010c7bb801908ae012c7ba849f0b4216940868a4d09160d646214043801e143c29c8d2b001e010c72493dd0a1e012c7ba80190d463df4284800d1e92005c74d84cf09da01a477591c50b363de42e6853d0c5a19240408f230352527a040c0ff032a22f2034c00f00863924287804b1eea00643518f7d0a1206ec00a8dcb01a2005c74d80350012078c17696331e461fbc0ca9748803300546e5800d1e92012c7ba80171d36003c00c8f770a1e4f748fa8eeb0086392406892a3111a3de4267850703c60ca417687ef1e461ed409e404389de360200ccf7b002a372c2578c0d05e2002400a8dcb1ef612bc00b8e9b006a037403487c50fda1f242908f13001a3d2400796330736078c7918f790a36075ca0a4015803200347a4804b002e3a6c004800f2326401c8bd801d1c92589c27b8265002a28140c78195024e3c8c51b81e728a63ba47ea401983ba003611481d9001a3ddc317800901c204cc72480191ee6003c02184cf2482063c107881b0fe2014c05083e900fa07f40258f75002e3a6c22b810d091e179c93486a901023bacb43857b0166574a040c10f2ad61cdc5f38fca808700340998e490086016c1284043845200347bb862f01c2012c7ba850703b201ec3dd80191ee6010c77580a71efa0c140408f6e814f115c023c5952315010e02180471edd020617e800d0266392400c8f7300a6003c695831106163dc47b68dcf05ce13cc21a8340808f005c74d80fd00323dcc00681331c9208a47bb862f01c2012c7ba850703b200242968893112e22543f888c1103a5a1c0a8820f042615ec1bb818f083a0fb492195d327a23dc428e84750d0a3df483a87810dd9010e00b8e9b00323dcc114800d1eee18bc070804b1eea141c0ec807b154e3df429688930fe25a1c2bd96f2803300340998e4904523ddc317804b1eea002402a8250801b011c7b9822903b2012c7ba80171d36002400680810032392426b93ab09aa1f542f687f12d0e3bac287832903de474200cc00d0032012c7ba82290a0e076403d800f1a56010c2ca83291dd6408c02e80b701b242ec6e54081801a012c7ba80471ee6114400b8e9b0452141c0408e4900963dd428380171d3600240078d2b008615ec2ca83291dd61fbc3fb88870c5a0cbc25d408188a2135c9d595a70975010e7f780210a1e360427893bd0eee06cc057400d801a012c7ba80471ee6114411480171d363c8c2da91af101220c443484d708de39246c28250801b005c74d80471ee6010c114804b1eea00240068f2301fe06442da8081025100360238f73045207640258f75002e3a6c0048d2b001a18b426a8e4901a6036406f8dcb1ede4e7417780a681a7002400b8e9b00963dd411481d9008e3dcc006862d09aa39240698eeb22f61914316801900963dd4114850703b217ac03d80091b96016c602818f293e48542e685591fdd034e00686450c9618b400c80171d36011c7b980430096)))) (q (q (ReplayFast.packedGroup 6 0x14c17d447b80be5bfa069c9d901a62a740928a8488f3154c7eb44778946129401687ac88db304424f445d84ca0e0465186b1170229ac0908ae2844348cc11085b70ca1077e0ef8a6e87270c641c9445b908a436a019c109034a00ca228c8452dc9110676e8dbd02d23a120dac3e9036910e61c48bf52b5d094e12981a72c7d0eee13283ba886f11bc1c0443187620994206c5a303ed0ffe451871087f33bbc83b425383ce094a1f6c45b1571023e1f4808e838704440e143e783b65c2212ed79304b90f360148664878301a45c543bf804610da1b8c5db06e10ed60909250875f5a94387910c87330d941248b0a870b09f43b1432f8492046ca338fe2865309842668358864709f4888431b875a4962188ca67189d0c2e1d7856086131e743a28d7e85e30ec473f42ef8eee1dd452e40e786720f8461c83fd075a1114221946b0f4e039c0d3843885db2adc0b482eb9d9a12ac76241898312024c261971085c305a46f442c78ede3ada12ec5e50dc500563b58a0126ed003e3cf860d001e221417080150e564f941e08fe6802b00543f3860d0f3e53ac0084015802a097413282eb13d21f9c12e800f0c1a1e7c44282e12daa0b1c132916d07820eec6748fe685d709742a985ac85c309743f3916d07690056163800f1ae21d344b2801526890b1e132800f0cb60b1c8a6813f0e56153490c42c785c20974007958d239a0b1c2a685ac85c3175c3068265235217440c2813e858f0994007865b0df218343cf888512ca5b540f895b92b860b1a12ec00f1ae21d348a685a50e4e2a6a115c8ff1431003e306800f045659c412e8ada8597175c6b941af95ce1ac4570400fa2da003c1658323045659c412e86fe801f09943f383bb059606bc115967112ca18342eb800f0d8e4ab4170885f23524a8413f84e322fe487c15c400f859608acb38825d2422003a170c0bb255a46a418d92a0801f09943f383bb059608acb38825d12ca09fc00796530199003e0d7822b2ce218342eb800f0e361734aa394e925590b2e30685d721aa4b8c38d96df0b99097630685d70a1a144c93541af845659c4306879f059614c412e871b0e265b549ce81af07821e620d7c22b2ce20b2c2eb860d0a62097438d85cd2a8e2b6c1328965155606bcbd087e7245a1bfc19192ad0776081c15c42cb835e08acb3882cb25c6144c12e42cbace218342eb871b0b9a0994163c5fb29dd097600786ff25c506be3cf85d704ba1c6cb6a81af28e50976115800f0c1a2be2115c9650c1a1e7c2eb822b04ba08740d296d50ba21c6c0078517002909762eb860d04ba1c6c2e6874f2dbd09763f3800f25c658fc37f422d84fa012c116825d194509ae4fe8afd024a2c9a12ec12503bd08b613e8c5e845745b4115822d0c1a52e43f38866845b08ac116860d04ba02f405f80ed15b61f9c13283bb0d8e29f212ec1eb0fce2594306826b04ba02c2135c1eb0fce0b1a116c7e712ca03cc11681eb1b9209ac163d2e30f1e088a135c1eb0fce183412ec5192832088a116c0f30c1a1e7c2eb93ed0f321c6c18c85cd0a3208b2115c7290c1a1e7c2eb822b0ba2173438d879707825ca2129c1a70d3908ae11587e725c61c6cb6a825d04a6554c950425d830a58fa129c60d045653e42eb92ac8457146411586fe84a309bc543422d92ca1834a0a80b104a65b52115c0bd001e1c6cb6a87e7018e0614111422985c2068a110cef313dd084e9468358841f43cc506420d8f424cfa103c54d0b9e4a84a9794bc83df1d1451341dd8d0619ec32f97b283af405cb88801083870e140b041c1ac6e19f20dec353166106ee39c93488367100499e419781d20af20cac7291c21064e3bf8717079906261ed92450e46410c9f1415187b60becaa18099038505161108219081235c4066413d83d62884b958a7c826709945ab412993d236b2086c4a91b1d034e09181211699027e8bd82ca80df060c5664069971201a402880d304f2027ca16876311e223e444e88b3119601bc8dc80a117c22e343d084cc80df014406982790ec623c4459806916f62dbc04f8b770a8a2d9c25c915711422e32034c0d300a209e43b188f9119623c4459889d00222d645bd809f13da028454b8be1171a1d44034806e81a701445b7809f16ee46e41ed80d3171a1cc44f680a117462a5a069d42d0e5240dc4f6409fa85a02bc04f8358815f09e45c485db285a1ca40288b6f12de02bcb7a92f116f601a45c6911111de1b547ed8afb01f62d5c0948b7501a606249aa40d3a4ca0f5c39485db2dea034c087810d028a033419a85eb0126420417d83eb187504a688888ad11f1043e1eb82cd07fe0f42069c18b07ae1ca42ed96f501a604345058be7086a0f24179410d8bb611fc1df84c51ca2386c914956281f71ca42ed96f506a630e454883fd0316062416780d3141616ec23f8e5081a709b404c946a815f50b45c485db0e521d6c4b780112372499c03487a9171a02bc0c4840f265902be1ed8353015e4fd416782cd2b720efc5408487045502be1a982791712176c39483eb081a240ca4095b90bd6197496f83bf29e6517c9f18be7040d029e3948183048a4154008835320ba4e0204fc26116c90146965942d014201445c482790bca1cac8dc9029013d0146028811b090609e454b85e516f628346dc82030ec614fc47885eb101a49440d18175010a) (q (ReplayFast.packedGroup 6 0x1e94393813507b2243a09ac3d70f4a5074b4685db141a266403b8075024e497c407889f0ad610dc48c412f84ca10f43d2872700ee01d4097941d07b2176c09a81ad0406048c0cd880f20c2227cb6185650e1e0d844ae846f12bd06b603d8075125a24d449b812503031494237856b111e138209bcc1312e904d603b807516f625e4a078940825f0f5c3d2812f2d1a313a097c265087a0f5c3d287272d1a01d44b1897318260f6449c411d9666270a07cc26512d900be39585b0804b08ec01785e707b600940e6809b023203e41ba802f0bce0f6c01281cd01364fa207cc02f0bce0f6c01281c9087e484a012c5770b4200bc2f380252dda2f0407c4025825e168c2a583db005e27e408e802513a207ea012c5a30b4204744aa85350aee179c0978025004e126c37d823f1c523f24ba68004823b04dc034811d004e00bc2f381190022460c1ed8135092e12ea09ac02f0bce04640089183021e047401685a304f21d8c478884b0aee046c2a583db13f20d0c390836304921a0424d86c7051e534a08ec137025e152c1ed802f13f2179c08c872b00220f6cabb81fb276a3bb207cc09b0cc64722072d0ef00e203940e5402f8b4603e403f802f026a04bc9ac91ff00fe04d424d956a81f303e401781a5035a04d408c92d900fe00941ed82d50df6060411f82370486555c08e80051f5a3c1c72c8f8f1eaa3e7c53f8fa500ba07541828ca68487060411b8243070108de2d080f9005e06940d685e7004a0f6c29a82372206477c1e48442848701fc0c0823f01f220fa11fc3d50d8d08de07b8662830315dc01740f98b4204641dd802f035a0ce41ed82f702320eec01781ad06720694097807f0e5651ac50782ab02fe0f2c1668181019a03e429a847d2bde164c989418180fe0464017812f077606b4a358497141d00be2a5971d08ae00ba0bdd19300e203940e7409595460db2017c23b00fe179c1ed854b0e560604017927301364b240bd9205046d00be0c0823b0b4201fc2f383db0a961cac11f809509d600bc5f382cf09ae10d4179423f84760ce40c0807f07b6283c17d423b8b4616847e180258b4604641ed802500221e848ef8a4704c20464012801107b652aa012c4d5004a16345bc413b8d822f641e840258b4204641dd822724da08ec08c83bb0b42089c9368025047e09946dc807f0b42089c936956b02760424121413b8e56152ca6c8265027642a49388e8108ba096a11fc5a10a960074010823b0bca121404c84fd2a5a2ab433140258b4249b4113811907765b2c012823f0b4209a411d423f804a1684936822702320eec2a586fd047500962d0926d044e04641dd826507b6009411f956b1b7208ea121d29928c90096113802700fa009470f8944847f1684936822702320eec132823f048636e416285e504bf120cb334243a4da089c1dd823a847f0d9ca32423b8a6a25547a84237a24e0bea012c0250046138a103c365078107ee017956b2e5d056611b802e8233046411f804f06a61d5c2a5872b25d2118c5124119847e097c145854b06a61cac97083db0486477c1d48023077e046417c849d0e561d5c1a98159074e17946e084270b42089c11f854b0212008c1ed91df25c208ec2d187a90bca08fc10384172996024c0fd411986a61cac3ab824307b6477c1d4828b02b20e9c2f28dc1084e168c2d0811907b629243d443bf8bca0d4c09783be8753090c2f28353215216847274243809e4fa211fc23f0486168c9d08a472cdd090e1ed8ed704860d4c11f87570a961cac1d482f305f6014c9f0828b02310ea61ed8ed704860d4c14587570b2a0ea2275d6ef2e390e7e159839e82331d5c0ac811907920e9a274c4110f29090e02785a30d8e13a41ed854b0e561d5c11f854f009e0d4c974866704863eec37e834b0b4616842508595204e001435a928289d308fc02783530eae0f6c2a5872b25d228acb8e920d09d10ea624e83a706765c4211fc04f06a61d5c2a5872b25d213ac1d4823f17a10ea61a992e90b2a1d5cb4783a70b42168c1ed872b0aea1dfc21383a889d70d4c23192e885f34ba487584dc84d3179464c404f86a60f6c974865f05f2098476b84eb02b21d045b5868304d2013c15993fa84d30d4c974826107b63b5c275815916d609a417c90fb071a1d5c95081bc89d70d4c2a5819504c213ac7f192990b4659ba275c3530b420f6c13082f90b461d5c2ba914b24d21a0c15083ad074e0ea620887a885f3168c1ed854b04c23b5c17c801d091216840ee83a924d215e4027946b27f63a843d443a98b461dd42f283292cdd0be61ed82611dae0d4c974865f0e82056494b82f90bca179c2ba83a90792046217cc3530a960654974865f07b6098476b87410b42056494b8dc10696168c93484eb053a1a0c17c8fe50aee255429a859f14e913ae1308ed70cbe19841618e9107fa2e4c3d444e98cce289400f8caa89cb43bc2bc444388861ea21a5d17b069601c2271c02f2ade04ea26ec57711f9136e15e964f2ab513661a8838086e31ca4737867727d5081e30c82652a5e0dc410344d798ba091226ad4652cde060c5a144d38f420cfc8fe44d1842a0232225cc030471006622580191c7508e6674877e846f08e411b8a11208912ee80b83ce83873bdc0e18724894f1c9c3a284a6897340647f784f6892302f4895448f9c1652cc627448d8922) (ReplayFast.packedGroup 6 0x1d410081210db2066440790611e2225ec76089ba8103066c4a180811352047409389cf026a168c03b8075026e26144c085ed0a8e4be41018916826f04dc09389cf026a168c03b807b00ea067c4cf854704b5067e03b807b24ae0814405881320da21c458885bc826b049c13280810336047403b807b00ea04d44b4895b125a2dec11d8545040a22c209ac127139e04dc3ce874504ca0204393819b023a01dc03d8075026a089c09f819f132a313c4bf891b24ae08146098121101639c4743897320da0f0c98084e8833f53744d38237130504d6040819b035a24fa093c9cf0b4e273c03b807b026a203c405906120da049c92685bf0a8e16944c94127939e04dc1328081033624fc4b48995024e41dc1ed89770762406a09ac2650102066c03b8075033e04d449f896924be26520cfc19b023a01dc03a893312b6497c4bf413584ca066c03b8075047e067c09a8201123508fe132892d035b24e40d6890e826f02040cd811d00ee01ec03a8137135a251c4c482431336151411f4243939e04dc0cd8947023a262404089ad00ee01ec03a85a3134a151c11fc8b1040224a209bc1370102273c03b807b039a08fc4d38269189e090c405906d0b82168c4cf4243826e08fc0e6811d130a01dc03a8243033d09a64d3811d130a01dc03d80750a8a096e45882438402248a11fc0811352273c3d1823f11b622dc393807700f649344cc85df24cd08fea6d89c700f601e436780b3138504de09b81cd8336250a09bc11d0102273c03b807b00ea04dc4d68989040a22c42a285471336168c4d2413784ca020403b807b026e495c405906d034349f44d441378102047403b807b12b6260c93e88b9102a04da040c081034207340d089cf03360474132800f125a256c11f8b7a8343273c08e807700ea090c12d82690f3a06841ed968d12fe497c09392908343090c0d089cf04d208fe92b8205102a204c46788710317108c1f5818a834309a412d824300ee01d41628851102608fc0d042c5847e41da134c25b048602041628269136d0b1603a8c131251096e040825b13a509a61ed82cb139d096e4e7879d0e4e0f6c933825b12f5090e04089cf0336251c3ce83db2d1a090a12dcb190b8a53aa121c11d033624cc0408947001e25044e7879d0e8a24e4710890e847f003c1328b7b0242248a11dc26512c50736132897083174b6ca5c4137876a245a040c081026d06263698990810304744c389cf0bb60f6c6b980810ab615640e640818f0208ec04089cf0bb60f6c3939267023a01cc03b807500520074015835b03162a04b1e92b503121db47194081847617ac4e785db07b635cc0cd89431362271c19681cd040a205436888cf1376020431a423b8bb60f6c4e78d7329e6173426281cd939e066c039807b00f2271c19688110da223544dd86cf17ce07320cdc9cf023a20ec0cd42379c4224820fdc1251db1073e0928c4e8337066c12241b193a617d44d041ab92ae1b544e3419b833607ec0d58c17206a01ec03a80791e4a393471b82cd079243fc72d8e631ff608da0d5c1fb2072066c03a81b1000607ec1f4807b00f2393471b83c902fe396c0d5823f2642073c72189d30486398411d83ee848701ec03a87831cc6144c72f862f136108fe0cd807500f638dc03c8e4d0792396c0bf81fb047d06ae71b83e90e4e01ec03a879d2a8a52e43bf81ab1c8608ee493807b00ea059c11d423f80ea01ec03c8e4d22a6189c73182379cc21e0c4e941b1847e066c71b81b100f601d41f48727046e1dfa11fd03903f7066c1f485dd030a072c990823f290a07ea11fc073030a38dc03b807900ea38bc16782cd0486099403990dd030a38dca5b959d047d090e2ee83e9030a072c86e8c170306130c262958303f608fc0f6923d222e2904852423f8bba0fa40c281cb21ba57a42e786bd0e460bec6e4932a83f70fa42d181fa8477164471242378eda39520fdc5dd03964f940f68c9e839b5ba44e1419b813604de4c886d3138d047608e8137139d060603b80751256244c4a783b724bd04de00385a700ee01d409b89631236073449c843d281e25ca09bc0070b4a1c9c09b818120aa24b20c0c5a5000e04dc0c081cd121d06062d28007026e060445288532b0e066c0e6c3e32b75066e21e89308303049493d85a50e4e1e9c84d899d07b224f209bc135101e418444f8137024e50c209bca0d1e5a259a09ac07700ea497c0d0812f8246283208ec135025e273c13280770302066c09b891b0b46247c2a385ed223222d44559099023904de0cd896d00f601dc0e685bd0bd63f3493e807503f616ac4d296ab1daa04dc49e41fb8bd6168c3a4951d133507363d28077116a22e44558815076a2ccc4e181fb039a168c4cc41fb8a8e17b484c41cd9326055449e419ba4f6066c5068123125a0f8c0e6895f0bd24aea0e6c07b00ee41bc237895c833701ec03b924d116a227cacc892683031e94393807512d224840cd899d0b4626544c58125087a25dc0c08c13131e4c6c49f418180f601d40c0419b92d224840cd89950f4a10f44bb8e0b2d5224fa0cdd335114a214c21e958712ed04d609789b5134e07344cf8077087a066c4bc87452a3a17ac09a41cd800e168c0e68b7a833726dc21e826512f22dec0cd899f0b4607366278923035b049493d419b80ee17f409ad095124504be4e7812f04ca))) (q (ReplayFast.packedGroup 6 0x9e45fd84270eb61e840a2818d8e9e1d8c4779067191227245348c7d13de31aa046c40300ee1e8419c808c828b1e5c28f879481d301dc49d821f028a0634074940b0c260cd410640e980ee05140c6821f12761e8431d80e8831b102cb63414580ee178c49d83e30f42051405d80c90c2a51cc9a34145962e01dc10f87a1028a100c3cc861308b905163d0821f07c6051449d95b92816184c3c884d3019902be1c288f911963b542f58077080e0f8c3d091cb075a3efc22384bf258a0ea203bc4270eb61e84057807707c20cf43a78319084e02bc03b83e1067a1c7482093710e9e291c17281c92332063219ec7a10826152218cd1df0fea16a2112d5230919051618c846680ef099403b8bfb015e1d6c00289c915c20994034876311e2212c7888a68814f2fec3ad806913922b8454c8a6880ef101c76a81452ef6089403b80a71c8101de2039091015e1e84132833d07ca008422f862500ee13da1f2c0af2122128219eca4700aa1282112d4010632101c3a880af0f4259e20a2c6051aed02beaad82251ae210243a680af084e1e841f083e525d6435430a95a9137a051419e80cd089a0a4c523849709810f964de83e1044a35c43a687a1028a0cf422487912ce630549f4433d866a0cf42424225aab609943d0822517f60f845f291df07c908962138ed5080e40b47c540af88f61d3405784071daa500434a94c30b222e82057c4c9097611ec3a684270f42131426b82b307ae100c0e4933d20b2089463d80ae89af59d423d44c997f609941f244bb88f612ec52384c5855a59d225dceaf0eb611ec2f08d71146a16b4395902b2ab5125e6b884090e9a14ccadc84858c2a4d1a23dc75b0d8d0f96523824907c91176046977322dd0f96a7294df07c9110e13c8a47049243cc1f2c3e5176d10c63ad9589078210c4b4986d515d110c63ad958907825a4c541442f8eb624bc1e04427884e1d6c00785b0884f003c3ad84270c3216ba213c5d90b911006117825a87df4c848c043d98ea21064aef879687ab52a4a11850b07e20d1443988530f82108421194212096037c0ec830a87a35c74b22873687870d1483b9511109217ac42a90b527d90efe24086a4876f0a2cb1c973a84b309647a5438b95de299c630425984b20e2a1dac5e127750ea67938952815f1e843a783d716f241942018699048a104c30f818d2a3602ba039c07308f50e46039953286eb01cc583436d80e621821b5c073151d02ae03980aa814b01cc052436780e644da1b1c0730f6d0cb60399172864701ccad1430b80e63772095c07302550be603987ba85ef01cc98a42db80e64cca16cc0730f550b2e03990cc816f01cc05b42c580e62332134c0730f61096e0398900848701cc859423f80e623d211dc5af023216c20f9c1f103e652e211bc27f23ad073659989c0839707340e58bb314b609945bb85a50b4e3194a598c4a839707345d98c8504ca296c5bb81cb18fa1e743a28c79046e2f7c710926f1896212c788907728422b5c08d824924264e94a4e4237839631f4a018c84839b32140e58daf18f9072e64281cb18f207341d895d918d10736132823716ed072e642879d04ca2ddc11d8745039a072a11dc23b0db22cba11dcbdf190a09945bb89ab061608de5d983450702073462584730b1e296a0e6c6691356169c21885a318ca296c5d98c850b4e09945bb8c791c162b5c3ce92132565072e6258e2114b50726b9c820c838753dc62541b3abb20f6c3cf8751082253ac530931d0c2640fa0d8c1251b7d06b62c58ef6835706ac16d82dd1a6d06ae68b82d91a3106863b9877b08924682023c595008e00acbb18390833f1a4c363419b918a0dacac0418988be13220c0c039246d05e68d081c2827709e4a3241378e1e428209acff301e22102093c3e3080205fc0d981c903965ae46e8977081d3100c3cc827f041902be0c6801d0275029e510923c810310bc113407ba3be04fc04d964a80f304245af4077aa3205e404e924701d2112203ac64f044d01ce03986d1138d01ce4e3808104f201cca4788d680e706240408073083a004403a807913861d5403b807b1376274c32e832311e222cc1a992df014e26a492685c113320d9c4d040a78102154c05397191342250c4cc826528d202ba03cc07b00f21b3c4e94075810201cc20e8011082226ec09388f1116620341328073138e1b5403a895707b61b4ca8b899103060cb203ac08100e61074008807700f601d44cc89c712da1b54926925f12ae26a44a18185265901ce039812781021d8c13c808081f709941e04073930e536c13288f11166212c406807312da25ec0d5808100ee01d4a1090770492046c1ac8183274a250c92f899880e71ca4039807700f60d4c5488c3907fa25b44e386d512ae0b3c07d824904da049c4a19055030a45e40bf89b11352197c2b18623036216f2093c07700ea497c1b28999023609740c440fb87ae0204039807700f60d640c18ab10e0e26c44e980fb0341047608c8d7681f309840734081823a261c04080f9024e09944a4412781f2073404089cf0336047403a835d024e25441028913044e0484609894b076201dc03a8e3f1e3601b4740412781f202044e7819b0b4e16940c0894c81f3249c132896d039a080407c807700ea04840cc880f10264184438836513620b7ca0d40f9924e03e40e689cf00ee) (q (ReplayFast.packedGroup 6 0x143c01c80f5008e0e0401c87790e521dec3b987270e561cb41a885b10c9a050c462819b027e01ec084808f0a7103d639487150e261c9c356800505261aaa01cc0392eae353201cccbd0072354c061c4ad070100e665e803902fe03d439487270e560a5c004850f0d8e16b43428cbd001a34fc06d8d550e261c5c3b9857b0b1a16543c98d5118de33ec28581e305020db41fb8d4b0186306c69c40f5801a1dec3b9844d002f03d400b417f801a1ca4393812705821a9c0028d52824f1ca4393819e805f12b42548cc4801b5d8c00687130e2e00bc0938ac9001a10cc017840502fe056c2c884672f4505fe093802f001a0b943898717074610b4b9d4127805e0a2c17240c3886233ea017c02f001a0cfc14c829d1aa63c4c172849d22ca1de43b980c7042a049a017c2e5093a00345c880c1005e003419f83370ef61dcc061839f0c5a08640bf82a90566346c65e80c7088e34340c791f31fb905fe017800d1992354c6998d130b2a10b406c8d0327fa355a061c2e5001a0cfc19b80c101861c5435691432bc9050e0a184ad082d050e2208cc102da33aa017c00d067e1c9c1589681018e00bc8bd9654818f1de4394877b0ee61c9c395872d027e112a061c7130ee61d0a006c7170ef6031c3ac82e5001a0ad414e82b3018e030c342857b0ef21c9c6a7802f197a002406e81431a961a4c2ca8d5519f61414140400d818e0b94bc38291001a0d04077817f01860e048d08d531a9e12bc65e400d8e2a1c4c065800c82ff0a44bc387150e2603dc13f96250681050e14883172156483c20d80f707e9031e06182e50ef21ca43bd87730e4e1cac39680c72e86050c0f581f103ea07e40bf83bb005e0cd46868cfb0ca61364b7c81672dda0c4a0bfc0c70ee60b940619743028607d40f881eb0d5a0aa415982b50e4e1cb40178cfb1a3632f46868d050c5a05ac01b80d92d6a29d450690e503224e120a1c3332c9e333420d40c7818e030c8d040c786660cec1728773018e22143f28f1308260aa46a940c78186031c6a587790e2e1dec3b98011079e064c173817f0446050c1cfc727005d088e39487270dde2fba0bfc7270e562f541f88c6282871de4394877b0ee61c9c395872d070211cc6a6848b0f3605fc0a189e9047105fe3bd87172c820ccc061915f02fe40d41d540c780221c9c5e240c38186056c06480c701820b943bc87150e2e1dcc393872b051631bcb9d83d9056637240fc95e50b6243fc32940c385ca1c5438987170446030c0658317062a0e7c006422385ca1de43bd872b0e5a11ec07982232b8a1274066447b8e4e119c01787790ee6163432944678ef21ca439580f722ee0314626853888bb1bec22e42e585ca109e39387290d8d0c4e09f823885cb1ca439382e51b2e0b94189842708331c9c37d841888bb38a46aa4431997a05ac68644278e4e1ca400244199c5235ba189d7430e521c9c18991ef21aa00146a983350562106413f842486271c9c39582e50e261dcc3968c5f078232445fe8e2114e90b9639581b30e521cb413c86fb1ade109c17283131a4a10c422e8c0906ee354c36b86d11712092c14c83ad056234cc664830f272220ac3e988dd19be0b9cad2445d992e1b7c64e44318e5232543688ca0884f1cac0d982790df635bc1ef82791a7a1b2c3968b892a3e29c2212cd6719920e048d184ab1ab9105e6598cb11969104e3bd8ed72f0d102ea9894e12889102608d867e880f1d1c240956b2eb10f86af38b7a865f43cc1979384862304642d741e5a2f65a04918418b831607940f7968483cb06cc654418b98b619a40d9946504ca2e243349439288632345de820510da231c0c541b3841a0e1447d887311f2232c18883e1036601dc0348bd3189e09e462d8c59158e265c36a8733040a2134a3b83030702428c31b81e50a06038c121406987c2099420380692a3e279a203c27904ca299c034440387b638acb3c43118eb609941e08381036601dc10683a9070a23ec43988f9119609e41f08403062253dc5e98205211a2134212863703ca0c0c2938523132e316c36a8242880709e457486d501662fca1f2c26500d109c660c827087c30994074806f0753099419ec75b07824a0ca8f942e836706cc10643358776354a0d9c1b304ca0cd4bdb80a116c90cd619a8265067a01a41d486d518b60994034951f13ce0994034820d04fa299a1d4cb25165a51a4541433dabb2083219ac07704ca083413e939516fa47bc20b83db0c22413c3cf85e1210e0cf419a95b92f0a498219ec5e118990cd66b8879f260a413c0078da92b72024c91f83aa86331e7c266420d80ee00420e4c55d0dcd06363a2950327d102365808af3162a15a453d407780ee1e84194808c81d31d6cbdb83c0811b01dc2658655011902be32e91b50cf5023604687a108061e54a8e872907ae109c9129064811b0994213875104f21cbc3ae88f1113a1c6403b842f25660234124811b0426181a046c8f1113a1d4438c807704ca10bc26582490caa4e943408469086101de03b808d042a02bc2f487a1024d02be3d08077011a102c51f84d0811b556c07480af17f601dc21387a104ca100c13c808d03fa086c0e49049031a1e5cab885eb26b600946d289af041a4c9c881420d96f631dc6198a5f190e2e6c627418d884e03a4057826504f22fec3ad818c839302bc074840304ca) (ReplayFast.packedGroup 6 0x32dc047830b1966078c0ea8cc7196a18fc80a402f80b2012c01c800d0e521c9c395872d2ebe049c69781431ab200bc6b386c70d0a353c156808f1a4233fcba985971002336c3e2913b02d205ac09d8cec8287049c394872b091600e40258d2f00b21de422b8f5b2a465dbc66d8d210d0a165a093c05900961ca439584ab095e050c6998d2d09163d6c52686a3099e334c68a81271a69050e255814314260ab46a6872b1499050e02c83010956012c01c800d0e521c9c39582bd0d8e050c68f84571eb61a8ca08808f148233446938d2319ea338c28281e31c31050e342830109560034baf87270e565d4c415880121721f4c3e2913b02861a4c2d6808f1abe163467e850505ee356a0a1c7290e56122c26793970e561cb43948c0109161de47ad84f9000616540b48cce80b3012c01c800d0e521c9c3958d43197634a4baf80590f8a20041c084ab095e35046a38a4d0d461b1c68c97552de102ae395872d027d016600684bd1a821de4394872b0916115c7ad8a4109f2339c1b9859502d233e2025c03900b21ca4393804b015600146b3413b827e06dc68740ab8542353a025c00d009601643bc87170ef61dcc39680ab02760a840a182d502fe3f3c1bb83ad070e0e341e781931a8e34946ab8d0305ba078466f806d04a6307435a838e8327003439487270e561cb413c822d03be064c67c8ce702d604fc0d28d0a83271ca4393872b0e5a326c5fe95bf1a3a338c20f813f034a341a0bfc2d505421ca4393817f04f236aa0bfc00d1a8e349416b8d3c828704ec15080ab001a012c02c877b0ee605fc20e83ad1f9e0bcc0a18d471a4a34f401b82ff04625d6c42187c9104a12f41278d5d17f6438420c417f82760a84055800d00960164394877b0e4e1cac396817f1f9e0e1c1c6819304f2050c11681df05f606840cd8bfd19c6347420f8e13036e341a0d0c00d0e56339c67c8e13036e05ac685419b8e521c9c3368c9a8327003401c805b1a8e355c68181e1065a10946b7417f82760a84055800d0072012cbaf80590ef60bcc0a18d471a4a34f421292b11ade1ebc6b141438e4e09e45a2413b801a02ac02c8427058502ae02580590072003414980ab1a7e0a4c14b8d5304f2284c11a817f05aa04ec0a182e91a9633641818c5082ff1c9c3948c9b0ef21cac39696c5283e353427e825482871044393845c82770a4c14b8d530e4e09e422e877b149102ae11a80590e2e1dec745404b80960a4c65e404b80b2050c66482790e4e1ca40068cbb0072331464d89cd0e5a012c071877b058632dc05595bf04960bec17984931f9e330c1c3838d0a0232fc659830303c2090a02cc13b00b200e40bf869b0d4e359c6b781931a4a0a4c6a94193860a1ca43958193095635742458f5b099e434c66f4193806e0c1416f96c882ff01640bf413b80b2003434d8d4680b304ec0068059052634fa09dc00d00b232ec01c8d43095e1ab43428d1923c61f3416188bf0325016609d803900b1064e35d86b90e5a28ca02cc7290e560e0401784af1ab24524353848b1eb601646b484cf19b6049c690413b80721ca43958381005e33042458f5b22921a9c2678caf00b2332c65b8127860a434a055ccb70cde3302023c00d0356335c66882d719a900e601c87270e5204ea01cc04700720034394872701561b1c1c382bd1c0200b47f940ab824e066c0c980f50072003434281a104c603d400682a1011e02ac68c8d0b1a9234a467c850b2eaa08fa055c05b01b6083c6838d271a2a33d40ec850b01560b6c0b5915c841f083c28585071a6a35942cb970119c1083e06d820f1a1233cc0f1830a841f036c0ec830b1a6a33dc182823e834300346a38d251a2635bc04783050a1608fc6814127824e44040234127833617ac0238039001a1c4c3b987930342049c1c341a1833617ac38987730f2600e40938513001a0af40cfc6a71b0600b4250419b808e064c01c87290ef61c9c395819f0342066c0d9820f0a224e2431d853d18f636aa107c7130ee635ac09387928343011c01c800d0e521c9c05e80cb064a0c74190853d057a18ec3638d231a8a34c46b68d3b0d0a165c2e58cdd0d9a5c046b0419f81ea00e400687270e560ddc1c3976505720e242d8863b1a8a344469888df1a01066e07a800d0e521c9c0cd819f1ad6348c6a28d110d8e0a843428d312ea620043e2972d263205ac67791251a01067e393872b0c7616c20cdc00d282635440fc841a832703d46648cb5073e18ec663814303b21ca43938cc90d8e1a1401c8cb7001a32ec65c8597072232bc2839701198505fe6648143854232f207ac7270e564bba023c0f5008e00e400687270e560b0c15e828b25de00340d040f5808e00e4006808f002e1c4c38b869b04c60e9c0d0408f8e4e1cac2ca85ac808f4b5c02384271aae35ac047800d1a8e332401c8d2506061de43268d1316764ac42ca8d631a06141c11f408f8ee6011c2138d57001a351c3bd864d0892344c20f872b17a61ca47fb8d5d070211bc2388bcc808f00e4006877b008e0bec03dc0eb1fe9011e394955a80735d5c01c82ad00f63324156800d1a8e036c02d850f04921ca438a87130e5a0a4c6998301008e35bc35592b1094a3fcc96b8d630b2a01546b585091a060b540f18242808f34cc0068d470e4e1cac39680471a0616c43268d1302d6237c1078a7480f7))))) (q (q (q (ReplayFast.packedGroup 6 0xf0a026cc7d009a022c59781832715022e16a92b280c70a2c3aa8a6080b311cc1c0404d94b60e0402680631905013656b80590242031c3168601009a029410094d111e644843b08a992cee092418188f111de23e41a3834911b2203483387fb02e205cc0b793c900ca07840cc817d1006201c85f87f110ca02dc0ab83fb0bfe4da2026cad700b204840268b9f070a23c447c880d10961b649ba87fb023e092412688d9011608045ef408b82e605bc03281a3033a022c0ed8a070fa1018e03180a504022b5a052c04d17bd018e02c80c70b4e0294132813f0b4a013407a876f00c6311c0d887f902de05cc0a3806107622eac1a2951508d212b4746918505d9018e0268265018e16942d3813f00b2029407a862d0252016c03180650762049c3fc886d115205bc0a78149029a2e3c5d28a9f266a310477a8543113622943868347102a278c0be8803101242fc13488c308d61154b4a85070c0602dc1f984228253013413280c70b4a169c09f8059014a03d43b787a302e61fe4a7e8127814a212c83b889d266a2e9207ace812c7e461407a8d8d2796401a07ad2431b3d038e06f8242818f31e456b80c701c609945bb804d17be03d41f881ca81eb0814211886d10963c4452d40c7818e2eca071c04d018e004464140c79356031c64180e305e248d2071c0c719060ec40268bdf18f22b5c10280e3190a31fc64086fb0dbe089c7ab40e3818e1e040e58c82818f0e1447888f91196031c0d98381256638d40ba880d009a2f7c63c8ad719025114bc086d1023630c412e8c7c818f2b5c3ad8265256601343d483db078253dc6408c4b23be5242026c04d256501de0028ef0809b013403b87a707fa0c6a03bcc7900ee03d4640407781c618b40638c8300ee14ea07ac04d018e320c1c288ef1fb601dc6428785152a31fa071c04d0eae0eb42c040c7887a0132055c1b1118d029609081251581023e0f78dfe809b01340478c83173e31f2047c04d190601645d98ad704f20cbc0e1405984ca2dda026c26516ee01342d28c6514b60164a598bb280b301342d38c4a809b01342d1874904ca296c5bb80592a0631f202cc3811766312c1a284730b1d0136632804d039a3212026c7810c421e94132804d0bea01645a8808f1419016602685f50f0218842d587a500b2296c0908a9f011f053c1eb83b9295a3c1202cc38100b228542fa907710a2232ca9f8a3b0bca507202cc5f50e76016454f814f20ee2124833858480b317d439d82031c164abc96188c707d62034425925103460d840ba82e306864cac581404d8f4a09945bd8ad3176229641a28f11029e212441b885503fa3bec1f583d72ab9012e3688c80808f1d5c0de402f81be07641214005811e001200fc04702e500360fc90fd265d001600287270e5616342d64005803e00bc38a87270e560014006804b0b5a0a7caf2813480971dcc0068005005e1de4394877b0e4e354c67d97a101ea136411c81671a19003639487270d8e1a1401782af056e0a8c0254005805e1ca439380050d8e0adc15182af0d0a007c0068d1b1aaa33ec6a88d4f1a7e0024182850b03c6038c200404b805e00348bd8d1b1a7e00242cb8cd8800b007c01787790e2a1c4c3b987270e565d8c00286ab093a2af42d8865305160a2414f8217018d001602c83810ef21ca4393872b000a4ac46ae84f50261011e0d887f8803f007c052804b005e00343bc877b0e4e1cac39682ab22f6027c17d89e9015604a46718ce705ba2d1200fc0a5009600bc006877b0e4e1cac39680ed055643bc038917b003e013415b82fb024e09ac18f8046824f00343bd82fb0ef21ca43b98727183a338c6738ceb000619bc16e8b3c814b012c017800d0ef21dec3b9872b0e5a06cc09381fd055602940bf90ef22f60adc17d8cdf1a8e349460e82dd028505fe39581b3005e0184394872d04fa28cc62b8a6d17062eec09281730ffa4412052c6dd00963f7c1f5802f024e0aac076838121de01c48bd801d0062013415b829f032646840e38bfb03361acc0bf80a51a3e03d42548d20814b00340d08d4119f2339c694846b0149068618181a11a5a334c23790d2834308bcba8882b10464eca0cdc00d19be351c6928d33214e340a0c9c02f001a1c4c38b837704fa40441d3414393fe2ca40928afe824f049c2f5872b03661b74394838102861f0c5b041438286049c2f5872b03661b74819802f0ef21dec395872d013e27aa0a1c143009505fe394872b2e79050e017800d0ef21dec395872d22f60aac04f88d90156339c0018ce3053e339418090d2824f049c1cf413b989e277c5bd41278e5606cc025802f001a1de43bd87730e5a194c078968105560adc14f917b03ca4f3c17d8a4711b213ec8db804713aa339c6758c1d19c63394001866f166d016601787290e565d02025c02f0e521cac0258d4f0702016425497411a9901660068d3f005e1ca439380591aa5012e017800d1a7e1ca4393804b00b30abc3638d1b05461a14004859722f63362025c7270e52354c002802f01e2003435395d0807329dc0928c60805f0e0402c804b001a1ca4393802f197200e46608127057a32dc36386850b2e3d6c65741278e521cac01780391982115ca914039807200bc66284a919925d3c01c802f198a12a466487290e4e1b1c3498ccb0a0a1a1402c80e3009632e4006872b0572) (ReplayFast.packedGroup 6 0x31ac0278c8904ca2dfc188843d0f3a2fb464e939301520234025854d047a29a45708121211a231c467884b073102366448547011a16e2054cbed19120824534408d99121cec25b86c91792209c29096011395013e08c85df009e2cec9f4404f823231ac1ed83530eaa4fa41b4820f193632741c288ef009e5784025404f8eaa04641a9854d0c160792026c063009a0f6c13280f917a6013c059808d18be09e41c281b311e231841ef880d258e21740c183eb158e4cb40ba8a4b11fe278a046c36925fd013e02680f9009e02cc6278bd304ca0c2437d83df149608240458183258d022e09f88ff2105013e62783db18be0e1405981b311de31841ef87a9258e3f6c9b2927700950136130804d009e0efc2514063992e316c031807d859e596a031c04f18e20134650873f06ee018c0c1825d21ae2ba408d838104ca32a41e08f1904f21c343879171114e03e453886f30d6e2fe2031c04d009e018c1a9874b042d018ebc48ca904ca0f041ac824904da018c08d807d15d20484538407d9e9605542f383d080c751fc1c2404daf120d4c12c92de805b0f6c33486d1005a10f41b48c3f191a018c62d945b02321e74638928b0e7617d40268ae9040a2ce4961404d84ca0f6c1b4843d0099018e36883db005a0da4646843d187e19a41a9855f00fa4a2c0318a7080fb305c0c5406384121d541328b890362049473a87f910da05bc7908c710846051c025855307d607841d3402d8da219a4a32806318b64a0ca8f802c80c704641a980631c6a10441db40638cd24a0c13283c10da204646389465070a0f6c1a9928b0662012c031811b02424a74574406387b619a4a3286d1023231c41a9838525160cc4025854d0e6a09941e0945b29a20924179811d00c631ec16687a9081e30f2016c265285900561c2813080270e042378c44801f3e747cc85b51e6d00160a284cb002600142d2863928223ff2002c02d0d8a00142d2944129f2004c1c085a7028a09943d1800f2316147401394b725f65cfc086400f805a1b1400290c32099001601685a50b4e00142f080431381001601686c5209a1d142d2807d27da004c2d38145001e1e8c32990ab002a022c14994670009022ea7d81bd077a05ca00ac47f002a3a4a016c08b29f21d149f680130b4a169c0a287a3005a122c2f086532156464c0548055a9f60af41f68214805b0514ade808b29f216940a2874504ca1e8c01690df0506462c353802100aa065c04e402d8b4e099409f808b209a01f4a7c944100260e042d28145001e012c3d19019231613dc016805505a62784046810d056208aa046c265027e275458f823915aa04b4046408b8b4a2944a7c407d8f4653aa009c0130b4e099441d813e80271d1431d808b28824fb432680cd002601f420a95b880270714009807f2b71033604586450c9a03ac6e2408b828a1d1431d93ed29f208d432685a50b4e003c13287a304624134ad780cd046e08fc4f985f9049653f4947808b034631245d38e09158d068e02585452a4a0fe411688a5175e080440a8b5505ba068a045cbdb172a022c5e9424ba9fa4a3c5ab8b5916ea2a5c0a78e66847f169c132973504ca283431d87a3047e41dca758a1c847f003c2d3804b10a2228c48e8a4a846f05142d3800f04ca275411f8249046e28349c789f0846f09940a282310b4e16943d194fd046d08fe0a280cd0b4a1d1431d93ed046253e411a80a9057908e613289f71656315457b94b329d62c12066c7450c764fb4a7c851328822af407880cc846f2c945968afb29662c2211ac51301ee587c8ed42318c7653e428986c315b508666d885b51bdd05160a2821905560abc826422387d2592a10cc2190f4619140cd42198b4a27046b89243291216944e08d7107b6169c132849f296e490c1c086c3021a169c13295bb13c1051610c833b0432051431c94f90e8a4fb428e877d1dae0e4c066c4150199051611187450f4603140648613028a08dc6b9865308560fa4b1f42238b4a088c013849e84470e4c3a280cd0c2a10549f641af835e0e0210cc223167e0862116ca9715a252cc5544223843218e4a7c85a50bc6178491789c10d2657aa086c2232f1e04346c8422385d6364a10cc7a3033503ae31d80eb1ffe14e20e4c65d0d7e5ba4a4481c1080e46d2002c0050391085e0028834842b00145a94213800a5582107c005206d083600293ea83df001421a41e5800a2a6a0f0c0050d3d077e00292e683b7001457a41cd800a46420e5c00528f9071e0028fea8387001490d41bd800a481a0d5c0052bf10686002931a833b0014a6c419b800a499a0ccc0052739064e002920c82ff00148104173800a1dfa0b8c0050e49053613081308293143c236401182620994008824904c210ba03dc07b09f104c60088359026205241098fe52f263a420a4c01106b204c40c180e984ca03a2098c01106b204c40a1cff10bca0efc12f413184ca04c43ad83c1158e2e9c54c8a4a82630994008827928ce083458d875d11ee23443ad83c114ce2ba45738aef0cb21b7c34540a78bb6012a008c011014e556a093c00520a9029e0938007014d049e093875b0b6200942d741278f4e049c03b8bfb088504a63d38076824f2fec0038b7e823f1d2c3b840f58a860ffc99a40c784124b0a026c89107625594206404b80960132052c34507e21ef2045c1250a86)) (q (ReplayFast.packedGroup 6 0x50a0c5c09501ae062a012c025032e06640d980c305b636d20d9cfb90b6a3cf20ccc04504ba08620cbc197008a09746f941979bf2030c7de4025859e3cfc12f802483173ef47e280c31bf1061e00887a52d51029e05394c083070994113828d027e3a0200fc125003d05765ba8b59171a0a445ab415980220a84a44415180221d1c35f9603291104b6ae997151f2a097c7cb40d7809a295c532404d8bfa0132028c1a10a6901362f78a52808f1b0c008c265025a00443c083c101ae01340234011802200542d78047025a056418c8050810701fc0414129a032021208ec9b91f45035e0938011002a16ba042c069046d01d62f580e6802301440088046805b07e412c4011825a004408e8074802304b406b8129005a09941e0944d010a060c008411d823a16c20a6c437278903ee2b881a5041e08da007c20f001e097c5e540f9a3a65ba4245407b80f614d206bc43d01f2011a045c235047e012a03ec7210e3a14743554075808e03ec026c04d029a035c1ae802d00a2061c0de818b02a24cb40ba8075032e1b840084075831600b40c3807d07b65e2c1a9815d0cba1bec0cc80110402022c2f0807482bb517c1064151831600b40de8187029a0fac0a88423040200420a8c15906ba21b4435884b113a3f6c10383612126092438484690f0e4b040cc404d805a013206bc02d037a062c0ac815101660fc439e90770332528a03ac0d7025a00b41ed801104ca0f040e68075030e062c0ac949302a101d6096802d002a035c13281b3027e00441ed95d900ea05cc3278e81030e08040c54075805a06cc09f8011005a061c0c58047040205cc05980750df606647474111922a04440ae42e5830a012a171cddf05c6097c06486251f290b8e7a68ddf1c4605b48628eb2802b168c00a80468287079cb8240259e863f142da8fc0802b168c00a929900a100562ba8143090600548ac8fed2ccd005600a8025207619d40ed41438b46050c13080158aea0b8c2418ff1002a599a0c1c1510306304c0c342e38b46014216dcdf50b6a37e2154cf611ebe16d478f404d831619a40ac855f030e01340a894930021020e0418252840b08e4102423dad46012a11dc231009608ec11e9116841f0aa47d041459d923b442da8e78824f049c06bc12d024e051206ac0d701aa3ab20f7c20f1461068e0d18eba824f0ee409385e321d207bc25f41278b4a169c59983b904ca049c09f81a31d760b6c75a82e32e2a0b1a171c25f06ae363216dcb330b4a574a0d1c1a32ba63ad20d1c25d2e2a3ada093c12704ca068c47f4137826e3aa2169c23101d5068e09381a2859f37f456f8db6834709942d381a2859b2b0c6e242ad9e06059c7a842a99f4616d479c42a19e2615bc32e874709021224ab58170846f08dc07542978e3e152cadb42918bea0fc41d7428386fa2422140d5d708ea14f213fc5ad0f4609f62d6870b0ee109e60f693c0840b08c4102804a84db12cc1c0426b89620e02134c4b50701099e293838084c7148c1c0425f89560e02032c06507010976254838084b316cc313404b8b9e012a12ac5d10095094e2e9804a84971754025423f8c1e012a11ec617009508ee30d804a830b061402542398bba012a11bc5d9009508d62eb804a8463154c025422dac9a0fba115c00508a102863ce84a6807b0284965403b807a00ea114c0051569067e28e819e80eb10fc03a41d787ba075a107c6690cd5081630c804a83af0d6c1e94011802229d20dec01128b106ce00889e8834700442e34199802238a20cbc01118e5062e0088bfc830f00445764183802232420acc011195905460088bc4829b004462f4145802201441da94648287004458e412d80222d0a08ec0110f3e59bc008807716850146008966e808f0044a32402d8022135200ac47f0d49004600a8265008e00441c288f1109600b4241878b025a0924133811d02360d94028412d802a00b40a18046805b132c00a802d002103a604d84f881cf57a40254025804a0e92037c3e901363caa034c54d0095011e008955b002a00b62af802d0099005607483a904c2053407383e501d20ea4130801511e2212c0378069028a0d84384812d11de3f6c13c8265027e053405981b30eb61bec1ef838b0f0e3af476983eb0542011c2d6414581d20ea4037813184ca23fa096c0e907520ca40d9875b0f5203a41d480b30eb618242d6411984664512086c5eb1bb2012a04cd2a10095024e5ee8170805b2fac01683e506ba19a419e402d96823024049809908fa046401684a281332d04604838506a623ec4398327021a0b9c548809927e904365a08c090bca046427c409987d6108461f40938bca2d041ed8c09012604c404d810c81270f94604838511e22d04049849522060924166840926e9024e2f28b4107b63024bc483e5070a23c4049824926ea046c2a792a1278e532c2a8809902b1024e5a083db23be1794604978907ca0d743ad82fb05e6026404982cf023a17ec0a88187047614c40168ace821b066c1a983db2f121d6c098809901260b9c8178847025a514c27a93c7021a26fa098ca9309fa14340cc9316825b0d4c5248a912a6a211cadc87a8823b1794b3593f0821b44fc50584c303ad03ae2e6804a819b4f9402540a984020484114408d824653fc7964063a68a012a027d5b500950136031804d18aa0f6c9f491df0232) (q (ReplayFast.packedGroup 6 0x3e8c024851d0f26024c00a85a70d41024e09f97ab03dd012625284a1002a52da01fcb5f007e3852019c049203200ca01fc0110eca19cc0d54033802209940498f51017600fc2cf8ad9019a169c31f803301cb083c12a40cd800e012413280931ea202ec01f859f15b216ac11393210ae203ec0d2827904a50126008826501263d4405d803f0b3e2b6400a85a5009206e4066876902e503360038011007e02ec2cf826501263d442d28015009206dc99094b700662b646f28fa5018616342c484a11f36012c07c887b1e4902ee2ca80070022024c7a881e92c72057c01581130176169c990849e8177024c7a885ab0c7e191c0259019041d024e132803f1bca05b4b418eb7020e44a42ca90192c7255f410780c9019a52dc24f4049800e099401f8de5044e04fc7a8816d1d6d00fe008826501da055c1568eb7009200fc2d396e7027e04242f183dd01c900fe008817f007e1b0c1ab403f802209948bd8e5701da055c1568eb702fe16ac2bb8f9b007e15c42ba80492aae3e34b4080cf017e02ec55e8f0300ba3d4482686291f46129423690190e8e024c0c780852c4e3e8410780890a0e0f1c3e8836b1f2d05fe008826501da055c1568eb7002a169409f817f0b321dd43bb809e82ff09940768157055a3adcb4080bf002a5b9c0858557296e05fa0abc007002209940768f5102ae3adc0c680150e92169400c917b0406082472b825100d61dc415182af056a06bc004418d8022063413281571d6e58e4076917b0b565b8c0e28ec113c1063600880072c7209940ab80ed1ea2169c8bd81c50519055e08396e7002a55f405d968081db004407681570f46169403880210b4e06342514157a2f603b40ab803100e1055e00880071cae089c0c7822b02ae002414a829b1ece3e3401d8fa70d4e1c0a0abc0072dd63c0cb7281eb1f2e4c84076964d282a3ce408181d102ae35ec7b3415786f20d8c89a844f105e408c24f857b02ad04a600a8a030251062e6278059189e062c5bd41b38b4e00420c1c011000e591a087c9c10021029e0c18ba704ca2dbc053810f091e292a053c183021e029c008800504ca2dcc5d4800717a6382452740a784ca060c0534143a486406424f802108c2401c0a180ea831b1b0c13e40a7800e2f4c0538b6e830700440c187a31d82315436c86d7164a01dc6164183821e15ec2d54121800e08040908e812c7e1292087c10f1891050600880070b4a3cca087c011021e05041d88ba6828300442d28265001d049e2d28010821f001c0088bd3021e292ca498f111892212c3a48c610f3a00149378c4e821f09945b740a79496524c5d3403987620042007c00711fe060a003c011077200441038007024e06f401c800f036609943d2813f0b321b1447f810f158e2b845738aa915de1b6402c87390cae0d145418eb51e52122c2a280a6821f00443d28127000e16643628207036605045348c5519122ee4101810f068a007c12f93108283001ca1f80590da229c40038265001e23fc2b588a510a606cc1038b9c821f06cc05592b6811f097c00f4051aba65c5475a825f1d6d00e6003808e801f00441f1800f031a3b843d28b5d2ab5004e2f585ef04720b92007c011000e004c630843d174e1cf400787a5043e06846168c4f00a20f8c2cc85ab069a00e42f790971f460fac6be8445053a276a01cc21b043e00e499c40138022003c10f80070b561e942cc843d0342086c0fe81b32672004c01c854502822ed4531952511362ccc3628c8b2e96322201cc239030a043c11d40138022003c10f87a5000e16640d08051036609946498013007231141a682c71c0e3e6a0c5c0192a2905060d992a51e42231c092889d029a290a077c6c500210146008800f043e1e94028400f80220f8c3d2844d067200440e687a507c61134003800f2cc203bcb409231056a1662070c4650799003e00880e1039a049c29a87a5215a2ccc1f18265000e1664362848b039e0504084928104724b5c958800e81c300440e681270a6a1e9459983e3088e11340c78007083a008401885990d5a1b1414e848b039e081c8cd820d2f52062c96b800904be4f64958935100be36ec6f58de303b20844070936c841b001c24581270a6a107441981ef1be23d746c48f0c840f10f400841cf800e16ac0e785951b39073e29a8007106607bc7cd41cda13a00420decb33002106ce0d98007024e16aa0d9c01104ca1d24a81942c835f3d9c81e8f8c83332d74b3d418b80223d8cb41876f1bf605ac78b41878bde08c209ec5eb0bde08e495880ea8033073c5bd40078022001c2b9941c800f004400c86c50d86061c0038015050e17949f4401980220ee400c813d1c76507209ec01100324a3c38d83b9209a2ccc9b08187000e169c00a833f027a555cb7182a72d021bf434180990a6a26e40c581a3055a0f8409081af15ba3ea43178f54831726e429a883301ae3e8a09ec01100324a3c38d83b9209a4d842d38015027a5b440cc8099278e36744dc85351066062a0ccc011027a10a44ee413d8022006409e928f0e321c6c59983b926c2061c00384c70af219ec5448bd706dd0066008928f0e3a061c2d38019087610cc8b383ce803300440c385a714424a3c38d8b3307724d8453e801909c904f60088b3307724d840c385a70f4a0ce471e813d24b1052600a81488287406424f80250056) (ReplayFast.packedGroup 6 0x39b401083b11d5a364406d805b0b1a3b2c0f180811d3a0a4c0cf8e971d9e0c14285824305aa0b5c8298ea2810300447668d9101863b0c22b87491e2609cc15e94fb04ae19dc0e5404b8096008432e93ac80f3001c1a7404b80420ac400880071d9a00846c880c30eda3b0c87095d30c4a468c2d2859526423b3c04a90d88077029c563402d814e2a72006c01100420ec40088007001a099401d862d004200b403c808d0102231c44e809307e21db404580070c5a0f740d08b4b029a08c40254093800e2d62025c239030a57c402540818076003431b863103fa17bc0318080811b001c01d8265005a01e4aaf8093011a2f6a049c2652abe00ec016807907e22d3c046c5f50c6223244559694805b0234016800d04ca00ec75f8f0b141a001c02e80fd0c5a00840b481671bda3d648c982ab053e089cb728faf1ed63dfc0c781ed03ce08bc0958fb31e76200c2f783e6811b001c046878107ba24541ad9200811b001c01d862d0117089c040c00704ca01ac006803b141a02645438a8507e2024a016c00d04ca00ec01083eb005a0e240408b0d25b2001c01087810712575c21c93d3064a0c8417e847503ea4bb4ae5808b013a1644046409d804210e40fa838902ca2a345f1801d1c7240bc04e408d8462092c22f8dda811718b43c085ef04b23d047b08ecb1f263e047c38fc703a6037c0c8918d01fe017c1198805217e1b9405b4081800e00840168781071207d41ee8110805b004401d8265001a0234040802d00420ec41f58b4d01160612016c0070c5a28340589321005a0612058c007141a0f240108095016208248bd82ab05620bd45788a1902ce29e2058c1750c6e231c4598e470309020600383eb001a099401d862d00420204035408d800e0994046806b07d6003401d862d00420206506808101262a1c04cc20302463a22049c265007618b41239084811b001c1f5800d04ca00ec3168781141a2c34049802d0472023402583dd2be102360038a0d046215545ed402d8c5a1e042f7802d0119024e003801100420ec423a408d800e3b2c78a816702d23d8426f8df8801b004400380930236099401d862d0f020084a5b813f07620234aeb8475047206141ee9151010e218c59a9723001a039a049c01100420ec40038265027e00ec08d808d04725234a5b878107ba45448bc81852d3e218c3918e1d0095023679a8b4d00f2022e39e90968113001c079822c810f001c90e403b84ca2dec00885a5002220ec0088007007600841d880871692283409f8a8501a61dbc1008e890c7e58fc0a140878022001c01083b100762d2450685e3027e2a14069864704023a2201dc011000e00841d8803b00f228341f8812717b6021c11a85e30bfa3be454340878022001c010876f141a00ec1f883b100f2049c5ed814f07d6021c78b80890bd618fc77c8edf150e0f7404f8da1018605b42b340898022001c0a787a30ca63c540fe85fd011a2a1c1ee81850479021e00887a31afa590c3294079800e2f4c1f88b4c807700442d2803b0022001c010813f141a0ec43c080792b5e575c23a90f1216e025203cc011004204fc5068b6f07623afc09180d3151a053c785813725b2058c0d685fd011500ee0088021141a0ec43c0818f00f2021c6cd863f1e163d640b581671bda3afc158917b0556222cb408f911cba3dacb08803b1f6d021e0088079004228342f183b10f46194c7d99643043a3c2c80c8fb1010e1c8c07585b51e7606a4add4087802200843b78fb50ece063c0f281930a3a3edc0438ded02d2030c75f8faf1c2a06e40cc408780420ac48bd8d7b1f22397401d8f6a80f3004400380210ede1d9c2f183b10f461e04aeb847522a201e432992fb01620c840f2800700221e0401083b108ea4c2c2524079800e0f7423a95d70bc607e431f838300f2075c1e38b3480f3001c23a83dd0c5501ae0538a8a8067040c0be4021800e0044049806b0042089cb1f85a501761292010c01100f2008436280790066024c7cd81ef239202d2010c0111f3601ac04980331f4a3c4c0618de522f6401c00e802103ba07bc37a84b90e921dc203cc06b012601e475b91931bca00d400891931bca063c01980890ed21b1424584cf0386021c72b40898022464c6f2818f0066413470e84570112395c95581bf034e0392044c00701a2479497987c705aa1f4c04484cf23a62dc4161406b8022024c03587a30176026496b92be817700442d286c304fd01ae035809980f23adc049813080d700440498079013202ec8bd806b0b321b1416640bb9ea2379406c80791d6e00d404985ab0af600cc2ca93671e05026604985ab0af63d4403c8eb71f3602646f285951e065a1c81187cb26310266008803322f601aca1585990d8a07ba049c0bb0022169c00a8099008e41340498128813300442d3801500f20264a0280938066035c08e4079802200cc049904d1f4a01e400a85a70aee40647cd80c31bca45ecb40970d2c4e0b445228a3d147217d47d140798022024c7d2803304ca04fca5b80790e8e1dc43d185ab0b1203347cd9489018607bc6f286f5012e2aba066cb5f1c2a042c0ca40798022024c7d2826525ae4ac402484a3017e1d24b4087711bca1dd406182d31f3601e410740bb8022005480c85a700664b5c4e086a11f45024e0088265007e3e6c3b2876900661b1436192d72562)))) (q (q (ReplayFast.packedGroup 6 0x3c94bcf879b1c2a464cb5d828f03520ae2033c57b029e3b6c02dc0ff0949003e004805b01b2020400a80cd01fa099436c86d70116003c0e380d480b702c42bd807b00b6043c044405b8af601ec004810f04ca15ec033805b014e01cc1a28e0b0cae036c110823901ea035c04bc06901d502461a283f12ada4d2c1d08ee680f74fa40728047011a1dd4004813d01220054074801501ca011c046877500f60054aa5809700e2061c60780792485025e0728047011a552c3bb8775017a42942bb817b0325024609e80e5008e02340048265013e148407b816d012e02f404890a51c2a06140c9c19d030d025e29080e5008e023413280972f3e5b149e795671c2a061c144819c812f14840728047011a1bd48bd8097030e02dc18a8589042a0aea0c3c04704ca0b04161828504e103de0728047011a1ddc3ba809b2392580422c822516da06a204fc13d00120394023808d0eea0994010812d00120084248813d01ca011c04687770eea099407b8193013e0b041618285180d03de07b80b6827b034c0728047011a1dd4081800904ca061c0d1812f027a00ec02c81d112162dd45689409175d07465778081171a4f0c63a41a3804209940a44187825e02d40a68f55008a36ec8bd84f8827b04f4066416d801216aa09ecae1177231ac8608c9c825f099400a800e825b064c03740d3801250dc646406f8136302c111806e815702ac84540bb830e04f2028c53510660082004c0bb0012049c0028357094a05d40968dde801309940d981bd027e049c00280d3034639ac00480511b1900268bd8003055e0ad41518e951d4e429c00440d393d6034c1f8816d002204bc06b40bb836602ea08ec20901ad021e08e808681d7406496a80ea80630734018411781925c1208ac117022a05c20e7cadd069a2afa0e6c5ed0bfa324a070c0ef04ae03820e4c0ef0ea505760cc848a81a3016421b80d0800f001c0ae41c3800e0a02008c00704a100160028010837f0724008411f823e00420dec83b002106e6ade8010836f07cc00841af800e46120d6c0072c9906a600387f2834f001c22d8010834b001c1158010833f3c24008419d800e0bba021c0430021066660b8010832b004400382288327001c1cb419195b600420c6c84500210616003900283031dac008417f800e0dfa0bec2f1002105e60038e0e82eb001c23a416d800e09ba0b5c00713950596003963e82af4e6c008414d800e0a32098c007288504ae448801082475104008411d800e575a089d5bb00210446a7c8010821754ac0084109a8a20042083d4b90021040e826801081ff001c99040fd8f3a004207dc7a3002103e63b3801081e71d2c00840ed8e920042072c7470021037e3a2801081b7001c55940d9800e2f6a06bc00717a503560038bce81a3001c5e640cf800e2a1a066c00717d902de0038340816b001c11340b1800e28a2053c00716b502860038bf8813b1afc0084099800e2e5204ac76f002102363b880108117001c5874089800e2e5a040c00717fd01ce0038bf080cf001c5fb405b800e2fa2025c769002100de3b680108063167463a4029804200a4756804b1d9a00c414f82ab1d3a3a5c180822f22f6000c06a82dd105a40c4ba98ecf0d0a4ac48d18ad521a500c600880291d5a364406d805b006e012c0408ecd002a00841d880c30b2a16347618e6d1d96115c8a4848b2f3e078ca91803100a653ec2678d831d2e000c76782dd060a2412025c2c7002100de0088021006e1dbc766403780960044003803700420ec46c880c30b563b0c09484572822490c8c58ecb29f20324990808d01ad00de01b804b80420a7c74e82ab1d2e08bc0148ead06020adc766917b0006035416e90311d9e20b4ba986851b2900de0088007000a00a475680210762364402d80db0ede3b340618ec32ba6115ca0892430d0a462c76584751d9e0dd475f40298022008415980290b4a169c1588d911d9a012c06190191d86115c7184029800e004401082b31d9a3c4c14c8e9d054a3a5c11782b1076200dc3e287ed10024e1c76780290af614742ca8e6d1ce63afc6e48095073639dc0f8878d2b960f1c019c1770b120672014c011000e008414c8e9d054a3a5c01b87c51002022411782b1076200cc0b181611b3656bc0e880291d963afc039830d0a0e09ec3b3804b02f23b1c34294f480670044003802105323a741528e9705663b3401b87c510024e1c767822f05620ec47368e731d7e4654019809501e6021a019c011004200dc3e28e6d05323a741528e97045e20047398ebf1d9600cc0338e7707920f1c75197ed0d0a0282033ce6d1d96078c3ff87ed02060e6c0be85ed14c500ce008800703c6008414c8e9d054a3a5c11780370f8a20047398ebf0ffe0ec4ae580d703e200cc73b40378022001c0448021056236441528e97006e0acc76683b10302019c0458ec3002a490c0649321011b058c04a4089800e00841598ecd1e260a6474e82a51d2e08bc1588d91019e036474480892642593404394151cda3afc73b80652235022e003802105323a741528e97045e0ac46c8803705663b340c080670b563b0c2ca857b08ae39b404a80f326425934043941509423afc73b8685061a5fd2025c0111b2200843b7804b1d5a036c7668767018640647618ec72ba6580c05986a70526414c7678e970f5e3a8a040c5950022) (q (ReplayFast.packedGroup 6 0x15f408282cb11c241fc17c826880170fc442b8859109621bca8940018dbe02841a286eb0e720fc4020805d0002002c05196d921962164127886f104a5284210404180a60fc41a286e90dd61ce4017904b25261a2413a868700ae078c028886d10de212c474888106c250840808041049e20843f682c505b258cc032845304d9014621180510841014e1a286df0dd21bac39c805280af3c74028934a80a70fc453889c5005e3bea028c1d501c500be3e08859121a21bc3c48423005e1082026c657068a0fc439c837b10b623443464049868a241c484890d1096216443983612d224a4a004c29f0011011e07c800880870ac4004403f8556002201cc095001100de01b80088057011c01580b5035e059432381270c7e050a01ad4b318cd00ae01a803900564fa201cc009006e071a01ad55b0057002401b802b0366049c0218fed033d00ae05a80b30489009e5ab809307e22e32011c6f70a360442010c0390011005e08885130321002601080150012008400a8027018a127a004c017000a03f4004826502ae07da010c017000a16ac07e82c90b1a0084091811109361bfa010c01702060224349858d0221007630e85130221005e00e8009002e03ec0ab8b170012005c09380fb0256008a00ec021002e03ec004812b003a049c011c5e1167500761328017001206cc09f801d01f6055c0958127004607bc02c843701a22aec0908b628047005c00480fb02ae06cc2458265027e278475a401d802e06cc00e803b0043005c07d800902ae071c9f4401d802e03ec00481b302ae2c8200bc021002e002414580472f36375400e8c6f261601f4380401d8012005c145812b0eee011c01082bf2f36007401183952652307a00ec00904ca03040ad801c80470024079839d02a616541094021802e0084011800904ca2af4015804722f6002408f8d8b030900ae00a81f68043005c09780208047002432e809d28ce070433d829502a2076c0268abd1cdd00860048265157a00760be81f6802f008401185950012118cb4782410942031405f801700e24f3c151801d03ba199a00bc02308c63fcc25080ff2646163400b80508043008c2c4810b0011005e01180211fe6005413294b70056009c2ca8061002e14d46ce81c925050086011859504ca008412f80351e0200fc419936f02d203fc0248eb4807f008c95897ab025d00d60118021008a4ac42c68595002a189406280cb017e03fc02d8833007e00d4077914900a63c94097403584ca3ea47aa8f071d7623fc3178035031e43da01fc00900c2005413284dd291a385401f80571e1e0dc405b82c280b701841328d9d007e04e2028d53726fe37aa011c02301de3a4a025d3350239008e00480f304ca0d540fb801b0046009c992400f804a0952004c009001e05840b1802b0192127a007c5950013003c077805b0302197433d877501ca0144025857b0206002450190192486126406297b3022a09540e685ab02b23ea202dc05b001e0144130804b0af603bc23b84a500f20b0202dc04b0af60d5a028c00f01de519ca9d805a8097003c02580d900a2519c0334051801e0984025817e809b0054057404b801e03bc025865d0cf6519c0728009009a005451181590aee580c0288f071d760a54170404d809600242d5800f01de060432e946704ae07043ba80e5001202bc7f68e4f0395012e0048265009631b400a804d14de31645df8b8503f6322a026c00f01de040c652404b801e03bc081804b18ea003c07781030012005407680e1011a01cc3ba87771fda393c0e4801d009a01bc03d8fcf1c021b0203dc2c100f21282037d17b2edd019e00780ef002a038402dc6832ace0dbc14780bd279d013600780ef04c20d2c1b7404b8e720134132800f002a0024097804b143a2e9c5ab8bb5036202ec463908a809704bc07783f100ce016c025406784ca2dec50680bb018d016e09780ef0206024405d937e809b003c0778265175e2dd402586df18e1012e1a283f109ce1efc1d083b2801f012c0588265009628340078009009a28741a2873d00f60fc4537812f14c629a449280bb0db23c74773934d269607fc105827704c6090a025c00900de2ed403780670012003c026804b00f60824040805b0c66231c44e8265174e2d5c5dc805926bd0206037804b04ca2e9c0928b5680df019c0268009001e01ec39e83f101a6082496180bb025d019e004804d025e033436c808b0dae01bc06a405b84ca17ac05d80b5027e02b409a944a809b00242d5804b801e0024132801500b6283402885e5009a012c50e8a6901621b64033819b13e9019e36c8a55218217d44f3934b2ada28b44fd404d80b602c450e800900b601442f2807b001e099450680150122013404b405b802a01ec004805b002a01ec1ab8265002a003c3c0807b1b3a3854bd480670042097c96b84a51b2a379c6f581750f060b8a033c01500f65c52007c07b00ce003c00a810e801f019c07e80df001e002413285ab013604bc0cc883307c202041a68e211859026e2d580210a6a0664097408981fa0b24250408184ca2dec5da8c89068a062c5314067801e01ec0048c9314ee08240408067178d020664e800900e6003c6498a77041231d404088d300df00541ed806e81030054132813f13d60502039cc930a6a57fc010406f80f6002413285e900de026c09681ad09fa) (ReplayFast.packedGroup 6 0x2e9a003c003000e00840134007801e002400180050236002c003814f11fe2e3409b85fd00c5001e003812716e9002e0038127001200ac0018b8d170a2dd4000814f05063732003c00906ee000c5bd800b03fa00ac05a8b8d000e2e1405d8eaa80172dec00582090125002e002800b001e23fa005cb7b0012000c002811b171a1cf496185ef00c500260108b56800b00241328005002203ec03b92ca8013099400280030042009c00780210006004c043800504ca2dec00881c300123c3c0358133171a024c0058a97029a1cf479092c3021a102a004c00f000a09945bd800300120f84a5b800d2cf62dcc0538b69041210dc7ae4013800a099401e801280130f840044013801e2dec09f80b51d06082410180ce802309940028b128017003c1328b7b171a2dbc5ba908901250016005800500420262005c0050016004407d8015002600140108baf002e4a242669308802f2c2400b81bd1551005e796907301510056007800b000a313c010800f037a00b2005c005002a004c00580051cea00845d74015801e00845d34013801e002c00a8209024e00141ae8021174e02ac79081b1003e08c43fc88c700c2004c0b78637027e02d40a380450d6900560938005002300845da400b800a000c0108bc6800b003c00280d7068a5454234817f021204c2004c535005100160078003000a00240058ed9189e049c624400b801e000c0028c608013003c83b885111461fec4248855029e4a4cb57816f1596012c1ee8113189d001683b88511146247446588491fb60d1499a95252a2a15041a28003000a049c00580590022002464940118412023c93a400983f6524ca1189b3186e322456e85eb01ce1d4a002c3450006001411a80830016016463a8c2f18d6524ca11875300ea2b42002c03503f631d2001c00f000a16ac00180110012122c07e81772eed004600780050b56163401180108013003c00180050b5603f400482c90b1a438422b9149020e04443538c292a46006c20a84da8013003c00285ab009e002400180e1090e3fb40078265027e00142d580fd01be16242c68177005e072c78989110289004607e80328013003c00285ab0006002410280112cda00542f491b4802b003c06f8003001200142d5820502ba03f4b8f8469002a4f1444e94472f6a49bc0bf4015801e5622008c00f032a02e400180fd005600140c68179034a11a4010826501be066424590472b261b9c15e824904c2077c1a18011278a2294429835f16c900460078b22801303f40d0800f00fe000c00280fd01be122c122971f037e513c13081b50e420f242014003800a03f400185350342003c00285ab0006007429e80f1034e099409f8009006e00ec02c8011141205ac6c380c31d19004693c80168013003c132813f000600140d3800913ae003c132813f000a002450481092e7d00260a68e848007003c13280050b5600948bd81a5002a00c40e2803b0042002401f804300222dec09d80290006010402c825d1d3e3a647588437166d01060e28aa52a2a0d145504011801e09940028037020e0fac2d5802522f6069400a8031038a01040148e39002205348424041801e00142d5802522f6069400a8031038a09940a688ff1d0a0974746403b801e00ea018c0fd02ee00c201bc00f000a16342d54015801e005400285ab004a45ec02181a501fa05dc0db80df02e200c42c38479020e37141e49713037100c6007826501be06acb734015801e00142d58025007e1c8c8bd80430b1a005401182f52efa00be2c680fd05920622012c0fd059216242c6817703b6008c0c480250495008e1e38106802b03f40bb81db0b1a0f14083400f802a00dc01c8265005e003c064846d093e1df4b2f945a801f003c0208023278e00c4072803922b200dc2f2819b0dfa0054132802f1b72490c06280bf00f255ac9e781e100a9008e020803101ca003c01c8015009a15e49218457018a008cb0184892ad60782011c00f008201342bc8015248602fc9e7802f248204a4a089019008e06cc0118e6902be5c14028814d05510146020802f007206cc0118833039e1ad40228d74809b00dc018857324f21df4a2d4047836600bc13285350bca0522020c0310aee01041ed92792ab5010601b857502e500c60d98031002a0d5a018c00f007200540208265008e085c08797152032574c6ca92d7094a0d6c1a98025019205d423b97050796063cb8e806d048a0b5401881971f063e244f28e651bfa0c1c08c4041802a4b5cb6f8084804700bc0c1400f806e06cc00796a70169003e2b68265005e05240178041002a01a401c871b0366008c4dc856d0aa215bc391901903ca045c007404180721c6c8bd85711ba615b400a826500120a5c14340238e361c8c00a810f00460792017c03702a9002e21b858e8003000401086df1785000600086df17310006005804d0d0e017c02080010dd21bac39c83f1005e4a4c02b805103c621b4437884b1102508483b824d0ce209ac13680dd02d20d9a026c001068a002c8258bad0099010636c80018002002e36f80a080031b7c34287810002002c53882912b0e4dfc0d983de80030d14424906110aa0004825400b94e231c4ac3801507bd000639c86eb0dd2000402f868900164a4c34383f1068a21bc48484230842508c0ec832b0646408c36d82df06be213c42488830f66))) (q (ReplayFast.packedGroup 2 0x140038125000631840078007000a049406b8009174e0d1402494a90e7a4204000850b00164a4ca58837b02ce052c624830f014a049c117801904b6099c842400b801e0014003812501ae0124a54800118b200ac1ea88af11fe046c42c886f20fe00640938c4920ae018a004c00f000e001409280d707e2) (q (ReplayFast.packedGroup 1 0x5ed2001c001000629dc1328a0d000e00140108a1d016609841a283f114de43640dd83b3064e09cc2bf93fa800f00040584005a50600061328021001e) (ReplayFast.packedGroup 0 0x1c80030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37472 : (runProg 6 (evenMask 217) (s37472,get4 s37472 0) p37472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h84 h93 h99 h100 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37472 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3443,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z770,(R Z4784 u76 76),Z770,Z770⟩,⟨(R u93 Z1582 93),(R Z5657 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2423,Z6885,Z2423,Z2423⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3654,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z943,(R Z4933 u117 117),Z943,Z943⟩,⟨Z1746,(R (R (R Z5832 u56 56) u117 117) u120 120),Z1746,Z1746⟩,⟨(R Z2611 u118 118),(R Z7072 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u1 Z396 1),Z3875,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1135 7),Z5211,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),Z6222,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z7249 u28 28),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u93 Z631 93),Z4435,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1368,Z5406,Z1368,Z1368⟩,⟨(R Z2212 u44 44),Z6730,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3211,Z7624,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z804,(R Z4828 u76 76),Z804,Z804⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5699 u56 56) u100 100) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2448,Z6905,Z2448,Z2448⟩⟩,⟨⟨Z296,Z3712,Z296,Z296⟩,⟨(R u84 Z1005 84),Z4959,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R (R Z5863 u56 56) u117 117) u120 120),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R u99 Z2655 99),Z7107,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z452,(R Z4019 u76 76),Z452,Z452⟩,⟨(R u71 Z1172 71),Z5271,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,Z6382,Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z7321,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4611 u56 56) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1390,(R Z5460 u117 117),Z1390,Z1390⟩,⟨(R u108 Z2269 108),Z6759,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u126 Z3294 126),(R Z7754 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3546,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),(R (R Z4855 u76 76) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1652,(R Z5748 u117 117),Z1652,Z1652⟩,⟨Z2489,Z6938,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z324 71),Z3756,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1021 84),Z5013,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1898,Z5998,Z1898,Z1898⟩,⟨(R u84 Z2696 84),Z7146,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R Z490 u76 76),Z4095,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1232 u120 120),(R (R (R Z5307 u56 56) u117 117) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2083,Z6502,Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z7389,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z695,(R (R Z4697 u56 56) u120 120),Z695,Z695⟩,⟨(R u93 Z1476 93),Z5502,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R Z2321 u61 61),Z6791,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3339,Z7835,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z141,Z3609,Z141,Z141⟩,⟨(R u84 Z903 84),(R (R Z4885 u76 76) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5787 u56 56) u120 120),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u121 Z2542 121),Z7024,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3824,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u54 Z1092 54),(R (R Z5044 u56 56) u120 120),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z1946 u46 46),Z6098,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2837,Z7200,Z2837,Z2837⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4272,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5362 u100 100),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2145,Z6662,Z2145,Z2145⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7480,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4745 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1541 126),Z5631,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2388 126),(R Z6840 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3449,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z777,(R Z4793 u76 76),Z777,Z777⟩,⟨Z1588,(R Z5672 u100 100),Z1588,Z1588⟩,⟨Z2428,Z6889,Z2428,Z2428⟩⟩,⟨⟨Z269,Z3665,Z269,Z269⟩,⟨(R u84 Z950 84),(R Z4940 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1758,(R (R Z5840 u56 56) u120 120),Z1758,Z1758⟩,⟨Z2626,Z7077,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z418 65),Z3883,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1143 7),(R (R Z5219 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),Z6298,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R Z7256 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u93 Z641 93),Z4467,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1373,(R (R (R Z5412 u56 56) u117 117) u120 120),Z1373,Z1373⟩,⟨(R u108 (R u99 Z2217 99) 108),Z6736,(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7685,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z809 u76 76),(R (R (R Z4835 u56 56) u76 76) u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1634,Z5711,Z1634,Z1634⟩,⟨Z2452,Z6914,Z2452,Z2452⟩⟩,⟨⟨(R u7 Z306 7),Z3718,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1009 84),(R (R Z4963 u56 56) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1830,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1830,Z1830⟩,⟨(R u99 Z2659 99),Z7120,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z462,(R Z4047 u76 76),Z462,Z462⟩,⟨Z1184,Z5276,Z1184,Z1184⟩,⟨Z2052,Z6406,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7332,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z681,(R (R Z4639 u56 56) u120 120),Z681,Z681⟩,⟨Z1421,Z5472,Z1421,Z1421⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6766,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3315 u120 120),(R Z7766 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3563,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,(R (R Z4864 u76 76) u117 117),Z864,Z864⟩,⟨Z1656,(R (R Z5758 u56 56) u120 120),Z1656,Z1656⟩,⟨Z2495,(R Z6961 u28 28),Z2495,Z2495⟩⟩,⟨⟨(R u71 Z331 71),Z3760,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1047 u29 29),Z5019,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z1920 u117 117),Z6022,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u54 Z2722 54),Z7161,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z497,Z4191,Z497,Z497⟩,⟨(R u57 Z1245 57),Z5314,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2097 57),Z6530,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3047 121),(R Z7413 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z701,(R (R (R Z4712 u56 56) u117 117) u120 120),Z701,Z701⟩,⟨(R u93 Z1487 93),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2334,Z6807,Z2334,Z2334⟩,⟨Z3353,Z7848,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z163,Z3613,Z163,Z163⟩,⟨Z907,(R (R (R Z4891 u56 56) u76 76) u120 120),Z907,Z907⟩,⟨Z1712,(R Z5803 u117 117),Z1712,Z1712⟩,⟨Z2560,Z7042,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z363 71),Z3835,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1108,(R (R (R Z5051 u56 56) u117 117) u120 120),Z1108,Z1108⟩,⟨Z1957,(R Z6130 u28 28),Z1957,Z1957⟩,⟨Z2842,Z7216,Z2842,Z2842⟩⟩,⟨⟨Z548,Z4283,Z548,Z548⟩,⟨Z1322,Z5372,Z1322,Z1322⟩,⟨(R (R Z2161 u46 46) u58 58),Z6686,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u108 Z3114 108),(R Z7528 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4749 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1546 126),Z5637,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2394 126),(R Z6846 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3455,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z782,(R Z4798 u76 76),Z782,Z782⟩,⟨(R u93 Z1592 93),(R Z5680 u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2433,Z6893,Z2433,Z2433⟩⟩,⟨⟨Z288,Z3689,Z288,Z288⟩,⟨(R u84 Z997 84),Z4946,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1762 u100 100),(R (R Z5850 u56 56) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2643,Z7083,Z2643,Z2643⟩⟩,⟨⟨(R u65 Z427 65),(R Z3976 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1149 7),(R (R Z5254 u100 100) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),Z6338,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7278,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z653,(R (R Z4543 u56 56) u120 120),Z653,Z653⟩,⟨Z1377,Z5438,Z1377,Z1377⟩,⟨(R u108 Z2222 108),Z6743,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3257,Z7700,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z35,Z3505,Z35,Z35⟩,⟨(R u1 Z817 1),(R (R Z4843 u76 76) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1639,(R (R Z5729 u56 56) u120 120),Z1639,Z1639⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6921,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z3733,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1013 84),(R (R Z4988 u56 56) u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1839 u35 35) u44 44),Z5958,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨Z2669,Z7126,Z2669,Z2669⟩⟩,⟨⟨Z476,Z4063,Z476,Z476⟩,⟨(R (R Z1207 u20 20) u56 56),Z5292,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2058,Z6438,Z2058,Z2058⟩,⟨(R u57 Z3019 57),Z7348,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z685,(R (R Z4663 u56 56) u120 120),Z685,Z685⟩,⟨(R u84 Z1429 84),Z5481,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6771,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3321,Z7782,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3569,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z888 u20 20),(R Z4868 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u1 Z1666 1),Z5774,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2500,Z6987,Z2500,Z2500⟩⟩,⟨⟨(R u7 Z335 7),Z3789,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u93 Z1060 93),(R (R Z5026 u56 56) u120 120),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1925,Z6046,Z1925,Z1925⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7170,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z514,Z4227,Z514,Z514⟩,⟨(R u121 Z1271 121),Z5319,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2119 121),(R Z6558 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3057 121),(R Z7448 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z705,(R (R Z4724 u56 56) u120 120),Z705,Z705⟩,⟨(R (R u93 Z1497 93) u125 125),Z5611,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2345 u125 125),Z6823,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3372⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),Z3618,(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨Z915,(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),Z915,Z915⟩,⟨Z1724,(R (R (R Z5811 u56 56) u117 117) u120 120),Z1724,Z1724⟩,⟨(R u54 Z2579 54),Z7053,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u71 Z367 71),Z3859,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1119,Z5195,Z1119,Z1119⟩,⟨Z1965,Z6162,Z1965,Z1965⟩,⟨(R Z2848 u56 56),Z7227,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4311,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1338,Z5380,Z1338,Z1338⟩,⟨(R u108 Z2166 108),Z6713,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3119,(R Z7588 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u71 Z745 71),(R Z4774 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1560,Z5642,Z1560,Z1560⟩,⟨Z2405,Z6858,Z2405,Z2405⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3470,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z794,(R Z4808 u76 76),Z794,Z794⟩,⟨Z1598,(R Z5692 u100 100),Z1598,Z1598⟩,⟨Z2439,Z6899,Z2439,Z2439⟩⟩,⟨⟨Z292,Z3696,Z292,Z292⟩,⟨(R u84 Z1001 84),Z4950,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u99 Z1803 99),(R Z5859 u117 117),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2648,Z7093,Z2648,Z2648⟩⟩,⟨⟨Z436,(R Z4007 u76 76),Z436,Z436⟩,⟨(R u71 Z1165 71),(R Z5264 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z6358,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z7290,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4579 u56 56) u120 120),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1384,(R (R (R Z5451 u56 56) u100 100) u120 120),Z1384,Z1384⟩,⟨Z2228,Z6752,Z2228,Z2228⟩,⟨(R Z3261 u125 125),(R Z7742 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R Z4850 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1644,(R Z5739 u117 117),Z1644,Z1644⟩,⟨(R u108 Z2481 108),Z6927,(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u71 Z318 71),Z3741,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1017 84),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1879,Z5978,Z1879,Z1879⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7134 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z486,Z4083,Z486,Z486⟩,⟨(R u84 Z1219 84),(R Z5299 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6454 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u57 Z3029 57),(R Z7357 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z690,(R (R Z4681 u56 56) u120 120),Z690,Z690⟩,⟨(R u84 Z1438 84),(R (R Z5496 u56 56) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6782,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3326,Z7803,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z897,(R Z4876 u76 76),Z897,Z897⟩,⟨(R u65 Z1692 65),(R (R Z5780 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),(R Z6999 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z339 7),Z3806,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1079,Z5036,Z1079,Z1079⟩,⟨(R u54 Z1934 54),(R Z6062 u28 28),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7191,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z535,(R (R Z4244 u56 56) u120 120),Z535,Z535⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5349 u56 56) u120 120),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2126 121),Z6610,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3069,Z7456,Z3069,Z3069⟩⟩,⟨⟨(R u7 Z714 7),(R Z4736 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5621 u117 117),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u126 Z2380 126),Z6833,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3632,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z938 u20 20),Z4921,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1735,(R (R Z5820 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2602,Z7066,Z2602,Z2602⟩⟩,⟨⟨Z386,Z3863,Z386,Z386⟩,⟨(R Z1127 u118 118),(R Z5204 u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1974 u118 118),Z6190,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2869,Z7242,Z2869,Z2869⟩⟩,⟨⟨Z621,Z4343,Z621,Z621⟩,⟨Z1358,(R Z5399 u117 117),Z1358,Z1358⟩,⟨Z2187,Z6719,Z2187,Z2187⟩,⟨(R u126 Z3205 126),(R Z7594 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4780 u76 76) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1577 u29 29),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2411,Z6875,Z2411,Z2411⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3445,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z771,(R (R Z4787 u76 76) u100 100),Z771,Z771⟩,⟨(R u93 Z1583 93),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2425,Z6886,Z2425,Z2425⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3656,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z945 84),(R (R Z4934 u56 56) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1755,(R (R Z5835 u56 56) u120 120),Z1755,Z1755⟩,⟨(R Z2612 u118 118),Z7073,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u1 Z398 1),Z3880,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1137 7),Z5214,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),Z6226,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2876 u120 120),(R Z7252 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z632,Z4439,Z632,Z632⟩,⟨Z1369,Z5407,Z1369,Z1369⟩,⟨(R (R Z2213 u35 35) u44 44),Z6731,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z3231,Z7630,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z805 u76 76),(R Z4832 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2449,Z6906,Z2449,Z2449⟩⟩,⟨⟨(R u7 Z303 7),Z3713,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1006 84),Z4960,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R Z5866 u56 56) u120 120),(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,⟨(R u99 Z2656 99),Z7113,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z453,(R Z4023 u76 76),Z453,Z453⟩,⟨(R u71 Z1174 71),(R Z5273 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2035,Z6390,Z2035,Z2035⟩,⟨(R u121 Z2963 121),(R Z7322 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4612 u56 56) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1391,(R (R Z5461 u56 56) u120 120),Z1391,Z1391⟩,⟨(R u108 Z2271 108),Z6762,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u126 Z3302 126),(R Z7760 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3547,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1653,(R (R Z5750 u56 56) u120 120),Z1653,Z1653⟩,⟨Z2490,Z6940,Z2490,Z2490⟩⟩,⟨⟨(R u71 Z325 71),Z3757,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1022 84),Z5015,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1899,Z6006,Z1899,Z1899⟩,⟨(R u84 Z2701 84),Z7147,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z491,(R (R Z4111 u56 56) u120 120),Z491,Z491⟩,⟨Z1235,(R Z5308 u117 117),Z1235,Z1235⟩,⟨(R u57 Z2086 57),Z6514,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z7390,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z696,(R (R Z4699 u56 56) u120 120),Z696,Z696⟩,⟨(R u93 Z1479 93),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2323,Z6794,Z2323,Z2323⟩,⟨Z3341,Z7840,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z156,Z3610,Z156,Z156⟩,⟨(R u84 Z904 84),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5788,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u121 Z2547 121),Z7026,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3825,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u54 Z1095 54),Z5045,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1951,Z6114,Z1951,Z1951⟩,⟨Z2838,Z7203,Z2838,Z2838⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z4275,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5367,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6666,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7481,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4746 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1542 126),Z5632,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2390 126),(R Z6842 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3451,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z778,(R (R Z4795 u76 76) u117 117),Z778,Z778⟩,⟨Z1589,(R Z5673 u100 100),Z1589,Z1589⟩,⟨Z2429,Z6890,Z2429,Z2429⟩⟩,⟨⟨Z270,Z3666,Z270,Z270⟩,⟨(R u84 Z952 84),Z4942,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1759 u100 100),(R (R Z5844 u56 56) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2634 u35 35),Z7079,(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨(R u65 Z421 65),Z3885,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1145 7),Z5241,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z6306,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z7260,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4483 u100 100),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1374,(R (R Z5415 u56 56) u120 120),Z1374,Z1374⟩,⟨(R u108 Z2219 108),Z6737,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3243,(R Z7689 u28 28),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z810 u76 76),(R (R Z4838 u76 76) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1635,(R Z5713 u117 117),Z1635,Z1635⟩,⟨Z2453,Z6915,Z2453,Z2453⟩⟩,⟨⟨(R u7 Z309 7),Z3719,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1010 84),Z4981,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1831,(R (R (R Z5870 u56 56) u117 117) u120 120),Z1831,Z1831⟩,⟨Z2661,Z7122,Z2661,Z2661⟩⟩,⟨⟨Z465,Z4055,Z465,Z465⟩,⟨Z1196,Z5279,Z1196,Z1196⟩,⟨(R Z2053 u56 56),(R Z6410 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7335,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z682,(R (R Z4640 u56 56) u120 120),Z682,Z682⟩,⟨(R u84 Z1422 84),Z5473,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6767,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3317,(R Z7767 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z882,(R (R (R Z4865 u56 56) u76 76) u120 120),Z882,Z882⟩,⟨Z1657,(R (R Z5765 u56 56) u120 120),Z1657,Z1657⟩,⟨(R u108 Z2497 108),Z6965,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u71 Z332 71),Z3762,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1049 u29 29),Z5020,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1921 u117 117),Z6026,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u54 Z2723 54),Z7164,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z499,Z4195,Z499,Z499⟩,⟨(R u121 Z1265 121),Z5316,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2112 121),(R Z6534 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),Z7421,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z702,(R Z4716 u117 117),Z702,Z702⟩,⟨(R u93 Z1490 93),Z5598,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2336,(R Z6808 u28 28),Z2336,Z2336⟩,⟨Z3355,Z7852,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3614,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z908,(R Z4892 u76 76),Z908,Z908⟩,⟨Z1714,(R (R Z5804 u56 56) u120 120),Z1714,Z1714⟩,⟨Z2570,(R Z7043 u28 28),Z2570,Z2570⟩⟩,⟨⟨(R u71 Z364 71),Z3840,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1110,(R Z5053 u117 117),Z1110,Z1110⟩,⟨Z1959,Z6138,Z1959,Z1959⟩,⟨Z2843,(R Z7217 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z551,(R (R Z4301 u56 56) u120 120),Z551,Z551⟩,⟨Z1328,Z5376,Z1328,Z1328⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6702,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3115,Z7534,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z739 71),(R Z4750 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1553,(R Z5639 u117 117),Z1553,Z1553⟩,⟨Z2401,(R Z6847 u28 28),Z2401,Z2401⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3456,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z783,(R Z4803 u76 76),Z783,Z783⟩,⟨(R u93 Z1594 93),(R (R (R Z5684 u56 56) u100 100) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2435,Z6895,Z2435,Z2435⟩⟩,⟨⟨Z289,Z3691,Z289,Z289⟩,⟨(R u84 Z998 84),Z4947,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1763,(R (R Z5851 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u99 Z2645 99),Z7084,(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3983 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1158 71),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),Z6342,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2949 121),Z7281,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z654,Z4555,Z654,Z654⟩,⟨Z1378,(R Z5439 u117 117),Z1378,Z1378⟩,⟨(R u108 (R u99 Z2223 99) 108),Z6746,(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨(R Z3258 u125 125),Z7724,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1640,Z5732,Z1640,Z1640⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6922 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z3735,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1014 84),Z4990,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R Z1842 u35 35) u44 44),Z5962,(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,⟨Z2674,(R Z7128 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z483,Z4071,Z483,Z483⟩,⟨(R u84 Z1209 84),(R Z5294 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2071,Z6442,Z2071,Z2071⟩,⟨(R u57 Z3020 57),Z7350,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z686,(R (R Z4664 u56 56) u120 120),Z686,Z686⟩,⟨(R u84 Z1431 84),(R (R Z5485 u56 56) u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2295,Z6773,Z2295,Z2295⟩,⟨Z3323,Z7788,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3570,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z891 84),(R Z4869 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1668 1),(R Z5775 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2504,(R Z6993 u28 28),Z2504,Z2504⟩⟩,⟨⟨(R u7 Z336 7),Z3799,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1072 u117 117),Z5029,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1928,Z6050,Z1928,Z1928⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7172,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z515,Z4228,Z515,Z515⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5321,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 Z2121 121),(R Z6562 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3058 121),(R Z7450 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4727 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5614 u56 56) u120 120),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2346 u125 125),Z6824,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3373⟩⟩,⟨⟨⟨Z194,Z3619,Z194,Z194⟩,⟨Z917,(R (R Z4900 u76 76) u117 117),Z917,Z917⟩,⟨Z1726,(R (R Z5814 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2589,(R Z7058 u28 28),Z2589,Z2589⟩⟩,⟨⟨(R u71 Z368 71),Z3860,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1124 u118 118),Z5197,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1968,Z6174,Z1968,Z1968⟩,⟨(R Z2849 u56 56),Z7230,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4331,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1339,Z5381,Z1339,Z1339⟩,⟨(R u108 Z2173 108),Z6714,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3200 126),(R Z7589 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4776 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1562,(R Z5643 u117 117),Z1562,Z1562⟩,⟨Z2406,Z6860,Z2406,Z2406⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3471,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z798,(R (R Z4809 u76 76) u117 117),Z798,Z798⟩,⟨Z1604,(R Z5693 u100 100),Z1604,Z1604⟩,⟨Z2440,Z6900,Z2440,Z2440⟩⟩,⟨⟨Z293,Z3707,Z293,Z293⟩,⟨(R u84 Z1002 84),Z4951,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u99 Z1805 99),(R (R Z5860 u56 56) u120 120),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u99 Z2649 99),(R Z7097 u28 28),(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨Z440,(R Z4011 u76 76),Z440,Z440⟩,⟨(R u71 Z1167 71),(R (R Z5265 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6362 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2956 121),(R Z7297 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z674 u46 46),Z4587,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1387,(R Z5453 u100 100),Z1387,Z1387⟩,⟨(R u99 Z2230 99),Z6753,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z3263 u125 125),(R Z7743 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R Z4851 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1646,(R (R Z5740 u56 56) u120 120),Z1646,Z1646⟩,⟨(R u108 Z2485 108),Z6929,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u71 Z320 71),Z3750,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1018 84),Z5006,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1893,Z5986,Z1893,Z1893⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z7135 u28 28),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R Z487 u76 76),Z4084,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u84 Z1220 84),(R (R Z5300 u56 56) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2080 u120 120),Z6482,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3030 57),Z7365,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z691,(R (R Z4683 u56 56) u120 120),Z691,Z691⟩,⟨(R Z1443 u76 76),Z5498,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6783 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3328,Z7806,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3577,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z899,(R (R (R Z4880 u56 56) u76 76) u120 120),Z899,Z899⟩,⟨(R u65 Z1694 65),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2524 57),Z7003,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z340 7),Z3808,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1082,(R Z5038 u117 117),Z1082,Z1082⟩,⟨(R u54 Z1936 54),Z6082,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7192 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z538,Z4263,Z538,Z538⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5351,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u121 Z2128 121),Z6618,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z7459,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z716 7),(R Z4738 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5622 u56 56) u120 120),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 Z2382 126),Z6834,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3633,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z940 u20 20),Z4926,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1738,(R Z5824 u117 117),Z1738,Z1738⟩,⟨(R Z2607 u118 118),Z7068,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨Z387,Z3864,Z387,Z387⟩,⟨(R Z1128 u118 118),(R (R Z5205 u56 56) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1975 u118 118),(R Z6194 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z2872 u117 117) u120 120),Z7243,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R Z624 u29 29),(R (R Z4359 u56 56) u120 120),(R Z624 u29 29),(R Z624 u29 29)⟩,⟨(R Z1363 u28 28),(R (R Z5400 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2189,Z6720,Z2189,Z2189⟩,⟨(R u126 Z3206 126),(R Z7595 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z754,(R (R (R Z4781 u56 56) u76 76) u120 120),Z754,Z754⟩,⟨(R Z1579 u29 29),(R Z5649 u117 117),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2412,Z6876,Z2412,Z2412⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3446,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z774,(R Z4788 u76 76),Z774,Z774⟩,⟨Z1584,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1584,Z1584⟩,⟨Z2426,Z6887,Z2426,Z2426⟩⟩,⟨⟨Z247,Z3661,Z247,Z247⟩,⟨(R u84 Z947 84),Z4937,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1756,(R (R Z5836 u56 56) u120 120),Z1756,Z1756⟩,⟨Z2613,Z7074,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z402 1),Z3881,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1139 7),Z5216,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),(R Z6254 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2877 u117 117),(R Z7254 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u93 Z635 93),Z4443,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1370,(R (R Z5409 u56 56) u120 120),Z1370,Z1370⟩,⟨(R (R Z2214 u35 35) u44 44),Z6732,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7659,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z806 u76 76),(R Z4833 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5705 u56 56) u100 100) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2450,Z6911,Z2450,Z2450⟩⟩,⟨⟨(R u7 Z304 7),Z3715,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1007 84),Z4961,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R Z5867 u56 56) u120 120),(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,⟨Z2657,Z7116,Z2657,Z2657⟩⟩,⟨⟨Z456,(R (R (R Z4037 u56 56) u76 76) u120 120),Z456,Z456⟩,⟨(R u71 Z1175 71),(R (R Z5274 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2041,Z6394,Z2041,Z2041⟩,⟨(R (R u121 Z2964 121) u125 125),Z7327,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z679,Z4619,Z679,Z679⟩,⟨Z1392,Z5465,Z1392,Z1392⟩,⟨(R u108 Z2274 108),Z6764,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 Z3303 126),(R Z7761 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3548,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),(R Z4858 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1654,(R (R Z5751 u56 56) u120 120),Z1654,Z1654⟩,⟨(R u108 Z2491 108),Z6941,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u71 Z326 71),Z3758,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1044 u29 29),(R Z5017 u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1902,Z6010,Z1902,Z1902⟩,⟨(R u84 Z2707 84),Z7150,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R Z492 u76 76),Z4116,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u57 Z1239 57),(R (R Z5310 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z6522,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3045 121),Z7395,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z699,(R (R (R Z4709 u56 56) u117 117) u120 120),Z699,Z699⟩,⟨(R u93 Z1484 93),(R (R Z5506 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2325,Z6795,Z2325,Z2325⟩,⟨Z3351,Z7846,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z159,Z3611,Z159,Z159⟩,⟨(R u84 Z905 84),(R Z4888 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1703 65),(R (R Z5793 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z7034,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3830,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1103,(R Z5047 u117 117),Z1103,Z1103⟩,⟨Z1954,Z6118,Z1954,Z1954⟩,⟨Z2839,Z7204,Z2839,Z2839⟩⟩,⟨⟨(R Z545 u67 67),Z4276,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5369 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6670,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u108 Z3105 108),(R Z7491 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4747 u76 76) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1544 126),(R Z5634 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2391 126),(R Z6843 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3452,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z779,(R (R (R Z4796 u56 56) u76 76) u120 120),Z779,Z779⟩,⟨(R u93 Z1590 93),(R (R (R Z5677 u56 56) u100 100) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2430,(R Z6891 u28 28),Z2430,Z2430⟩⟩,⟨⟨Z271,Z3670,Z271,Z271⟩,⟨Z958,Z4943,Z958,Z958⟩,⟨(R Z1760 u100 100),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2637 u35 35),Z7080,(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨(R u65 Z422 65),Z3886,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1146 7),(R Z5243 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z6310 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),Z7267,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z647,(R (R (R Z4504 u56 56) u100 100) u120 120),Z647,Z647⟩,⟨Z1375,(R (R Z5416 u56 56) u120 120),Z1375,Z1375⟩,⟨(R u108 (R u99 Z2220 99) 108),(R Z6738 u28 28),(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,⟨Z3246,(R Z7692 u28 28),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3501,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,(R (R Z4839 u76 76) u100 100),Z811,Z811⟩,⟨Z1637,(R (R Z5714 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2454,Z6919,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z310 7),Z3722,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1011 84),Z4985,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1834,(R (R Z5872 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2666,Z7123,Z2666,Z2666⟩⟩,⟨⟨Z472,Z4059,Z472,Z472⟩,⟨(R Z1203 u20 20),(R (R Z5282 u56 56) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2054 u56 56),Z6418,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7338,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z683,Z4647,Z683,Z683⟩,⟨(R u84 Z1425 84),Z5476,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6768,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3319,(R Z7768 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z884,(R Z4866 u76 76),Z884,Z884⟩,⟨Z1658,Z5768,Z1658,Z1658⟩,⟨(R u108 Z2498 108),Z6976,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3763,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u93 Z1051 93),Z5024,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1923 u117 117),Z6030,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2735,Z7165,Z2735,Z2735⟩⟩,⟨⟨Z500,Z4215,Z500,Z500⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5317,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 Z2115 121),(R Z6538 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3055 121),(R Z7444 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z703,(R (R Z4721 u56 56) u120 120),Z703,Z703⟩,⟨(R (R u93 Z1495 93) u125 125),Z5602,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2342 u125 125),Z6818,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3357⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3615,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z909,(R Z4893 u76 76),Z909,Z909⟩,⟨Z1720,(R (R Z5808 u56 56) u120 120),Z1720,Z1720⟩,⟨(R u54 Z2573 54),Z7048,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 Z365 71),Z3854,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1114,(R (R Z5054 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1961,Z6150,Z1961,Z1961⟩,⟨(R Z2846 u56 56),Z7222,(R Z2846 u56 56),(R Z2846 u56 56)⟩⟩,⟨⟨Z557,(R (R Z4303 u56 56) u120 120),Z557,Z557⟩,⟨Z1336,(R Z5378 u117 117),Z1336,Z1336⟩,⟨(R u108 Z2163 108),Z6706,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3116 108),(R Z7568 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4768 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1558,(R (R Z5640 u56 56) u120 120),Z1558,Z1558⟩,⟨Z2402,Z6851,Z2402,Z2402⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3458,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z787,(R Z4805 u76 76),Z787,Z787⟩,⟨(R u93 Z1595 93),(R Z5686 u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2437,Z6896,Z2437,Z2437⟩⟩,⟨⟨Z290,Z3692,Z290,Z290⟩,⟨(R u84 Z999 84),(R Z4948 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1764 u100 100),(R (R Z5854 u56 56) u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2646,(R Z7085 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z430 65),(R Z3988 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1161 71),Z5258,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6350,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2951 121),Z7284,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z657,Z4559,Z657,Z657⟩,⟨Z1379,(R (R Z5440 u56 56) u120 120),Z1379,Z1379⟩,⟨(R u108 (R u99 Z2224 99) 108),Z6750,(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨(R Z3259 u125 125),(R Z7733 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),(R (R Z4848 u76 76) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1641,(R Z5734 u117 117),Z1641,Z1641⟩,⟨(R (R Z2478 u46 46) u64 64),Z6924,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z3737,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1015 84),(R Z4992 u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1843 u35 35) u44 44),Z5970,(R (R Z1843 u35 35) u44 44),(R (R Z1843 u35 35) u44 44)⟩,⟨Z2680,(R Z7129 u28 28),Z2680,Z2680⟩⟩,⟨⟨Z484,(R Z4075 u100 100),Z484,Z484⟩,⟨Z1210,(R (R Z5295 u56 56) u120 120),Z1210,Z1210⟩,⟨(R (R Z2077 u100 100) u120 120),Z6446,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u57 Z3021 57),Z7351,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z687,Z4667,Z687,Z687⟩,⟨Z1433,(R (R Z5491 u56 56) u120 120),Z1433,Z1433⟩,⟨Z2310,Z6774,Z2310,Z2310⟩,⟨Z3324,Z7789,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z892 84),(R (R (R Z4873 u56 56) u76 76) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1680 u35 35),(R (R Z5776 u56 56) u120 120),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨Z2507,(R Z6995 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z337 7),Z3800,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1076,(R Z5032 u117 117),Z1076,Z1076⟩,⟨(R u54 Z1930 54),Z6054,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7177,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z518,Z4231,Z518,Z518⟩,⟨(R u121 Z1276 121),Z5322,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),(R Z6566 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3059 121),(R Z7451 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4734 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5615,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2347 u125 125),(R Z6829 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3620,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z932,(R (R (R Z4901 u56 56) u76 76) u120 120),Z932,Z932⟩,⟨Z1729,(R (R Z5815 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2590,Z7060,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z369 71),Z3861,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1125 u118 118),Z5198,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1971 u118 118),Z6178,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2850 u56 56),Z7233,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z599,Z4335,Z599,Z599⟩,⟨Z1340,(R (R Z5387 u56 56) u120 120),Z1340,Z1340⟩,⟨(R u108 Z2175 108),Z6715,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3202 126),(R Z7591 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4777 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1563,(R (R Z5644 u56 56) u120 120),Z1563,Z1563⟩,⟨Z2407,Z6869,Z2407,Z2407⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3472,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z799,(R (R (R Z4810 u56 56) u76 76) u120 120),Z799,Z799⟩,⟨Z1606,(R (R (R Z5695 u56 56) u100 100) u120 120),Z1606,Z1606⟩,⟨Z2444,Z6901,Z2444,Z2444⟩⟩,⟨⟨Z294,Z3708,Z294,Z294⟩,⟨(R u84 Z1003 84),Z4956,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u99 Z1808 99),(R (R Z5861 u56 56) u120 120),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u99 Z2651 99),Z7102,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨Z443,(R Z4012 u76 76),Z443,Z443⟩,⟨(R u71 Z1169 71),Z5266,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6366,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2957 121),Z7299,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4591,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1388,Z5458,Z1388,Z1388⟩,⟨(R u99 Z2232 99),(R Z6754 u28 28),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u126 Z3291 126),(R Z7745 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R Z4852 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1649,(R (R Z5744 u56 56) u120 120),Z1649,Z1649⟩,⟨(R u108 Z2486 108),Z6930,(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u71 Z321 71),Z3752,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1019 84),(R Z5008 u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1894,(R Z5990 u28 28),Z1894,Z1894⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z7136 u28 28),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R Z488 u76 76),Z4087,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1222,Z5301,Z1222,Z1222⟩,⟨(R (R Z2081 u100 100) u120 120),Z6486,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u57 Z3031 57),Z7372,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z692,(R (R Z4684 u56 56) u120 120),Z692,Z692⟩,⟨(R u93 Z1474 93),(R Z5499 u117 117),(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6785,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3333,Z7809,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3579,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z901 84),(R Z4882 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1695 65),(R Z5785 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),Z7004,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3818,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1088,(R (R Z5039 u56 56) u120 120),Z1088,Z1088⟩,⟨Z1937,Z6090,Z1937,Z1937⟩,⟨Z2825,Z7194,Z2825,Z2825⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4267 u100 100),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1288,(R Z5353 u100 100),Z1288,Z1288⟩,⟨Z2131,Z6622,Z2131,Z2131⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7463,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4739 u76 76) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5624,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u126 Z2384 126),Z6838,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3635,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z941 u20 20),Z4927,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1743,(R (R Z5825 u56 56) u120 120),Z1743,Z1743⟩,⟨(R Z2608 u118 118),Z7069,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u1 Z389 1),Z3866,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1129,Z5206,Z1129,Z1129⟩,⟨(R Z1976 u118 118),Z6202,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2873 u117 117) u120 120),Z7245,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4360 u56 56) u120 120),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1364 u28 28),(R Z5404 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2202,Z6726,Z2202,Z2202⟩,⟨(R u126 Z3209 126),(R Z7596 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z758,(R Z4782 u76 76),Z758,Z758⟩,⟨(R u93 Z1580 93),(R (R Z5650 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2413,Z6881,Z2413,Z2413⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3447,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z775,(R Z4792 u76 76),Z775,Z775⟩,⟨Z1586,(R Z5671 u100 100),Z1586,Z1586⟩,⟨Z2427,Z6888,Z2427,Z2427⟩⟩,⟨⟨Z268,Z3663,Z268,Z268⟩,⟨(R u84 Z948 84),Z4939,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1757,(R Z5839 u117 117),Z1757,Z1757⟩,⟨Z2620,Z7076,Z2620,Z2620⟩⟩,⟨⟨(R u65 Z415 65),Z3882,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1141 7),(R Z5218 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),Z6294,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R Z7255 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4459 u56 56) u120 120),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1372,Z5410,Z1372,Z1372⟩,⟨(R u108 Z2216 108),Z6733,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7679,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z807 u76 76),(R (R Z4834 u76 76) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1633,(R (R (R Z5706 u56 56) u100 100) u120 120),Z1633,Z1633⟩,⟨Z2451,Z6912,Z2451,Z2451⟩⟩,⟨⟨(R u7 Z305 7),Z3716,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1008 84),(R Z4962 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5868,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u99 Z2658 99),(R Z7118 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z459,(R (R (R Z4039 u56 56) u76 76) u120 120),Z459,Z459⟩,⟨Z1182,Z5275,Z1182,Z1182⟩,⟨Z2048,Z6398,Z2048,Z2048⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7330,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z680,Z4623,Z680,Z680⟩,⟨Z1393,(R (R Z5470 u56 56) u120 120),Z1393,Z1393⟩,⟨(R u108 Z2280 108),Z6765,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3306 126),(R Z7762 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3550,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,(R Z4862 u76 76),Z859,Z859⟩,⟨Z1655,Z5753,Z1655,Z1655⟩,⟨(R u108 Z2493 108),Z6959,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u71 Z330 71),Z3759,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1046,(R (R Z5018 u56 56) u120 120),Z1046,Z1046⟩,⟨Z1919,Z6018,Z1919,Z1919⟩,⟨(R (R Z2713 u100 100) u120 120),Z7158,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z493,Z4119,Z493,Z493⟩,⟨(R u57 Z1244 57),(R (R Z5311 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2095 57),Z6526,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),(R Z7401 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z700,(R (R (R Z4711 u56 56) u117 117) u120 120),Z700,Z700⟩,⟨(R u93 Z1485 93),(R (R Z5507 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2332,(R Z6796 u28 28),Z2332,Z2332⟩,⟨Z3352,Z7847,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3612,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z906 84),(R (R Z4890 u76 76) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1704 65),(R (R Z5799 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2556 u117 117),Z7038,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 Z362 71),Z3833,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1105,(R (R Z5048 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1955,Z6126,Z1955,Z1955⟩,⟨Z2840,(R Z7205 u28 28),Z2840,Z2840⟩⟩,⟨⟨Z547,Z4279,Z547,Z547⟩,⟨Z1317,(R (R Z5370 u56 56) u120 120),Z1317,Z1317⟩,⟨(R (R Z2160 u44 44) u58 58),Z6682,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u108 Z3107 108),(R Z7526 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1545 126),(R (R Z5635 u56 56) u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2393 126),(R Z6845 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3454,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z780,(R Z4797 u76 76),Z780,Z780⟩,⟨(R u93 Z1591 93),(R Z5679 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2431,Z6892,Z2431,Z2431⟩⟩,⟨⟨Z287,Z3675,Z287,Z287⟩,⟨(R Z969 u67 67),Z4945,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1761 u100 100),(R Z5848 u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u99 Z2642 99),Z7081,(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3975 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1148 7),(R (R Z5244 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6330,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z2947 57),Z7270,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z652,Z4523,Z652,Z652⟩,⟨Z1376,Z5435,Z1376,Z1376⟩,⟨(R u108 Z2221 108),Z6740,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3256,(R Z7695 u28 28),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3503,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u1 Z814 1),(R (R Z4841 u76 76) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1638,(R (R Z5722 u56 56) u120 120),Z1638,Z1638⟩,⟨Z2463,Z6920,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z312 7),Z3724,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1012 84),(R Z4987 u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1837,Z5954,Z1837,Z1837⟩,⟨Z2668,Z7125,Z2668,Z2668⟩⟩,⟨⟨Z473,Z4060,Z473,Z473⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5289 u56 56) u120 120),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2055 u56 56),Z6430,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3018,Z7341,Z3018,Z3018⟩⟩,⟨⟨Z684,Z4652,Z684,Z684⟩,⟨Z1427,(R (R Z5478 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6769 u28 28),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3320,Z7771,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3568,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z887 u20 20),(R Z4867 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1659,(R (R Z5771 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u108 Z2499 108),Z6979,(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨Z334,Z3764,Z334,Z334⟩,⟨(R u93 Z1054 93),(R Z5025 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1924,Z6034,Z1924,Z1924⟩,⟨(R Z2745 u61 61),Z7166,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z503,Z4219,Z503,Z503⟩,⟨(R u121 Z1270 121),Z5318,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),(R Z6550 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3056 121),(R Z7445 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z704,(R (R Z4723 u56 56) u120 120),Z704,Z704⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z5605 u56 56) u120 120),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2344 u125 125),Z6821,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3359⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3616,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z910,(R (R (R Z4895 u56 56) u76 76) u120 120),Z910,Z910⟩,⟨Z1723,Z5810,Z1723,Z1723⟩,⟨Z2576,Z7051,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z366 71),Z3858,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1116,(R (R Z5055 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1963,Z6158,Z1963,Z1963⟩,⟨(R Z2847 u56 56),Z7225,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4304 u56 56) u120 120),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1337,(R (R Z5379 u56 56) u120 120),Z1337,Z1337⟩,⟨(R u108 Z2164 108),Z6710,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u108 Z3117 108),(R Z7578 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4773 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1559,Z5641,Z1559,Z1559⟩,⟨Z2404,Z6857,Z2404,Z2404⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3469,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z788,(R Z4807 u76 76),Z788,Z788⟩,⟨Z1597,(R (R (R Z5690 u56 56) u100 100) u120 120),Z1597,Z1597⟩,⟨Z2438,Z6898,Z2438,Z2438⟩⟩,⟨⟨Z291,Z3694,Z291,Z291⟩,⟨(R u84 Z1000 84),(R (R Z4949 u56 56) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u99 Z1802 99),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u99 Z2647 99),Z7090,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3999 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1163 71),Z5262,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z6354,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),Z7285,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z663,(R (R Z4577 u56 56) u120 120),Z663,Z663⟩,⟨Z1381,Z5442,Z1381,Z1381⟩,⟨(R u99 Z2226 99),Z6751,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R Z3260 u125 125),(R Z7736 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R Z4849 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1642,(R (R Z5735 u56 56) u120 120),Z1642,Z1642⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6926,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z3739,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1016 84),(R (R Z4998 u100 100) u117 117),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1871,Z5974,Z1871,Z1871⟩,⟨(R (R Z2688 u20 20) u56 56),(R Z7132 u28 28),(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨Z485,Z4079,Z485,Z485⟩,⟨(R u84 Z1213 84),Z5298,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2078 u100 100),Z6450,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3022 57),(R Z7354 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z689,Z4671,Z689,Z689⟩,⟨(R u84 Z1435 84),(R Z5495 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2313,Z6777,Z2313,Z2313⟩,⟨Z3325,Z7790,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z894 84),(R Z4875 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5778,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u57 Z2509 57),(R Z6996 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z338 7),Z3805,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1077,(R (R Z5033 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1931,Z6058,Z1931,Z1931⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7186,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z519,(R (R Z4243 u56 56) u120 120),Z519,Z519⟩,⟨(R u121 Z1277 121),(R (R Z5324 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2125 121),Z6594,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3060 121),(R Z7452 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4735 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5620,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u126 Z2377 126),Z6831,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3621,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z935,(R (R (R Z4902 u56 56) u76 76) u120 120),Z935,Z935⟩,⟨Z1734,Z5817,Z1734,Z1734⟩,⟨Z2596,Z7063,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z370 71),Z3862,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1126 u118 118),Z5202,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1973 u118 118),Z6182,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2868,Z7236,Z2868,Z2868⟩⟩,⟨⟨(R Z620 u29 29),Z4339,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1341,(R (R Z5394 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u108 Z2177 108),Z6716,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3203 126),(R Z7592 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4778 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1574 u29 29),Z5646,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2408,Z6872,Z2408,Z2408⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3475,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z800,(R Z4827 u76 76),Z800,Z800⟩,⟨Z1614,(R Z5696 u100 100),Z1614,Z1614⟩,⟨Z2446,Z6903,Z2446,Z2446⟩⟩,⟨⟨Z295,Z3710,Z295,Z295⟩,⟨(R u84 Z1004 84),Z4958,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),Z5862,(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,⟨Z2652,Z7105,Z2652,Z2652⟩⟩,⟨⟨Z446,(R Z4015 u76 76),Z446,Z446⟩,⟨(R u71 Z1171 71),Z5268,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),Z6370,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z7302,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4595,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1389,Z5459,Z1389,Z1389⟩,⟨(R u99 Z2233 99),Z6758,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u126 Z3293 126),(R Z7746 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3545,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),(R Z4853 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1651,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1651,Z1651⟩,⟨(R u108 Z2487 108),(R Z6936 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u71 Z322 71),Z3754,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1020 84),(R (R Z5009 u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1897,Z5994,Z1897,Z1897⟩,⟨Z2694,Z7140,Z2694,Z2694⟩⟩,⟨⟨(R Z489 u76 76),Z4091,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u84 Z1225 84),(R (R Z5304 u56 56) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6494 u28 28),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u57 Z3032 57),Z7375,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z693,Z4688,Z693,Z693⟩,⟨(R u93 Z1475 93),(R (R Z5500 u56 56) u120 120),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6788,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3337,Z7815,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3606,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z902 84),(R Z4883 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5786 u56 56) u120 120),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u121 Z2541 121),Z7022,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3823,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u54 Z1089 54),(R Z5043 u117 117),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u54 Z1940 54),Z6094,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2836,Z7197,Z2836,Z2836⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z4271,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5360 u56 56) u100 100) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2136,Z6626,Z2136,Z2136⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7474,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4744 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1539 126),(R (R Z5629 u56 56) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2386 126),(R Z6839 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3641,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z942 u20 20),Z4931,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1744,(R (R Z5829 u56 56) u120 120),Z1744,Z1744⟩,⟨Z2610,Z7071,Z2610,Z2610⟩⟩,⟨⟨(R u1 Z392 1),Z3868,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),Z5207,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,Z6214,Z1977,Z1977⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7248 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u93 Z628 93),Z4431,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1365 u28 28),(R (R Z5405 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2210 u35 35) u44 44),Z6728,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7600,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z768,(R Z4783 u76 76),Z768,Z768⟩,⟨(R u93 Z1581 93),(R (R Z5651 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2418,Z6884,Z2418,Z2418⟩,Z3441⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37472 ok37472)
