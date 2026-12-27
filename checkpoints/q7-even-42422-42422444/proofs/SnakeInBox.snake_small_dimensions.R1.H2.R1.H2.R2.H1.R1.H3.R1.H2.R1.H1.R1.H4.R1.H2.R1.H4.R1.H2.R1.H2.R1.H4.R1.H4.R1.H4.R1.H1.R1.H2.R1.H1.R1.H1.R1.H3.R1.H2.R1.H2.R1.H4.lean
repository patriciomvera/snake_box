import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s25210 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 136348770959466) (lf 286739) (lf 286739)) (node (lf 3288653833) (lf 864790091615698996) (lf 3288653833) (lf 3288653833)) (node (lf 15034097808) (lf 123152819290202) (lf 15034097808) (lf 15034097808)) (node (lf 3449251) (lf 7305703377987562766374) (lf 3449251) (lf 3449251))) (node (node (lf 702640716170477700) (lf 1008889885857742872) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12550824099) (lf 864791191529979958) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332377) (lf 8559964864919107715080) (lf 53332287332377) (lf 53332287332377)) (node (lf 3490133) (lf 8560226103384309628990) (lf 3490133) (lf 3490133))) (node (node (lf 117108525670533) (lf 7084387479601361141788) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094124061) (lf 105560230395968) (lf 4094124061) (lf 4094124061)) (node (lf 15638225061) (lf 7674755336560062316552) (lf 15638225061) (lf 15638225061)) (lf 83571943997464)) (node (node (lf 6375596059) (lf 6040387628) (lf 6375596059) (lf 6375596059)) (node (lf 40136939708425) (lf 126450951569480) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407076245678) (lf 7231871356900223533078) (lf 131407076245678) (lf 131407076245678)) (lf 1035930178205564986))) (node (node (node (lf 7158066364012550996100) (lf 83567715909656) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102266259726474) (lf 1035926877187440692) (lf 102266259726474) (lf 102266259726474)) (node (lf 12544308436063486623764) (lf 136347495825514) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3277079) (lf 7453376409769309945894) (lf 3277079) (lf 3277079))) (node (node (lf 1433759) (lf 954846691000483864) (lf 1433759) (lf 1433759)) (node (lf 93696104730988573316399126) (lf 1116992771199696950) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136903762026649) (lf 8560027915313891016712) (lf 136903762026649) (lf 136903762026649)) (node (lf 3514795) (lf 8560262136579375169606) (lf 3514795) (lf 3514795))) (node (node (lf 118207768879251) (lf 954848890426392604) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115691372719) (lf 8265105220901695832128) (lf 106115691372719) (lf 106115691372719)) (node (lf 108203214782563847118798886) (lf 6493920523659648335884) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 1035913685262712860)) (node (node (lf 12953313433) (lf 116555346772012) (lf 12953313433) (lf 12953313433)) (node (lf 57730333745161) (lf 123151745499212) (lf 57730333745161) (lf 57730333745161)) (node (lf 811091) (lf 7674728322658879438870) (lf 811091) (lf 811091)) (lf 117656804573256))) (node (node (node (lf 188423) (lf 8264952076524132401176) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 9150548929844295155764) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 1071971068376105040) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178809) (lf 8560145027595900534826) (lf 3178809) (lf 3178809))) (node (node (lf 1712273) (lf 83570400772120) (lf 1712273) (lf 1712273)) (node (lf 4362526745) (lf 100063075057718) (lf 4362526745) (lf 4362526745)) (node (lf 53332690034775) (lf 7674611221371986198536) (lf 53332690034775) (lf 53332690034775)) (lf 3359091)) (node (node (lf 10268893333) (lf 98963563118636) (lf 10268893333) (lf 10268893333)) (node (lf 5033746499) (lf 105560633327680) (lf 5033746499) (lf 5033746499)) (node (lf 9076843046387410583718) (lf 7969669056758351577100) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 837768496066019380)) (node (node (lf 1008911880117485712) (lf 126450951569452) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 1495239061920055308) (lf 8486466160781729382484) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8121147495) (lf 6272640672762163413028) (lf 8121147495) (lf 8121147495)) (lf 9060614220))) (node (node (node (lf 106507) (lf 9150404799263056248856) (lf 106507) (lf 106507)) (node (lf 105564995960976) (lf 7084387493895012302902) (lf 105564995960976) (lf 105564995960976)) (node (lf 9076770979996205891734) (lf 6493920521460625080328) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227975) (lf 8781541988576371720240) (lf 3227975) (lf 3227975))) (node (node (lf 29139004497941) (lf 810733699665920028) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 8265006138411358617658) (lf 1531963) (lf 1531963)) (node (lf 1585320401457315920) (lf 7674701293364533772296) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3416479)) (node (node (lf 102814874558611) (lf 102261695397932) (lf 102814874558611) (lf 102814874558611)) (node (lf 116561454579844) (lf 116555749425224) (lf 116561454579844) (lf 116561454579844)) (node (lf 61030076801099) (lf 7305586274501646270484) (lf 61030076801099) (lf 61030076801099)) (lf 100064618414134)) (node (node (lf 98967120789636) (lf 9150404814656219037748) (lf 98967120789636) (lf 98967120789636)) (node (lf 16040714443) (lf 1117009263874408532) (lf 16040714443) (lf 16040714443)) (node (lf 8121147481) (lf 8560081973902582349860) (lf 8121147481) (lf 8121147481)) (lf 9329049690)))) (node (node (node (node (lf 1204357) (lf 6715317487938654404632) (lf 1204357) (lf 1204357)) (node (lf 303113) (lf 954862082686779444) (lf 303113) (lf 303113)) (node (lf 6107619411) (lf 1117019159478976602) (lf 6107619411) (lf 6107619411)) (node (lf 3260681) (lf 8191147093527231856678) (lf 3260681) (lf 3260681))) (node (node (lf 81605370723245044590002182) (lf 1116976278525247512) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 93091568025196665124454420) (lf 963870381587365942) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769417) (lf 7305604282303086018568) (lf 66526963769417) (lf 66526963769417)) (node (lf 3490135) (lf 8781560013969997512772) (lf 3490135) (lf 3490135))) (node (node (lf 7822122132367603810436) (lf 864776895194464284) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094074925) (lf 105559156686912) (lf 4094074925) (lf 4094074925)) (node (lf 1908933) (lf 8191291192222633558024) (lf 1908933) (lf 1908933)) (lf 83571944144920)) (node (node (lf 1302683) (lf 136347495497772) (lf 1302683) (lf 1302683)) (node (lf 57730333745223) (lf 136347495776328) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856716849) (lf 8781397859094644441110) (lf 62129856716849) (lf 62129856716849)) (lf 105562445021248))) (node (node (node (lf 4630618117) (lf 83568923869208) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 7896161325630509187124) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530437) (lf 738667312554737676) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277083) (lf 8560181054193896308774) (lf 3277083) (lf 3277083))) (node (node (lf 1140957193) (lf 8265105198911463276568) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322647) (lf 8486457137089800208438) (lf 135802505322647) (lf 135802505322647)) (node (lf 1117012018962530456) (lf 7010510420318724866056) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3457383) (lf 7969930299621600002122) (lf 3457383) (lf 3457383))) (node (node (lf 6715326495144419672198) (lf 1116978477548781596) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864796144299327646) (lf 1008911876090445888) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 131407277777095) (lf 7453151215494289850380) (lf 131407277777095) (lf 131407277777095)) (lf 105562444922924)) (node (node (lf 12953297049) (lf 1008923970718318636) (lf 12953297049) (lf 12953297049)) (node (lf 58829979623499) (lf 136347495645260) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 8191246163922941165590) (lf 2023651) (lf 2023651)) (lf 123154362794056))) (node (node (node (lf 1237127) (lf 9150395792063801491480) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 98963563429940) (lf 11745452199) (lf 11745452199)) (node (lf 103367511405016791359471638) (lf 6272523563778688778248) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3391803) (lf 8191291210914331230250) (lf 3391803) (lf 3391803))) (node (node (lf 1812127763) (lf 819740897712635932) (lf 1812127763) (lf 1812127763)) (node (lf 8120623129) (lf 1008906379606097974) (lf 8120623129) (lf 8120623129)) (node (lf 105784551419033653416149022) (lf 7010555456314998652936) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3506547)) (node (node (lf 14563877015) (lf 100060390408236) (lf 14563877015) (lf 14563877015)) (node (lf 15235326147) (lf 117653516157000) (lf 15235326147) (lf 15235326147)) (node (lf 66528037642343) (lf 7674593209172499939340) (lf 66528037642343) (lf 66528037642343)) (lf 98965375254580)) (node (node (lf 12013838499) (lf 136347495825452) (lf 12013838499) (lf 12013838499)) (node (lf 6376005711) (lf 1035944469373599828) (lf 6376005711) (lf 6376005711)) (node (lf 974903) (lf 7453232293481722200100) (lf 974903) (lf 974903)) (lf 1035944471588290644))) (node (node (node (lf 1155211) (lf 7822284261949826400280) (lf 1155211) (lf 1155211)) (node (lf 12886352016) (lf 837769592289312822) (lf 12886352016) (lf 12886352016)) (node (lf 53332287348821) (lf 7969660047360073564168) (lf 53332287348821) (lf 53332287348821)) (node (lf 3408201) (lf 8560226095687728234544) (lf 3408201) (lf 3408201))) (node (node (lf 83417800140907063963435012) (lf 8486313007608072929308) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11584834534455804051498) (lf 1008908577555415098) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101272273) (lf 7305793433487435923464) (lf 15101272273) (lf 15101272273)) (lf 3539325)) (node (node (lf 837755303000948874) (lf 105558217064492) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 98531217785703672605851654) (lf 117654858416200) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545428901930) (lf 7305658332095684329492) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 963870384875814966)) (node (node (lf 88859811120685952352403462) (lf 8264979113515059462196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8781650092566125297862) (lf 117655261102166) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712122584) (lf 7969885242734605287460) (lf 16712122584) (lf 16712122584)) (lf 123154362876000)))) (node (node (node (node (lf 1335431) (lf 7895909108658213191704) (lf 1335431) (lf 1335431)) (node (lf 860169) (lf 1035926877187407924) (lf 860169) (lf 860169)) (node (lf 14295916691) (lf 1035951066711900256) (lf 14295916691) (lf 14295916691)) (node (lf 3162383) (lf 7969849215037097885734) (lf 3162383) (lf 3162383))) (node (node (lf 1433745) (lf 1008889885857775640) (lf 1433745) (lf 1433745)) (node (lf 99517749035156) (lf 100062672257078) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709622509781) (lf 6272631650169745866760) (lf 123709622509781) (lf 123709622509781)) (node (lf 3473755) (lf 8560262135479863541828) (lf 3473755) (lf 3473755))) (node (node (lf 7822230220957885309060) (lf 864776897476165660) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738356244535) (lf 7896161332227578953792) (lf 35738356244535) (lf 35738356244535)) (node (lf 127558517031076) (lf 8781623031379431981064) (lf 127558517031076) (lf 127558517031076)) (lf 1035911486239457304)) (node (node (lf 10671579287) (lf 123151745384492) (lf 10671579287) (lf 10671579287)) (node (lf 57729796874309) (lf 1035944469373550668) (lf 57729796874309) (lf 57729796874309)) (node (lf 1657386792661942320) (lf 8781442895090918227990) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1035933476740448320))) (node (node (node (lf 13221568645) (lf 1116976278525018136) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350157) (lf 954862084163272756) (lf 33538393350157) (lf 33538393350157)) (node (lf 118761551708356) (lf 999876090942701580) (lf 118761551708356) (lf 118761551708356)) (node (lf 3195179) (lf 8191291208715307974694) (lf 3195179) (lf 3195179))) (node (node (lf 9731940489) (lf 9150548914451132366872) (lf 9731940489) (lf 9731940489)) (node (lf 1107986125593821334) (lf 963870381855916086) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232909840411) (lf 7674593206973476683784) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457387) (lf 8560262142076933308496) (lf 3457387) (lf 3457387))) (node (node (lf 7896026205551422750854) (lf 864790088797028396) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1581121) (lf 1116998268757950528) (lf 1581121) (lf 1581121)) (node (lf 128108608413863) (lf 8559955859918876213260) (lf 128108608413863) (lf 128108608413863)) (lf 9328754732)) (node (node (lf 15101075613) (lf 126450683035692) (lf 15101075613) (lf 15101075613)) (node (lf 113263322349706) (lf 1117015860944044108) (lf 113263322349706) (lf 113263322349706)) (node (lf 1859763) (lf 8191327228716233981974) (lf 1859763) (lf 1859763)) (lf 9329049672))) (node (node (node (lf 4899151881) (lf 819738700165857304) (lf 4899151881) (lf 4899151881)) (node (lf 16040452263) (lf 1008905280094470196) (lf 16040452263) (lf 16040452263)) (node (lf 135804653084887) (lf 7305541231908302716936) (lf 135804653084887) (lf 135804653084887)) (node (lf 3309887) (lf 7969849220534656024624) (lf 3309887) (lf 3309887))) (node (node (lf 14161191059) (lf 954848888547016732) (lf 14161191059) (lf 14161191059)) (node (lf 434201) (lf 9150620988537844842550) (lf 434201) (lf 434201)) (node (lf 123160269275294) (lf 7674638242969750470664) (lf 123160269275294) (lf 123160269275294)) (lf 3424633)) (node (node (lf 119307280490633) (lf 1008906378532012076) (lf 119307280490633) (lf 119307280490633)) (node (lf 14161633475) (lf 7114162248) (lf 14161633475) (lf 14161633475)) (node (lf 8121032807) (lf 7674638245168773726220) (lf 8121032807) (lf 8121032807)) (lf 1008905281906409524)) (node (node (lf 15235080355) (lf 819754093328646196) (lf 15235080355) (lf 15235080355)) (node (lf 6375989319) (lf 1008922871877861460) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 8781397866791225835556) (lf 16712130791) (lf 16712130791)) (lf 1035945571099918422))) (node (node (node (lf 1155085) (lf 8486367048604578218008) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 864791188845625398) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348809) (lf 6493929528659879837704) (lf 53332287348809) (lf 53332287348809)) (node (lf 3391821) (lf 8781623053369664536624) (lf 3391821) (lf 3391821))) (node (node (lf 117108525670547) (lf 6863008536317934354460) (lf 117108525670547) (lf 117108525670547)) (node (lf 104466155454634) (lf 8265096210403906191418) (lf 104466155454634) (lf 104466155454634)) (node (lf 7181459523) (lf 8191237149027105013768) (lf 7181459523) (lf 7181459523)) (lf 3441023)) (node (node (lf 1279055281468424212) (lf 1008911876090232876) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 963883583311200390) (lf 126450683035720) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129856929895) (lf 8560181044298291658772) (lf 62129856929895) (lf 62129856929895)) (lf 1035927978913873974)) (node (node (lf 819750800901554310) (lf 9150422829054728552500) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62128917192781) (lf 1008923971792142422) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986864223) (lf 8560262117887677497380) (lf 7986864223) (lf 7986864223)) (lf 1117015860944044043)))) (node (node (node (node (lf 1597579) (lf 9150287705672744402968) (lf 1597579) (lf 1597579)) (node (lf 58827831861283) (lf 954862082686812212) (lf 58827831861283) (lf 58827831861283)) (node (lf 1744981) (lf 1117015860944126048) (lf 1744981) (lf 1744981)) (node (lf 3293455) (lf 7305793449980110340134) (lf 3293455) (lf 3293455))) (node (node (lf 1695883) (lf 1116976278525280280) (lf 1695883) (lf 1695883)) (node (lf 4228309031) (lf 1008906378532192310) (lf 4228309031) (lf 4228309031)) (node (lf 123709622509721) (lf 7453223270889304653832) (lf 123709622509721) (lf 123709622509721)) (node (lf 3375457) (lf 8191291226307494019142) (lf 3375457) (lf 3375457))) (node (node (lf 84022336846697872777953286) (lf 85769021095964) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96111964126363120197550110) (lf 954868681233039424) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731273252903) (lf 5682263784414951669772) (lf 57731273252903) (lf 57731273252903)) (lf 864776899690758172)) (node (node (lf 14966579351) (lf 136347495530540) (lf 14966579351) (lf 14966579351)) (node (lf 57729259970569) (lf 117653784674380) (lf 57729259970569) (lf 57729259970569)) (node (lf 958563) (lf 8560145016600784257046) (lf 958563) (lf 958563)) (lf 9060319304))) (node (node (node (lf 11074183301) (lf 810731500911099928) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 8265105214304626065460) (lf 1433647) (lf 1433647)) (node (lf 118761551593620) (lf 936845487368699952) (lf 118761551593620) (lf 118761551593620)) (node (lf 3457325) (lf 8560262118987189125158) (lf 3457325) (lf 3457325))) (node (node (lf 1187977) (lf 1116976278525394968) (lf 1187977) (lf 1187977)) (node (lf 450613) (lf 9150548930943806783542) (lf 450613) (lf 450613)) (node (lf 1558297154224209946) (lf 8781397851398063046664) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3441009) (lf 8781695128555888640080) (lf 3441009) (lf 3441009))) (node (node (lf 5972893719) (lf 98962086723628) (lf 5972893719) (lf 5972893719)) (node (lf 12953575601) (lf 9150593972437638709312) (lf 12953575601) (lf 12953575601)) (node (lf 135805189808295) (lf 6493929530858903093260) (lf 135805189808295) (lf 135805189808295)) (lf 123154631229484)) (node (node (lf 1008893188419813520) (lf 1035951066443415596) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 44535388872717) (lf 136347495776332) (lf 44535388872717) (lf 44535388872717)) (node (lf 958549) (lf 7969741122048971030554) (lf 958549) (lf 958549)) (lf 123154362794060))) (node (node (node (lf 79174032212100) (lf 8264961083723387158552) (lf 79174032212100) (lf 79174032212100)) (node (lf 4362477613) (lf 9150620987438333214772) (lf 4362477613) (lf 4362477613)) (node (lf 118211661586583) (lf 8781280757807751200776) (lf 118211661586583) (lf 118211661586583)) (node (lf 3547567) (lf 7969876242132420296752) (lf 3547567) (lf 3547567))) (node (node (lf 12013756563) (lf 1116978477548273692) (lf 12013756563) (lf 12013756563)) (node (lf 991297) (lf 864793387868880954) (lf 991297) (lf 991297)) (node (lf 53332690018385) (lf 8781442887394336833544) (lf 53332690018385) (lf 53332690018385)) (lf 3187075)) (node (node (lf 50031738724379) (lf 1116992771199516716) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 116554273030216) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584161865) (lf 8191291194421656813580) (lf 7584161865) (lf 7584161865)) (lf 98965375549492)) (node (node (lf 1351717) (lf 8264961099116549947444) (lf 1351717) (lf 1351717)) (node (lf 14966989007) (lf 1035944470044786772) (lf 14966989007) (lf 14966989007)) (node (lf 16577781943) (lf 7305703376888051138596) (lf 16577781943) (lf 16577781943)) (lf 123154631229530))) (node (node (node (lf 80999653353768227677749252) (lf 83567984574488) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 864791190053584950) (lf 12148170899) (lf 12148170899)) (node (lf 48934106505241) (lf 7453160220494521352200) (lf 48934106505241) (lf 48934106505241)) (node (lf 3375445) (lf 7969876249829001691198) (lf 3375445) (lf 3375445))) (node (node (lf 99516071190661) (lf 8264961085922410414108) (lf 99516071190661) (lf 99516071190661)) (node (lf 855786745484361882) (lf 963875879145504832) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859747) (lf 7969885227341442498568) (lf 1859747) (lf 1859747)) (lf 810731505138958360)) (node (node (lf 86321998758028) (lf 1116998268757737516) (lf 86321998758028) (lf 86321998758028)) (node (lf 8486466157489704943750) (lf 1035951066443415624) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040902862) (lf 6272631657866327261206) (lf 16040902862) (lf 16040902862)) (lf 864793392365174842)) (node (node (lf 8486322024707295297670) (lf 7896071253637961613364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15034097870) (lf 1117010363385987158) (lf 15034097870) (lf 15034097870)) (node (lf 210014103650366) (lf 8560054953404329705510) (lf 210014103650366) (lf 210014103650366)) (lf 126453166243942))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 136348770959472) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319497) (lf 864790092018352180) (lf 319497) (lf 319497)) (node (lf 1728595) (lf 1117015860944044122) (lf 1728595) (lf 1728595)) (node (lf 3482023) (lf 7453277330577507614758) (lf 3482023) (lf 3482023))) (node (node (lf 79174300680324) (lf 1035911484024619032) (lf 79174300680324) (lf 79174300680324)) (node (lf 12550824083) (lf 9150449851752004452406) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865737) (lf 8781325793804024987656) (lf 66526426865737) (lf 66526426865737)) (node (lf 3359063) (lf 7674737355146901635140) (lf 3359063) (lf 3359063))) (node (node (lf 117110136348821) (lf 837755299711893532) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575925) (lf 105560633049152) (lf 4362575925) (lf 4362575925)) (node (lf 1859781) (lf 7969903241739952013320) (lf 1859781) (lf 1859781)) (lf 83572212432920)) (node (node (lf 4228112407) (lf 123151745351724) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852103) (lf 126451354222664) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407076245678) (lf 7969741119849947774998) (lf 131407076245678) (lf 131407076245678)) (lf 102263910383674))) (node (node (node (lf 872488965) (lf 83567984345112) (lf 872488965) (lf 872488965)) (node (lf 102266058326154) (lf 98963160662068) (lf 102266058326154) (lf 102266058326154)) (node (lf 102762974708232082422267924) (lf 747672312786239496) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3326231) (lf 7674737338654227218470) (lf 3326231) (lf 3326231))) (node (node (lf 1695903) (lf 954846691403137048) (lf 1695903) (lf 1695903)) (node (lf 105015642841255) (lf 7896161326730020814902) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930329) (lf 8781388844198808289288) (lf 136904298930329) (lf 136904298930329)) (node (lf 3359079) (lf 8560289158177139441734) (lf 3359079) (lf 3359079))) (node (node (lf 118208171548823) (lf 9150539909450900865052) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115691372703) (lf 8486466149786613104704) (lf 106115691372703) (lf 106115691372703)) (node (lf 108203214755541699262988326) (lf 7010429357724455305228) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 1116978478823964700)) (node (node (lf 15100797081) (lf 116555749425196) (lf 15100797081) (lf 15100797081)) (node (lf 99135754527527676485877828) (lf 126450683035724) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 811059) (lf 7969876227838769135638) (lf 811059) (lf 811059)) (lf 117657073008712))) (node (node (node (lf 319495) (lf 8486313005409049673752) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 1008905279020679220) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 5460866824533992112136) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277113) (lf 8781505956480817807402) (lf 3277113) (lf 3277113))) (node (node (lf 14027202705) (lf 1116976278525526040) (lf 14027202705) (lf 14027202705)) (node (lf 8120705079) (lf 1116992771199811638) (lf 8120705079) (lf 8120705079)) (node (lf 6510338139) (lf 7969759126551875895304) (lf 6510338139) (lf 6510338139)) (lf 3391859)) (node (node (lf 84122774184073) (lf 1116991671687872556) (lf 84122774184073) (lf 84122774184073)) (node (lf 13356277955) (lf 1116998268758081600) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266164902) (lf 6272586616372495335436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 864790093830291508)) (node (node (lf 3422904355) (lf 126451354222636) (lf 3422904355) (lf 3422904355)) (node (lf 1695823) (lf 963886875604074580) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 6494001601647080685604) (lf 8121147479) (lf 8121147479)) (lf 9329049676))) (node (node (node (lf 221195) (lf 7084387477402337886232) (lf 221195) (lf 221195)) (node (lf 12886352046) (lf 837769591081353270) (lf 12886352046) (lf 12886352046)) (node (lf 9076798002144061472918) (lf 7010429355525432049672) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260743) (lf 7969903263730184568880) (lf 3260743) (lf 3260743))) (node (node (lf 46731190542357) (lf 810733699934355484) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638710399019) (lf 8486367067296275890234) (lf 34638710399019) (lf 34638710399019)) (node (lf 193520556769360) (lf 7969849198544423469064) (lf 193520556769360) (lf 193520556769360)) (lf 3441021)) (node (node (lf 6862900449933387776138) (lf 102262098051116) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1630279) (lf 1117009263874179144) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 7674521155976508391444) (lf 61030076604459) (lf 61030076604459)) (lf 100064886849590)) (node (node (lf 1368103) (lf 7084387492795500675124) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 1008923970718351446) (lf 14966972615) (lf 14966972615)) (node (lf 13872496543863466164312) (lf 7969849213937586257956) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 136348502523994)))) (node (node (node (node (lf 1335429) (lf 702645109585575960) (lf 1335429) (lf 1335429)) (node (lf 860197) (lf 963869282075738164) (lf 860197) (lf 860197)) (node (lf 6107586579) (lf 7517061210) (lf 6107586579) (lf 6107586579)) (node (lf 3178765) (lf 8560081975002093977638) (lf 3178765) (lf 3178765))) (node (node (lf 1187979) (lf 954846689524023320) (lf 1187979) (lf 1187979)) (node (lf 99517816152213) (lf 100061598515254) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287234073) (lf 7674539163777948139528) (lf 53332287234073) (lf 53332287234073)) (node (lf 3359067) (lf 7969930296323065118788) (lf 3359067) (lf 3359067))) (node (node (lf 7822230220957885309074) (lf 864776895462899740) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094074909) (lf 1008911876090331200) (lf 4094074909) (lf 4094074909)) (node (lf 1908901) (lf 8560226073697495678984) (lf 1908901) (lf 1908901)) (lf 83572212580376)) (node (node (lf 1302679) (lf 116553870311468) (lf 1302679) (lf 1302679)) (node (lf 48933166964745) (lf 136347495825480) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454063665) (lf 6494019608349008805910) (lf 62129454063665) (lf 62129454063665)) (lf 105562445135936))) (node (node (node (lf 9463472261) (lf 1035911484024389656) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 954862083089530932) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530389) (lf 792710508083281932) (lf 119311307530389) (lf 119311307530389)) (node (lf 3440925) (lf 8560199068592405823526) (lf 3440925) (lf 3440925))) (node (node (lf 3288473613) (lf 8486466127796380549144) (lf 3288473613) (lf 3288473613)) (node (lf 855784546461073558) (lf 954863183674900534) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1117015867454570648) (lf 7231871349203642138632) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3359083) (lf 8191291228506517274698) (lf 3359083) (lf 3359083))) (node (node (lf 7895918115861830975622) (lf 1116978477548830748) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864796144299262110) (lf 1035933474257322048) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407277777063) (lf 7674512144379207122956) (lf 131407277777063) (lf 131407277777063)) (lf 9060286508)) (node (node (lf 15100780697) (lf 117655261069356) (lf 15100780697) (lf 15100780697)) (node (lf 99739700883462732043010058) (lf 1035951066443415628) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 7674755344256643710998) (lf 2023635) (lf 2023635)) (lf 123154631229512))) (node (node (node (lf 1368199) (lf 6863008534118911098904) (lf 1368199) (lf 1368199)) (node (lf 12819226795) (lf 1116991671688183860) (lf 12819226795) (lf 12819226795)) (node (lf 119311441748167) (lf 6493884492663606050824) (lf 119311441748167) (lf 119311441748167)) (node (lf 3440955) (lf 8560262121186212380714) (lf 3440955) (lf 3440955))) (node (node (lf 10134659219) (lf 837755296490553372) (lf 10134659219) (lf 10134659219)) (node (lf 532533) (lf 9150593966940080570422) (lf 532533) (lf 532533)) (node (lf 123160269340878) (lf 7231916385199915925512) (lf 123160269340878) (lf 123160269340878)) (lf 3252619)) (node (node (lf 119307280507017) (lf 100060658843692) (lf 119307280507017) (lf 119307280507017)) (node (lf 13624729795) (lf 6040420424) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243913) (lf 7969741114352389636108) (lf 62129454243913) (lf 62129454243913)) (lf 963869285632622644)) (node (node (lf 15235063971) (lf 6863008549512073887796) (lf 15235063971) (lf 15235063971)) (node (lf 7449747535) (lf 116555346821204) (lf 7449747535) (lf 7449747535)) (node (lf 7986798679) (lf 7674593222366639472676) (lf 7986798679) (lf 7986798679)) (lf 116557293158484))) (node (node (node (lf 1269899) (lf 7896071238244798824472) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 8264979114614571089974) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 8191020976244990836744) (lf 48934106603593) (lf 48934106603593)) (node (lf 3424585) (lf 8781587024572645507120) (lf 3424585) (lf 3424585))) (node (node (lf 99516071190675) (lf 810733701947621404) (lf 99516071190675) (lf 99516071190675)) (node (lf 11584834534455804051482) (lf 102261695512634) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123709958062288) (lf 7453367386077380771848) (lf 123709958062288) (lf 123709958062288)) (lf 3359103)) (node (node (lf 837756402512576650) (lf 954868679756480556) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 98531217821735768159698950) (lf 117655261069384) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630361895557480490) (lf 7674593213570546450452) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 100064886997046)) (node (node (lf 127005338427555) (lf 8486340042399976734772) (lf 127005338427555) (lf 127005338427555)) (node (lf 1712209) (lf 1117010363385856086) (lf 1712209) (lf 1712209)) (node (lf 136905708339416) (lf 7969903257133114802212) (lf 136905708339416) (lf 136905708339416)) (lf 123154631311456)))) (node (node (node (node (lf 1597575) (lf 702645110793535512) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 98963160629300) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 1035951067114553440) (lf 14430134467) (lf 14430134467)) (node (lf 3211535) (lf 8191210143922015158310) (lf 3211535) (lf 3211535))) (node (node (lf 1695889) (lf 1035911484024651800) (lf 1695889) (lf 1695889)) (node (lf 12148048020) (lf 100063074910262) (lf 12148048020) (lf 12148048020)) (node (lf 136903762043093) (lf 6493992579054663139336) (lf 136903762043093) (lf 136903762043093)) (node (lf 3490139) (lf 8781695121958818873412) (lf 3490139) (lf 3490139))) (node (node (lf 1237015) (lf 864776897878818844) (lf 1237015) (lf 1237015)) (node (lf 4362592315) (lf 954868680159297600) (lf 4362592315) (lf 4362592315)) (node (lf 1892455) (lf 8560289124092278980616) (lf 1892455) (lf 1892455)) (lf 83571944325144)) (node (node (lf 12819095707) (lf 126450682921004) (lf 12819095707) (lf 12819095707)) (node (lf 44535120437257) (lf 116555346772044) (lf 44535120437257) (lf 44535120437257)) (node (lf 13577312605488242360368) (lf 7305766419586253045782) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 105562445267008))) (node (node (node (lf 10000375941) (lf 6715425574329711493144) (lf 10000375941) (lf 10000375941)) (node (lf 11068316686594672508964) (lf 954862084565925940) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 118761551708308) (lf 1044912087216488460) (lf 118761551708308) (lf 118761551708308)) (node (lf 3260715) (lf 8560226090190170095654) (lf 3260715) (lf 3260715))) (node (node (lf 1187981) (lf 1008889885857890328) (lf 1187981) (lf 1187981)) (node (lf 1107989974220062870) (lf 8265105215404137693238) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 50033349713947) (lf 7969741112153366380552) (lf 50033349713947) (lf 50033349713947)) (node (lf 3285391) (lf 8781623070961850581072) (lf 3285391) (lf 3285391))) (node (node (lf 1253401) (lf 98960878764076) (lf 1253401) (lf 1253401)) (node (lf 4362592317) (lf 8486511185782886891584) (lf 4362592317) (lf 4362592317)) (node (lf 131407143526599) (lf 8781316788803793485836) (lf 131407143526599) (lf 131407143526599)) (lf 9060433964)) (node (node (lf 12953264273) (lf 7114276908) (lf 12953264273) (lf 12953264273)) (node (lf 44535388921925) (lf 126450951569484) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 8560262110191096102934) (lf 1728691) (lf 1728691)) (lf 136348770959432))) (node (node (node (lf 79791760533807327459983364) (lf 7822239225953552613400) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040583343) (lf 9150593965840568942644) (lf 16040583343) (lf 16040583343)) (node (lf 122610110881943) (lf 7453115184498247565320) (lf 122610110881943) (lf 122610110881943)) (node (lf 3350935) (lf 8560145030894435418160) (lf 3350935) (lf 3350935))) (node (node (lf 10403111059) (lf 1008892084880769052) (lf 10403111059) (lf 10403111059)) (node (lf 991285) (lf 100063075188790) (lf 991285) (lf 991285)) (node (lf 1008928926440472734) (lf 7969786148149640167432) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3449251)) (node (node (lf 14563877001) (lf 1035927976698888236) (lf 14563877001) (lf 14563877001)) (node (lf 15235375299) (lf 7516815432) (lf 15235375299) (lf 15235375299)) (node (lf 7047274569) (lf 7969786150348663422988) (lf 7047274569) (lf 7047274569)) (lf 1035926879402246196)) (node (node (lf 12013887651) (lf 7822239241346715402292) (lf 12013887651) (lf 12013887651)) (node (lf 7449731143) (lf 1008922872280514644) (lf 7449731143) (lf 7449731143)) (node (lf 16712130775) (lf 7969759141945038684196) (lf 16712130775) (lf 16712130775)) (lf 117656804786262))) (node (node (node (lf 42334217707533) (lf 864774698452910104) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282405043) (lf 864791189114060854) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769431) (lf 7010438362724686807048) (lf 66526963769431) (lf 66526963769431)) (node (lf 3457357) (lf 8560289146082511536176) (lf 3457357) (lf 3457357))) (node (node (lf 117110136283283) (lf 7084369465202851627036) (lf 117110136283283) (lf 117110136283283)) (node (lf 104466155454618) (lf 1116994970223198266) (lf 104466155454618) (lf 104466155454618)) (node (lf 7181459491) (lf 8560172030501967134728) (lf 7181459491) (lf 7181459491)) (lf 3473791)) (node (node (lf 1279055281468375052) (lf 1035933474257109036) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1035941177349128326) (lf 7114276936) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211051) (lf 7010456384819777716246) (lf 7584211051) (lf 7584211051)) (lf 1035927979182309430)) (node (node (lf 1035923583015338118) (lf 864790089333997620) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62128917192777) (lf 9150593984532266614870) (lf 62128917192777) (lf 62128917192777)) (node (lf 210014640652382) (lf 8781623046772594769956) (lf 210014640652382) (lf 210014640652382)) (lf 1117015862219309152)))) (node (node (node (node (lf 1335443) (lf 810731499300421656) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 963869282075770932) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 46734814781461) (lf 1117015860944175200) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326223) (lf 7674728331454972461094) (lf 3326223) (lf 3326223))) (node (node (lf 1302663) (lf 7896161310237346398232) (lf 1302663) (lf 1302663)) (node (lf 4228309015) (lf 1035927976699068470) (lf 4228309015) (lf 4228309015)) (node (lf 136903762043033) (lf 7674584199774221926408) (lf 136903762043033) (lf 136903762043033)) (node (lf 3408225) (lf 8560226107782356140102) (lf 3408225) (lf 3408225))) (node (node (lf 84023517438318590189256710) (lf 1116978477548503068) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115691405495) (lf 954868681635692608) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029808365639) (lf 6051198665889813790732) (lf 61029808365639) (lf 61029808365639)) (lf 85770967253020)) (node (node (lf 14966841503) (lf 116554273030188) (lf 14966841503) (lf 14966841503)) (node (lf 57730333810761) (lf 1008923970718318668) (lf 57730333810761) (lf 57730333810761)) (node (lf 958547) (lf 8781505945485701529622) (lf 958547) (lf 958547)) (lf 9328754760))) (node (node (node (lf 13221666949) (lf 7822230218754297856024) (lf 13221666949) (lf 13221666949)) (node (lf 4228243499) (lf 8486466143189543338036) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 1044931878425788464) (lf 1761367) (lf 1761367)) (node (lf 3522861) (lf 8560289140584953397286) (lf 3522861) (lf 3522861))) (node (node (lf 11879456905) (lf 1008889886529028120) (lf 11879456905) (lf 11879456905)) (node (lf 3691421721) (lf 1008906378532306998) (lf 3691421721) (lf 3691421721)) (node (lf 1558295504352788506) (lf 6494019600652427411464) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457393) (lf 8781695132953935151192) (lf 3457393) (lf 3457393))) (node (node (lf 1677893641) (lf 1008905279020367916) (lf 1677893641) (lf 1677893641)) (node (lf 12953567408) (lf 1035933474525855808) (lf 12953567408) (lf 12953567408)) (node (lf 9076870068535266394310) (lf 7231799293808627335180) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 9060614188)) (node (node (lf 1008911880251736216) (lf 123152416636972) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1495239061920104516) (lf 136347495825484) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 958517) (lf 7969786158045244817434) (lf 958517) (lf 958517)) (lf 123154631229516))) (node (node (node (lf 83572078723204) (lf 8486322012608304431128) (lf 83572078723204) (lf 83572078723204)) (node (lf 7583703085) (lf 98963563561012) (lf 7583703085) (lf 7583703085)) (node (lf 9076798002144061571270) (lf 5534689829625983565832) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178821) (lf 7674737344151785357360) (lf 3178821) (lf 3178821))) (node (node (lf 14161240211) (lf 6715425576528734748700) (lf 14161240211) (lf 14161240211)) (node (lf 8120705049) (lf 7822284280641524072506) (lf 8120705049) (lf 8120705049)) (node (lf 1585320401457315920) (lf 7231979435594699227144) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3219847)) (node (node (lf 85231410240267290920763402) (lf 864793387331960876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11953832472922519257092) (lf 1008922871206674504) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8121032777) (lf 8781623033578455236620) (lf 8121032777) (lf 8121032777)) (lf 1116991672963498036)) (node (node (lf 3557138469) (lf 8486322028001467220020) (lf 3557138469) (lf 3557138469)) (node (lf 16040730831) (lf 9150621005030519259220) (lf 16040730831) (lf 16040730831)) (node (lf 16577650871) (lf 7674638258362913259556) (lf 16577650871) (lf 16577650871)) (lf 9060565082))) (node (node (node (lf 81000833945388945089052676) (lf 954846689523990552) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550856883) (lf 8265006136212335362102) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882073) (lf 7674521149379438624776) (lf 66526426882073) (lf 66526426882073)) (node (lf 3391829) (lf 7674737351848366751806) (lf 3391829) (lf 3391829))) (node (node (lf 117108257235077) (lf 8486322014807327686684) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362575931) (lf 105559156654144) (lf 4362575931) (lf 4362575931)) (node (lf 15504007363) (lf 8191246156226359771144) (lf 15504007363) (lf 15504007363)) (lf 819738704125280280)) (node (node (lf 1302559) (lf 5100863532) (lf 1302559) (lf 1302559)) (node (lf 44535120453701) (lf 123152416637000) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040902830) (lf 6493992586751244533782) (lf 16040902830) (lf 16040902830)) (lf 102263641669690)) (node (node (lf 319525) (lf 864790090541957172) (lf 319525) (lf 319525)) (node (lf 123159329751184) (lf 1117010363386036310) (lf 123159329751184) (lf 123159329751184)) (node (lf 3195139) (lf 8781415882289246978086) (lf 3195139) (lf 3195139)) (lf 1117019160754192486))))) (node (node (node (node (node (lf 1106053) (lf 702645107706527768) (lf 1106053) (lf 1106053)) (node (lf 860199) (lf 9150449850652492824628) (lf 860199) (lf 860199)) (node (lf 5839167571) (lf 126450951569498) (lf 5839167571) (lf 5839167571)) (node (lf 3514795) (lf 7674638259462424887334) (lf 3514795) (lf 3514795))) (node (node (lf 85771571798154) (lf 83569997840408) (lf 85771571798154) (lf 85771571798154)) (node (lf 1482805) (lf 100060658991158) (lf 1482805) (lf 1482805)) (node (lf 48933972287513) (lf 6125012661583527231496) (lf 48933972287513) (lf 48933972287513)) (node (lf 3424599) (lf 7969885260326791331908) (lf 3424599) (lf 3424599))) (node (node (lf 117110136283269) (lf 837755300114546716) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575917) (lf 1116998268757803072) (lf 4362575917) (lf 4362575917)) (node (lf 1859749) (lf 8560199052099731406856) (lf 1859749) (lf 1859749)) (lf 963853892201398296)) (node (node (lf 6375596055) (lf 7114129452) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874311) (lf 1117019159478976584) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856913489) (lf 8191102048734865047574) (lf 62129856913489) (lf 62129856913489)) (lf 1116994971498381370))) (node (node (node (lf 1409392645) (lf 954846689523761176) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 98963563315252) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308434414017740820) (lf 792708309060026376) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195163) (lf 7969885243834116915238) (lf 3195163) (lf 3195163))) (node (node (lf 1695919) (lf 9150539907251877609496) (lf 1695919) (lf 1695919)) (node (lf 105015642841239) (lf 954863182601158710) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867454570708) (lf 6272640657369000624136) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3408231) (lf 8781650087062056714310) (lf 3408231) (lf 3408231))) (node (node (lf 118209782161559) (lf 8486466129995403804700) (lf 118209782161559) (lf 118209782161559)) (node (lf 7084410014100092207262) (lf 963875880890449984) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 108203214782563847118569510) (lf 7231790286609372577804) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 98965375057964)) (node (node (lf 15101075615) (lf 1117009263874179116) (lf 15101075615) (lf 15101075615)) (node (lf 99135754527527676485877768) (lf 7114276940) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 679987) (lf 7674737329858134196246) (lf 679987) (lf 679987)) (lf 9060433992))) (node (node (node (lf 581639) (lf 810731502924365848) (lf 581639) (lf 581639)) (node (lf 12819243183) (lf 1035926877187555380) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151174) (lf 6051162634893771505672) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3309881) (lf 7674728333653995716650) (lf 3309881) (lf 3309881))) (node (node (lf 1543675923) (lf 1116976278525575192) (lf 1543675923) (lf 1543675923)) (node (lf 450585) (lf 8486511180285328752694) (lf 450585) (lf 450585)) (node (lf 6510338135) (lf 8560054936911655288840) (lf 6510338135) (lf 6510338135)) (lf 3424627)) (node (node (lf 119307280507029) (lf 837769590141796396) (lf 119307280507029) (lf 119307280507029)) (node (lf 13624713411) (lf 1116998268758130752) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 7969732107153134878732) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 98965106786356)) (node (node (lf 11208532131) (lf 7517061164) (lf 11208532131) (lf 11208532131)) (node (lf 5436465227) (lf 9150548947436481200212) (lf 5436465227) (lf 5436465227)) (node (lf 974951) (lf 7010510435711887654948) (lf 974951) (lf 974951)) (lf 116557292978260))) (node (node (node (lf 352267) (lf 9150422813661565763608) (lf 352267) (lf 352267)) (node (lf 11879694480) (lf 7822257256844736544822) (lf 11879694480) (lf 11879694480)) (node (lf 9076798001593970114710) (lf 7305577260705321746440) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293511) (lf 7969930285327948841008) (lf 3293511) (lf 3293511))) (node (node (lf 46732801155093) (lf 7822230220953321111580) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576115755) (lf 9150449853951027707962) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101321433) (lf 8560145008904202862600) (lf 15101321433) (lf 15101321433)) (lf 3473789)) (node (node (lf 711654513434574986) (lf 1116994970222805036) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 56630687899719) (lf 117653784674376) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545429098570) (lf 7969669061156398088212) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 954863185621057590)) (node (node (lf 6912532515) (lf 837768491569725492) (lf 6912532515) (lf 6912532515)) (node (lf 16040714439) (lf 1035945568885227606) (lf 16040714439) (lf 16040714439)) (node (lf 136905775456473) (lf 8560145024297365651492) (lf 136905775456473) (lf 136905775456473)) (lf 136348770959450)))) (node (node (node (node (lf 1597573) (lf 702645109854011416) (lf 1597573) (lf 1597573)) (node (lf 401417) (lf 98962086887476) (lf 401417) (lf 401417)) (node (lf 14430150867) (lf 136347495776346) (lf 14430150867) (lf 14430150867)) (node (lf 3195149) (lf 8781442903887011250214) (lf 3195149) (lf 3195149))) (node (node (lf 1187975) (lf 963853888912982040) (lf 1187975) (lf 1187975)) (node (lf 12148162724) (lf 1008906378532159542) (lf 12148162724) (lf 12148162724)) (node (lf 66526963769369) (lf 7969687068957837836296) (lf 66526963769369) (lf 66526963769369)) (node (lf 3391835) (lf 8191291225207982391364) (lf 3391835) (lf 3391835))) (node (node (lf 7822230218758660702340) (lf 7822284264148849655836) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094009373) (lf 1035933474257207360) (lf 4094009373) (lf 4094009373)) (node (lf 15637979301) (lf 8191327221019652587528) (lf 15637979301) (lf 15637979301)) (lf 1008889888475185176)) (node (node (lf 1564831) (lf 117653516156972) (lf 1564831) (lf 1564831)) (node (lf 57729259986953) (lf 116554273030220) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657386792662138960) (lf 7969786155846221561878) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1008911878707740736))) (node (node (node (lf 10000343173) (lf 83569997611032) (lf 10000343173) (lf 10000343173)) (node (lf 33538124898317) (lf 8265096207105371308084) (lf 33538124898317) (lf 33538124898317)) (node (lf 117112149942421) (lf 855760902866583564) (lf 117112149942421) (lf 117112149942421)) (node (lf 3522845) (lf 8781559997477323096102) (lf 3522845) (lf 3522845))) (node (node (lf 5435957261) (lf 963853890255241240) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974220161190) (lf 954863184077553718) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1117015867454554264) (lf 7305658325498614562824) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3391851) (lf 8560262138778398425162) (lf 3391851) (lf 3391851))) (node (node (lf 7896026202252887867526) (lf 819754091852234796) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 864796144030826654) (lf 105560230543424) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 135805324288199) (lf 7969660049559096819724) (lf 135805324288199) (lf 135805324288199)) (lf 9328721964)) (node (node (lf 12953297041) (lf 1117010363385823276) (lf 12953297041) (lf 12953297041)) (node (lf 13826089098) (lf 123152416637004) (lf 13826089098) (lf 13826089098)) (node (lf 2023603) (lf 7969930271034297679894) (lf 2023603) (lf 2023603)) (lf 126452897726536))) (node (node (node (lf 1630343) (lf 7084369463003828371480) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 8486511179185817124916) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748119) (lf 7010393326728413020168) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244351) (lf 7231979457584931782704) (lf 3244351) (lf 3244351))) (node (node (lf 10403094675) (lf 864776894657429532) (lf 10403094675) (lf 10403094675)) (node (lf 4362510361) (lf 1035927976967716918) (lf 4362510361) (lf 4362510361)) (node (lf 1008928926440472734) (lf 7305703361494888349704) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3375481)) (node (node (lf 10268876937) (lf 954863182198259756) (lf 10268876937) (lf 10268876937)) (node (lf 14161600707) (lf 123151745384520) (lf 14161600707) (lf 14161600707)) (node (lf 7584161895) (lf 7453250294686092181516) (lf 7584161895) (lf 7584161895)) (lf 98965375369268)) (node (node (lf 11476983971) (lf 7084369478396991160372) (lf 11476983971) (lf 11476983971)) (node (lf 5302214727) (lf 116555749474388) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 8191102056431446442020) (lf 7986798647) (lf 7986798647)) (lf 1008923973335646294))) (node (node (node (lf 1400971) (lf 864774697379168280) (lf 1400971) (lf 1400971)) (node (lf 3691421747) (lf 8486340043499488362550) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882133) (lf 8559955857719852957704) (lf 66526426882133) (lf 66526426882133)) (node (lf 3342667) (lf 8191327243009885143088) (lf 3342667) (lf 3342667))) (node (node (lf 117108257235091) (lf 810733702350274588) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276715) (lf 102262098165818) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859683) (lf 7674728314962298044424) (lf 1859683) (lf 1859683)) (lf 3383707)) (node (node (lf 1286173) (lf 963875879145439276) (lf 1286173) (lf 1286173)) (node (lf 127007486173379) (lf 1117010363385823304) (lf 127007486173379) (lf 127007486173379)) (node (lf 13355938164155175485482) (lf 7010555462912068419604) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 1008906381149601846)) (node (node (lf 127005875298467) (lf 837768493851426868) (lf 127005875298467) (lf 127005875298467)) (node (lf 53331750395977) (lf 8486511197877514797142) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712007896) (lf 7969930278730879074340) (lf 16712007896) (lf 16712007896)) (lf 123154362925152)))) (node (node (node (node (lf 1204363) (lf 8486204919017992585240) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 98963563282484) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134419) (lf 9150621011627589025888) (lf 14430134419) (lf 14430134419)) (node (lf 3244303) (lf 8560145025396877279270) (lf 3244303) (lf 3244303))) (node (node (lf 1302667) (lf 83569997873176) (lf 1302667) (lf 1302667)) (node (lf 1499191) (lf 1116992771199664182) (lf 1499191) (lf 1499191)) (node (lf 119311441764505) (lf 7231862342004387381256) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293535) (lf 8781560015069509140550) (lf 3293535) (lf 3293535))) (node (node (lf 47830433718291) (lf 9150449837458353291292) (lf 47830433718291) (lf 47830433718291)) (node (lf 4362592311) (lf 8265096213702441074752) (lf 4362592311) (lf 4362592311)) (node (lf 61029942616135) (lf 8781695088973470040072) (lf 61029942616135) (lf 61029942616135)) (lf 1116976279800709144)) (node (node (lf 14966579355) (lf 7114162220) (lf 14966579355) (lf 14966579355)) (node (lf 57730333745221) (lf 116555749425228) (lf 57730333745221) (lf 57730333745221)) (node (lf 1657386792259289136) (lf 7969849206241004863510) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 105562176880704))) (node (node (node (lf 11074117765) (lf 7084360455804573614104) (lf 11074117765) (lf 11074117765)) (node (lf 11068316686594672508940) (lf 9150539922645040398388) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 972894631594852500) (lf 999883787524096026) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3375405) (lf 8781587019075087368230) (lf 3375405) (lf 3375405))) (node (node (lf 11879456909) (lf 83569997987864) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 8486466144289054965814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 8191102041038283653128) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375473) (lf 8560289163674697580624) (lf 3375473) (lf 3375473))) (node (node (lf 1677910037) (lf 98961147199532) (lf 1677910037) (lf 1677910037)) (node (lf 4362592305) (lf 1008911876761583680) (lf 4362592305) (lf 4362592305)) (node (lf 127008828350631) (lf 6051207673089068548108) (lf 127008828350631) (lf 127008828350631)) (lf 9328869420)) (node (node (lf 15101075609) (lf 7516930092) (lf 15101075609) (lf 15101075609)) (node (lf 44535388921869) (lf 126451354222668) (lf 44535388921869) (lf 44535388921869)) (node (lf 135255098540210) (lf 8560289131788860375062) (lf 135255098540210) (lf 135255098540210)) (lf 9060433996))) (node (node (node (lf 684626317392527492) (lf 7896026202248525037592) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1450033) (lf 1035926877456089140) (lf 1450033) (lf 1450033)) (node (lf 135804250415303) (lf 7674476113383164837896) (lf 135804250415303) (lf 135804250415303)) (node (lf 3375425) (lf 7305793455477668479024) (lf 3375425) (lf 3375425))) (node (node (lf 12013723795) (lf 85769020866588) (lf 12013723795) (lf 12013723795)) (node (lf 8120606745) (lf 1116992771199942710) (lf 8120606745) (lf 8120606745)) (node (lf 122609909481630) (lf 8191147077034557440008) (lf 122609909481630) (lf 122609909481630)) (lf 3473785)) (node (node (lf 972861642219094152) (lf 100062672109612) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8338874188302428700867) (lf 136347495530568) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642313) (lf 8560081960708442816524) (lf 66528037642313) (lf 66528037642313)) (lf 98965375500340)) (node (node (lf 15235113123) (lf 7896026217641687826484) (lf 15235113123) (lf 15235113123)) (node (lf 14027448523) (lf 9150593983432754987092) (lf 14027448523) (lf 14027448523)) (node (lf 16712130743) (lf 8781415881189735350308) (lf 16712130743) (lf 16712130743)) (lf 1117010364661170262))) (node (node (node (lf 42333143932933) (lf 864774698855563288) (lf 42333143932933) (lf 42333143932933)) (node (lf 12550840499) (lf 7822284278442500816950) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348761) (lf 7231799291609604079624) (lf 53332287348761) (lf 53332287348761)) (node (lf 3490125) (lf 8781695110963702595632) (lf 3490125) (lf 3490125))) (node (node (lf 99516339658901) (lf 7822239228152575868956) (lf 99516339658901) (lf 99516339658901)) (node (lf 104466155389082) (lf 105558217130048) (lf 104466155389082) (lf 104466155389082)) (node (lf 1892579) (lf 7453376393276635529224) (lf 1892579) (lf 1892579)) (lf 3506559)) (node (node (lf 10537361557) (lf 105560230330412) (lf 10537361557) (lf 10537361557)) (node (lf 1035945575395639430) (lf 7516930120) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211047) (lf 8191048005539336503318) (lf 7584211047) (lf 7584211047)) (lf 100064618741814)) (node (node (lf 1035927981061849222) (lf 864790089602433076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62127843385361) (lf 1035945569153761366) (lf 62127843385361) (lf 62127843385361)) (node (lf 210014640652350) (lf 8560289139485441769508) (lf 210014640652350) (lf 210014640652350)) (lf 126453166194790)))) (node (node (node (node (lf 1597587) (lf 819738698689380376) (lf 1597587) (lf 1597587)) (node (lf 837765199679471754) (lf 98962086920244) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48933972254741) (lf 1117019159479009382) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227925) (lf 7969876236634862157862) (lf 3227925) (lf 3227925))) (node (node (lf 1433735) (lf 8265096191712208519192) (lf 1433735) (lf 1433735)) (node (lf 3691307031) (lf 100062672289846) (lf 3691307031) (lf 3691307031)) (node (lf 136904298930389) (lf 7969732104954111623176) (lf 136904298930389) (lf 136904298930389)) (node (lf 3440993) (lf 8781587036667273412678) (lf 3440993) (lf 3440993))) (node (node (lf 84023517546404981246148614) (lf 1116978477548535836) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115691405487) (lf 9150539929242110165056) (lf 106115691405487) (lf 106115691405487)) (node (lf 61029808136231) (lf 6124985642184786214924) (lf 61029808136231) (lf 61029808136231)) (lf 85771235688476)) (node (node (lf 12953313437) (lf 1008922871206674476) (lf 12953313437) (lf 12953313437)) (node (lf 48933703852041) (lf 117654858416204) (lf 48933703852041) (lf 48933703852041)) (node (lf 974947) (lf 7305793441184017317910) (lf 974947) (lf 974947)) (lf 116557292929096))) (node (node (node (lf 13221798021) (lf 7896017195049270280216) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 963869283418030132) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721043) (lf 1071953476190060592) (lf 52232775721043) (lf 52232775721043)) (node (lf 3522869) (lf 8781695105466144456742) (lf 3522869) (lf 3522869))) (node (node (lf 14026940553) (lf 1008889886931681304) (lf 14026940553) (lf 14026940553)) (node (lf 8120623157) (lf 1035927976699183158) (lf 8120623157) (lf 8120623157)) (node (lf 12765570287405265141786) (lf 7010528434717234380808) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3482023)) (node (node (lf 5972893717) (lf 1035926877187244076) (lf 5972893717) (lf 5972893717)) (node (lf 1597507) (lf 1035933474928508992) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 7453160222693544607756) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 9329049644)) (node (node (lf 1008911880251736208) (lf 123152819290156) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1495239061920104460) (lf 963886874530332756) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023543) (lf 7969849208440028119066) (lf 2023543) (lf 2023543)) (lf 9060565068))) (node (node (node (lf 83572548509830) (lf 819738702179123224) (lf 83572548509830) (lf 83572548509830)) (node (lf 62126769446957) (lf 1116991671688314932) (lf 62126769446957) (lf 62126769446957)) (node (lf 8191327264458147414166) (lf 6051198663690790535176) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162439) (lf 7969885249331675054128) (lf 3162439) (lf 3162439))) (node (node (lf 1220629) (lf 6862999529118679597084) (lf 1220629) (lf 1220629)) (node (lf 991257) (lf 7896071256936496496698) (lf 991257) (lf 991257)) (node (lf 193520556818520) (lf 7305766411889671651336) (lf 193520556818520) (lf 193520556818520)) (lf 3375485)) (node (node (lf 85232590831888008332066826) (lf 102259413696556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14295802051) (lf 1035944469373550664) (lf 14295802051) (lf 14295802051)) (node (lf 16712016103) (lf 8781695091172493295628) (lf 16712016103) (lf 16712016103)) (lf 837769595577647158)) (node (node (lf 12148056227) (lf 819754095341912116) (lf 12148056227) (lf 12148056227)) (node (lf 13893198023) (lf 116555749605460) (lf 13893198023) (lf 13893198023)) (node (lf 1117028512710705334) (lf 7969786163542802956324) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 9329000538))) (node (node (node (lf 81000834017446539126980612) (lf 963853888912949272) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 8486367065097252634678) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 7969669054559328321544) (lf 53332287332425) (lf 53332287332425)) (node (lf 3424597) (lf 7969885257028256448574) (lf 3424597) (lf 3424597))) (node (node (lf 117110136316053) (lf 819740901605031964) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124085) (lf 1008911876090298432) (lf 4094124085) (lf 4094124085)) (node (lf 15504007331) (lf 8560181037701221892104) (lf 15504007331) (lf 15504007331)) (lf 837753102634795032)) (node (node (lf 2080595991) (lf 116553870278700) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 123152819290184) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407076245678) (lf 7010501420816051503126) (lf 131407076245678) (lf 131407076245678)) (lf 102263910105146)) (node (node (lf 2617548809) (lf 8265006135112823734324) (lf 2617548809) (lf 2617548809)) (node (lf 14027440272) (lf 1035951066443415642) (lf 14027440272) (lf 14027440272)) (node (lf 3260675) (lf 7010555472807673069606) (lf 3260675) (lf 3260675)) (lf 9329049706))))) (node (node (node (node (node (lf 1138821) (lf 6641530511643681980440) (lf 1138821) (lf 1138821)) (node (lf 401445) (lf 98961147363380) (lf 401445) (lf 401445)) (node (lf 6107603027) (lf 126451354222682) (lf 6107603027) (lf 6107603027)) (node (lf 3383707) (lf 7969786164642314584102) (lf 3383707) (lf 3383707))) (node (node (lf 85771370446980) (lf 83570400493592) (lf 85771370446980) (lf 85771370446980)) (node (lf 4094074901) (lf 954863182198407222) (lf 4094074901) (lf 4094074901)) (node (lf 66526426865689) (lf 7010456377123196321800) (lf 66526426865689) (lf 66526426865689)) (node (lf 3473751) (lf 8560181070686570725444) (lf 3473751) (lf 3473751))) (node (node (lf 6641530511650192507012) (lf 9150422815860589019164) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362575901) (lf 963875879145537600) (lf 4362575901) (lf 4362575901)) (node (lf 15235326117) (lf 7969930263337716285448) (lf 15235326117) (lf 15235326117)) (lf 963853892469833752)) (node (node (lf 6375858207) (lf 7516782636) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453641) (lf 7517061192) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856913457) (lf 8560036930209727168534) (lf 62129856913457) (lf 62129856913457)) (lf 105562176553024))) (node (node (node (lf 2483134469) (lf 963853888912719896) (lf 2483134469) (lf 2483134469)) (node (lf 33538393350187) (lf 1116991671688069172) (lf 33538393350187) (lf 33538393350187)) (node (lf 12544308436063486509076) (lf 1044909888193232904) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3244315) (lf 8191246172719034187814) (lf 3244315) (lf 3244315))) (node (node (lf 7600842271574581133446) (lf 963853889181499416) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642742935) (lf 8265096208204882935862) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008925627905638552) (lf 6494001586253917896712) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3424615) (lf 8781695123058330501190) (lf 3424615) (lf 3424615))) (node (node (lf 118209782145171) (lf 9150620974244193681436) (lf 118209782145171) (lf 118209782145171)) (node (lf 864796144299327662) (lf 9150548936441364922432) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 128108608643239) (lf 7305577262904345001996) (lf 128108608643239) (lf 128108608643239)) (lf 102263909990444)) (node (node (lf 10537345169) (lf 117653784674348) (lf 10537345169) (lf 10537345169)) (node (lf 1663051) (lf 7516930124) (lf 1663051) (lf 1663051)) (node (lf 13651122103079349665842) (lf 7969885235038023893014) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 9328869448))) (node (node (node (lf 1122439) (lf 810731503327019032) (lf 1122439) (lf 1122439)) (node (lf 16040468655) (lf 98963160776756) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 6124949611188743929864) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3359035) (lf 7674737340853250474026) (lf 3359035) (lf 3359035))) (node (node (lf 1812111379) (lf 810733698323677212) (lf 1812111379) (lf 1812111379)) (node (lf 991287) (lf 1008906379203444790) (lf 991287) (lf 991287)) (node (lf 6376087639) (lf 8781415865796572561416) (lf 6376087639) (lf 6376087639)) (lf 3473779)) (node (node (lf 10268893321) (lf 864791188308672556) (lf 10268893321) (lf 10268893321)) (node (lf 14161584323) (lf 116553870311496) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 8560027917512914272268) (lf 1908841) (lf 1908841)) (lf 98965375221812)) (node (node (lf 11476967587) (lf 136347495776300) (lf 11476967587) (lf 11476967587)) (node (lf 5436465223) (lf 1008922871206723668) (lf 5436465223) (lf 5436465223)) (node (lf 974935) (lf 7305658340891777351716) (lf 974935) (lf 974935)) (lf 1008922873824018516))) (node (node (node (lf 614411) (lf 864774696171208728) (lf 614411) (lf 614411)) (node (lf 105564995960976) (lf 7896044233139708969014) (lf 105564995960976) (lf 105564995960976)) (node (lf 1777753) (lf 7674512142180183867400) (lf 1777753) (lf 1777753)) (node (lf 3342663) (lf 8191291214212866113584) (lf 3342663) (lf 3342663))) (node (node (lf 46732801187861) (lf 8264952078723155656732) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 954865381221662778) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321425) (lf 8781505937789120135176) (lf 15101321425) (lf 15101321425)) (lf 3506557)) (node (node (lf 837756402579759242) (lf 105557948629036) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 98530627489893313900199942) (lf 1008923970718318664) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630363545429098538) (lf 6493992585651732906004) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 954863185889493046)) (node (node (lf 6912663591) (lf 7896044232040197341236) (lf 6912663591) (lf 6912663591)) (node (lf 16040845519) (lf 117654858448982) (lf 16040845519) (lf 16040845519)) (node (lf 16712122600) (lf 7674737337554715590692) (lf 16712122600) (lf 16712122600)) (lf 1035951068658057312)))) (node (node (node (node (lf 1204359) (lf 7822122132363240767512) (lf 1204359) (lf 1204359)) (node (lf 860209) (lf 1008905279020531764) (lf 860209) (lf 860209)) (node (lf 14295916739) (lf 136347495825498) (lf 14295916739) (lf 14295916739)) (node (lf 3244301) (lf 7305766428382346068006) (lf 3244301) (lf 3244301))) (node (node (lf 1302673) (lf 83568924131352) (lf 1302673) (lf 1302673)) (node (lf 12148162708) (lf 1035927976699035702) (lf 12148162708) (lf 12148162708)) (node (lf 66526426767385) (lf 6125057697579801018376) (lf 66526426767385) (lf 66526426767385)) (node (lf 3440987) (lf 8560226106682844512324) (lf 3440987) (lf 3440987))) (node (node (lf 7822230220957683957892) (lf 8486367050803601473564) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564735) (lf 1116998268757835840) (lf 1564735) (lf 1564735)) (node (lf 1613989) (lf 8560262102494514708488) (lf 1613989) (lf 1613989)) (lf 1008889888743620632)) (node (node (lf 1826975) (lf 6040420396) (lf 1826975) (lf 1826975)) (node (lf 48933703852101) (lf 1008922871206674508) (lf 48933703852101) (lf 48933703852101)) (node (lf 1657386792662138928) (lf 8560081966206000955414) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1035933476472012864))) (node (node (node (lf 11074084997) (lf 83570400264216) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 8486457135990288580660) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 936825696159399948) (lf 119311307415701) (lf 119311307415701)) (node (lf 3309863) (lf 7969930279830390702118) (lf 3309863) (lf 3309863))) (node (node (lf 5436219409) (lf 963853890657894424) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974220161174) (lf 9150539923744552026166) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 52232909905995) (lf 7453232278088559411208) (lf 52232909905995) (lf 52232909905995)) (node (lf 3441003) (lf 8191327260602071187536) (lf 3441003) (lf 3441003))) (node (node (lf 7896026205551489900678) (lf 837768490630152236) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 860289795624386718) (lf 105560633196608) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 135805324288167) (lf 8191020978444014092300) (lf 135805324288167) (lf 135805324288167)) (lf 9060319276)) (node (node (lf 15100780689) (lf 123151745499180) (lf 15100780689) (lf 15100780689)) (node (lf 13624688778) (lf 123152819290188) (lf 13624688778) (lf 13624688778)) (node (lf 1859795) (lf 8191291199919214952470) (lf 1859795) (lf 1859795)) (lf 9329000520))) (node (node (node (lf 1122313) (lf 819738699897421848) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 1008905279691817012) (lf 12819226791) (lf 12819226791)) (node (lf 122610110881991) (lf 7231754255613330292744) (lf 122610110881991) (lf 122610110881991)) (node (lf 3277119) (lf 7674701315354766327856) (lf 3277119) (lf 3277119))) (node (node (lf 12013707411) (lf 85766739165212) (lf 12013707411) (lf 12013707411)) (node (lf 8120705077) (lf 1035927977370370102) (lf 8120705077) (lf 8120705077)) (node (lf 123160269340830) (lf 7453277314084833198088) (lf 123160269340830) (lf 123160269340830)) (lf 3408249)) (node (node (lf 14563877013) (lf 100061598367788) (lf 14563877013) (lf 14563877013)) (node (lf 15235342531) (lf 126450682921032) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755017) (lf 7969759128750899150860) (lf 66527500755017) (lf 66527500755017)) (lf 1008905281637974068)) (node (node (lf 12013854883) (lf 819754093060210740) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 1117009263874228308) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 8560036937906308562980) (lf 7986667575) (lf 7986667575)) (lf 1008923973604081750))) (node (node (node (lf 1663115) (lf 8265006119719660945432) (lf 1663115) (lf 1663115)) (node (lf 3959857203) (lf 9150422830154240180278) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603545) (lf 6124994647185017716744) (lf 48934106603545) (lf 48934106603545)) (node (lf 3375437) (lf 8560262124484747264048) (lf 3375437) (lf 3375437))) (node (node (lf 99516339626131) (lf 9150395794262824747036) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015911211163) (lf 1116994970222919738) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181492323) (lf 7969876220142187741192) (lf 7181492323) (lf 7181492323)) (lf 3408255)) (node (node (lf 15944730714125) (lf 105559156588588) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023044291) (lf 123151745499208) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 7969885233938512265236) (lf 1957999) (lf 1957999)) (lf 1008906381418037302)) (node (node (lf 127005875364007) (lf 837768494254080052) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843418185) (lf 1008923971389489238) (lf 62127843418185) (lf 62127843418185)) (node (lf 25502318652) (lf 8191291207615796346916) (lf 25502318652) (lf 25502318652)) (lf 1117015860944044039)))) (node (node (node (node (lf 1335435) (lf 702645112269930520) (lf 1335435) (lf 1335435)) (node (lf 58827831894059) (lf 1116991671688036404) (lf 58827831894059) (lf 58827831894059)) (node (lf 963886882651390098) (lf 123152819372128) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3260687) (lf 8781505954281794551846) (lf 3260687) (lf 3260687))) (node (node (lf 1433739) (lf 83570400526360) (lf 1433739) (lf 1433739)) (node (lf 4228309043) (lf 954863182198439990) (lf 4228309043) (lf 4228309043)) (node (lf 136904298930391) (lf 7305649318299359805448) (lf 136904298930391) (lf 136904298930391)) (node (lf 3318163) (lf 7969930297422576746566) (lf 3318163) (lf 3318163))) (node (node (lf 47832447000599) (lf 963856087936204828) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341815) (lf 8486457142587358347328) (lf 4228341815) (lf 4228341815)) (node (lf 61029942616103) (lf 5534689831825006821388) (lf 61029942616103) (lf 61029942616103)) (lf 819740903416971292)) (node (node (lf 12819095703) (lf 7516815404) (lf 12819095703) (lf 12819095703)) (node (lf 48933166948361) (lf 1117009263874179148) (lf 48933166948361) (lf 48933166948361)) (node (lf 974965) (lf 8191210135125922136086) (lf 974965) (lf 974965)) (lf 1116998270033264704))) (node (node (node (lf 13221601413) (lf 810731500642664472) (lf 13221601413) (lf 13221601413)) (node (lf 11068316686594672459788) (lf 963869282344288308) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 117112082825364) (lf 792723702222815268) (lf 117112082825364) (lf 117112082825364)) (node (lf 3391789) (lf 8191327237512327004198) (lf 3391789) (lf 3391789))) (node (node (lf 14026940557) (lf 83570400641048) (lf 14026940557) (lf 14026940557)) (node (lf 4362526773) (lf 963870383332311094) (lf 4362526773) (lf 4362526773)) (node (lf 1558297154224275482) (lf 8560036922513145774088) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3408241) (lf 8781650092559614853200) (lf 3408241) (lf 3408241))) (node (node (lf 1677910025) (lf 954862082686615596) (lf 1677910025) (lf 1677910025)) (node (lf 1441187619047702576) (lf 1008911877164236864) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 135805726941383) (lf 6272568601973985820684) (lf 135805726941383) (lf 135805726941383)) (lf 123154362794028)) (node (node (lf 15101075601) (lf 136347495645228) (lf 15101075601) (lf 15101075601)) (node (lf 42336231399437) (lf 7517061196) (lf 42336231399437) (lf 42336231399437)) (node (lf 991349) (lf 7674593216869081333786) (lf 991349) (lf 991349)) (lf 9328869452))) (node (node (node (lf 684626317392527492) (lf 819738701105381400) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7583703087) (lf 1035926877858742324) (lf 7583703087) (lf 7583703087)) (node (lf 119311441649815) (lf 8559919828922833928200) (lf 119311441649815) (lf 119311441649815)) (node (lf 3408193) (lf 7674728336952530599984) (lf 3408193) (lf 3408193))) (node (node (lf 14161207443) (lf 85769423519772) (lf 14161207443) (lf 14161207443)) (node (lf 532505) (lf 1116992771199991862) (lf 532505) (lf 532505)) (node (lf 1843297) (lf 8560081958509419560968) (lf 1843297) (lf 1843297)) (lf 3506553)) (node (node (lf 1269787) (lf 100063074762796) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 963886874261880904) (lf 1613893) (lf 1613893)) (node (lf 8121098345) (lf 8560145011103226118156) (lf 8121098345) (lf 8121098345)) (lf 98965107114036)) (node (node (lf 8338730055520019054755) (lf 819754094268170292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027448519) (lf 1035944469642133588) (lf 14027448519) (lf 14027448519)) (node (lf 16577781975) (lf 7231916400593078714404) (lf 16577781975) (lf 16577781975)) (lf 123154362794074))) (node (node (node (lf 42334217805837) (lf 9150449835259330035736) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170915) (lf 7896071254737473241142) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882121) (lf 7305586267904576503816) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244369) (lf 7305793463174249873470) (lf 3244369) (lf 3244369))) (node (node (lf 117108525703317) (lf 7896026204447548293148) (lf 117108525703317) (lf 117108525703317)) (node (lf 102816283967642) (lf 954868679756546112) (lf 102816283967642) (lf 102816283967642)) (node (lf 1859779) (lf 7674737322161552801800) (lf 1859779) (lf 1859779)) (lf 136348770959367)) (node (node (lf 10537312397) (lf 105560632983596) (lf 10537312397) (lf 10537312397)) (node (lf 1035945575865442438) (lf 136347495645256) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7449960551) (lf 6125057705276382412822) (lf 7449960551) (lf 7449960551)) (lf 1116992772475125814)) (node (node (lf 1035927981531652230) (lf 7822284277342989189172) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 101553901283135817486237712) (lf 117655261233238) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 210014640521278) (lf 6494019617145101828134) (lf 210014640521278) (lf 210014640521278)) (lf 126452897808486)))) (node (node (node (node (lf 1597603) (lf 864774695634173976) (lf 1597603) (lf 1597603)) (node (lf 95668988559498) (lf 1008905279020564532) (lf 95668988559498) (lf 95668988559498)) (node (lf 12544308436063486623812) (lf 1117019159479058534) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3227927) (lf 8191237165519779430438) (lf 3227927) (lf 3227927))) (node (node (lf 1695879) (lf 8486457120597125791768) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 100063074943030) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622493337) (lf 8191093033839028895752) (lf 123709622493337) (lf 123709622493337)) (node (lf 3490145) (lf 8191327255104513048646) (lf 3490145) (lf 3490145))) (node (node (lf 84023517546408279848181766) (lf 8486457122796149047324) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115691405471) (lf 963875879414054976) (lf 106115691405471) (lf 106115691405471)) (node (lf 108203214782563847118798918) (lf 6272559594774731063308) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 1008892087766876188)) (node (node (lf 15100797085) (lf 1035944469373550636) (lf 15100797085) (lf 15100797085)) (node (lf 57729796874249) (lf 117655261069388) (lf 57729796874249) (lf 57729796874249)) (node (lf 974931) (lf 7453367393773962166294) (lf 974931) (lf 974931)) (lf 116557561364552))) (node (node (node (lf 73735) (lf 810731501850624024) (lf 73735) (lf 73735)) (node (lf 7449600047) (lf 963869283820683316) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 999913474338046032) (lf 52232775721031) (lf 52232775721031)) (node (lf 3424567) (lf 7969786166841337839658) (lf 3424567) (lf 3424567))) (node (node (lf 1450129) (lf 9150593950447406153752) (lf 1450129) (lf 1450129)) (node (lf 532535) (lf 100062672404534) (lf 532535) (lf 532535)) (node (lf 1826911) (lf 7305676339897124077576) (lf 1826911) (lf 1826911)) (lf 3506545)) (node (node (lf 5972893705) (lf 98963160465452) (lf 5972893705) (lf 5972893705)) (node (lf 4765294659) (lf 9150620994035402981440) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 7674521151578461880332) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 136348770959404)) (node (node (lf 1008911880251703440) (lf 1117015860944044076) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1495237412451287052) (lf 8265105231896812109908) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 991351) (lf 8191210137324945391642) (lf 991351) (lf 991351)) (lf 9329000524))) (node (node (node (lf 1138699) (lf 819738702581776408) (lf 1138699) (lf 1138699)) (node (lf 7583834161) (lf 1116991671688364084) (lf 7583834161) (lf 7583834161)) (node (lf 9076798002144061571222) (lf 6124985639985762959368) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211591) (lf 8560181059691454447664) (lf 3211591) (lf 3211591))) (node (node (lf 46732801122323) (lf 7084360458003596869660) (lf 46732801122323) (lf 46732801122323)) (node (lf 11511308769138041061400) (lf 864793389076840506) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 193520556818512) (lf 7453340364479616499720) (lf 193520556818512) (lf 193520556818512)) (lf 3391869)) (node (node (lf 102815008792731) (lf 1008908577555300396) (lf 102815008792731) (lf 102815008792731)) (node (lf 14295801989) (lf 116555346772040) (lf 14295801989) (lf 14295801989)) (node (lf 16644907238) (lf 7010438369321756573716) (lf 16644907238) (lf 16644907238)) (lf 864791193341919286)) (node (node (lf 12148056197) (lf 819754095744565300) (lf 12148056197) (lf 12148056197)) (node (lf 14966972619) (lf 1117009263874359380) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 8191147092427720228900) (lf 2039929) (lf 2039929)) (lf 9060614234))) (node (node (node (lf 81000834017453136398098442) (lf 83568924098584) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12282388627) (lf 864791191127326774) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 8191029983444245594120) (lf 66526963769429) (lf 66526963769429)) (node (lf 3473749) (lf 8560181067388035842110) (lf 3473749) (lf 3473749))) (node (node (lf 99516339626117) (lf 9150404801462079504412) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094124077) (lf 1035933474257174592) (lf 4094124077) (lf 4094124077)) (node (lf 15638225093) (lf 8781541966586139164680) (lf 15638225093) (lf 15638225093)) (lf 864774700667502616)) (node (node (lf 4228112411) (lf 117653516124204) (lf 4228112411) (lf 4228112411)) (node (lf 57729259987013) (lf 1117015860944044104) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040706222) (lf 6494001593950499291158) (lf 16040706222) (lf 16040706222)) (lf 1008908580441292858)) (node (node (lf 401447) (lf 8486367063997741006900) (lf 401447) (lf 401447)) (node (lf 123159329751184) (lf 123152416637018) (lf 123159329751184) (lf 123159329751184)) (node (lf 3318163) (lf 7231916401692590342182) (lf 3318163) (lf 3318163)) (lf 136347495776263))))))
set_option maxRecDepth 524288 in
private def p25210 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x196431d462d8cb218b234fc6a10d3d1a4e35086928d131a8434446818d421a0233ac6a10ce91aae35e86b08d531af435446738d7a19ca351c6ed0d551a5e37686a28c8b1a5c32246438d66190a2f7c6e90bdd1b7e37385ee8d931b7c2f746c78dca17ba2d3c6c90b4d17f636385a6800717f40014f7387ae3dca7cac04b1f293d462e98f509e3b01b478e4f1f80da3c7a771c04d1dc5139e06084e6810f01a4043408380d2020a0f8c04b03e10ebe03783ae83f3012c0fc41f5809607d20f9c04b03e507de02581f6843b01b410e421f80da087a110c06d0441088e036822286e701341b94129809204a2097c049025d04c6024813080bb011c02e408180d20202042c069010904b6024812c8257012409540db80d6036a0b2c06b02c9058e035816282d301ac0b44375809a0dd21bbc04d06ed0dc602683709dfb0d2c77e4ef380623bca761c04b1d853dc60c5804902823dc231cc6bd0c713ea6024818b028e04a2317c0490316051c3174f5d8056011c7ae4fa7801e00741b94379809a0de2786c0c107f9194634b86509ddb07fc1018cce8cdb13144d346538ca619b202bc02f1e1900b601680569daf00bc776465d927226dc167896e8c2f01b476b44b389661b02305c54b1e35022630b808887b30f64053405988862e62008c0110016016203ec60b00f918be09480090c5d0fde2c483f686b70d6c32e4fa589ca11827cdc4c517c93dce0258f9a8c2b01b412080a6875b01bc1d6411b8112185408d43b180de0ec232dc04b0486029a1adc6d90cb60d6a533c0b3014d186e30d80888c23184404446c38dc21b0c2d3464f862a299a313c6b30c9d187e30f86268bf7000c0448f730bf5199e32986668c17182c04446138c260222312c2e7011218940ad4fa3811e09827d0c409098212da7b1c04b1ec5086e032821a9f3f1bbc324c6e10c913e762ae85e69f3714c41bb4f998b7e3e5e2618f529f0301a405a8f809f2b090c0f84f938bde1b3c37086de9f2311940a4845a82d701ac0b54055811e026c02a46058c0a1a027b1c2431ec53e3e20084dc8d1b1b8434646d18da61b4230cc61901113e3634486a10de919ee370867a9f1703d41474f898b8e13142fb416b831203340b54f8784e20c5c1754f6981663da236ec6dd0bdd18be05c862e9db300bc02d46478dda191a36dc0a3065d183636d860c8d83169c2f78ed90d813e1637585f69f0716dc7a686eb8bde3b6437546e38dc617ba7c0c035010118c636d86308c17184436c860a8cc31b2c3304f7f89a2116a7bec34108860daa780c02d1e013dee0178eea80ab00b402a4f79805a016a30fc6cb0c3d185630f86cb0c293dde14781e09ed301a40bb8f688c531acc3144f75808e0152312c6251ee71b6c30940578286015a0b3c06b02cd3dc606581289edb01b47b6462f828e015a2ffc5ff0c5d3dbe37786ad8dc21ab27b6c24b04413dae03580d302d53da601980809ecf02441974f658096093c7b1c1c503e13d86025824f038a07ca35dc58f0c07180c35d4f5f848a02fc1324f5d8162015a7adc5bf0bea3b2e76585e29eb3130c26d4f57801a007c0f04ee780623b9a303c30f0be9180637586f10c0e180435a86a70b1e07fc2904f5581760992194c06b02d50c9e19480a1064d3d4e24483f30aaa3c627a8c4930bd107460e781d10b69181630286d69e9f0494158454f8b82153c2f1417182b205c27a6c5bf0bed3d2e07a8f369e93172c1b284449e6f09cc14744df8bde137c79b86de9e8f17542f44f399e7213720e4c1c900413d1626e85b9080a1a7433e84209e87174c24d85e89e8317242fb4f3f81ea3cf613a828e9e77136c79cc67b1e6f1b8434d4f35881a125407b84329e6709d4798c0fd051d3a762ba83651d391b1636285a68c5718ac33ec6d30cf93cbe028847918f93cb62e885e69e5719e4345c6ed0d153ca62d3868f0da61b12793c4451e4b19e4341c6ed0d053c8e17982f50502087a790c5cf08ea045c2234f1f8496087278ec249043d3c6e2f9858d0dd61bb435a4f198bc63c5e26d84018da21b4c34e43f987f2024c2004f158b7211ac202841e9e27002400e83609e230bcc17b8f0f80da071c125821e9e1b011c05d805480b7011c02d4f0b80de0f741a583b09e13050406581069e0f3c1c683838519f13c1e7818d0b071233da782c093014606e2781c39b070633f2780c0470172053402b46218d66188277fc2750519072e04c809f004107260e481cb0b693bf602683dd06e13bee2e984ca9df3034420b4ef78b5216bc22f4ef58ba217aa779c0b9008e054c02b4ef1829e12b20e0c0cb021106ee0e0808f0375139e27383d907fd3bbe05081bc9ddb011c05d80589dd7011c02c4463848e160222ec4630b561172774c45f08ba175c1eb84cf809a0d0c1b944cb899e028c2654ee7808e02f402c4ee587b21342771c3d706e13b8620984150b660a3476fc1df03ba008276ec3a9096a3b6e2f7868b1db31bb436e4ed7849a088276ac3a90ad13b4e1198ed18bde18e435e86e49d9f16cc2d5819103260aba766c3a909753b2e3668ec98dda1baa06dc0db02c9268e58d830513453b1e207841100413b1612e85949d87073412481f89d83130420484b496432c84239847715f92c8657c848916413afe75f8a8909122aca75fc47308ee2a322f1c5b70bc53af61f783f31761) (q (ReplayFast.packedGroup 6 0x1c3402580491b2e0c5c37e82f302ae138434d87090d1a3e8284ccf41212f1b2c37a50958baa179a849c76103ce1eb2848c04b009209cc15847658ec21db43b4908b0ec9423e27a8540a11b012c846820d0412370a846c04b008e329c1038c8ea11710147a484db21131a0c34c50878f0e0b2c3a25085801607c2841c33f06fa0d9a840c03100b541fe0e58372a0fb07440f846198082061430c507b819e002c13b810682830504095507981ae116409850778d561a4283ac04b03e6005c053481d903a01dc4045073881a41c62ed85b4a033063480c506d898641b42d0859f20df15947b785f2a0db130c1349062a0d70c3403b90698d8e19cc1e050678bb6116a832c27901e60a42831c4c309691ac636486b0a0c315c42778564a0bf00dc043505d867609542c7505b894217a282cc5631c19371614d8dc49b37366c14c8d88a0af038c3ae50558b9a13bc36050538b7209c418b82a8a0a317340f385fca09f0fbc2c64e13812e0254045832f1a7f099419d4d3b9c2634fc1d98d3a9c270ed41db8da09b2f365c14e8e12a09b131426387d8a097005c0f85049a0361372823c4971fc9411676485f4a083037421245a78b4e1a0420f4fa9812a022c0dc4dbd8ce21b3c6dcc5bf0bc51dae2488fda8ecf101c210475d880a11bc21047178b9e045c23780e3088e3c94210464b812e02543ae90410e2e1d9c1978015012a04a40988f430e461ddc18082710ed60bac325863f00d61ddc00a81131f52321c10185c905411dae0ac87e48ecf1c5c3ae8015012a04a4098876b09361d9a3b5c75d012a005409887170ed5323636386030b191dbe35d86c68ed73f943b3c3170eed1d8e37585f485530bfc1544717802a025409481490e2e0b1c3b54717812a00540988f711fb641043ae809700d61dbc19282c70e2e1d9c3af815906261d8c6de476f812a005409481b50edd1d8e24187628edf025400a81311ee23f6c820875d00d63ea48228159058e1dbc6468097002e01ac10181f11b7141161638716a087130c25b504180d201ac7b881788edf1d9c23f876ea07f0adc3ad46058c0a108281ec6030d8d3f367e686e29fcf3f9c20f475d8eba025400a813102523d0c1638784a07709240e681f2a07302fc1218264a06f090c8185035806e020a267c125081a10c422f846107c6133a819c5770ce21bbc81642a9842a0aa20eac1d303aa16d2818c1c503e540be27284d28237032408d502d8b8a17d2815c18d014d40a605f818f014d409e1f28376a04b09040e3821ca047007480b8ec70211335e8118cd70406382a811c20f03fe083465b50218b1e407e30186d4a03b0e741c98da2a0371a7c36f501980da092c05340c5818a032468c411b8082046a80bc4fb202b17642da5013812602442bf4011814a024c00881f2a02306440698130a01f0f8c1bb4fed87ba3fb2806c56720170c3c10982f084d31a4c37a86910d5615cc2b2859d0be5098e134809104c5390e10a85731c85402618d827b05e1401e76485f2a00b0fcc78d5003894617b2800c3f11e35360e14d8d829fff101423484209feb10147fa4f39880a11a42628f3908413ff623484c51ff73e247fcc4dd1fef1a7c37a4ff588d23e24210867d0de1058e2d6828e822303340b1410b822200240854ff38ae617d27f8c0cd02c93fbe19d85e7061e16f42fa4fed86960dca7f5c5ab0bd13fa636386030b293f9e34086de9fcb174c2f44fe384ea0bda25ec4c709793f861398fd69fbf176c1574fdd8d8e1aac2b54fdb881a10ca7ecc27305213f5e2ed8125055d15a62b985689fab19ec2628fd38d36136a7e8c5db024a125422f4fcf898612e27e6c67d08413eee27c8fba9f971a8c36e4fc980ce01942b44fc7835e067c0534f939f26178a7e2c27505e136fe0e3821e9aeb101c25d4a6780d2299a2fec5210d5217f26b9cd7302fa3f126b9cd751ae606146df4d75830605fc0c38d749f8b06040bf8d968cbf183432f4fc39f8639741cb8e549f870e041c58e589f8300ac04041198536046206cc0d904ea058a7dfc0bb1f7b00c47754fbb89ee00827dcc265014a0ff2299c5330a6e16d21a7c34f069a16d2312c065047618927dbc34906c13ed620684309f670ce47d8c18d06553ebe139828c9f5b06640944fab800e3baa7bec24704c93dde173817f02b53c1e196827b05ed1bb618f80a68c3b042408880cf0519183e065813085d300247ba42a98dda0ba2074c2a9054a16d203cc07901d218743074f038d2612d2376c6470db91ba61a183608dcf094c2c046e58036002406a8f7686d30cfc1b446e1819604a21a4c349068e16d236cc6eb0be51b4e36f86cb8d3e136a364c6750dbd1b162038359083d0ace09585db05590aae15585ad056518ce3198627063101f6030807c8d7b0f3c7be46b38a8e3c1a1b5c39d1e05014e01f805282b7018c0ad415d80c605721b4c04506d101e6030807886cf01141b341e9808a0daa021c04303d10476020811c823f010408f4119808204621d5c067075501ee030807a80ff018403f46b187e20eea144c5bb0511108e2dc8422884f16e421344258b721092210c5b90841107e2dc841e805b012401646a78da61b12350c6d30d4d1a1636986848cd71b4c335463f8da618fa338c6e10d91196637086708c6f1b8431b461d8d961872308c6d90c2118f632c863c8c77) (ReplayFast.packedGroup 6 0x6542bd414183160502723c3151e811ea629387a88f1f124c3c74e459c8e39141c08cc09c4f168425d4db59f9615a26d7c27b055936a62e385f29b0310c42d585ea9ad3090c0fb4d0d838a07d2680c5b10a8131fe2d982b098d309d417940b7816e021262fc039021d316e185830d128504f609e8c5a97030e1c3bd47f78aea15cc5c047ed8bb213d429d46fd8aae15345c246b38dfa1aca390c72113e60b544334721859e0b6c41b436b8dfa342c1b58d0e8dfb1c8437e40b181623f023f3c5b506921f4e27e80208f9b16fc76585f28f970bdc19747c7839a3c723d6c0b900b915ee1ef84d08af315e4052857a8f5316a42d781d1048607ca3d0cc69026e35923cec05d00b6024c00683708f2b0c0c13686c08f1b101c20f4787a036138a3b8c77109551dee3bd839307323a6a3bdce83073e3a1a3bac5db05691dc620684368edb013402585d70a81150e1c285428ed3407c2c64761880616d23abc04d009216bc2d4846487130e241ca8ce88ea71d4c74283a11d0d1d4e1cb83991d411d161c0838d07163a42390c38b070e0e3475844cf8bb6133a38dccfd06fa33ca388c37d19991c0668083b718a91bf637e839d073e3a8237ece9707423a6a2a1c37f19d914fe2d785a908c1023604e808d04c913862a185a90a7d046e2df85f2801f05f408d4005801e001427086fd0e02003c27082cb0e221db41f987748e23003c27087650e9e0fcc3ab4701801e001427082bf0dfb1e341f98794801f00140078761057e1e1a007c765210e0016002871109c2003c2508768801f138400790950bce17443b88da90ec21bf4380804b0406084471d47018096011c3908cb4801f1c6c3888005001e053c380470d861e3fd2007c55d0e360374002871109c21c3424d800f0e8a1f1c1f987ca8e8b1c4423384e10ea60fcc3a2400f8e221384002870d09360e4c00747458f9a1f9c2028f491e4a108a38dc71b000a1c4423384e10e8a1574386849b0ef60fcc3a987ca8ef7013402580470f9a1f9c1b28d69040631923a9c7ed0fee1f4c2028f491e4a3ffa3a2c71b000a1c4423387010f521e7424d8f450f411c6e38884670ea61eb424d81a9040631fc3d4879d0e36317c2dc87451e7a1dec180904898ff138404f809b009a012c1c384cd1c4d317e3ce80e70e351eb600284e10ed31c343804753800a1c443a987010f3a126c0d4871b01ce1d143b28769013e026c0258047099a32d23b4c76909c11d4e00284e10e1a1c4424d800f013e026c025804709a632d4678850d03f6327a007c4e1013e026c026804706f6134c67d40058e22027c04d804d009601243a985e5000a0ac42d9800f0cbf1344232407b826a31da007c133001e129c388400f80921c44025800505560c3c23384e1013e026c24984d3001e1ea47fd87a0801f1eb40248047070e0dec63f8cf1026a10bc63540058e2213840268049000a003c6d78387072604ec09b8d61085e3672007c711000a124c007876100f61e82007c711000a124c270800f07e61f4c3ba807b822e1c44249809f0136012402384d318fd003e162876c800b1d4c27087690ea61384025804900260014686843b001e01ec09b83611b0101ee1c98dae801f012c0238133009a01240078005195a31bc1e3813518be04240bb816d188e02b42848cab06f60cfc01483b906ce197c03d4daf858a1d82686c7110266129a3a9d0950ea51c86024804718fe344c14e87208ea734343a94da9809a011c3e88ea3073e33ea686c4e1008e179c3b887ad0fa30e1c1c28d128f5b0134024804719f604dc6d44753809a012c02487610ea6179c2e887710f5a36146d485191b691d4e08b87a10e27174c2f3470d8e1a0fcc38947118ea61384026804b0092011c3888d0d1b6238dc74f829d070e3d1c3b047c9880a107a3b2c5d521211d4e270804d00960124388845d0ea61f4471387651b091d4e024804d08ba011c1018cfb0ea60e0c3d047698aba1f243b483f30eea079c3fb478f8ba61e3a3e8c04d0096011c1c1839d19591f262ae90928f1f0134024840d08c11dc604f809b0ba6134a3b4c76d03ce1f9a3a9c04d0092011c6868c7f088233ea270c4e1009a012c02480470e2211743a98d0d18fe32d467d829d08823d1c3b4476588821e823a9c4e10e22027c046804b04060ffc7184711813e026c7f284d289c3138404f809b09a1138602384e100921c44046809f07fd1c8628c87708e2336bc09b8d088e0b15d475b44e189c2119c382849b0e1a171426d86991d9217cc2ba87128e0b138404d809f09a6144c04f809d011a013402583ff0b0238c474c851d1d6d138627087050aba1c42382c09f0136023402580470936134c1ff8d09040638c2270c70509c11c2680386988e0b126c2508467212a3cb438287650ee11c1679690950136027c24d84d308ce027402580490dfa1c241968d970e421d4c2e683650e091d4e18a87868e430c543c747098136027c24d84d30dfa128423385e70b5a16f42e887050e120d943f387c909b61a6c33d81a9029e3ffc390828f01ce1d4a384c4a108ce1e743d484db0d3619ec0d4814f1ffe1c6c14780e70e891c1604d809f09a6012c3e687d109b61a6476485f30a3a145471d46fd809a012c0248da9053a389a37dd0970bed1386233809f01361c3484a86fb0bce16b42e9870509a61384187909889c3))) (q (q (ReplayFast.packedGroup 6 0x1ffe78585bb074e2f445ff89bb080e0c2478186e317de19f43ff8bf51832174c22d84670936108407288ba97eb0e9c5ff83090b761b743458d7502ae421c316906c8fff0d441d747e780420a043f3407385a601ca382c3f316e50f0e1a283ae80e73c2c1d391af075a0ebc05283c307aa0f8400f83510b7601cc6058c0d13662d0484c8309180a2f9c36e840b8b8a15d4262900680e7087c2dd91ab00e60c244ca89c721c20fc42618705138101ce36e8ec90d163b040398b4121322fd41dec4c321bd01ce36f86750dba1a2c4e387ff17720fc426190631f9e0ef4724859f081601cc03b817f1f0946ae2dd89c518420c2484c91ab08122fda8d8c40d213146be78585bb074e2ffc4dd8c1906120ebc1a8909917de3c0e20486df098e3c0a8d6c1570c5946ae36f869320c53e664e28f99130946a6181830912e9469e07b8438a34b2b1c15d88baa3470c2446a51a188e612245b4519f861225ca8cec30912e142662499098a33713148995199861223628cbc4c322d9465607b84aaa327450417851918986391a8c7c303061225e28c6c5d909fa16d2896d12d1671462e01980b50101462626384c317e545f62d785ab22f9461e4ff83051279461649d830513f9460e17b82f30496087a8c0c3ed09b545fe13d9072a2fb07b42a24f938b6e3e4a8bdc30f05e945e62eb85b4982b44d460a517789861a3c3788fcf21d343a47a64f6f8aee44d47b7902ca2eb09ec2ea85b4a2e328ac5169171145d45ce5548aa5154e45c62619132a2df3c5c6dc516384f60be2899d1351ede45b246fd133118e0c1446f48cd86060c2c18488cc9db716e44d989bb12ea43141818edaa2b716e44ca8bad174a0c2487246af8b7244144e3830921d915b620385b909de15dc2e291350ada1abc37786a722c617d28acc68b0d4645622b6c4ef080e16e434686ad0d8635d48ad856ca2db15dc2e285f2a2d7101c7f35169857a25428b3c2bd1575459615e894ea20b16e486291051db5458e187826b05e14586052801f043d456e109915aa2bf055c17a515d8ba616d28adc15704d60bda783c1651e0d456689a8a45218a2932783cf0705e9455e25184eaa26319f48988426a2ab09ec804831b0baa1f1c156515380163e528a8c4c50be5453e2ea82aca29b079c1b28e00a15b13bc2bb90aca2970af455350c389122822344c69f0d121a042e38405098a430a8a4c5d90561451e24d91458ba617aa7f3c5b91fcd450e168881ea2831f1c6d7513f8aee293289cd139133d00d601a8086a27b0af454b494d857a253289dc5ad0bcd44e636386ab226944de15e894aa26b13bc2bb8564a2670c341838930a263119c2f6512f84da0a22316c27b06360bca0b9c62d02e544b615b8acaa2570b4c59c512986360cea893c30f0675449613d9016a24713148245121857e2782783c1651e0d447e2e88544a23b175c2a2511b80de3b1c2188433068a44660788020a22f131c25a511581460cb2200c4dd0802178a7cfc573098e1f32488c9111f3d444e0668106a223122423b8beea21f0b2c5a1510d8d1a3f4a885c2cb1689442616782d510d1027e1f985590b19004e009809ea20f297c8758a52a037172418a85f485870b0c4fe409f813e0ec23a9d01b0ea542662e9845a9fbb13bc2e290989c4f389c2cc859b0ad641dc25d4e278dba3f743458e26a1bb28ac86e8a30a20b101c23f90c521de1a3a881c8e9060e27fa880c47f09062dea87fc47f09062df287ec5550bc543ee15790f98322034c0b24f2989de3ca287bc2cf162d43d606083fe85870b0c4ec50f38d3e138a878c3e10afd43be33e8287084143b68728c0ca1d73a7c52550e9861e055c1794b418aba13d45a050e787e61e1a872cedb2189438e35686b70b193a962638ea4a1c3157479650df8b8a15d42f950dd94663a7c51650dba18a2dca86bd0d717b943661f98a129683174429d4b3b968215d459d491386160c0c4894ea586ca3a9286bc57517ad435616582b91501434e2b98577170543462b985771825433e08b8f2ea19b15cc2bb8bd8977b130c2628bbca19715cc2bb8a56a193130c1f98eb6a18f11cc2448b56a18b101c83150c3883e11141bd84daa1833c942358a388d6710542da436b8d660daa795c4071e5635d285fc2c713b142f68318f2b9e56107a5f6c4c717d942ee06582b0a17330642618c0ca16f16b417950b58d161a62859c18902c942c630a833aa15f0b744205099a13215b2856c3650a3d15b627785770ad942ae3428444a1531b5c6dc50a78fee2e1a852cf531425428e2b98f5aa1430adc563509f88fa11a45b4509d91da0c1c501509b9f1228f284cc6a70d5d424e2db85b9146942462ba902ca10f0b3c59a506d857a2b1a817c4670bd5406e17e830b12053fee476830113dd3f2e23e847f17112446185830312213f06163883297032e044f1830111bd3e7e475830714013d162388bc29e4b11f42348a0a9e3b11f423f846916d93a7652d8a1314aa28f41f98e9c9d970c5c7c38f9f0be93a86351856892030bf4185830312012e0618382fb11b927b623e847f142d1d4e4f6830111d518964e782c3142d05fe0bf8624899f125426743eb87d62e020b8c30102e1150e1c685428e8b1d143a94e9f8ae641b238bc4050e2d3a1e0c7902e8233060c08c44bd881212f235ec0450d7915ee0a987ac832b) (ReplayFast.packedGroup 6 0xfc420686030c7a164421b858d04ba0374080854716621ce428887ff03b244bc5615087981a2e9432e86dd0dbe0fc45f38ec90d3e131486f84db180a119c836c55d1de941a62dd8c0b181e197436e8be91d9213148b690e1180d1b0e1698073002616ec2618bf706060c247248fcf0ae63a7c1d4899912d219748aa898d1296171c204826d0be61bbc37886c30d0a13bc79089931046174482d4e49861227144e3899507e243842bc89c10aea0fe475b4bf7898616ec36386dd0d563b243458bf70ad645b41d48e49200f15cc2f985f90b3a167c1878567096e084c8af4e49977643845da4bf78b761b743458ec90dc61a142618bf721be39241f884de9c932ee48708bb297ef130c610865d17ee10247d08f8902ae0c3c72482f315a616cc790843109422302447c473091a2e6479a888e9f9f130c4cb83a9130e0fe4781c3ed1d5536a62ba8f1a9353131458f4737875244ca039c0730e6e30043ec87d70ae61ee45d08b6f07de36a46018f9b13522ca48aa82bb95760aec0d488b29b5315542c686b90da236e416a847711663cd45f147b9980215cc5d087b9180619744d48b2922aa2aec7818439094236a2781c0f71b530aec45949a99352305615b8aba935326bc12e8be30b8e392418785f50de6180c3ddc59107de2dba3dcc9af180215cc18485bb059e2ca436386ab22ce402410987c70ace1ee427785d917f91ee618d8dae8e7316bc27c84f7223210da39bc07300260b4c60a83f90f720c2439b89bd0e7226fc4c889831f360ea41f789a9098e3aaa3dccc1500e60b4c2dd8f030ae61b1c36e86ab1d921a2c76a8bb10f721eec6d48f9b86be0d7420691b109263f6c0788f230ba63dbe01082810b693c8e27c84f520fd3c0e2dd8baf18360ea436385090d5644d47968c12982b01cc1698def061226f44df89910cba0ea460a4def8b7637bc2b986c70dba1aac764868b1daa2ec432e8da99736131c6d44ed58ae60ea476a8bf50aca084c18785a105ea055c7664edb9616406c54c4def975e306c1d4865d0dba2fc43458f02958f0f6c1ff49c3875236d436386dd04261aac76482f1061e2fd2039c5bb182e26ec5ff8309032a30640398357175a0fe45bd83ef20d2142428789c31bde131c7a88bee93870c242dd822f1fd2179c2a585d1182113b614185b480e726ec18485bb0cba2fbc26385c7081201cc59a9155158e09b436e8f850d823b24345830f09da437c2f984b7182215bc0ab855d0ba214f43e382f480e719745f785c7098e1b747648e471f0a01cc563465d881a124c2184195982e26ec18485bb16f615540ca8dbc8a9315d42a4858c8b4744b415e82cf14f50f960f683378a8214f41f28370832b44442478f351175004e037801307be065426880a103363c8a009c28500250a2627a855d200d01ce1878e48802701cc1d38f0b00260a2419b91b1075a0f845a084bb134e466c4d844bb89863a7c89989c2866f0a240098073097626dc32e833722c912ee1d38e9f139212ec19b82bd12ad12ee74f85bb12ee0c0c2b5428980263c2c03985bb074e0c2425d828923620eb41f08b410ad61b1c36e86ab1d9244d46038abd17ca15cc2e49150851301cc00984bb061216ec1d386c70bde1aac301863d0ad63b6c2b98db50aca0ebc27685a306a20d1421b80dd0512076411285110a8e163a2b5c6dd0d161b1c35584c31f9e418c0ab85a10b3e15ac7c2821322f53b6e56082bd181d12ee13d83090b760e9c1d683af014a007c1a88353043e44942da917f05e216f41878f6f1f0a130c7cd40139e1601cc1d38013066e12ec4a889af137a0af44df91b1182b26a425ac409098e09a425a44bb80e6004c19b83090b761b743458ec90d8e1aac1d382b9159212ec55d44bd85aa216219bd009075a45841d74013802616ec1d3833712e226f418183af003e00341a8835322361b1c36e8c1509261aac764868b22ea12f219bc5bb074e0c2436386dd0d563b243458edb066e2ca425dc5730ad22fd42b28213061e168417a81570975401e5a0854107c209442bf44bd8ad22fd4109830f22be12f260ac2b718290cde1d38edb061216ec36e868b1e160adc60a91b1066e2aec5598f038812445a60ac5bb0d8e1aac1d383af06a20b3c60a912515953b6e18485bb0dba1a2c36386ab18022cdc89a8c1309ea3b6c15b8ac89db709ec2ec917f0b6a2fc420191168caf09ec8c944bd862a2aec25e8ab28cab12848d343378baa09ec184919304ba0e9c18783370cae19543568ec917eb15cc2b2859d0be91ffe18d90090bb64502382c4890aaa36f2375cb2d16022cec86446b187da2e1a357c25d0b211a9e1f78b7a8a372f9c7a188b487ab151c288407380e60e9c78587ff0d5e0eb41d780a507aa0f8400f821f0e0a40245fa85bb0dd6456c1f886b1061226cc4e38955080e130c8628b4104da172474c8eb70d1e270428d86a68d631b74358868b06b2436a375c5bb13423b6c18486ea97eb16ec4e2830917e91c1678585bb074e46a45fa91a90b761b747648edb21da2d043824edb97be2d045eb4e4984f617548c94705a35216ec36e86711d921a2c35b8bd71db643146028b2d0aea0974382859097af2f2c1de8bd697eb2f748728c0a8d5f01cc3ff8bf5074e0eb41d780a5003e087c80485df057a2aac3578abe97eb01cc3ff85df074e0b3c58c86af1659)) (q (ReplayFast.packedGroup 6 0xdd474e81a70f8713b41f985731d6e1b0e26284c3146d13b65038a0b0d8628320d3ca3f1492285452b90cb1d49026e00981a7081a3cd4218843708ce040c3f0809b059313b43f487e30592155450387a514190b26164884689db13b43e0409b881a09ec2ed917f0c7a026c035918289db13b43e185731b721f3436a84c30c0628743da858c89db28945248a15098613b46dc47c394b616fc5098f97148d1f0650f8a4f14a2283c2b98db90ed30fbc3b44739a242281204dc40d086e040407884f909ee1ce40e5809b0eaf13443ab4269927e0c1450041a7834e03dc45b826885930b244ef4269834e03dc3ee8013034e03dc08187e10f8609a43f381570a8e0bcc18787c0896b290c51c8a1f149e29441d484b4916f16cc3ee488f875215aa43fc09d043d1f9e2d782690a22055c78847c38fce210423d8a388f831f843e18db90d9a3b2484d90a31f1228fa134c1a70b66100c009810301ee09a443f87e70f8236e42ab82dd108d1f0613487c1061e05d417947e7891a11cc41e4269948628e450f8a4f14a21f9c1d484c704d11f9e5218a1f1d9a293a0d3c439034e12aa0dfc1bf031a0bca0d3c1a9034d1f063668ec90d9e1a3484d87c11f1228da3e0cfa11d9a286a0d3c4370b66069c0ab843908ce004c3f38f330f8221fe52f8a5d1496289c1d490ea8f83100c2db87c10d9e36e43f5c5570ab628523f4ca5b0aaa284a3f3cf330f86294c3f1ca0f0aaa29423f0ca5d1496289c1d491068fbb12ac21847c3948628e45278a531f3e29423e0c68d0ce21f041828a0113ea3b344fd47c1927e24d476689388f7b01ac03682f48f731234239848910f90a06140802102c2460a3dbc7b708f6123c5b347b7910211dc45444cd81261332228c45118050a06140828300411e66035806902f11cf616882b910991cee1f98ec4837f05e405981be8d870fc436141a781ee05e48c181a70016020a361c3a90d851cd61658a828e670c0c8ce470595762a6436e868b1d991b262b985c90f8113b61f68f16897b15cc08d4195857a12f2039c4cb0d921972009c07309963cd421d84bf0b76004c36481950e0a13b4399873b0f6a26dc5bb87350fb91cee2dd83a90ad63a7c18489c88e6716ec4cc889917762d541848ebd0e6513b61af835d081a16fc43f87e306123e641d48e9f09761cec39e84f50bae13b2382c5bb0e0a2ee44e388c317121ac439ac3090e67122c369419580e6004c36484cb1e6a12fc0ca87331802300c4598b6f0ae6123c2aa87cc8e67065403980130d920d5c16984508d930d7c1ae84cb081a12fc77d8005092610cc078863d0042072c04a84d08c7b0a0427c85b488a316ec60d8bb1137e2dfc1d4830907de1b241dd419580e6004c1af835d0996103425f85bb032a1fa460b89bb0fd63bec249830908661b740788ec90fce437c6084013802601cc265840d087612fc32e8431089e114439987350f3221fc4db8c0f061218f23ccc79917ee0c244cc89c90f4b0ea474f4799886e040407885bf0fc60c247cc83a91d3e12ec39d873d09ea0d547b747358e6601cc265865d0f720b4c6f78309137d1cce03984cb0cba06543828c0d138e0c245fb4195832a3062398c4a10bd91cbe2a38f2c8e17096c7f446c38982443476040738d8601cc00985bb05a61ef41fc872f0e621ed4385830306121cd44b78733136e26d44c091551f3615cc4a789a70b9213143e1470b8e621ed436386dd0c063b243db870b098a171c23885f30ae62dd2385c7990ae616343858b6516ee1e943d38f9a8e17151c233848b0a961f743f0878f1e6a1c2c7cd47e19dea2f923eec8b91e6a2faa3ccc7e10f311ede39887870f6b0fc41f68b748f331f7c6078f9b17d11cc61af835d17522e9c3da87b716963e6c2b983f3173213142388eb71d5e15e421484f50ba213b627687e68e5f16ec261879906123f3c74f857307522664398872f12f63e6c1f9898d0b8e1f0e23887c1a12e17ca3ccc4c30d8e1b8c36e86df0ad61aac3428ec90d161a7c1d48799200e2d4c23887c30f822eec7cd8b9e8f33130c8b684db0fba15cc1f985f316aa1e643cd85c71f362d223eec7c30f822eec5da8f9b173e171c20485f3088a15bc3edc36316811efe24587868f7b0b4c36180730b761ef46068c0b174a26cc3ed87dd16e63e6c1f8830917ce1b7c26286cb88e21b2a3dec5bb0986392436f869f0f7a137c358c3f10d611ef65db87bf0f7a2d445dc83f31f36136c2388b9c90ff223c43f8309136a26042b983f1091240b243fc5bb0dba1b7c764869f10fe046c2b98b7507da122426d487f898a21fc26285bb05aa22dc834c3f10f0d22de45b8f3517d1223e5d3888f169615cc1f9902d8aaa3fbe3b48db89f33265c7a9897a8fc7130c2dd856b0dbe0ea434f87ff09b91c162dd87e31f32302c4d98b7306121c127ccc5bb09863e64184904890ff1234244887f1e6a2d926c0c4ef0aee403481647ff88e612342448b491e6a21e23f1c48d0912468479a88848d870b4c03986c30fc60c0c18489b312de26dc8aa865d129e269c4da85c9131e13142b985f307e21bd478d869f0a8e136c2338d808fc71b0c16980730b7641a484385730c7a13142e386d88c7b16ec84385730c7a19745cc89a707e21b1c36e86031d9216342c8854704aa09747f78b1e8c7b16ec4db87e50fc62ea45f586c70bde) (ReplayFast.packedGroup 6 0x1ab4764856920162fd23a4c5730b9217ca33ac3591e2919ce36a86a90a4115b60c08b2a89e306045d1445189ea1442177c4070ada084c7ee4181a06615dc277900c8007000c002874705de11442788a27142e28d45258a5d080e0602278c003000a0bbc228874709e219cc16389d68ce713cc2a78a130c7b0ea474f8a148a9f101c1ac83ed01be1e341d4867b16a63f4a279c2c713a113c60018c088967130c886906288a327641638a5280070bbc001442588fa037e1ac83ed01bd06061ac83ed0752037e20f83bb0ce619fa001c0050a9e000c06f8309030226dc4e3899913120b8620383a908fa0d6485e4181861245940c0840708fe0c2488284c321de0ea434e918113090606184913681bf037c0c082b9158506062dd86dd1d921b7c349898d03020b841dfc47d06b245aa170cdaf171106062dd8bb9154215ac2e484c304da12cc0adc5610be5037e23f85bb057a037c545855b1b79037e2dd86df0d3e11fc15e916b01be0d6454883a92209037e5428dbd09860e4426d4003800a153c0b68003061245a44df40038b760b8436f86750d021a4c31e8acb17622dfc3f887ef0e92300c60c845104da0d642e48edd0d820ea41df8425030213cc278802501be056c31480028c7b18f42dd86df0d020af454c8a8d0d8a2aea2a7c54f0fc62a9415e8bce8fc71f8c184894d13491f8e2dd87e317be223c5cb47e38b7644f415e888f1555153e8a58bd485df0014177874718123564849854f127e2fdc3f1493fa126153c49f868f131a055c31682690fce36be1d490c4927f424c2a7867d0f1a2fdc3f38359127d153e13d86df0ce21a0434986cf1b5e153c5254daf880e2e7e4c6842102ae03748c1800b0ee9153e50e8a0d06b2153c7f38b9f1489356650f8a0f1486293c1d4835922d63cac8d691849813001445cca1914561f8651883a921b90bbe16982ee8eb30fb423e84da88a32ec43a48c031d9a3062177cbf7000a30242dd827b231e1b7c36e86810d263b2435184510eb21f1c177874d1e22460c005801f06c214442a387e1080e1dd406e84211f9611f45aa8ed517151dd60bc80b301050bbe36f86930d0209ec0ab82ef131a2ea45bb83ed06b21efc78a88b917d604943ba47598b761b7c349827b05ee0bc40ab830f131a2ea45bb875906b211f44f684031fcd11465d88b7f18320d642284c098b762f3c5ea8bdf134a2e5c184888e97ef40243e3862d02c2057c18d8daf0556176c0d4812a97cf101c7664bd78016007c1b04b9f880627b25cec59f1fcd27b627a9014931b101c821428189f213dc1404935974a0d645b9487fa31e281418289428903120425a47ff88fe120c24388808fd30b1c16c89cc8fc316ec6068b77136e303c2b983f3061232323e1c573013d1206240848516fd1f061f9878f86121c2a3acc5bb181a26dc6048757861240ca3aacbd717b918f615e847f0c791d460b0815f00d613e427b81cb0eae0a023a7cf711dd11d362d884f923051cd639a8b14837f04340df47499806101c5ea4425884a2f523a3c747142e294c23e8a348e8f1d1c4f690c28e8f283c2418a2c8e6b122457b463d954e120c54644ed85721cd225ac8bf111211f4452428984ba3fa2118c4051fcd01ce3e08a48809301cc78e90c7009101ce144823100e50b2643f828085132efc5ea847716b508c6236848316cd03de1b884e0813701ac00b918280e72dfc2358bf280932f142388b62802704ac1554005813601cc02483f906ba0ebc1af8013000a103479a84930f1e174c31e828104621d643aa87490df21d1c3a68b9909160ea4754400580e601241fc835f06ba004c26584b505121b0c5cc800501ee069c7578429085e1e64140863d0ba215e41ba8eb70ae63a7207bc0f7094210cc2d5905a8093026c02442318ea21d3c1404049802601cc1af835d075e1f84276840d1e6a08c43e18049059212342448836809309ec316831b2012176c03587c70c7a0ad402482808f87004c03987e106ba0ebc2768f350462140c8bf82c90ffe122449f4231931a08c2276c7e107f2132c25a86c3126a1f0c5cc84db0d3a1b446dc87e90aaa13b25ccc3f107e6281a3ffc7ff144d2d4e2618a46931b21042478a0e927f285c4998a1313e628342db8305111d24d649a848908e2290249aca17116f11cc50547e7926a0c144fa47e392720c144fd47dd89de15c42b347c19272291c4fd8a0d148a09741f985711cd51956499830513e512e626d90b509710ede2189195086d08c652987e30f8101ce039809b84ea040c14740738136195432e8013096a01cc0d3c1a7106e11d450541a7891611c441e4073834e026c009865d096a1b0c32a807307f21f7421b810105121f9c27683f31d1a136c61f837f07321a6c74c8d090ce23c2c7ae8f7501763aac6ac8e67076e08c449a47e78d86288c5098a47147a1ac42e384091d1a136c1bf90ab0d390a26361893f0f86174478582888fbb1b0c20783af0f8615642768a128f8728945248a5b142a0ea478141a78026026c32e84b50d86195403983f9116e069c3ee87e71d6a0fcc27641a787f212d42ae81a70af213dc8ba893f0f86211416289dc927f28fc5128a4914b6295c2608736916f026c009865d00e616ac20781a70bcd1f9e5118a47147a1ac42608eb48fbb28fc5128a49142a131c1f68eb4834f0fe425a855d0af2)))) (q (q (ReplayFast.packedGroup 6 0x1a6c36e868b1d922f9c39d916d0eb22dc239dc5bb0dba1a8c76484c50bce16b42e98d8117c90efe00282850006060411a9095077e2e4c54e8ba5132a172418484c30b763e1436e830f0d1626340ab90b70e751a9e26290de877f3cb41df84f182ae12ee89d82ee877f42542dd83bf0612262c4a5898f131a101c2e4826d1e52264a1dfc5bb0dba1a8c1df913b09e10efe2dd87e28303000c0c082350aba151c8aa8005077e0c2425d86a68e931a7c35f44bb8a8e1d2425d87a50572253a25dc9b5075212ea3a4c6b1136627144aa89c1098617246d446a78b76262c4ca894b132e263c4c9840704da13bc2b89050877f00142ae854722aa16ec33886b70dde0aec1df86a70e0b0fc438246a78b761abc353888f16e91a9e23e86a68d5f223c5e646a787da16ec338869b09b61a9c1ac916b05722b02353c4c317990efe2dd86710dde1adc3aa86b1077e16343fb847d0f0d0efe5c383bf18150aee15d86a70d5e0fcc382c5730b191abe5a58a8509861d22353cba7232e2ed22b6d0cd172a027c5a342bb96a22ecc15d8bb6877b2f3412e899a806f1dd401b8178837f19c435b81bf07e2097c7f441bf837e25ec3828992837f0974762858f07e615c45a74181846a06041848303235225bc4b483a91d3e25da0c0c1bf0d4e0ef40df818104690bbe3a687ee830316ec0c086710dde1adc2b686af07f20bba357cc07157a2cac2b9901a85df15e42bb82ef165e2bec58483f10a963ae2177d01b129e2a2c1778ac08adb15ac26183a922da2c347238a9a8303001413d87f102ae1b7435186710d6e1f8c278856d0f6a060460389b10ae61aba3f1c6df0d2619c4377856b098626341d4916d17210ef60df82350d4e0ef239dc5bb098617ac23390488d4f3cb400143bd8b761cec33886ef077a1a9c15b8b2c8d4f130c353473b800a16ec3f881570d8b19c436f86b70dde1a4c3aa898d181630145968b7313660bbe2a586ea837f08d400185470aba06fc1848303235225dc4b389730ae60fcc2e28f1b098625ba0dfc00305de15742a38235037e16ec33886b721aa15cc2c683f107e62bd4375897a837f001417780030aba151c11a85bb04f61a5c0ab81be8d2f1b7c34986710d6e1a5c362873a8d2f1a5c89c898b0752266a39dc98d136a1f0c4c047058ae2027a375c25d1d8a163c1f987f68d8b1b7435186df0d2619c435b8181131a301c2b685730f751a5e36e86a30ce21adc0c090cd17b21eec58b42ef80060fe42ae8547046a16ec00286710dde1d541778157037e1bbc34b85790d4e0ef425f84c3062a1bac60541bf8e9a000c002827b0baa460c00581be8d4f1a9c2e48e47167617ca353cad321be2b3234bc6ef0d2e26cc4ba919112a91a5e37786b7077a17247a085f509862cec853873b18150ef655f8ad3077a2b320dfc27b05ee460c8ba87c70036007c15881bf024a105a177c6710dbe1adc349898d181630145b982bb8aea027a11ac003057608d48aa80050d2e1b143538309132226744a8826d135e16ec1d482ef1e5a26e2353c003057608d434b86c522aa16ec33886df0dba1bbc34986a30d4e15cc3828ed50b7619c43778abb0b9217d42f3830f216d1c160028003057608d434b86c50d4e15cc2dd86710dde45545c78a990b921d242fa830f05ea2e841098705096236d2353c5bb00061b7435182bb0d2e1b1479686a68d8b16ec4dd8c17061219c437785e70b5a17441798c11061e424234bc003046a45542a3855d0d8a0c244c889bb137a260c4dc895121a2079c1f785c509de163429086970d691b16001855d0a8e16ec33886dd0d6e1a8c2f890d10d4e163c2c685f907de096c4c145f984b626422f8c9bb175a305c12d85f0846b1ccc15d85bb000608d43ca86710dc61b7c36e86ef0cfa1a4c35180050fc61b142b987f11db63b542fc47f18e9a09ec3f7cf1123062f5c28846c598022ebc35385d10bd6119c3628b7c8f2b000c2a3855d0ce21b7c36e86b70dde1a4c35187948f7709642c74795a1a21a9c2c7825b13223b544d746a798022ebc60983a9226918ee1fc8263133a2e3c5e98b5b04b60fbc73542358e660aec2dd89bb175a2cd42f786e30c7619f460b825d0be226ec59a8c1704ba00145e887330e9a16ec5ff84070d4e084c769823503b201c42888357208205e2353cb3505ee09ec85045f18a8e1a9c7f445618aea163a15dc5bb000600140ab856122aa17c43ca82bb061226444d78951075209b417790e113710aee0ab82bb0e0b16ec36f86930dc619f42038ecd0e0a12dc13684c720aa2e6c5d585d31e86157481787ee8f2b16ec4ce83090ce21b7c36e86ef0d261a8c3f145f18b762f445ff89bb080e0c2436f8693096e131c5f78f43234915860ab85bb0006001439986710dbe1b7435b86ef0d261a8c3ca87e30ac217c44d78b2918022e8412e85730f7517c62ea827b0b76101c76681811f3a2eaa2b0c7330ac2305459445618b761b7c34986710dde101c6ba8ecd096e1c145858edb0be215823f7c4071d9a108407288908fc72f1c5c78ed517a51e5639985bb0dbe1a4c5e88bff166a101c25b90a1166a26ec2dd8733175a305c12e86710d6e09ec3ca86a70b211e5660b8bff098e2fbc2b78575182215744f68b4108963bd22fccb2920362aea2b0c5610f29167635b86b50d5a3b242f985f90b3a40322b4c6b70d6a) (q (ReplayFast.packedGroup 6 0x130c4d4425d85961cf2116c4ef0b9a15c40f38520844f007c20b418188be11841f184d082bf094483e40df88e2282204fc35913e502762458b6280e7028c1fd405b88263b7a002c74909b5000e002805b000609d4039809f013a2ffc5e58b731f9616fc2ad85e30d9e19ec49a8424813b027c039805b000609d400280df16f62f442ad84070906027206fc4c304da2d7c2ad84891b721b5c34f84db07da2e4a04fc07300b600145ef8b89181a3064261815e80e7016c039809f000609d42a7809b000a037c5b787d7178e156c14084831b721b3c366867b0d5a3b246c0818117f906fe12d858e83032f1c5d083591e2a107c5f1840322f1037e00180050302122413a854f013606fc5c687c507da156c1408db90d9e1b3436b86ad1d921a7c6c084db1792037c5de41bf8302122413a855b1b721b3c36a86cd0dae19ec35686031d921a246c087c304ea153c04d8ba70fbe2fa460383590502175c3b0841e83032d6423f8b4b16ea1ed42b985571fdd027e039805b18062ddc0028bcf136e2ea460783ed06b211f42dc85730ab2096c04f8fe90d6e196433d86ad0782107c11685a10acd058620985b480e7016c0b08072813b36e4367867b013905860018275000a05840df899d171e0ea40c08bd2837f09d420381bf0906097435c8483044e0d643c686810ab642a2113cbaf0ab615cc2fc858e837f09d45a6898307522df40c0c57304b6155c2b4858e82c316fc13a8005098609b40b08f5309122e541d4855b03010586002826d168e0ea474f8b6081bf175c77085b480e7016c0018275000a01cc5d889bf16fe2f541ac85b918360ea41f78573138615a41dd85910cde089c750407384ea153c04d800501be2e5c5b183a9037e0bbc0ab816100e5037e13a8289057611f406f869a8577130c144847d05c2136c1f98bba85132d543d28b8a84db130c203827508fe097434786f1131a3d340ab830f18d1097633e809c837f151c74f8be1091206066dc86d122ed057e0ad8bb881bf101c33d868d173d01ce26183a907da44cc25c8049091201cc5ed409d877e1082039c4f50bae1db42da84130ad5016e06f800504da151c2ae805b22aa0fe403988b9013a287c5278a4314a2283c1d4913f07de456435a858c813b02745a98a231426056c523409d8af2027450e8a0d1272292452289d707da432c12d81e71cd635a471a409da196130c04e84bb144228942e29004813b18f4503407384ea142c146405b80b609b42ae854701be00140398a4f145a46142dc879480e70fe4131857900e6060451289f514321f9c51185b9037d016e136855d0af2001404e805b17a2433431d405b813a09b42a385b900b62dbc4d78b291742300418283ef0511016e136809d0b72016c59a89bb060a17c202dc26d04ea02742dc815f1e7e153c02d82630aba15e486882bb13222c2c5d7889104ba014466c42bb813a0014375815704ea153c79f826d0aba15e436483a906b20b241d783611d11057e5bd8afd169a260c5be83051385027613683f9000a3cfc13a854f00b6098c2ae8579013a057c5898b59171a0ef45e68bcb07da15cc735415f84c615e4261815f05762e4c4d08b1911421ac45ee83050f7e09740288c248577130c866859d0ada0ea41f68e9f1882268c357415f96be2d1c39b8b5c813b0014375815704ea09b42ae85470b72027434b86c4813b09b42a3855d0dd6055c15d809d16120c144c7409d800a09b42a3855d04ea1bac0ab85b905761a440af81610a9e026c1ac83ed09e2109c164809c8d232dcc4c08afb060a1a5a15dc275080e1aac23e867f131a1a3c34886930cfa180c37a842105761d3606e8f368d571aac4c646eb84ea3c4477f46ab8d221a4c35586030dea1bac6c0874d169d1bae4c28b010dd62e1a3a6c6930dea1a4435583a91b023a7c5c1409d9dfe077404e8ede8e771a2c25b46c98b72101c36483590e763cac7f383a9166a0c144dd473b88d6121445446c996f62bf45b38983098e0c1476e409d8eca02722b5c3611dbe1442164c4130ad5027613a809b00420b2404e832d1f8919fe261815a8ad7174c3a885b48a9f03fc28dc1df052113c623e8fd51e29109e58f8305134d109621383bf81ba0a3a0c0c7e10976284c4f98933060a0602136c0df000a09b41df8a0f143e28b45218359084a119c8a290c0884b293c3c6867f0cf21aac764868b1daa29421dfd095077e27445038a1d1432288c261847d144a0fcc36443bf877e109425d8a3107523cb48b844bb88fa153a212ca1309860ea48998f2d14210efe5158a0d06b20fb423e8713146e1b0c79d8f1484db3cfc11ac5e70bda174c2534181875216e42b540df877e0014142823509760c2406f89b31342130c4c2815b86b20fb423e8f3b0f19037e25d83bf000a0a140018181046a0c2406f899b09860ea48998f2d133d037e18480df0752101c3d28425130d037e18490950b7626044a785c904da037c38989a681bf11f41ac84050d1213142d380df0dea056a25dc3bf000a0a140018181046a12ec27885bb0a362d7c5e586dd0ce2130c1f6868b0d363e8426d8bc308ce451228dc5bb0a361b74345898c8a3716ec5b9893508fa1b8c36f91310d12039428d44bb800a0a140018181097600141428003077e060484a823502ae3cb439d874d07520ae48b9474d85722a9239dc5bb0ce2) (ReplayFast.packedGroup 6 0x12f6065812c895f09440fb431d863a42c47e2443d81fa0a4a1fbd13b05190fd63f8802101d60a3a1e7c4fb06de15021b3c273143a264a18cc1031e6d0b9618786b720b90b8e2d6828c84af07947f9423b9d8e10c210dc6a90de507961878b2c83870fbc2a441878a2615e427785730b7e177c2db82c705b218041fb8ff3097a061c0e1858f0d6e1ae435686a11f9241842b3851f0a420f3c11d8045087e080c0f2821b042a0c6432686270cc202241b3908307ea157c75c8e931dce345210dc23b030e19c4171821a838716fc2b984ef0c023fcc25e818707ee0b6416385b704b6095c0ff85210d4a1a8435686b920c2159c2a483cf09b2070c2fe843d095e132434a865106320b8c33841c385ca070c10dc63304350fde27785730b7e17342f181ff0ce50eae8718564868b00f41a2407f8d361bbc26d85850be5019e1a083cd008a019c0be861b0c26194c318860d0756086c0ac807e815f02bc1fb4b7583a207d25b8c1c503e10f6605e804703360f621b3c3cd06820d9a292c1e70a492d6633d866896a705647d04b4d87023a3a5a5c29b05323612302c6050bc52cb612a833a91bf174c59648cd919a237a0a0c0cb02812d1e2ea85a09677007c81141c9805e072259ac03b1e260422596c4970bd52c6633d8674962f04c4586c279051d18ae24f843282e3101c07184210c5605c2585d10116be12245e84b0985ba0b4c41d4afd89863d0257bc0a1014615fa1bfc74519de0dfc687445f824e11841f1845e90ef1f8c43b470f8e2a1e5c166875a8b470b6c16786f88587168c161448d8e1e122424687028e1f1c3c24787aa95eb13bc83747a388f6123c3d1484b8626212a39dc35f0e752bc62088328831306241944ae784fe0ca225ad189096a300a56dc41306a905862ed8160959b37c468781fd1c712afe26286d29137077c44d4aab8906298e16c82d313e528ae1658a26944b0b4c4fa4a1f83c228760e2854e94330b6458f4a0784e6405a119c2150465271e17d892e8d571aac236848315f1271601c81e0813f027c4fa49c386ba103c21b46b38bae1aca1a2c06f068927064e08e3f1aa608ac6ee49c1938208941178d4e938335141148dd28d2f022c04b826089c3138434b8efc937b090411040f78d2e03da4dcc241043901ce0478072936b064409549b381423e8a0e3c1c7044526c616289af85a227823d0c7a1027604d463e49a9840638e24d3c19101a604a21a2c345004124d649a8ae909062bc249ac47f1269257e18482fd12bd229e4538942934710dc4cfc5b3051d266e15882ad032e04aa02dc98d10ee016a4cbc1ab0cb126562dd9092932704942a78fdf131f093c0f946598cb220d616c82d305ba20d21f1c3e306e5003e221800e931b09cc83842b385660aaa4c5ca79098629ea4baccd11cae0e0472d437f86fe33e244dcedf0fe2226a3cac5d90fc616d23b2c7650f2925ce1898a628d471a8c2b34969868641fa3dcc3430fe11ede3dc87b692ab36e4367867b127e107c202894d85b20b4c4fc493f85a60b644fb493589122b9a459c2b11153035c2da48a793e2085452e489b81de0a3a447cea30fa23ad243bc5db0d651fde4c1847f12f91fc613b827900411cee1ae873a8fc709f43f147ef931226fc23e89a48fd3028c1b947e7889a16d23f1c27f00411f86640844319f91f7e12881f28faf1f5c43d848d16b51f5e243847f11011cee081873a8f2b2b9418b8a82896b13145f54481977a1e5204ec481096a02745ea473ba0ca0a4413b80208e731cec39c44158bb6105413f85b481bf3c9406f8a288fa710242638f488f8b3b1c01080f108651cd63a382cf0e691f0e09282aa8f7f03d414947b58b660ab2327c3130c9d1cd639a8b05163a11f459c47358e6a120c23f8afc8f4b20fc263883c8f2b2efc2638bc685030a0445984c7115117762ee85b48cb3196416582d110ed1e1e3c382bf05ae21823c3ca83058a21da3b6cadb062e29d23b2c315062629ba31fc63f0de11d8666b8211041e081465347558baa1d523acc0cf01a216d23aac27f05591d462ac8b048e7b1bf45c1855117151cee165912a8e73294c16c89fc8dab0fb436a473793fa27cc4fd89f50cfe27da399cc391fd11c2612382668ddb156450b44ed8d9213b236bc3f30f6a2d2a36ac35908fa3a2a276c4ed0e711b2616987e8863b0c7437646938ae63c6a348ca3f08ee2852347c6930d211a063478681090a11bc5b646c58d8a120c24388848d8b2d7c24788a08d63120c247889a8d5f1abc4bf848f104d1abe23b847b10411aae57b847716211a4e34988ad08d6221234bc5d70a791a4e242846f16d11a465e188a108f22d7a347cbc5114a11e45b14681911211ac458466f9b4231d41c38d9c88b711847d6845a8cdb0c244b34269a35209a232cca0505ae212231ec091011e0cb231dd10f14b917e62d685e88bef374c6f585631be517c61a183748b9b15cc8108db88b4b1cec36e45a1894617a22ced0771d9916462eb85b509f61f4a2b6ca3908ee283a2b5cf8d088d12de2d284b68ad3101c36786cd0d1a3b2487484b68a9f176c7a744b98826405a213d12d14a51096109823287f7411435a43c1892617aa1dfc73323090ef62498fda87773fe42fb42ef85120c2436142e18b3e12da164c70909b90aee26184c517d10a26261866c8503130c26288a684db))) (q (q (ReplayFast.packedGroup 6 0x118a1e9c0a509a90cf6690811f841a047a174c5350a7216d211ec27d22fa463210ec0010439010e02180119a3a004410ec203188507a60068f7482f7075410e411f8002310a021c17b0002310c09b80a11886047c8188042823f047c0bdc18b1a2d047e0c28d310a5634cc2988d2707a605ec08f818f1a5d05ee62180a103e20714021411f9a4e110c289817b01460a5408f86230cce1af40f48d29067a0ec20c2c2111885060e0cb8130823b40dc021c2091a3500060008d310172082c7bd8d1a8023047468e40018172004469380011a66010c7be8d20802302e408e8d1d0c66004208ec0b90239051e06a88a8823b3dec3a040118a6200441b940c584063472021c043015f07fc68e4043800234cc128852b2062081c68d4001828e1cbc68b80011a421eb409981ff1a3a054c69683d301723ef4692837d2106198c33086210cee010c14a829b1a46093c3bb4043808e047408f80c502f6060c0c2806b1a4634bc12783d9014e34ac1ef86a3015d00060a383d31f7e34942bd8d2d2106198c33286210bfe1eb409982e91a3a08f428e829d0086000408e42e981720ba414a877285d3047c0c18d23067213620a3c43b0af634b42208d17031602e40a382e902551dde8428eea8ee7454c7754757841a310a3a0c1fb1a351cbe05c814700b91ca67d284648e4f1c9c67783871d151c9e1bd83811a0d027604e87d70ffe123c244889c8e4b0a3479b803902111c6637b82ff060a278a352c6a5062a0c4c536445588aa112c2da42258e3208ac1128d388e3334d41148d7a8247048c0aa46ff8dfe1c6446880e5118d1c6607080e3126d1bfe412880501ce206a37bc30306120bf44ad46a387720ecc694464d8076043a325c64b1b9e0844647464b8412082c65b46359696365a0c9c2f703260bc2314c815123e039447445fb909621322d1c31512e5160e1828307119d16061c3837b19e51466251849b0995145e684838d1d3114562069178879b040c3cc42f585ea1d0417f872485f315fc3f6405f80be0be42ab87b0864b0c943944341880a11b421043258e321e4c3c587890ef20c4610a806f00d201b403580771a9a350c1d481590f050be62ad805e85eb0bf418487268433168c37f82d50e85022609582ae80bf022402f8019002a001c00b872f20fd085e2d685b10a7507e611982150d4618d20aec097012a01b4035815d065a0bd20aec06d00d605748b1417d8a8e0e343bd415d812e02543c0405f8422017c2a390950113200c2ac87b280eb1d6c165879680bf151c02f808902ba005c3de8f9500e905767098696811302241928bbf0132025c2c185150c9a2eba044c0890a8e2efc036806b02ba07e489d82f882bb025c0be80898a8e2efc036806b1c26057417b405f812e0254036806b0a8e017c1878089064a2ef43e585ad0bce20043ad873f0ff616ec3ab417d812a0cb20aec5150b5a1602044c05f012e005c2a381f100eb025c04a806d00d62f143e54067976e019c62282251895019e114822b1925017e037806900be01b40358bc7177e145c37b877710021e5c28c864b0f0a2ec41888c87197a313466f8cc918e6085c10a821901560f341a0817d0192019c04485fb075218a403a815c8a332f1c3cb87730eed07e63cb8777012e005c3fd81f90a321e143b9cbbd207d14665d883110a3232a228bcbbf178e151c28b8f2d0a2a1e4228bcbbf0a8e3cb43b98515812e02642c1801703f2145428b4773812e02642c187f90ee61fd42b9831519cd193632685150fe92ec6036806b197e2ec464445158a3214525e3c7bd1c250c9604b80951c260c925e2c5ad1a011e063c0832a977f022c7d5478184f6026a2c0c5e70ff5145604b80990b02025c00b81f900de32bc0368bc3197214543fa464d8c96025c00b81f9013201b42c1864d177e2f0c28c8773062e1e025e1cca50ac632e25dfccbd0ac6339a326c097002e07e40378cdf18f232bc326829f0ee52ef6036806b1fc52ede6248c91045e32ea5dacc5919b208bc6514bb185ce337228bccff0a2e32b25d7c06d197e01bc67a8cff0ac620045a087f4975720cc42980e710112ea651f83f314152e9e0da84a497470b4c85f4ba18906121c41b4923924603944774b9f8bb20ad25cdc3ef1fd10a8e2a28b93054616d25cbc24f1eca2e560f881cf05192e4e127907c97230ab41588197116641cc095423385fe08ca5c7cc9b0716379a5c6c277051927ae1f7859490ef0e4c72c404590ee008201fc03f008924f649e89eb042a2952022c041008a31da5bec5db024a11825bbc5c309823c622b5c4050b8e3e2426284690ad52cb62068fd095c71dac2488a1d807610c23e4c7c9080a3c9a30dc3e70c3526d62ba85c51e351ed62d587b48d4b2b8c18b8a7c8d2b093c0f8468b87ae0dda2f9c5f3041e082c1028dc28be717cc0fd82071c1517ce6f081ff1b9d0b862618ec90d160b842f94673818213aa329c5b90ce1194624e85ea8c9b193471085151c59193628c85171d2918ce0068eea8c63158c3d74627a096029a30dc2530afd184e00d81068c1b0ae44a440538046014a300c0d7026117f61c38d608acf0664097406580ca018c6a14549853235da27dc0bd00b9092615f82b913f907360e6824903e1015606580550251136605d83dd8486099a1bcc0d313690d2e1ee834b06f113261398039051d) (ReplayFast.packedGroup 6 0x36e21dec4f5211e14ec12883e685833d0c42241d783da075a06bca1301ae27743c98a5d058213947a340d78f2629741de85250f2629742d0843b01ae11bc475879314ba0b0425f88450e2e045c518849d1e5e3de484084388a4b17ac3c98a5d058212fc52d85bd0baa174c2e889dd147a295486f85750de21a8450983650a4917ae3c98a5d14b617ac2e88a550a96284a2f5c79314ba151c46f8a3d08de23ac16084bf0bd619442518a31108a1c5c84a89dc8b9719cc4ee446f8f2629740d581b1108a280423785d50d6111be16084e508dd16962dc8fcc88df1e4c2f48a5c877b411c51e4199893a10ca06bc0d70582066423783bd0f263d1c52e446f89ca0b021dec1ab025d035e1de8a010e9e23ac3c98a5d058206642d28a31147a101408984bf168e211409580e308de09fc06b875d0cf21a0c22385cb13da29521dec2c103321e4c52e83bd1462169624e8f470c02183c21943bd858206641de81b5025d0ef651e840511d61e4c52e8b471e8e21141bc84670c5a1d4c1de459d82b216921f3c3e70afd163619a86ba85830b0435143bd8b72188a160c2c11426125c51e849d14620ef42c686b6877b296c1608a130ab2125c51e849d1462119c39588450e1a0ef4334858d8cf619d451143bd8b1a0e962b7857514aa01443ed83a485830b04500879314ba3d1c0d888eb0e5621140d283bd1462042c071904713ba211451e812f022e11bc6b243bd858228040d2879314ba3d1c4ee872b108a291c1de8a3d025e045c2638db108f2284a1dec65d0b3a0ef23c9c72b05ba2112160c72b108a0b6c52e82c10bd217544ee474f857e277239dd0fd14251cae0da8a01057e27745a3861e8b3b10342ce470d9446296c1f78a128dd70f6c02c46b185822772351ca5d0c3e0b740da8844867b0cf474b46738aba425231dc67307fa13aa30fc63b05a60b64500460d8c1a307c2bb8c208c1b15cc2ba8c1c8233046430f8f768c0f0fd407c8f368a4313bc2bb8520846f0c3403b8ed1046d121e1fd858c844b089423b86b0844b089423d848716ad089643d846d10f901c603882251a6d16763a784ea8b3713d48bc41f988c2032c22d413983f224cc09c860c845b1534116421d807610bc789810c827307e410e8f4708ce24cc2cd8493093a10ac4c1917512ba0bf44bf84c5027241222cdc93301ba166a173c27b06360b9c316459b92fa166c16888208b372d1c7a189831e7225fa10ec21d0b623d1c5a389830baa0374250849b028a25f44bf870d055d08760fc821d1041166615782b1049e07420fcc1f90b321a8a0fcc59b12fa25fc20280dd02723ebc2b28eff08ce25740fc88210f7e233c1808fcc8b3703f441085999f5e07e22b2c5f90519146e24e85ec827316ec499897b0b3616644c28565130216740ab8139119e0564375895c827316ec49989810b32166c2dc897d12f626142b2859d02ae040c09c851b0ee916761d4859c8acb15cc4c34139930a25ec2cc89810752159435686ef130a25ec2cd8599075204e42cec59d0ac904e6395872d0b7225f42dd89330c0e25740ac88cf0272040c4e184371dbe1cea303c5bb1266165c3038c688f23422426e405b84e6016a3a4c58f0e921372351cf431041198618d827b1fad192e0928f570cc21f8c50f4649823e14f2295c64b0d4512be29584ae896f3d34175c6ef0c921a3425b82ea8f170c341808964809b01343dc478999da0ed4675422f9a76367a038c071044a35e41178d8a804f009c42782bf10cd009e16b82c514e1008e0118027005232523c1c34f06e11e06005801b021118a6314878101c6039c4214781913e038451740b3816602123bdc0b9203106f6045809503791de610a87dc8eef0f5c22e4773819a42ca3abc34f06e91d062a285410ade151c3e644278c9e29da161c2c3084d0b2626182c88daf292436b8a428e5f2ea451c464b840a192a35ecb05152a0adc50b46a38c96080c0fd8ca08cef11fc7c946679f7614421a9c353075d199628885b10521146e2d9851a899313247d746638b3e3f32330c039005e05522a7c2730a9d18ce2db876e8c6309cc19d90390559189e1f78c8c8c47038c7e64621803a003408345ff8bfe038c07288ec8bff24840708a328bf70b4452045718ae2358c09d8c7a8ae304d409b8c6689632f942628bfc88870aec60043df84f62b9a1eec2d3108d0f662d585b3055d0da605081f2867b1c9c1c98cf885cf175484a8f47229e0abc19d87a90fce0de210ec2d1126507e61628948833740441794185842a392a09fc2ff13d104f60cd84d2827300240778774823f16c42d482ac823b15c427781f8815f1e8409c813f02790166129902a808717ec18a831710c5004625880588003000405f833c8003047c0008c431a4206146988011043a3474298811c802300441ee818507b202bc69983690086012c12186270cb61854804806b00de347c68c8d290ac61e0c17383391a450f7610e83dd1a390f661b4804307b2347c03683de87b3110c6948d270002310c695838706d206146988043043a34741ec865b0c6234ca26cc24104c9110e1b4804300de0f7e32d801086d302941324261848209820c2c001030907460e881f2818b0f1c1bd8368815f03146908d31015e02f43ab40af87b63484057804307b309442959074818b34c41ec80010a56031462143d987b6)) (q (ReplayFast.packedGroup 6 0x1c3e27b870e94b70c0c8c34a558616039c2d24a4f859e28ea1bcc3790555133604784cc948f000c7834481920a1e5208dc481023519ae006866a9473041451c4a1d943a10ca51ec27b063643ec31640458e4a1e040938044947303cc01046498bb20914123864880ff13142db867100fd28c613f899a94571f8c2da48eb85b20b1c538466d91d6242418589f28cab19b432a4a2588261642511c0cd02110bae180831715fa130c0ac82ea943f06347b381b893cb12447da44b7860212da311c6230986131c5b3464782b21b743238f868fd3168c53885a3062e2b620eac1d504451dce3f4877313c90ad687c82b49427284c4f982d110cd284e16582d7106d280616382dd109d27d61628a94930b10342c8478981fa3f62380c0fd1e6d1af60488eee857b0af435e412f831604ba1dcc43308222612117c22f026e0ece3c4870107660ee462949dd85a20b144e74985831205e24aecd0f026e36ca3f4c2fd06122572312c47b16910af63128a71057a27ca370c7e90dc12606081899e8e9f16bc2d9874e92ff1e04148493386160c344994047816a0212022c04700890fae02383ea8bd7011c2f540ed808e03b2325c0470c95030602380c08c0f011c3034667808e199a4bdc0471f8d16460238590868b011c1a24059808e01623cac0470f2925ce0238fba8477011c11d431d808e0c721fac04707e9226e023889a80b7011c02d47c5808e1f123f8c0470fe11f8e02387e292b7011c80c4615808e1852335c0470cd5248e0238a669243011c76f491f808e3b82053c047014d00860238020920b011c7634625859e1892475c303060e23822c1c58312120c344b3466d860619b2471c2d3141d235e1068caa919709cc3c1477385fe0bf4499476985ba219a113c01b044d10ee21d87728aab43f42aa87689167032c0954147828e04aa3c4c789189d22be1f9857090f7142c2f347a98702386a2a4c595203e178a046c7a90a9235f2025c20319a1011e0258047011a1d84285887b0406423244ec20d113922a61068e04914b040c21c489f8206268a220cd911cc21104738489d83fe32c2388cccb0e22334a43dc047211a07ec431c1ff1925212e14d8d9a908b0a6c14c8d868f331e6470a481791ae0c2c4a0458b85fe0c0446c43eb87d63cc413c85b30b1603f41498437007a270c01041438286342c5a68e9a8803131420045419bf2080c662421784a60cea0afc5b10b5a16cc2a0815f042d0fae07e8f371e66384a125c2ff0602233a0bdc24b02f5050e1f5814319f9162e13b8f3082a702e40a98fbd087116162c2858b1ce11ec636187b11485200624d8ef48fff306c87f8bd286b701dc000433f806202e4775401180223632062c0c513e60b4c58240c585960b6450b4029877200a41bd833f06b6031229fcecf1fe1058604a8bbd0655004672e8e591cda398c7328dbb07660042022c5db08c214fc2d9804480c7096412f89c8808b0584022400f80c6003a3fdc7fb057e0b1c59347fb95720b6453b47f985b229d2055c5d900f309cc15740258156009403c435186a2281a117cd3b045e34f41dc8daa8ebb1d74477463f94562c3a150c63f05411fd60c784ea885b10b477c47e78baa416a3eec7dd06060c2c48547dd93ea0c1c47147db86020bf447747d7891e11dc45747bf826e04d463147bd9abe04ec63947b9951a2b141b28ab28f63131c51c47a9853a3712387c70f1ded1e86241847f13051e6614e8d988f270bf446545878bfe205c0738846818f3acc2c38e6480f3031c0b780788ef7030c1ff443b88761edc5bf847511111dce3db88b116da122c5f9453d8b5a16c429e43a388d63c545ac83a28ebb0b2c48a474f8f06151239dc3f10b291cae05c8f7a896f130c25b47278906273a387c3e30a7d12de0ac84b68b970f6412785ca8c9b3c4c326470d8e1a248c07180e114691c36452881901ce212237dc5b90b7627da37ad10b14bd1bae3758a0305a221d2375c2cb05ae211a365c2d9144905ee2d685b302f51aee7fd82fd06162412358c9d90912273a351c0d50305111620484c7088903ee56182b9149503b607680fb0041030606086ea8a431714290468988d61a222c0c5c722a1050e1c285808153011c3bd40538152014a02ac14300a91a661228fb2879f175c1e7406582ea1dca030c06100c91a062068ae2832306447b5466b80322cea0e4c0470391169e2dc85a6801f0f44007427f84fe22ca334c5b71b79086610c870e844b0894340465d89ee3c8a328c343069a10da311cb65098a2dba300c5b70b76292a2f5c243205109361268dbe8b9716ac63f433d867a1c9c1c5838306fa33b219ec33d0b960e5c1c78cf68b973a0c1ce8ce8867b0cf47424525849e07da271cb9d0ced102e26286fa8783174c1e043a587e60b06271840b0d31035e5098a5b074a297406b8a4f058228f426285c71ea50e961608a3d01ae293c2628a5b0a4a284a164c1171b590b061608a4701ae293c2618a5b01ae293c1648a5d0b7e4292164ca5b0592035c5278f430c4621142f58a130d3a0fcc33583a4859317ac3008a5d059217142e485cb14a90b2606b8a4f0592291a311ca5b0ab2284a300c69d0da2296c2df873a8bd7035c5278a5b21b2138a160ca1301ae293c244848b05822972292c0d7149e0fcc29286f50d4e438452a452581ae1b2c527446f9f1e) (ReplayFast.packedGroup 6 0x332c1bd8ccc801f31bc6428cad001e32d211fcbc3195d05f665c823f1951050e0be81428bfb04dc2fe866e948f19bc14d8cda8bfb0e4c1c08da4827704ec09b85fc8c3300ec01e829282a315940a88292878f0dec1e3866f0c3233c250fca1f0675288e6828cc50ac63452503c3f300091c6e3a2871a89f720c44d684fb12b1030e0618fb893570e1c75c44878ae6121a45fc8bf091611c445848bf917e11e45f9499d87f23af42b98eb2930f18342bc855f0ab23aea3cecf791db20a4a063c0c71d7639bc2c48eb088873d8c7ca828d20f60a4a15dc2bb08850c7679b831d0bb21d6227dc1171e5e3d74840879d09f635046d18da7005236b24b6c3ed1775110e5f884c7088525ae5b08a9315da414c4c346db814a1b6a152c2a5051d001600285948c37186c15141c1851a0a3c01c81c08a6b14d4158496387d616945ef492986021692478c8f116d22d7c2348b7a91e323c484f846b17dd23c67a28bd091bb2da45af8ff516f51ffe5c485591841191e4948bdf0b7217fc46a8af30c8e30323fdcf0521e91fe6523829287470fbc1ac83a28f4743fc3ff8b608e0f25cc3f190728a3f1e8c38384770e0510fe277857722da10fc28f47198b82170c59145518aa23e4a2c7c5c308e63e4a15ec2c7057a0b6453f447f866a163a15ec2bd058e155c331866908fe0b1c47584830ff10af615e81ab0fed11fe15e82c70fee155c2ef81ab0cc61b2446e85bf1f261fec23b88ea857b0b1c15e82d914f50af615e871905b20b1c2ab8a7314ea11fc1ac8a7088ff11fc53a42bd858e1fdc2ab8719057a0f3479988f112c623e454c8951157629ac1d48159042a389a4b1c48911d523c638c82c38aae19a215ec5df05860af43344719858e1c6433146a38d4625aa331c663140d1c66001871882a70c5c84841118ed6054a06cc0d90221228e2418f92857b122415e489f8c923e4a236c46d090611dc514446d941611b4504415382a6127c21981550822068c09842f785ee064c7f845558ae6155244dc88d08ee21e2426c81108ee202a3fbc2c705ba0b6442644259dfe3f140ec84248fdf09644d547eb86de12b422d472584b625b21e6c89f079a0d7407f45ff925e09d477f8f3d2306077c51145878b0e17fc451470f860e0c1446846a3860e0bec4784663860e0c14464464992c623322cbc4f50e1d138e1218648888b171c222442d88e62dda1a3c2ff0fd50bb61a3842c82f70bb40bd42a5854a1a8a23fc47f09c515462cb8662863b09cc3924119977a0c72064c0c90231061e2a881868f431e843f740ff913603fa3d0c7f70f4212244ce4a4780761872481c4bd161a04b246ac8d5061a0bfc48148d592c20c0446a498189ea1452081c103130210ca503c8f3061a251a4b5ca61060223ca486c96b061a24324e3c5d70b62271c3f849ef8b6216b42d9835521e215123ffc5df0ffd272e5de82751e7a03cc4c24161812e05824e3c36f0a8918ae07e899f0c55095e2b986b70dde095c2c7497f881e28e2487c2c7121d161617f830913dd031e2c280c692ef296c8cf918692c7000c37b434d80060d344f782ff128124be0ee8932921f0b4c4ef48dd81fa1daa2cec409098e1672463c92f118e0bfc46e4303a2060c2c181890e87b70f6c2bf490192022e02258c4b109862fb2088c111051d0ee621c9035077125164a282ff05fa24b24a2c9450612272a07fc28d052603fc3f847198e320c1417d89448e33298417f89468def1bdc38c89c71261207640e8850863f028410f831e926709dc4bf431f863e3f12497c30d060224ba476c8ed060a0c0c4a048ed92ee0c24501454386ba09dc51c417d82fa150c674839119ed23863f88a39051d155e2ab80110ab60b1c549432f95ee0cba467c35708a1205e49988cf061223821eec81707ba0c3447647eb861a0c2446e46078eb20422240c5b10b310f961ae8afc87bb0a141848816877b103c218436d84f636021a6c30905fa205c0018962823724145364011823600442ab855b05ba221a008c5d90fd609cc008805f0a8e3ebc0ee81df13da0a3c1fa834d0fda423c1de82510afe2b640a784ea8023004408d43518a2216bc21843498142023c132411f8b5216c42d78599019604ac0508197023d0be616e83dc8237156c2ef86fd0aa22e0a008c05f161e1fac139801107ca07740ef890513d900463f58273161e17644f68011069210b479b4011961e13d43f585470bbe046c7d782730f6e12ac4f68ae305f202940498dbf04ca17640518147014a132c79b87591df2291c1b683510652083c00843e589ea176402f854708a20d7c1ae83e509010cde02d8fae84971164158411b8bb2177c02f854715ce143c58782f9014a024c0518dbf1ef61fac13981dd03be3d2c3038a07069e3cdc482801d08061fb452380dd009212942b7837f01560c3c08d824b15d216fc31183ba8237177c02485b70ce21694377811a8157050405542f98bb20be47ab88cb066d2c3e57384f500be016c3f54a47a012291a57ec4f506be1202573cfaf0fd70b4c3f543378fda423c0f7857e85f313d42ec833706e207bc17c47ff89121ffa571c54721ea2b661eb83db0fd92b1e8098ac685b7442416d4a6d81da18aa16dc83b05b627da27cc1270b31047e27c81f3023d117e2ed845e8d7b1af40f94a67924213dc02d460783ba181a52ed0370675))))) (q (q (q (ReplayFast.packedGroup 6 0x17b483685ad051e037414a833b001e0f4e5b48b5f1e722dea14ac171005217b42b2906d0bd216b414780eb01ba3d1c28681a1036a0c3c78788dd14b602940b240d18af23aec06890a682e300a414a84a7010205c47d789330ff20a4c30e800d00660f4c0fa84e909ca0f5c14685ad1dfe16cc0ea8faf0db60ce41d884d306c2019c162882c87af0ebc1b08635058a22b426388b487a705c414a84a9051a16b47ce4171852a12a425384670052142c2f38f2d0b5a0a3c27481df0bfe2cd4084801d06ea050c5b9891916be22140b88aea86c321741178a9c863b057c0fa852a852b0a544f742df8602167214acba70a16179c2d6814f051d071e18d81b991aa19a20c2c28b01d6232a029cf631eca0cea014c0530f3a00a2068ce911a1e0dfc1c9868b1d6100ee1b083f906860daa014c053125e00a42ef82250aae12a401d80d11f5e1fe422881f51599034628780d082f7158c75d40d183be00a42ef8053044a155c254803b01a228047488d0f06fe0e4c75883d71e1905467488d0f07260fe475840d1807600a42ef8053095208942ab8f3704e6042400e80d113da15e41ba8ebb06fe434a057ce1d0702389201dc0290bbe157c27a805309520c742ff80af051a0a4c30e80c10b6616b4006803b02a21fd40db84eb07a60cec36d83710c3505462898a00815f014c014892f0bfe088c2ef855f09ea12a4112831d010214340ef817b067602cc7b282530db60eb453080af0bbe157c25486070a5a0544500414d812205320bdc02903be1434029892f0bfe088c2ef855f09ea12a4112831d01023e0422180c3017e09947be80a5075a29840bd852d0c0e02be0578203058e20746a5417b867a28020a6c0a10371014e029817b029a0a4a0bdc72b00a705ec02982930052155c2ef81b5029e012468782091be105ee0bd8a47067505ee029828d02f600a42ef81b500920a4c0a781b30b6216b42d98eff1f5e2e4c2af86db1c2601642fb82a280a700a42ab85df00a6142c0da80491a1e061481c89a8830b0834737411d836a06843d440538052177c5d3402989f6014c14682930b6200a430e803b0a2100a60298293051a16c477f8faf09f600a407c85111c2601340a68eff052606d40a7804907f20dac48d8b8b16c62dfc5aa878b0b7241a2029c4fb0052014c25482250102077c2ff879d038e0474057895d0516042400e80d1030a3c4c14a837506fe1bf45c54295836e13d44f6829506763d9436d825301ed0a5681c8265014a091c07b4185844a12a478287fb06e208441b58cc313120854577411d9112231441888650ab20612040c90304e60702029c1b50e5600a4252804903be077419884fb02660a140d98081023a1d843e58d0d20621f7c14a80a505be183487a83770c86356c688836b0c12014a3e5c7cb0675288e0558f368f9712945cb8f370bb2037407587cb019a1fb4563836a823b06cc25281df03ba076412a83392072099426c8fc5012e029412383f50ef613dc511837706d62e2c5c28989023a2bba511c4e10a81138e2ec84e30f96099480987ec8a273c143fd8371067913ee27d851313333c0414945138e5613ee014855f0a26142c1468faf1dfe0a4c2d985ad0182288c30e84a9044a240c01981d5133213ac3fa81b707a6270427d898887a70f4c132499985261874019803b044a12a44cc8ae3817e06e40508264944700a42af850b01820a342d685b305263bfc07c8a23036a01245238509010e07544ccc9c1131226944df86d51331291e2858faf144606d4014828d04ee16b42d98eff1f2a01242af84f503aa06cc7be85450bef3bf42fb82090c89288e28589ef829e0a4a322c23f03f60f2a060c28d0b5a16cc14984f50c8a1874003800d1dc6030c19d80c10545232e2968783869e072c3c147cb84e6232c1a781ca8f5343d404c80a507ae0fd40f88dbf13de0cec00e816582ca1f2a322c1b507f105461068fc2819b2db45b18f3916fd00a60a880291e5a42542f385ad051a34343d48761212a179c2d6828d046a0a3c01c8109019a3cb400e8d0d0af205447889025036e099405283b10a83150432247a982a200a42f385ad051e053c2f6434583ba0d12322ca23040a08fa320c211040638a41c38e328a83084410185411c7a158c7154611840638f20a8c79d0e560542014c50b0aba15e401444d3841a08241018dc280530a3413b8faf03ea15942d685b305263bfc269833b029e3da405f84a70c3a09940ea84e9001a00ec05283750051134e14682771f5e07d42b282931dfe05ec26984a70c3a003401d803306ea13a436d802987620f1c01481fb047d134e149814f0ac908ae0fd8ca50456311a014cc97194631146478c9b192a147401443cb9932328c2b18c90865f325c64d837b192908e611c8cb084a7094c19743c78412080c6e88dc10ac6372211cccab06f632b20b7ceed01b333642b18cba801f40dc7c081b5026614341988285017e0ce40d084d91efa09947e280a50472036487a837709a6296c0a4814f001e0326101806180c20e4c1c38e1880c31ea4711400f9ae600fc030800f15c603240b780ad05be19043228611078e0f2c67f416f948e0a6414e837b1b2503267228c7b19163384633816f01912b8e6278c5506f63142007cc47196202b40074a6d9bee41647014a61998634442b18d0294b743d41bb833c8cdf) (q (ReplayFast.packedGroup 6 0x3c14981a91db1087e01d800f01ea3de201dc00f0362003c0d4803b079a129a01dc03b0bda142c2b241039b5a407463e403b843e143c10f800f02063c4c0d4822507323ebc09681b10c3200ec50083f905910e66284821f87323ebc10f800f114a06a411281b11e6e03bc1fc831d01ba077426480cd0022343c10682031cde38e427180c88733087c00788a5035208940d8890307f20c7450082c98592222210fc00f0352087c1c8c50b1f5d087e08f800f0a2603fc1c8833d114a06c4024800d1206157c294833d1dfa06c40d68083043e08bc16e8bbb133a2ee2164cb6d152a0f2c1644391801e06c41fc431d863a0e641c883931a1d0e6668383991d610f2e5c58b5507e22dfa1b0c14d03e10c7e13a9183063e3fc2129c88710f20fc4440403d8cca0414333400f801e0fac3ce803c843f132c02582811d5d012e02588bd07de2242043c3f1151900f600780871f5e0a3414985130a8600f206cc3c70796036201ec0871f5e00f41b0833b1dfe003c14685b30862127414986db075a094c10f43cb840e0f2a1b0c03d010e3ebc77f81b704ca0294007828d0b6610c4149849d075a091c10fc3eb1ed2087c27482770446240c1aac361078e191210fc00f010e0a342d985ad1f5e0fac10bc44317260cea08fca01023e22220e5c4a51c61036606c8cce8233230c1178bb8810f143c007803d134603cc0438431081e04642898920823310c42d5840f0b5e268c14580f3020a0fac5188631038a0c8c0e584d50c75021e043800f0876142c01e89a3085612747b4828b00a6077408c85050bb9047e50089f48233046400783eb1206268c08284f50b6a087c08f853706aa43c4123821686ab0d54470817d0ec1047e270811e843f003c1f5890302863bf429984fa8233087c11180910142029408c44fb8a820d861b082c7058a230a21dc50b001e00f44d1842b093a0a2c04389ed01920fdc1bb80a5012609943b043f78af2050c1dec5630e7a0cbe3088d1481933d8452e408789d200f6007803d051a0a4c7d78eff1c26150c01e828d0b66003c218803d051a003c13b8293020a3ebc77f83eb09560fe41fb82231e0a021c2ae837703ea00a409c8ae309a6019a014c029019207ec197411f8a8201f65a8822f110900f621d800f0a7601f42af811f007a17c40ee835d07f223841b585a4823f0fac27d81050516077408f83bd0a59047e08f84310b5624145c88097206114ee21d850b0bd910ee28781df03ba01f400783eb09563c141bb90f50a16179c84a81430b5616a42de843b074e0d54296c8e10a272ef4709443b8ac6144c1628563151e2a24548843b1519144e440888510fa220c21dc4c515e901f6287807c86f7144c21d407d80fa003c27d810501e60a2c0ee84f506f610c42d5840f120a1e0c0e580970afe14ea1bdc07d06f6077400784fb020a0a2c079906d07d614b42fb88cb067a10ec08e45f789ea14c4297833d0b6a24142d2cbbd04710dee007817d06f600f40ee83c586ba23821bdc00f02fa01f427d810503ba08ea0bec08b012e099203ec00f07d643842554041805207fc0648ccd12ea0dec66540238b3a07ec1048cb1188e31bc0be8caf07660f1401180ad008201f22cec08d06c20f2e1e383ca8ac7434c853404b87da0fcc44b4025804a07fc02540259ad6352470280251b6d14e638182dd0f6514b600783eb0ff5144e3db88be89f7267c21a44a5996a0e4c70f4403995a0df465542019a12080473343d787ae32c41cb8e1a87af0e741c78caa87a7344c1018e3a8547447c1518f9506750c767488e8b073e33ba188cc9d1bda0e1c6f442a590ee399214ac641040a32b41c28cb0837306e4659423f840607ec64e42398f5e1e6c3be872d0e3a0c443d341b99c3a0e4c717416f83fe080c0b74185847e0834536417182e232c41c18cac82e30e2c1ce8e2282a3079c5a7411d823a07fc1018cd2823b32cc1068e06815f02bc65940d181a20a7414c8d9481a3360c70840c1996638941c38e2e810337fc1c08e0080c31cac4cc400f801e2664395800e8053018411c400f805205c4007868f023a1594068808102e204742b2855f1f5e00a400787f91dfe0a4c060861d001a071c19e8371014a024c36d8d3e823b00a4007868f02e2142c2f680d1010317b404088c3115a228420285c3058e18143a6885c81ef17fc0dc864715a903462ab87fe810302044ae400f8052003c0da88f101a23ebc14682931dfe16c413b80f91c2603dc18e804d0a2103de0148eff11aa0a4c06e85470cd22fe45ef840512c5034600781710052047406881a1030a0a2c01c80eb03ba0fe40e3836b01ee17c40a841c795220b1c5c440f789ea0dac3c185390a6e05441a181cb01ed054647881510aae2ee45ef86d51831034608e802911e2003c0b881c70af20fe414a855701a23aec2f8836b214d0a5661089871711071e79b80eb01ba00a413984c9023a05c447885d903ba0fe44f68783080614fc1b58f1112322d7c4948aea823b05c4007855f038e068408e8185962e055208ec00f0abe07740b8802903be061406e811d0a1a0cec061833d07a504760b8800f0abe071c28681df03ba00a41878339023a0a541528154852b03740c2833d11b9071e2a3802911e23cdc13989ed080614fc78888d514463cdc06e85a5038e2f7a007c1710052177c0da85650bd2) (ReplayFast.packedGroup 6 0xcec0da800f009a176c13984c91e6e3ebc02c82b1038a263c27a85150c0d016600781b51f5e09cc0e089e50a0e41ca029c00f009a176c19c8630809b03ac012800f208e144c026833b036e03cc79e828f00a61b6c02c81df138e03de2af876081e7009402681b5034a0e840db833b0a2603ac007828b0072014c0ee843b01ee2cd418f80f309d207e2079c0390db603ca07bc3c513c9013601281b50a2603dc14785ad0b6603ac79e9025004a003c7c08f63208e02fc0d282650742091c394804d1e16077c06189c70abe13ea07bc38901d600e41458f630a26009400781b50876030c28780f3a08e157c4f283f71f4e0422075c28d04ee16c42d685b305263bfc012800f208e144c07981b50676085c78f8f711ed206dc394804d13ca144478585470abe14a436d83fd01d6011407b40eb804a003c4f281b5008a03aa079c29323163bfc1468277137216b42d98243017e099412380c301e503de362811881e70a34012800f052616b42d98f710e523c2c289804d036a411c1aa40eb801e009482380f6818f017c03680c702f61ff2064c58b0f16241a022c16f030900f61c4877a80673a9c4d58d14804b003c0128faf1e6e132413985db00663d0c7a890950c0e07041588527019100ce00780250bb609cc2648f371f5e00cc1a7803d008a0d9c1f184ad0c0e070477b4045801e0fe40128faf1e6e1324019803d04e6176c1a780451fc2153c075830f063607141748021089603cc298831c81e71ecc3be871d0f5612dc3d3404584e6181c0e08534807b09cc83980f30cb900ce01284c91e6e3ebc007804506ce00cc1fc80251f5e003c02283671e6e157c01e80f30b4a299a022c00f004a176c13984c91e6e3ebc1fc84b9008a0fac7f0854f01d63edc18d81c50042017c08281430f661df438e87ab0f3e0c042df8676820b0e440124045806609cc4c04033821200540224025801e00942e985e70066142c00785d30bce3d447a182930c3a0034782855d06e5021e1fc808701b3057c10482031b95021e162825280772a4c0438a8480670094019800f0ba621ea019c025001e3d447a183f91dfe0a4c499861d0ff20034019836100763c1411183b1020a05347b8857d0082036403e4105801e3d0c571403b851a16c42d98f431ea224cc77f85d3054600ec50f403d82860e541b54025804a003c091855f1ad200f41498f3d051e384c8128279020a3fb4026838908c605a47f6855f07f2087c233844f0a8223540a8855b0aa630720a8c3d30cd242e2082d0251f0235a42af8389020a0d14231815102d315040e341518abe0fe414a86410a82342c6828cfd18ae345465b83b50a3a2eca082c3890abe0fe40a1873d08c606e201ec025024635a42af803d07f2003c082803905163e040b48fed047e03ac0be838912e6248422a846306860c7439e81510ac6184211fc109003a0e241b941699ad2157c0b4838908c60ef42af83f9029e0daa0dcc563065d05a61fc84ad166a0cf408f41058abe0412091c03d004a048c149828f0b66003c2eb827904ee0fd47b181df02fa271c0d98f7c8247009400784f5024600e414581dd02fa0fc2091c00f0bae009414685b304863bfc01e812301f205a41b78e130fe105a6007803d0bae0a342d9846082bf326c0fd8cb082470fe4256809d166a047c11f81b8820b0a3429582771f2900f625281230abe0fac012800f020a03cc0be897302be0a2c2a1803c82bf157c0be840d07f20a34490835d086211540a1811e824700940918293051e09e40be845c8247009400781051396048c145898082470a3413b800f02460dbc7098a3882470a342d8800f0bae0fac22185450077091c1c4857e804b00ec14983d700760a4c029800f00760a3c2d8829308a23cf413c82770b6616b41fa81df0a261fc41b7815f0a1a2b6c01a813307f2271c12683e10082048c2338169076612fc01287410795009614280250792080c454412386de048c7bf43f5801e12b422d836f03be144c010403b88a200ec1fa80f907ae157c0078eff051a384c2d985ad0b621fc4288834308c10fd62af878103ea1d8201dc451001e00ec07580f907ea0a2c289891f0b210fd607c8eff051a09dc26a8e1307e9135614685b3001e175c1b784619de23dc4230403b801e175c22884ad013a2cd427a85130eb2181c48f803908b600ec298811c88a30fac78284510949057e1b7815e894b0a3c13c82930a2611764e1892088a30fac7d48451051609dc2d680f307d6003c51c845d0abe12941a1803c894b157c079840d08b610bc01e445d8b6216b4206836f08b610bc1d68ada88a30a340798105001e144c4c283d78abe34343b0404584e612b402243b387660a3c2d985ad1f210ece7b88ef108b9013630c804c83730f5c0dc43a19ee22c34094439b854a07fc1eb42a5854a0e6c1cb839d1cad0e6e668838f19950a961528cd282f73ab40bd8e4a872b10bc59a4243848641f20a8ccb7076605421c4c0a50126099201dc51108a200ea18ec36b0dd2087e10f831d07420e541cd8cec86ff0dfc3a283890e3505460a88a848877077427a83f18d66289401043d180e63b921e4ccd118aa08a4660439987a20f2467b42c987260e1c72a421f863a087c1cb838f1a15087e679839d1d1d07e6273877707f900ee2d785b10b5213dc2cb82910dc207e2007c21f0076))) (q (q (ReplayFast.packedGroup 6 0x36c08086af063a0bec03b851f054616dc0838223087203740b985ee820f03b40048201032a02d423380db02021abc18e82fb00ee02cc2ab85df0b6e092c2bc855f06a235546ae83570b1241aa080c76b0d0227941aa8107002a088a06dc62d034a036c2198a1d222503b60ca800908ce02d40d081b522520d9c19d830f1eda05bc27a81d50202088c218840f01da10e20b7c19506ce080414a8228820305bc11c40b58012177c05a81b1067902d62ef8195001202d410085b702022c2c3a387a1126a09bc89382a882030ba400440b584f60c6c804862d0f8e02d404e8fd7009102d60da82250bb60ad2004c5df047a0cbc18f8221032a155c00183f902fa06a400480b5206a020c00581010ee208ea004c34902fa000c1a3819115e20f7c19489ed0036002400e85990f8a176c255434786920e240be8003137a05e40d68339020203c4132865b12e6091c3da82ab068e0edc2188457223a08aa1a3c36b03aa0f9218fc23d044209541008557065e19a4001834d0b9a16fc06b8309063d0cbe0d8823c84fb09ec18d865702d216a4839416984f60c6c80487c702d108f610081950aae08f413bc31b201218b43e3832e847b16fc0eb8f9284770ee4080823a844713d41f281d303a9088613b82010aae06c419d830f0cd23d6c16980d70ae60d320ebc8c7068e0c2c3c941d584fa075a0e9c5d91eda1f1c11182210c2e07540e980a5047a2e7c22c874e86d7157c2bc908106ba0d7c28187e320e612ac1ba8ebb06d6158a1b3c40d092a176c0928180869f10347ed8a1d069d0d860a6822086ab1dac340840d09220d3e310845f020d0b0e005801b17ae199a018c12502aa2df4018896884ef08042ab82c304ee0f721a2c1250932165a1a1c2d3049908a62df85b70ec608a47c1433d83520272197d0f905550c76426848f08f6245a17dc89b091e1892174c201036a0b56584824385a62e820cac2010d92090c16382fb04020ba40ca82d48487080412142d585a6080417482c70aae277c18e80d6832b1ac475f82d51e6a0654244884e863b0c744e8431f934226ec4b082fd0ced04fe09f893a84870b1c12182d313a5090e1638201121e090c2ab82d30e4e0b4c16e883301ae27440da831d974616fc2f1901f0e090c1e185830911910af640b848305790bee17d8201060e0c5616982c70d610c1e1698201060e0b1c49643078402155c16388db061a19a217dc24305d3080416382dd05a606d441942a38546205a13bc27706760c3c85142c994661d9c524425384a6239a15ec2bd06160c2446842bd926e0c3447242a3891e0a8c185830910090a8e40d830d100d0a5640b848904a6234c18488e684a70c34129427781ae0c2c8d180d684a70c2c49d424d8ada122445b424b8fae2dac23d888684870804364423f8d560b3c236418b831604c20c3c2dd05b221cc438818710e908067d782008457157c2884229896215d415d421f85b20b1c53a41fd9bf637540fe8cc6842f005400c8416838f1fdc3c3406380c62d1403181c68403003415e41f9857e2b420e5c3f30e15071e12d8978838b07d46868b8c8383156439e41b990ae0afc436417582ea24541808ae4832712747a3418592ea05ee164866e82eb0c1c17d89068097012c129416f88ee12243e7416986f20bca063c1490555016602c897900b2031a0afce4d083a35b20a8c2f103260cb209ac4671f6a0dea00fc151026a007a0a8ce7719b60e2c73c41399fd610c209ac39706fa3372091c7bf0f79047e05291148213104c8ae4105a19a435a07fc21b212103ce21383170c9e2b72075c517073e1f4467d40c7860e2362043cce51d020e1c73f407d8eda0c4c18a8a6480e33af41e5406f8e1e243202cc30d060a2452029ce411ca608a46ab404d826a010a022c2bd0ec90096033813700e1008e2fc828e803f338c1c08e7c801b0184006400f9cd207fc719400d804a06c4012800d1e6e03bc00783191e963ebc5338097013215fc00f850b2129007e045809907fe01bc0be85db04e6027425680c70a0214342af898d0a720cf4298824a801b00940d88513004a03fc27b800d003a003c48f83cd003e3cfc13a8a250b6a174c082401f8a26009407f84f7001a007c007891f01e63d0c2e98fe50e2615742da8b7508ce0fe4011833b033a06b41d0830f1e3e020c04382930a1a1b6c02986e709a23fb4026804500b201f2043c513004a03fc00680f3004606b4041801f06763c7c187800f1e8606741d083f90e263f94233855d123e174c5ba84f70b6a0a2c28486db0dce021c0848041089e3c2c022805980b2130c07541098ac604e42698bb4810f0fe408f80411e1601360228086804703cc00787130046142c149403b87e62a7a011c0f30712144c01280ff003e26e400787130a8e3f94233855d123e174c5ba84f70b6a3d0c1e6828b08c606741d08f69067205d4284804d089e3c2c01d8d7307f2048c011810907e60362091c087004716741e3822b0045021e45d822f1759013612a83f915b611941d384bf0052158c0268b7b22662de201dc3f901b2021c01d411f810e2a32084c8c1058a2b4a079c513004a03fc006800f123e0f340d480f3020b12b408f855f07f20c72079c01d0bae1faa075c1cb04020eec1f685c90b8a2a6a02ccba5045e22d2029c5ad0b66197a026c74912d62e1a012c02500a6) (ReplayFast.packedGroup 6 0x67419d8321035a029c19d82e71e8e15ec1908579092606742ea84cb006e03b41fc816f04fe0ca4063842b03a20b0a063c4370eea0ac4005898e816b02d40d0813d07123d7c06381b30cb504f605a833b0642175482d8f4303e63d1c2bd82c2816b2b8c17390951e8e15ec09e810b0a8e0d7c05a86b7059e1bfc2c386290323096c2b0413d9e8e15ec1138f0506420c8c49190f505ce124c1ae8377027a0d841d682a703220b6c104820719a90a9e7a3857b054d089e571833a818f031c7a341f383e6089c0e842cf859e0b5216fc5bb05bd0d7e2dc85bb11710d767a3909509fe17541af842906ba28aa1b7c1ff1ce50db65a282d711890dae2bc836a844b1764112436b8c1a39d21b4c2cb12f10d5662d919886a3297c16888c4869b285c1688888868f0b4446287c110610cbe19782d1059621a2110c22105a20b2c436422193f60b5c41f40798bd20514139822100f10cce2348332868b2c941658a3e868728a41658b10850f448c1438f3886832cdc1658a50867b28b41658b14866b28cc1658b1a8667448c1998ffc865f27dc16b883a86570abc16b8842860720f416b89f8834f069c16882cb0606219a157c87105a227fa095ca1505962c0a050c99b1ec240c415780a102550c7e18f82d70596206a18fd14312610c6e18d82d70596210218dc9fd05a221ba181c47110d50bf63c082ad855a263c85d899a855b0abc156836911650a9e19d82a7058509fe2ea801b03e609fa174c19d035a004e7af801285b7377c1068c9e85ab359c1068c5c859f081c1048c6085870b0c16740138676004c1c4865a859f134c4318c8e8587081c0fd8209194d03a622680e8857b1bfc10480668513188432840ff81fe1482140cc5b0362466447741918c460a042fe822f00ce0a244c84037832204ac4598411006e10da009c75500250ad60d88354847f1adc377823e856317542d785b314610a8e1fd87ba852b1f6c4f8830b120d0a0e141894305fe27c2141c30905fa259213ec3f301b509be2e285750d8e16343b142698aea323211fc575047d094e1f684f0849711f420284c51e9108fe23f909080e301c460d896d171508f6169874a847711cc3bf87d905be1c7a11cc2530cd108ae16982dd103508a63d88568844b4524065899a8447432c06b418f965a063c1b3408984e6005404a8161011108867b082b083871d9c1a08a18832b0cac1ec4181823e25ea0b9c28305e504fe1698836824f0b4c279410785a60b747e0410592be04fa03fc5c700fd04061a683dc81e31b2c31f40db8b8e102a04fc25b046d01262ba904e806308040048195006201240ea8a630bbe155c04f80db091211dc39c894d0446279206dc6f70cd1027e0ca80090062012410085df14c6196427a85570b6e45fc4a684771b721b4437188cd03561922024c0090402177c32c80090402177c30f86cb013e155c02485bf1f2623b42aa8654813f00241008557119a24fc555893f0b6e3e4c371859f0cfa027a018c10701b600c479a80090402155c0d586490449036e06d80090402040409380db801208042ef86590402002406d81950aae177c2af81d504560b0c2d8899301e2041444f412780620024100804983560122082c1ab0061036e100800906ae00c40ca855701b619240248f930b8205cc87b8a2e81b7049c06d86f706ae06ac08240db81b6049e0d5810182020b6a06dc27b06ae06ac6dc80db020b05cc16d40db8d9a3b2436786ad04d236044bb4031801208042ef8659006200240ca80db0402155c26780f10442041206dc0090402065401881c30aae08a406d80f112221f7418181270cda0fbc2bb84ef08ee121c1d5833307522c7a06dc0f10b6e1b1c36e86a90c063b240c082cf01ae1a4406d83351fe506060c08af9160210fc57f4229801206541008031038603c42ab81058bc61b3c36686ad1d9204147c942258bbe25342c7873884432c84167824c83ab0b6416987428387133c1aa418188ee2c9459181c3160d05f61698a02813f0b6404f41738b6e19c43678b9d0bc5049e489909c820b2444480836d060500c60188009040223342ab82db0cd20406241872081e3170c2e08a4f0e31027e20f8421013e039c4848359121501262ef8734806300c41878009040223342ab8669009217842db87628093041424185628063002410081950aae177c018810100921cd40784049868a08aa018c03106ae002410085570bbe01240188bd70012065435e87c280633c4c5eb82010c9a00240ca85570202049424c83d9006101260248954820f00241008834820308fc078c5bf119a3e4a076c5af090102d60eb86708013002423380b50bbe06c40ca80f1035203b2078c5df067902d605a800908ce06542ef80f10202041c24687b704fa26f42ed840d06920e240c084d1024e419c0b984f503aa0dbc218835f004105ce2af837306ba0d420b7c5f107860fa209ac35d0861041e0048101040203c405a819506920d9c1a1410181e202d40048467032a08040be80c3071213ac2f5833905561ed42198a1d1e1103c6004820105aa080400482bd016a09542ab81b516161e8c06dc5730c6502d605a80db0012119c0ca85df035206c4076c48d0f6e04d47ed835f06ba03c438340db816a00242338195040203b406d848d0f6e09f4206834f044610c206dc0ed001208040ca80b508ce)) (q (ReplayFast.packedGroup 6 0x3cdc15681dd1f5d030e7d78000816f3cdc00040b5801a000204fc3390ec102165cc8a1481070fe406c40718afe2d02033c3f3211500862d784f70bb61f8c27c80208067172c0ca403186b208c2012c4c501d500261f980c68003002400080250066126432580308067009400481ab00662334000894d0bbe031423b80110cd100de24f811b120a04d2019c033004b000441a80090362000411582f90b7e004413b81d71f26009423380010012090c5848037069d00962db803103b20bec04f831c8003019c0008009004a411c4cb402580ce00240d580010cb20c7c2ea85e70a8e1574375802500e2020c263822081070c0c16882cb10d501c62ba90df0de6180c0df406780e200040048067168e1d7405a88cd04c6018c37a80f1018a01dc27a83ef010602dc6158237173641ac0ec8547119d020e6a8873320be00d41ea4071800200240338b47016a1bd403182630eba03142af80b301e201dc2ac8d5480cf233432c831f0baa179c0c985470aba0cbc37586530d6e0644012c2af05960caa000c009036200240da8000802727244958237177500060048001004a00dc00989950502019c12a8351069a15647f483ef0105019e0048001004a00dc08580130e1a04340db805d00e20d441a6825b00a2318201bc4f50ed61a0420686210f290096004800109ea176401283490712051c0db8f5f0cb60aaa012c009002600040598169021a13d42ec81a5006e0cec0a38f6d036e3c3402e8ad90a16009201bc001016600240d28169002600dc2e3810d09ea176414081b700ba0cec0a381d3061e00947ab850b0a1e0ebc08c8351069a096c2b9855918761d8a012c067004a212440c88c5113208242dd809e806706d40044001801206d400980090502043401982b5132a1c340db8071021602cc000808505a201dc5134033801205a4009810d06a2096c019869906a2157c1a6855906d500ce0db835100ba157c1a6855906760e2423183770c1a030c0194013801206c40048b4705ce075c7a390950a8e19cc0c99047034a06dc2bd80b30026142c08582c3059e40ec2c386ff0c520af412d8575186e1dba095c46b14a9041622281019f1a437a042c91b124e24ac48e854b0aea189a038c071106101262a5804880e32264085870d010a0d6c40c404b84263b4a01bc5fb11610026080804b006e031403882dd027e19843b980110cd2119c3258008820300dc02580c500e20d343308aef1312285c18481db0b762e2c12d8ed3042a2e22038c04b00e2040447185c3002211cc200410185a6282a038c04b006e262450b830903b616ec5c5825b1da61b1c109863920122bbc1198b888097012c038810105a62942080c0710096040416c817c820301c40088489009636e436782f9020216dc33086710b0a0b4c4a04101809601c424482bb002211ba038c03700e2012c60d40eb8b8e45b410d90ac80e300dc0258a5f06a2303c88584c300e22f840ad8bba80e3068452f89c9061216ec1b38bfb08e201c455f409d81d6223a025c0370ab2012c169809d0e7242bc5218101145a1d1c3348db9020a09ec3308228820306841b3824d035208e204ec04b09120fcc1698559013a096c2ca86b90da236e204ec939098645ba041c89905a2289a025c559006e020c4ca804b0202294a025c0370106012c1f989950ab20274031887f1fd102761f989950ab2027412d81cb0b2a0a0c18486bf0cc229043448a34813b250c4d287a1136e101c52a81a911b1012e1f98559013a043412d80050096130c525410d92860b4441840838ab2020c01b8a530b7604064df825b061201c47f440838ab200dc1f9808304c6018c43f80ed87f21cca05ac3691285020e04181a106ce00dc2ac83f30106068425a84cb016a17640d48a3d02ce0a0c07685bb0c0230d44f8815911dd03b61f985590da611c40e589ac816b157c1fc8eb4810700dc2ac804b1286292c424825b0986122c503404b8b760d1a01bc037009604ac339804b006e195404180e9016a0b2c508854d04dd02d64b38aff0a9a0402025c037016a0d0401b80b50096020c339816f1e8603b419a82cb068a043452b416f806e012c05a80830ce62cf458d813d1e862c9209ec47d021b13143c8824a816b00dc05a867301060cf42dc83bf021a19c42ac82cb047e2932086cb3312e21564080c575207a06fa05ac04b1e86020c01b8673016a03b623e8471068502d605a83f30ab20b2c12f87b1000902d637d80b481d316e42dd8a08818f136c7fb90de816b0fcc063854b12ee02d2063c0c712ee0bbc4da40c784d202d625886d2814f15d430540838fce012e01b80831ea20c6c0258a13063e1bac32485590395020e01b86490636069c3758a1307e60fe411084cb098630fc369404b8b720cba01bc673212a142c05a81a9016a0b9c01b90951e8e067423385470af606b40418389007a26f47af865b229e09ac2bc835f014e036402582d101ae22e411181fd127a171427780e90d82106c06340e9820a1dcc1f98100818f19c437182570cfa0b22053c57901b2012c16880d71172088c0fe893d0b8a13bc2d384070dad020e05a81ad006e067419d8321014e0b9c7a3857b06760fe40d68579094e175407480ed082a062408680c7010504360bc810d018f002c06340e988a6115c074835307d1031e4c782c2806f02d47a3849305d2) (ReplayFast.packedGroup 6 0xae015800b1c2200bc04881fb1dae378a048ce1103fe3942022c00b04c60462017ce110406338a015c00b0c7a0c9c0158eff002a3dec08e401584c20052015c0450c7a047c054818d065a0914775802b005e270404882cb021d024649882b9128d01160058045048a0472022c18d0659002e00584ed008a3d8c5c68f94808b073400584ed024a3f14048813f040e04d4395804519c504d627681351bc504fe0e684ed024a3f146698e510e5604d610087648123073400584ed024a3f1410680451ca1002e048800b041a082409a8ddc812341b46b4400b827e41b40fa81f700160244775413f99a6081c64e8135a0da3432092c3271eca3bfa08dc00102360494553411b82362c52092c00d057228b208dc2bf154d043e00082bf1259043635b81be82070a2c62f40f78002087a078c5d10bae12a2077c0f101de2cfa078c00d14b2000415c8ad081df00040fc40e98002215406282bf001a21aa00ac275002903660da806a819b131484b8580818b0ae4162883c81870b4c4ea40c185720b1c520401d802217c41ba868b003a04b408140b58016184a050c8450f31025e0b880c0810b0d5462d88ee80a7014c006808500f20214029800d00e902168708053001a000404289dd106e025c0da8a0e812f014c00680850002277441b8f43012a273c04c800d14221a9c37886a1045a035a042c085012a3d0c0504085a1c2026404282b90a8e00045478575012e1bcc30181bf1291025e86f84c71515021604b80850143000416882b9109d025e0428053001a00044e782c5106d021602985e70ba602542f684671e5a003404c9003012e284450780850581025e029800d0e6203a480185e70ba602542de8f2d0132025c5ae8b5b12fa15d426283090db1025e79685ed08ce179c2e980952006003439880e9012e0a1c5bc40978bda119c2f385d3012a16f4801800d0e6203a42ba828713060c2404b405380a6028400082cb057229c2050c9f300020afc4e740538002028405a8a8d004e026453888eb152a014c2a3854d151e41b440084a1012a2a1c05bc5b90665014e00080a1016a2a34538809904be009c4758a951292098c1828053151e41b42ae8467093630ec891809480a70c1400085750b8a014a05ac001014229c404c825f004e23ac54a84a30b4217b42d685bd0ba2151c7c58a8f0b0615d44a48053854608fc18780530b45028615f80a0815737f41018cc8814302644b3800111d62c1401380ab093602542e780a121c22bfa055c00111d62c142e4906d15fe02862ba854d04b6000401381bf0d6e1ad431b8ec90bea0c3c3f48f3f0b06109204cc00115260264581800d0572285204cc099056e285204cc00d1606000415f8a92812f188c36c4095812a282c00082b915110256000800d15f20afc544408986222e3c1ce8383192d01e61698071800201c203aca17058e00044e74071952a0ae450b406f95960ae4529406d944e0ae4550406b800213b2034c205042232a202fc9d913a600e44ea405b8002071a029c637084900e623484c51ff21602019c55913d5008629490268033006440f825f04b220ba00cc25b04b221d2009c0130e4a2c9200bc39f070a337200ac151048a3f12009c25f0fdd00461bb8375012607a2003c28906e9000600080130022005400381611fc1001e000801104e60064003821713d9001e00080150026005c5a38099012a022c04b9075000e3bac34b80f68033005400880010026005c5a3869702c23d2c5de878901fa127c19284390a1a0b6402f806900da1e1439f831300a5005e0008011002a004c7a581bc802b0034008c013002a00440008f43002d004600a80010132025c00c801706e201c4008401783aa01d200ac013002219cc00b81a90002001c0458eeb036a063c4ca812500d618b402f8015021e055423380211b721b3c17a867080430a5440187f321ce1eca00bc013036a004c0088673000201ac316805f0352005c2db823d0b86413411d8f930f9a1aec2b98752802f1e143ad87d50e460b7c3f240118002022c0038eeb0021004e0008013012a005c01082730bb202244f68bbd00663ebc22c8099012e15fc28587ec804309cc0008099012e0254045801520ea05841594013802e000410c85d51f3a004a00bc001004219cc0068016804300340094017802e0b7416986f8802f1c54168875a8027000404580071eea00460458099012e025483a8007002e09940f082c28003004c008800109ea0cda009c00100223ebc26481dd0042016a008c0b50002004405b801304e627b47a5853f007205048a440399f5e09cc0f78f111f6202aa009c0110bb213d40008273016e08940f6806f1f5e00e400986731ef207bc06e80b513da1d643c1897f05da1fb41bf83db07ce031427582d9019901be1c88000802700040088273016e08940f6867309520c643358a388023004c0008011016a3d2c0c34013800200447a58faf04e63cdc07780a10baa02d40784011800202dc06e800d021a004c00885bf01b201bc2f186cf0cf6070a037c06f0cd1004e000800d0186076403c801282333c0408e40138abe098c031836b0af2183439e8c3d0ab2004a086c001001a02dc03c80fd030e03f400680f18abe098c031836d03820daa06cc2d90d5503163b48b0480f3000405b85d5018a09cc17e80791f5d03162ea82730e02)))) (q (q (ReplayFast.packedGroup 6 0x3f947a388db13b606c44ef857500bd051e2f485ad01ba0a3c8368fe51e8e02740a3803b13a627544ed81b5014a131423484dd0d3a1a1412589ce828f3d1c2f485ad01ba0a3c04e906d1fca039c5518aa910a606d40a1c11b155a0134543414185120dc209fc50d052504ee5678365156d004e009825b022e251a09bc137058a0b5c540413790be0afc43a4135826a07fc1018c70826b31bc1068d7e824736241018c828233048c08c8cca824707fc46b411d80020ae454d407f860201fc26280db062e000402983f3009a11c426d869b0d1a2d4c55e90e11585036e04080db07e6014a040c47100a501fe03f858e809b11c41d24007a08e001c15285e90ba21a2c7e18710800f135c25180070946411c2f2804d023a02046eb8ddb070237647b982c2810302040c280010246080c70241238a623432040d0470002080c0ee90e103ea1a2c040411d8946179402684e919a10136823817b023a324c2ae8001001a1d5c1bb828b04f209d408f8c61025a33240268c70823b00041c98dd70aba343408cc2031bfd030e00080c31571045612f873a821f122c242811a81e703cc00f8094821b003401d402f859600ba03cc28500f1040e1ac8252819f033c081410780021e1a080c0a914bd03c6233839a80ff11cc03f406980d233941018e1481c70b1401d40a5814a03848708a52814b038c49d8a5101ae29342a680f1014a1de4356810c81e32944526854d01c2294c07889fd01c6035c49d915513b208b435086b9037d03c619880cc81c729442b980d681c300045d140cd8002092453d82cb13b102c62dd83090dbd02b600082b915ad029e7bd8efe814b029c0528ae0814f000415f8a6a814b000400689e9057229aa04dc4bd219d01ee12e82d7058a2732023c573019900ee00880471072211c01d883680b704043e94047a1c2210a01dc3ef0b8a029c01d90470f4900ee42084c3107d00d6142806a8063016c0068011802201ea017c2bf004f0004008886113c2256401382751dfe3ccc7c581d9155e23fc2dc800d1506096411b8aa0804f00044ac8a6f05fe009c147828d01fa076455785b915aa0854006802f1505009e006800114de2a0c3b283270002256412c8aa1004e2abc1e6843d11fe076401a8077185a08da013c00112b209ac2dc82a915a90046099805b001a0292003c0030022001c15f800d10dd001e1628003802200040188003000e005e16b8a7a800f000c00080110062003416889d88007005c006803b0bce16a40019081021d000e000803b006217b400882350782011c029802708ce3cb40978571043a3da40a1834b000e08bc00189d1153e25142dd90e6808f00441fc403b814a00c2013c3ed0075005e018801700020b5c53940178136016c0188027008e0b3400b800107820f344ea4017802e016a023c05b0022000453b83c10469009e04d8031004e11d426284dd0d3619ec000867505ae29d41e68046813700440dd405780020972023c25d139900c6023800110a2000401885ed109e119c0088859078221541f680cd10ba00042b9885e8063011c00bc23500230004008809b002e218446f85ed0a36179c2e88855109e119c42985bd10b60d9401887c9098e215a018c35910a1005e00880170062026c40c880b0bce174440a88df10220d942de851b101e17b4233880d06b21f24263881280630044018805711be146c2f385d11126223444585b9080a208c186889520660a5c82a40578022011e02d800d00f500c604d8011006220c446f85ed0a36179c2e888271042119c41285bd10560d941ac87c9098e20a2018c30d008e076400882b900ae237c2f6851b0bce03a423382e3107600c441b40578136004402d800d1091011e03b80ad002e000405880e1008e30cc614820504223d8c02b8c2281c330ac01a8c368163083c1068c330162309a056c077002e08dc107820d015a02c401a8ca0815b351c3958c568137177c02d800d0bbe01ec008c01111be026c052c001020e26c204dc01111be003402d408780023e5434a833a80230b140088001010e041c4d74087801a021a008c087002e000400682c500220b4446d40118002146c043800d058a0274796809b002e042c16889db13aa154c1b280511ae20044636409d81c603844e9409b801a024e00089dc810f005c02d85ed0a36179c2e88467058a000401382d714ee29d44798a7d20ae0d9433c8683088a29e2013c001004d00fe4ea84c713ad005e01f81b100b6005c27485ec80f7000408388490572218201fc1b100f60294049800100b6179c2e88267007d01ee049805c807f07dc3b040178002005c01f81b1064d00fe00b81190bce16b40d8809b00020604122824f0ec1005e08c85e70b5a17b428d80f1000206c400b815d05e23b0c4bd82410ec1005e0d881190bce17b428d80f111be0ddc000812f007e010c00b8026807f06c408c85e70bda146c07888df06ee000401f8571024603cc35287e906ca04ec03d8c64807f237c28d85ed08ce179c07883770232067c0d78e87036205b42de80dd02ee05ac0298001013a005c01f86a4802f021c00b8e7b071a338201fc14306ae00fc00080f300fa10141b284230cf21a0c2248137022a1f84628839919ee3224056820f02fe333430a8cbe823317b477985e70b52043e76c85108153000448740918ae63fba017c2591da5) (q (ReplayFast.packedGroup 6 0x20c3d882b90113130c2638ab28107020c10281fb012a37d2041ce3b041608441078dcd196a3b5c704402f9e5a00040714021804a0ae40178021058a0b1c08680831e8628dc50690e1148a001425180a5009a2922017c00d00410096000802f15860084044802510ad022600090e1157a00145608f4309462ac4029804d157500be000802105a600344eb40218002008453c82d9005e026404b80890ba241b42d0905b09362aec55280b71561022601080010126253c5608001004229e412c83050596275c2e2854d0aea0a8c11f830f062618dc2128a6880430afc15c82c7166227ec0108eff15be2bec597855921c2024c0a985750de6180c0df896e80430afc57d8099012e0b1c15f8b31013a168482d8b13165211f4597855901120084503906d093609b2010c2bf013a2cbc04c8097058e2cc42d08b2920b62c4c044826308fa0004686809303ce008424d8e06813b0afc1638b310002174c2e88d0d0126008657d855303ce2c7c59782630aea02248a68e0d0042382a04cc00105ae0b1453c4097800206e204ac3d31c763b5c1b7409380022cac15f8abc8113096c12f896e8107000407d4081800229bc15c89f080db0004036407b815a040203bc0c1018501462ae89fe807b17247654011802200340834039944e23bc03b8942805328d43c68a4a804b003400ec1330f5a024c1688025003a06c4052813300220b140018001005200042ae850b01c6020a014c3f313bd0076049802902660b141688011004a00140008051007a3c1405280390926007487a89df07e6319a01ec133092e1274272801d007e31aa01cc133000204bc16880a5058a000487a88af13bd00a60998011004a001400080b5021610bc7a8849d029a3c1404989c503e20504161803d00510096000813300f500765d5809d11ea039446d4005801a020400285ed0a8e3f947a3801d13aa273c01280eb01ad00960408fe51e8e00fa00ec081003a00ec01280050bda151c2f485bd0b5a3f942ba8039012a025c4f38089061e0bcc0da833b02ae029439782550b261ad41708a36811315d404485f4812f3f9401c809501020094002815301131bcc3018049143500e60298025000a020400e816100750076002803920da3f947a3813300a60314099811700390096006802501120204002803920da3f947a389df0076045c04c801d86ca11e400e8da7097a35ba012c00d0102035c04480050bda151c04c802502b902260408fe5001a28fa040c2b9012e06d404480811e8e2ab47f28ab700723ce45644089811204e2057c0af072e0e3c68440af9d1a0e7467840979e8e020415c82d110bd022615c808120da17b47f28f47156e255c28680990be204ec0ed8de905a211c442f81b5159102060298005057216ec7a38081009a025c00285750bda151c2f485bd0111025e184830703622542044c7630ce20b92040c2b90b763f947a382d101d206d45598081061606a447b40818bda00142a383f304d1017e0578403072e0e2c70c4005a0da3d1c002805f012e3d1c83680050162020404440b19e8e41b400282b9151d02067a38fe520da001404083f31e8e41b400284c508e2136c34f80b10572254a04dc47104f9025e15c8ac480bf17a42d5805f086214242f6408985722b3a02fc1b1000a41b47f28f4700be0ae4554405f80be020615c8ab480bf101415c88fb02562a3a002c00d000a017c8368a2f0bd216ac0cc8f4713b602047f28a11036a1eb404d803a800b02042f6854720da003405284c51442284452b847107da09f40f280048103017c8368fe51e8e2ad451d8bc107d60b14455405fa0da3f9402f800d1475017e006803900be3ce4052405f9e8e41b44ed805f036a23a44ed803b0e2e131c522405f880a00e40d880a5098a3ffc33c868303523c8401d40398bd216b483680dd051e017c040816702a228bc04481b1014a088c01c408980be17a42d680dd051e41b40a88a1100be17a42d680dd051e41b40b38151145e020431481b5014a040c510408180be17a406e85ab20da3f940408433178102062f485ad01ba0a3c7f2906d00be28ec07380e5124a06a4455405f9fca41b406e85e90b563d1c2f685ad051e017c06f8081028610d42f8819907f2025428680e3067e02240fd809682870ae451440818bd216b406e828f00be037c04082b9058a00ec0da811b1466013402940819e8e41b42f485ab01ba038c0cc8fe50996017c2d6828f03ce0ae405287b1010238da071c5250285037e02f85e90b5a037414780df02a206d407140df828e05442f485ad01ba0a3c7f28a3f014a106439780df0d86031a0a3c14702a30ae402f41478bd216b406e828f014a1314234840500be17a42de906d1e8e051c3c88446828f044c1dd830f053e360c0a1cd690675017e7f28f4700be05a40a1814701ce23dc47e815b02a223e20adcf470286017c0a380e701ca06d440441478286059c7a3814711e9050e0b481671fca3d1c0d8815b02862a8a0adc1b1035205a402f8fe51e8e039442a815b10b105a60b3805f20da3d1c55480e701ca23ec0d4885a82cf17a42d580dd0865017e2f485ad01ba0a3c2f685470b7a16ac8368fe51e8e276c4ef857500be066405289d10f62400202fc0dd028e017a0b0c04d02bb06d4052415b81ca3d1c0a881a910bd05462ba803880bf17a42d6828f20da) (ReplayFast.packedGroup 6 0x2ec046802d0525009600b8003057e3b648a3900300a63dec2ac84cd164a2cdc2628082803b1d8400e801704c5007e501855913e500763b08263001a000c163800700331bb40804017800e3cb4029800d0aa6156452b401580be0a6400f401385d60082004c003058a001c086800d0051000e0018052800f0b4c02b40038002002426b8003003a001c82380490076400c2d085470ba2276c4ea80d7007e03aa003c003006200bc035400380120a140018031004e0b642ad85bf000e06ac00680010ebe1a8c10081df03ba00dc45180f6800f0a140138031001a000479e8f3f1e66037407b84830cc61542001c003002a1eb2001c01700060b0c0068262800700940048015002e000c0069047008e14340ec84c7208e003400082630026001c2b381ff041a32d2009c00d000204dc8238263000e04d412f80130031005e8708034802b0024823800d00021684251806d0ba2016c55a8aa9002e11ac00580150d4a00aa02dc00900c216842d685d10946400c823800d0002016c1b18365006a005419380f30a1a0a3200ac0610946400c00680011e7a3bfc03280450c7a0df400a850d0231016e00480610b4216b47c585d1001a000400b8035051e016c032863d023e256c17b40658b4216b4147806505e5016e0008009208e29dc2d085d1064e193c02d900f0d16455a02dccdd0406383a01ac0010389005e00480610b42174400081c5001216842e885ad0946411c0068001002e403c2f8868b051e008402284c7015d005e00484a32006005c10482031b8e143402f4017801201b4251800d000233e4656846b03fe333400b80bf0029005e193807d19b9002601a80090002005c09b4047800203a416b8a76802f00240008ac9000200240238021002e01b4556867f153d011e00b85df00ae002400089de806b005c2ef8057001a0074019c0290075005e0188017001a00ba00bc017004e000416c80091501005e16980468013002400b800d005e00c200bc0090ab2000401a802705b216fc53d894707e6122412d8548801300042ef805700de00cc00484a100da41b406689db009a3d444ea400980de000400180170aba016c16b848b14fa262c004405b80de005c001855d0066000442d804d1ea203a2019c06f000200cc00180170aba0fcc02d807110b6019c063407180de00cc000801700b60fcc001855d05ae29f44c580c680b7043c02d4033800200cc233807108fa11ac7f28ab280e300cc2338001023611c47f28aa2806701bc03a8559000200cc08d8a75152e0fcc03840338ab20fe4037800100662a6453983f304be098c4a583050e6500ce2ac83f900de00041f7835900f201ec12f807100662acc58c86b680f729ec2788a7680f3000424d9147008a04fc745407580de177c02b85590002273406689d307e611f44e88071822a43cc35f406f8bbe015c2ac800121c200344ed801d00763d0c01c89d513a60d941d189d080db416c07e816280b711f442940178002005c42c4057808e4384029804905a2000415c805b10be015c002846710b60024033c4c30049016e02b82850051015e024800105720b2c02b805b228e2a0453b85c7098a29c42ac83f30d2629fa02dc00105720b2c53880570aba2a0453e804d1e8629da024c2cb0002016c15c8285019a411c53b8021098e015c2d085d114fa29c454090df0de6180c0248a7280b70ae4168828500020084014885905720b4400080050946411c42a84c7109e119c870885f00b6216a023c001057200d41688861050a00ba01cc4a1000900a60da8029000a00bc15c8075007201dc0528471058e01c201cc029000a00bc15c82c7004200e44778f350362026201cc1b5005e0b1c014800500da0ae403a80a507da00840b684c3007202cc0428047185e0f4461840478986137a017c1b5005e000418a8096805f014c0148005036a024c000802700f616ec05840298052128c0178f430a8e119c0108053008e0ae40528067147e1ec487080091475019e15c90e1081213042e7806714ae0fcc26d869d0d0a111c14d809a80cf173c260840903ce0d947a486870d52148c27780d6808f00a402990e1094612847a184670042000402389d3014a27544ef89db0982019a023c05321c23d0c0108001008e1ee45598ac9158a02240824047a1c200040238ab7156a02240044047a1c213042048001008e0fcc26d869d0d0a3d24554867f0239011e0008aad027a2b3a014c4670042000401482b905a601e40da809300de01dc56b83f3008e2b52037c495057200041698aaf00f219fc5504029836a0084017854700ea0294014807700de119c038c02108120252037c001013900a601780a50052151c23380a907e6024406b402988ce029424a8a3500f600a41ac8a26805f119c000802f0936125424c8995012e01c403780ad05722b5c058c55907e61e3c4ac40ad804200bc24d84950932119c04b809880530fcc01080290cf61a6c7ac4099946a00040378071097601b204bc0e1058e000416989cf0ab60084261846e805f0084000802f012e026416989cf0ab606d403b800101c2027621683ed024d026604b802f00ee01c40da8001004210242338acb15420fb425983a915a9025e010802f00ee1024233800105720b1c50b81b500de025603683ed09660ea406b409380020384565402f804200042518519005e))) (q (q (ReplayFast.packedGroup 5 0x72008c003058e0044004814f0af63cf400b402183ce15d44258e16803f079c2ba81230536385a00ec015000604d414e829b0055005600f800d0042007c00e8003058a0afc0008015026e269c094812d18d226cc823804310de023c029805d00e60fcc44e8e4e805732a41068dfc802b098c00f80150526007c131801500420a3c2d685a100420074131800f0aba14347a18053000204c404780a300e63dec1bb8040802b008400780530aba007c036801d0006000402a80f9028a03d402282c3019e143428081dd002a03c483f81090d150086007855f00060b1c00f82bf004200345a24021803e003400182c7001e007c01282bf163a16e4008801d000200ac02a80f500420a340ec8979002e018c02c804b1f89008600182bf058e004407a891501f2000402a879704ea0a2c5728175058626cc09889c70ade00840ac803c8057007c79e80010c5e005a012c003058e00443158003058e00441f58f330a8e0afc59c805307e60f34064826300c603b200fc01f0b5a16ac00e8113001e000c15f8007000200ac2e9819b004900ae000855f0b36062a00fc003058a001c01d8029000e000c00782c7057e28142ae8003057e001c162803b005602940298a03058e28144ff804d1e8627e200ec11300060b1c16282bf000e0354065801f052200ec090802f005a00c450289e313f2168482d8317003a0292018c0cb003e03541488018805b000c16280070076003c15f8025005a0574035402f81a605ca016c003058a001c01d82c7057e009403b806b0202020403f81a911dd00ae2d080d8804f00a403540258b7a17942e88005140627fc4f181e702a609c418b82a0803f032c372401784c6000c16380010eca018c055400f8006005c10281ff03f60a6400f800f00d23b5c729400f802e08140fd80030532007c14e81ff00023d7c3b08d8f00aa1b9400b820500063d7c0fd8299003e1d847bd8f5f002e08143b080bd001e022c0ff8003053a363c0cb81fb0532007c0f382c7000204a40c1814b228e014c73780ef0706175c1e78e5f20f2072200fc5f30a5637941228f54803b15ac4fb4017802e08440278761017e13646fc8003003e028416382c5000e09941238611003a00ec0a485ed114e183429e82f0803b003400e401f803a005c027809e803b005c02782630ec1005e00182c5057e001c00b8009003a00ec0359147200627e405284c5099638ea00ec017196e00043178009002e32dc001800101420c9c31e80a68033000c16280070065005e00182c7000e007400b8019002e003400182c7057e1d445a2401780060afc0038017003e005c10580030002009477f85f3064e) (ReplayFast.packedGroup 4 0xc003800b00d60b1401d800100120734043833b0036073c0f581a103520592008c00b00d6000407180088017001c00280a5001e000c162803b00120afc00080390942002c7f289f908e227ca002c00f00060b14003803b00120afc000849f0022001482390030b42280c4fc84af022216ac29781a30c1e3c042188d691a1a27fc2f885750882081c1068ca28023000c1628007004e00ea007c01900060afc0038a03000200240e681e300a61564007852503ea27fc0e782f101ae278c18b80fe801f001c00182bf058e2814162803b0ba2168439b400980060b14003800f007600a4004400f801a0026008800900020c9c77f850b001d004600182bf000e00444ff81e714060024187800f0a8e03fc06b4011800e000c15f82c7140a15740074009801e000c16382bf000e00240088a0500a2002400b80211e02007405f870900060afc00380111406005400f40218012000c15f80070022280c1638a05058a00ec00a81550172008c384906d004227fa011c003058e001c00482bf00222814836800900060afc0038011140600544ff81e70aea1cac04682070af23832008c011002e008c780802a802f00242bd80168023000c1638009057e003c5a28025163a0054000801101a200ac780833f1e7a1d94131806302bd00ae004801784c6)) (q (ReplayFast.packedGroup 2 0x241288001000a07340928fc5000d003e002800900022dc45ca400b8012000400290e10389001e5a2876515ca25e47218b42800b00540088003058e001c005806b000a0294162803b001e02040d4801311dd003e00480011f2a073c27e80070016040400280a5001e07341788515061e036c03b40158022) (ReplayFast.packedGroup 0 0x2800d00060b1c15f800f0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25210 : (runProg 6 (evenMask 217) (s25210,get4 s25210 0) p25210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h63 h64 h80 h84 h94 h100 h109 h114 h118 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u117 := (R u126 (R u118 (R u114 Z2803 114) 118) 126)
  have u120 := (R u126 (R u118 (R u114 Z2809 114) 118) 126)
  have u102 := (R u126 (R u118 (R u114 Z2815 114) 118) 126)
  have u86 := (R u126 (R u118 (R u114 Z2816 114) 118) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s25210 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4716 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z976 20),(R Z5348 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R Z5820 u109 109) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨Z3333,Z7581,Z3333,Z3333⟩⟩,⟨⟨(R Z294 u86 86),(R Z4842 u100 100),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u121 Z1279 121),(R Z5440 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2255,Z6762,Z2255,Z2255⟩,⟨Z3713,Z7789,Z3713,Z3713⟩⟩,⟨⟨Z484,Z4966,Z484,Z484⟩,⟨(R u62 Z1510 62),(R (R Z5594 u100 100) u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u114 Z2590 114),Z6869,(R u114 Z2590 114),(R u114 Z2590 114)⟩,(R Z4002 u100 100)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5250 u86 86) u100 100) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1822,(R (R Z5698 u100 100) u117 117),Z1822,Z1822⟩,⟨(R (R Z2876 u120 120) u127 127),Z7219,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4404⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4772 u86 86) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1073 u86 86) u117 117),(R Z5368 u102 102),(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨(R Z2159 u46 46),(R (R Z5869 u117 117) u120 120),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3427,Z7612,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z330 71),(R Z4864 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1367,(R Z5462 u102 102),Z1367,Z1367⟩,⟨Z2284,Z6804,Z2284,Z2284⟩,⟨Z3763,Z7828,Z3763,Z3763⟩⟩,⟨⟨Z523,(R Z5018 u120 120),Z523,Z523⟩,⟨Z1584,Z5618,Z1584,Z1584⟩,⟨Z2635,Z6890,Z2635,Z2635⟩,Z4102⟩,⟨⟨(R u80 Z790 80),(R (R Z5273 u86 86) u117 117),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1838,(R (R Z5725 u102 102) u109 109),Z1838,Z1838⟩,⟨(R u57 Z2945 57),Z7267,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4478 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4792,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),Z5388,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,Z6685,Z2198,Z2198⟩,⟨Z3581,Z7658,Z3581,Z3581⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4898 u117 117) u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u28 Z1400 28),(R (R Z5485 u109 109) u120 120),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2402,Z6824,Z2402,Z2402⟩,Z3833⟩,⟨⟨(R u80 Z573 80),(R (R Z5205 u86 86) u120 120),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u1 Z1672 1),(R (R Z5647 u117 117) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2663,Z6913,Z2663,Z2663⟩,Z4260⟩,⟨⟨(R u80 Z810 80),(R (R Z5303 u86 86) u117 117),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5756,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),Z7489,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4542 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4811,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1229 u84 84) u86 86),Z5418,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2239,Z6737,Z2239,Z2239⟩,⟨Z3645,Z7717,Z3645,Z3645⟩⟩,⟨⟨Z452,(R Z4940 u100 100),Z452,Z452⟩,⟨Z1447,Z5514,Z1447,Z1447⟩,⟨(R (R Z2479 u16 16) u64 64),Z6851,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3875⟩,⟨⟨Z631,(R (R Z5231 u86 86) u117 117),Z631,Z631⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5669 u100 100) u120 120),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2731,Z7046,Z2731,Z2731⟩,(R Z4322 u100 100)⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z5325,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u71 Z2019 71),(R Z5786 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u28 Z3081 28),Z7520,(R u28 Z3081 28),(R u28 Z3081 28)⟩,(R (R Z4640 u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4736,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 (R u20 Z984 20) 28),(R Z5353 u100 100),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u57 Z2095 57),(R Z5830 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3355,Z7585,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z317 7),(R Z4847 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1313,(R Z5445 u100 100),Z1313,Z1313⟩,⟨Z2259,Z6772,Z2259,Z2259⟩,⟨Z3722,Z7807,Z3722,Z3722⟩⟩,⟨⟨Z488,(R Z4979 u100 100),Z488,Z488⟩,⟨(R u62 Z1518 62),(R (R Z5600 u102 102) u109 109),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u118 (R u114 Z2598 114) 118),Z6875,(R u118 (R u114 Z2598 114) 118),(R u118 (R u114 Z2598 114) 118)⟩,(R Z4018 u109 109)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5256 u86 86) u100 100),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1826,(R (R Z5703 u100 100) u117 117),Z1826,Z1826⟩,⟨Z2888,Z7226,Z2888,Z2888⟩,(R Z4428 u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4776 u86 86) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,Z5373,Z1079,Z1079⟩,⟨Z2164,Z6045,Z2164,Z2164⟩,⟨Z3446,Z7616,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z335 7),Z4869,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1386,Z5468,Z1386,Z1386⟩,⟨(R Z2292 u100 100),Z6809,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3789,Z7833,Z3789,Z3789⟩⟩,⟨⟨Z540,(R Z5052 u117 117),Z540,Z540⟩,⟨(R Z1602 u127 127),(R Z5625 u109 109),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2645,Z6895,Z2645,Z2645⟩,(R Z4204 u86 86)⟩,⟨⟨(R u80 Z796 80),(R Z5278 u86 86),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1879,(R (R Z5730 u102 102) u109 109),Z1879,Z1879⟩,⟨(R u121 Z2955 121),Z7275,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4797,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5394 u109 109) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2213,Z6719,Z2213,Z2213⟩,⟨Z3591,Z7679,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z398 1),(R Z4922 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1404 28),(R Z5491 u120 120),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2423,Z6830,Z2423,Z2423⟩,Z3840⟩,⟨⟨(R u80 Z579 80),(R (R Z5210 u86 86) u100 100),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u65 Z1695 65),(R (R Z5654 u100 100) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2671,Z6966,Z2671,Z2671⟩,(R Z4272 u102 102)⟩,⟨⟨(R u65 Z845 65),(R (R Z5310 u86 86) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1986 7),(R Z5763 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7495,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4570⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4828,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R Z5423 u109 109),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨Z2243,Z6744,Z2243,Z2243⟩,⟨Z3653,Z7725,Z3653,Z3653⟩⟩,⟨⟨Z461,Z4947,Z461,Z461⟩,⟨(R Z1469 u61 61),(R Z5525 u100 100),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u80 Z2498 80),Z6856,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3879⟩,⟨⟨(R Z650 u109 109),(R (R Z5236 u86 86) u102 102),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1788,(R (R Z5676 u100 100) u117 117),Z1788,Z1788⟩,⟨(R (R Z2743 u54 54) u61 61),Z7100,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4334⟩,⟨⟨Z943,Z5333,Z943,Z943⟩,⟨Z2024,(R (R Z5793 u109 109) u120 120),Z2024,Z2024⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7548,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,(R Z4658 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4742,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 (R u20 Z990 20) 28),(R Z5358 u100 100),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R u121 Z2119 121),(R Z5843 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3382,Z7601,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z321 71),(R Z4852 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5450 u100 100) u117 117),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2269,Z6794,Z2269,Z2269⟩,⟨Z3738,Z7813,Z3738,Z3738⟩⟩,⟨⟨Z492,(R Z4987 u117 117),Z492,Z492⟩,⟨Z1554,Z5608,Z1554,Z1554⟩,⟨(R (R u114 Z2610 114) u122 122),Z6880,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z4030⟩,⟨⟨(R u71 Z742 71),(R (R Z5261 u86 86) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1830,(R Z5712 u102 102),Z1830,Z1830⟩,⟨(R (R Z2902 u54 54) u64 64),Z7247,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4452⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4782 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1090,(R Z5378 u117 117),Z1090,Z1090⟩,⟨(R (R Z2183 u110 110) u122 122),Z6089,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3519,Z7624,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z361 71),Z4874,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1391 u92 92),(R Z5473 u109 109),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2310,Z6813,Z2310,Z2310⟩,⟨Z3806,Z7844,Z3806,Z3806⟩⟩,⟨⟨Z545,(R Z5195 u86 86),Z545,Z545⟩,⟨Z1606,(R Z5630 u109 109),Z1606,Z1606⟩,⟨Z2649,Z6899,Z2649,Z2649⟩,(R (R Z4212 u86 86) u102 102)⟩,⟨⟨(R u80 Z800 80),(R (R Z5287 u86 86) u109 109),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5736 u102 102),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2962 121),Z7287,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4504 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4802 u102 102),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u71 Z1174 71),(R Z5400 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2221,Z6724,Z2221,Z2221⟩,⟨Z3611,Z7701,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z422 65),(R Z4927 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 (R u20 Z1408 20) 28),Z5501,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6834,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3860⟩,⟨⟨Z587,(R Z5215 u86 86),Z587,Z587⟩,⟨(R u65 Z1703 65),(R (R (R Z5659 u100 100) u102 102) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u20 Z2675 20),Z6987,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z4288⟩,⟨⟨(R u65 Z853 65),(R Z5316 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1995 7),(R Z5770 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),Z7500,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4602⟩⟩,⟨⟨⟨Z247,Z4833,Z247,Z247⟩,⟨(R u57 Z1248 57),(R Z5431 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2247,Z6753,Z2247,Z2247⟩,⟨Z3672,Z7729,Z3672,Z3672⟩⟩,⟨⟨Z473,Z4952,Z473,Z473⟩,⟨(R (R Z1495 u94 94) u125 125),Z5544,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2524 57),Z6860,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3883⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z5240 u86 86),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R Z1813 u100 100),(R (R Z5682 u100 100) u109 109),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2826,Z7156,Z2826,Z2826⟩,Z4350⟩,⟨⟨(R Z964 u84 84),Z5338,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2044,(R Z5799 u120 120),Z2044,Z2044⟩,⟨(R u63 Z3228 63),Z7562,(R u63 Z3228 63),(R u63 Z3228 63)⟩,Z4667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4749,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1041,(R Z5363 u102 102),Z1041,Z1041⟩,⟨Z2136,(R Z5848 u117 117),Z2136,Z2136⟩,⟨Z3388,Z7605,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z326 71),(R Z4857 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z1346 28),(R Z5457 u102 102),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2275,Z6800,Z2275,Z2275⟩,⟨Z3758,Z7824,Z3758,Z3758⟩⟩,⟨⟨Z514,(R (R Z4998 u100 100) u117 117),Z514,Z514⟩,⟨Z1574,(R Z5613 u117 117),Z1574,Z1574⟩,⟨Z2623,Z6885,Z2623,Z2623⟩,Z4072⟩,⟨⟨(R u71 Z749 71),(R (R Z5266 u86 86) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1834,(R (R Z5717 u102 102) u109 109),Z1834,Z1834⟩,⟨(R u57 Z2935 57),Z7263,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4470 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4788 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,Z5383,Z1129,Z1129⟩,⟨(R (R Z2188 u110 110) u122 122),Z6513,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3531,Z7628,Z3531,Z3531⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4881 u109 109),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z5479,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6817,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3828,Z7848,Z3828,Z3828⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z5200 u86 86) u109 109),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u80 Z1640 80),Z5636,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2659,Z6906,Z2659,Z2659⟩,(R Z4228 u86 86)⟩,⟨⟨(R u80 Z806 80),(R Z5293 u86 86),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1937,(R (R Z5748 u102 102) u117 117),Z1937,Z1937⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7328,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4526 u102 102)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4806,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z1193 20),Z5410,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2230,Z6730,Z2230,Z2230⟩,⟨Z3620,Z7708,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z430 65),(R Z4935 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 (R u20 Z1412 20) 28),(R Z5509 u100 100),(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨Z2459,Z6838,Z2459,Z2459⟩,Z3866⟩,⟨⟨Z609,(R Z5220 u86 86),Z609,Z609⟩,⟨Z1723,(R (R Z5664 u100 100) u109 109),Z1723,Z1723⟩,⟨(R u20 Z2685 20),Z7028,(R u20 Z2685 20),(R u20 Z2685 20)⟩,(R Z4304 u120 120)⟩,⟨⟨Z864,Z5320,Z864,Z864⟩,⟨(R u71 Z2012 71),(R Z5780 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3059 121),Z7515,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4624 u109 109)⟩⟩,⟨⟨⟨Z268,(R (R Z4838 u100 100) u102 102),Z268,Z268⟩,⟨(R u121 Z1271 121),(R Z5435 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2251,Z6758,Z2251,Z2251⟩,⟨Z3707,Z7772,Z3707,Z3707⟩⟩,⟨⟨Z480,Z4959,Z480,Z480⟩,⟨(R Z1499 u125 125),(R Z5589 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6865,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3988⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5245 u86 86),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1817,(R Z5688 u100 100),Z1817,Z1817⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7203,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4372⟩,⟨⟨Z969,Z5343,Z969,Z969⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z5812 u117 117),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7576,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,(R Z4700 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4724 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 (R u20 Z978 20) 28),(R Z5349 u120 120),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z2083,(R Z5821 u109 109),Z2083,Z2083⟩,⟨Z3335,Z7582,Z3335,Z3335⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4844 u100 100),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u121 Z1280 121),Z5441,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2256,Z6763,Z2256,Z2256⟩,⟨Z3716,Z7798,Z3716,Z3716⟩⟩,⟨⟨Z485,(R Z4975 u117 117),Z485,Z485⟩,⟨(R u62 Z1513 62),(R (R Z5595 u100 100) u120 120),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u118 (R u114 Z2592 114) 118),Z6870,(R u118 (R u114 Z2592 114) 118),(R u118 (R u114 Z2592 114) 118)⟩,(R Z4004 u100 100)⟩,⟨⟨(R u7 Z722 7),(R (R Z5251 u86 86) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1823,(R (R Z5699 u100 100) u120 120),Z1823,Z1823⟩,⟨(R (R Z2877 u117 117) u127 127),Z7223,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4773 u86 86) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1074 u86 86) u117 117),(R (R Z5369 u102 102) u117 117),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨Z2160,Z5977,Z2160,Z2160⟩,⟨Z3430,Z7613,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z331 71),(R Z4865 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1378,Z5464,Z1378,Z1378⟩,⟨Z2287,Z6805,Z2287,Z2287⟩,⟨Z3784,Z7830,Z3784,Z3784⟩⟩,⟨⟨Z526,Z5019,Z526,Z526⟩,⟨Z1585,Z5620,Z1585,Z1585⟩,⟨Z2637,Z6892,Z2637,Z2637⟩,Z4116⟩,⟨⟨(R u80 Z791 80),(R (R Z5274 u86 86) u120 120),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1839,(R (R Z5727 u102 102) u109 109),Z1839,Z1839⟩,⟨(R u57 Z2946 57),Z7268,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4480 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4794,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5390 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,Z6713,Z2207,Z2207⟩,⟨Z3585,Z7659,Z3585,Z3585⟩⟩,⟨⟨(R u71 Z370 71),(R Z4899 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1401 28),(R Z5486 u109 109),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u63 Z2404 63),Z6825,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3835⟩,⟨⟨Z574,(R Z5206 u86 86),Z574,Z574⟩,⟨(R u65 Z1689 65),(R Z5648 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2664,Z6920,Z2664,Z2664⟩,Z4264⟩,⟨⟨(R u1 Z828 1),(R (R Z5304 u86 86) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1977,(R Z5757 u117 117),Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z7490,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4544 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4813,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R Z5419 u100 100),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨Z2240,Z6739,Z2240,Z2240⟩,⟨Z3647,Z7719,Z3647,Z3647⟩⟩,⟨⟨Z453,(R Z4941 u102 102),Z453,Z453⟩,⟨Z1449,Z5516,Z1449,Z1449⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6852,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3876⟩,⟨⟨Z646,(R (R Z5232 u86 86) u120 120),Z646,Z646⟩,⟨Z1765,(R Z5670 u100 100),Z1765,Z1765⟩,⟨Z2735,Z7048,Z2735,Z2735⟩,(R Z4324 u100 100)⟩,⟨⟨Z917,Z5327,Z917,Z917⟩,⟨(R u71 Z2021 71),(R Z5789 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3092 u64 64),Z7535,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4642 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4739 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 (R u20 Z985 20) 28),(R Z5354 u100 100),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R u57 Z2102 57),(R (R (R Z5832 u109 109) u117 117) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3372,Z7586,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z318 71),(R Z4849 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1322,(R (R Z5446 u100 100) u109 109),Z1322,Z1322⟩,⟨Z2260,Z6774,Z2260,Z2260⟩,⟨Z3733,Z7808,Z3733,Z3733⟩⟩,⟨⟨Z489,(R Z4980 u102 102),Z489,Z489⟩,⟨(R u62 Z1519 62),(R Z5601 u102 102),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u118 (R u114 Z2599 114) 118),Z6876,(R u118 (R u114 Z2599 114) 118),(R u118 (R u114 Z2599 114) 118)⟩,(R Z4020 u109 109)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5258 u86 86) u102 102),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1827,(R (R Z5705 u100 100) u120 120),Z1827,Z1827⟩,⟨Z2897,Z7227,Z2897,Z2897⟩,(R Z4440 u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4779 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R Z5374 u109 109),Z1082,Z1082⟩,⟨Z2166,Z6057,Z2166,Z2166⟩,⟨Z3454,Z7621,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z337 7),Z4871,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1388 u92 92),(R Z5469 u117 117),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2293 u100 100),Z6810,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3801,Z7834,Z3801,Z3801⟩⟩,⟨⟨Z541,(R Z5054 u120 120),Z541,Z541⟩,⟨(R Z1603 u127 127),(R Z5627 u109 109),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2646,Z6896,Z2646,Z2646⟩,(R (R Z4206 u86 86) u100 100)⟩,⟨⟨(R u80 Z797 80),(R (R Z5282 u86 86) u120 120),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1893,(R Z5733 u102 102),Z1893,Z1893⟩,⟨(R u121 Z2956 121),Z7278,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4488 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4799,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5395 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2217,Z6720,Z2217,Z2217⟩,⟨Z3593,Z7683,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z415 65),(R Z4923 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 (R u20 Z1405 20) 28),Z5492,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6831,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3854⟩,⟨⟨Z581,(R (R Z5211 u86 86) u102 102),Z581,Z581⟩,⟨(R u65 Z1698 65),(R (R (R Z5655 u100 100) u102 102) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2672,Z6967,Z2672,Z2672⟩,Z4280⟩,⟨⟨(R u65 Z847 65),Z5313,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1987 7),(R (R Z5764 u109 109) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3032 57),Z7496,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4578 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4829,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,Z5424,Z1235,Z1235⟩,⟨Z2244,Z6745,Z2244,Z2244⟩,⟨Z3654,Z7726,Z3654,Z3654⟩⟩,⟨⟨Z469,(R Z4948 u117 117),Z469,Z469⟩,⟨(R Z1470 u61 61),(R (R Z5528 u100 100) u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6857,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3880⟩,⟨⟨(R Z651 u109 109),(R Z5237 u86 86),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1791,(R (R Z5677 u100 100) u120 120),Z1791,Z1791⟩,⟨(R (R Z2744 u54 54) u61 61),Z7102,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4340 u109 109)⟩,⟨⟨Z956,Z5335,Z956,Z956⟩,⟨Z2030,(R Z5794 u109 109),Z2030,Z2030⟩,⟨(R (R Z3121 u92 92) u122 122),Z7553,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩,(R Z4660 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4743 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R (R Z5359 u100 100) u117 117),Z1023,Z1023⟩,⟨(R u121 Z2123 121),(R Z5844 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3384,Z7602,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z322 71),(R Z4854 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5451 u100 100) u120 120),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2271,Z6795,Z2271,Z2271⟩,⟨Z3739,Z7817,Z3739,Z3739⟩⟩,⟨⟨Z493,(R Z4988 u120 120),Z493,Z493⟩,⟨(R u63 Z1557 63),(R Z5609 u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2613,Z6881,Z2613,Z2613⟩,(R Z4038 u120 120)⟩,⟨⟨(R u71 Z745 71),(R (R Z5263 u86 86) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1831,(R (R Z5713 u102 102) u117 117),Z1831,Z1831⟩,⟨(R Z2903 u64 64),Z7258,(R Z2903 u64 64),(R Z2903 u64 64)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4784,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1098 u54 54),(R Z5379 u120 120),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6093,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3522,Z7625,Z3522,Z3522⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4876 u109 109),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1392 u92 92),Z5474,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2313,Z6814,Z2313,Z2313⟩,⟨Z3823,Z7845,Z3823,Z3823⟩⟩,⟨⟨Z546,(R (R Z5196 u86 86) u100 100),Z546,Z546⟩,⟨(R u28 Z1607 28),Z5633,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2651,Z6900,Z2651,Z2651⟩,(R (R Z4222 u86 86) u109 109)⟩,⟨⟨(R u80 Z801 80),(R (R (R Z5288 u86 86) u109 109) u117 117),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1925,(R (R Z5743 u102 102) u117 117),Z1925,Z1925⟩,⟨(R u121 Z2963 121),Z7288,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4508 u100 100)⟩⟩,⟨⟨⟨Z163,Z4803,Z163,Z163⟩,⟨(R u71 Z1175 71),Z5401,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2222,Z6725,Z2222,Z2222⟩,⟨Z3613,Z7703,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z424 65),(R Z4930 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 (R u20 Z1409 20) 28),(R (R Z5503 u117 117) u120 120),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R Z2452 u127 127),Z6835,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3861⟩,⟨⟨(R u80 Z590 80),(R Z5217 u86 86),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u65 Z1704 65),(R (R (R Z5660 u100 100) u102 102) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u20 Z2676 20),Z6988,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z4294⟩,⟨⟨(R u65 Z854 65),Z5317,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1996 7),(R Z5771 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3047 121),Z7508,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4610 u120 120)⟩⟩,⟨⟨⟨Z263,(R Z4834 u117 117),Z263,Z263⟩,⟨(R u121 Z1265 121),(R Z5432 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2248,Z6755,Z2248,Z2248⟩,⟨Z3675,Z7730,Z3675,Z3675⟩⟩,⟨⟨Z476,Z4953,Z476,Z476⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5582 u117 117),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u57 Z2525 57),Z6861,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3884⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z5242 u86 86),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R Z1814 u100 100),(R (R (R Z5683 u100 100) u109 109) u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2827 63),Z7179,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4352⟩,⟨⟨(R Z966 u84 84),(R Z5340 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2047,Z5800,Z2047,Z2047⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7563,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4768 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,(R Z5364 u102 102),Z1044,Z1044⟩,⟨Z2145,(R Z5850 u120 120),Z2145,Z2145⟩,⟨Z3390,Z7607,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z327 71),Z4859,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 Z1347 28),(R Z5459 u102 102),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2278,Z6801,Z2278,Z2278⟩,⟨Z3759,Z7825,Z3759,Z3759⟩⟩,⟨⟨Z515,(R Z5000 u100 100),Z515,Z515⟩,⟨Z1580,(R Z5614 u120 120),Z1580,Z1580⟩,⟨Z2625,Z6887,Z2625,Z2625⟩,(R Z4074 u100 100)⟩,⟨⟨(R u71 Z751 71),(R (R Z5269 u86 86) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1835,(R Z5718 u102 102),Z1835,Z1835⟩,⟨(R u57 Z2936 57),Z7264,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4472 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4789,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),Z5385,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,Z6525,Z2189,Z2189⟩,⟨Z3534,Z7630,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z366 71),(R Z4885 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1397 28),(R Z5481 u109 109),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6818,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3829,Z7851,Z3829,Z3829⟩⟩,⟨⟨(R u28 Z560 28),(R Z5201 u86 86),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5643 u117 117),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2660,Z6909,Z2660,Z2660⟩,(R (R Z4242 u86 86) u120 120)⟩,⟨⟨(R u80 Z807 80),(R (R Z5294 u86 86) u117 117),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5750 u102 102) u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7349,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4528 u102 102)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4808,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u20 Z1195 20),(R (R Z5412 u117 117) u120 120),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2236,Z6731,Z2236,Z2236⟩,⟨Z3632,Z7713,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z431 65),Z4937,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1413 28),Z5511,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6848,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3868⟩,⟨⟨Z620,(R Z5222 u86 86),Z620,Z620⟩,⟨(R Z1735 u50 50),(R Z5665 u100 100),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u20 Z2686 20),Z7033,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z4308⟩,⟨⟨(R u20 Z875 20),Z5322,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u71 Z2013 71),Z5781,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3060 121),Z7517,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4634 u109 109) u117 117)⟩⟩,⟨⟨⟨Z269,(R Z4839 u100 100),Z269,Z269⟩,⟨(R u121 Z1274 121),Z5436,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2252,Z6759,Z2252,Z2252⟩,⟨Z3708,Z7777,Z3708,Z3708⟩⟩,⟨⟨Z481,Z4961,Z481,Z481⟩,⟨(R u62 Z1504 62),(R (R Z5590 u100 100) u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u121 Z2547 121),Z6866,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3990⟩,⟨⟨Z705,(R (R (R Z5247 u86 86) u100 100) u102 102),Z705,Z705⟩,⟨Z1819,(R (R Z5689 u100 100) u117 117),Z1819,Z1819⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7204,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4374 u100 100)⟩,⟨⟨(R u28 (R u20 Z972 20) 28),(R Z5344 u109 109),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5814 u120 120),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3319,Z7577,Z3319,Z3319⟩,Z4704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4734 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 (R u20 Z979 20) 28),Z5350,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R u57 Z2086 57),(R (R Z5828 u109 109) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3337,Z7583,Z3337,Z3337⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4845 u100 100) u117 117),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1288,(R (R Z5443 u100 100) u102 102),Z1288,Z1288⟩,⟨Z2257,Z6766,Z2257,Z2257⟩,⟨Z3719,Z7799,Z3719,Z3719⟩⟩,⟨⟨Z486,(R Z4976 u120 120),Z486,Z486⟩,⟨(R u62 Z1515 62),(R Z5596 u100 100),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u118 (R u114 Z2593 114) 118),Z6872,(R u118 (R u114 Z2593 114) 118),(R u118 (R u114 Z2593 114) 118)⟩,Z4014⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5254 u86 86) u100 100) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1824,(R Z5700 u100 100),Z1824,Z1824⟩,⟨Z2884,Z7224,Z2884,Z2884⟩,Z4416⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4774 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,(R (R Z5370 u102 102) u120 120),Z1077,Z1077⟩,⟨(R Z2161 u46 46),Z5985,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3443,Z7614,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z332 71),Z4866,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1379,(R Z5465 u109 109),Z1379,Z1379⟩,⟨(R Z2289 u100 100),Z6806,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3786,Z7831,Z3786,Z3786⟩⟩,⟨⟨Z529,Z5024,Z529,Z529⟩,⟨Z1600,(R Z5622 u120 120),Z1600,Z1600⟩,⟨Z2638,Z6893,Z2638,Z2638⟩,(R Z4192 u86 86)⟩,⟨⟨(R u80 Z794 80),(R Z5275 u86 86),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1843,(R (R (R Z5728 u102 102) u109 109) u117 117),Z1843,Z1843⟩,⟨(R u57 Z2947 57),Z7273,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4482 u100 100) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4795 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5392 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2210,Z6717,Z2210,Z2210⟩,⟨Z3586,Z7662,Z3586,Z3586⟩⟩,⟨⟨(R u1 Z389 1),(R Z4901 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 (R u20 Z1402 20) 28),Z5489,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨(R u63 Z2407 63),Z6827,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3837⟩,⟨⟨Z576,(R Z5208 u86 86),Z576,Z576⟩,⟨(R u65 Z1692 65),(R Z5650 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z6955,Z2665,Z2665⟩,(R Z4266 u100 100)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5307 u86 86) u117 117) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1981 7),Z5759,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7492,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4558 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4824,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),Z5421,(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨Z2241,Z6741,Z2241,Z2241⟩,⟨Z3649,Z7723,Z3649,Z3649⟩⟩,⟨⟨Z456,Z4942,Z456,Z456⟩,⟨Z1458,Z5519,Z1458,Z1458⟩,⟨(R u80 Z2487 80),Z6854,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3877⟩,⟨⟨(R Z647 u109 109),(R Z5233 u86 86),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1773,(R (R Z5672 u100 100) u109 109),Z1773,Z1773⟩,⟨(R (R Z2740 u54 54) u61 61),Z7049,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4330⟩,⟨⟨(R u20 Z921 20),(R Z5328 u100 100),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u71 Z2022 71),(R Z5791 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3105,Z7537,Z3105,Z3105⟩,(R Z4644 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4740 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 (R u20 Z987 20) 28),(R (R Z5355 u100 100) u109 109),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R u121 Z2112 121),(R (R Z5833 u109 109) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3373,Z7587,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z319 71),(R Z4850 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5447 u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2261,Z6775,Z2261,Z2261⟩,⟨Z3735,Z7809,Z3735,Z3735⟩⟩,⟨⟨Z490,Z4981,Z490,Z490⟩,⟨(R u62 Z1520 62),(R Z5603 u102 102),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u114 Z2602 114),Z6878,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z4022⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5259 u86 86) u102 102),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1828,(R (R Z5709 u102 102) u109 109),Z1828,Z1828⟩,⟨(R (R Z2899 u54 54) u64 64),Z7244,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4442⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4780 u86 86) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1084,Z5375,Z1084,Z1084⟩,⟨Z2171,Z6065,Z2171,Z2171⟩,⟨Z3458,Z7622,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z338 7),(R Z4872 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1389 u92 92),(R Z5470 u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2294 u100 100),Z6811,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3803,Z7838,Z3803,Z3803⟩⟩,⟨⟨Z543,(R Z5193 u86 86),Z543,Z543⟩,⟨(R Z1604 u127 127),(R (R Z5628 u109 109) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2647,Z6897,Z2647,Z2647⟩,(R (R Z4208 u86 86) u100 100)⟩,⟨⟨(R u80 Z798 80),(R Z5283 u86 86),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5734 u102 102) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2957 121),Z7283,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4800,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),Z5398,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2219,Z6722,Z2219,Z2219⟩,⟨Z3609,Z7697,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z418 65),(R Z4924 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1406 28),(R Z5499 u117 117),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2449 u109 109),Z6832,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3858⟩,⟨⟨(R u80 Z583 80),(R Z5212 u86 86),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u65 Z1700 65),(R (R Z5656 u100 100) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u20 Z2673 20),Z6976,(R u20 Z2673 20),(R u20 Z2673 20)⟩,(R Z4284 u109 109)⟩,⟨⟨(R u65 Z849 65),Z5314,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1990 7),(R (R Z5765 u109 109) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),Z7498,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4594⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4830 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1239 57),Z5426,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2245,Z6746,Z2245,Z2245⟩,⟨Z3670,Z7727,Z3670,Z3670⟩⟩,⟨⟨Z470,(R Z4949 u120 120),Z470,Z470⟩,⟨Z1484,(R (R Z5529 u100 100) u120 120),Z1484,Z1484⟩,⟨Z2507,Z6858,Z2507,Z2507⟩,Z3881⟩,⟨⟨Z652,(R Z5238 u86 86),Z652,Z652⟩,⟨Z1803,(R Z5678 u100 100),Z1803,Z1803⟩,⟨(R Z2745 u61 61),Z7119,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4342⟩,⟨⟨Z958,(R Z5336 u117 117),Z958,Z958⟩,⟨Z2041,Z5797,Z2041,Z2041⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7557,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,(R Z4662 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4746,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,(R (R Z5360 u100 100) u120 120),Z1032,Z1032⟩,⟨(R u121 Z2125 121),Z5845,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3385,Z7603,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4855 u102 102) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1341,(R Z5452 u100 100),Z1341,Z1341⟩,⟨Z2272,Z6798,Z2272,Z2272⟩,⟨Z3755,Z7822,Z3755,Z3755⟩⟩,⟨⟨Z497,Z4989,Z497,Z497⟩,⟨(R u63 Z1560 63),Z5610,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2619,Z6883,Z2619,Z2619⟩,Z4044⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5264 u86 86) u102 102) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1832,(R (R Z5714 u102 102) u120 120),Z1832,Z1832⟩,⟨(R (R Z2904 u54 54) u64 64),Z7261,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4458 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4786,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1100 u54 54),Z5380,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R Z2186 u122 122),Z6281,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3527,Z7626,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4879 u109 109) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,Z5476,Z1393,Z1393⟩,⟨(R (R Z2316 u46 46) u61 61),Z6815,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3826,Z7846,Z3826,Z3826⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z5197 u86 86) u102 102),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1611 28),(R Z5634 u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2655,Z6903,Z2655,Z2655⟩,(R (R Z4224 u86 86) u109 109)⟩,⟨⟨(R u80 Z803 80),(R (R (R Z5289 u86 86) u109 109) u120 120),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1928,(R (R Z5744 u102 102) u120 120),Z1928,Z1928⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7290,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4522 u102 102) u109 109)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4804,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1182,(R Z5408 u117 117),Z1182,Z1182⟩,⟨Z2223,Z6726,Z2223,Z2223⟩,⟨Z3614,Z7705,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4933 u86 86) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1410 28),(R Z5504 u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6836,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3862⟩,⟨⟨(R Z596 u92 92),(R (R Z5218 u86 86) u117 117),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1706,(R (R Z5661 u100 100) u102 102),Z1706,Z1706⟩,⟨Z2683,Z6990,Z2683,Z2683⟩,(R Z4300 u117 117)⟩,⟨⟨(R u65 Z856 65),Z5318,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2007 71),Z5772,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3048 121),Z7511,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4616⟩⟩,⟨⟨⟨Z265,(R Z4835 u120 120),Z265,Z265⟩,⟨(R u121 Z1268 121),Z5433,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2249,Z6756,Z2249,Z2249⟩,⟨Z3677,Z7732,Z3677,Z3677⟩⟩,⟨⟨Z478,Z4956,Z478,Z478⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5587 u100 100) u102 102),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6863,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3885⟩,⟨⟨(R u80 Z679 80),(R (R Z5243 u86 86) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1815 u100 100),(R (R (R Z5684 u100 100) u109 109) u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2830 63),Z7185,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4358 u120 120)⟩,⟨⟨(R Z967 u84 84),(R Z5341 u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2049,(R Z5807 u117 117),Z2049,Z2049⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7564,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R Z4696 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4769 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u86 86),(R (R Z5365 u102 102) u109 109),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2151,(R Z5864 u117 117),Z2151,Z2151⟩,⟨Z3415,Z7608,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z328 71),Z4861,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 Z1349 28),(R (R Z5460 u102 102) u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2280,Z6802,Z2280,Z2280⟩,⟨Z3760,Z7826,Z3760,Z3760⟩⟩,⟨⟨Z517,(R Z5010 u102 102),Z517,Z517⟩,⟨Z1581,Z5615,Z1581,Z1581⟩,⟨Z2632,Z6888,Z2632,Z2632⟩,(R Z4076 u100 100)⟩,⟨⟨(R u80 Z787 80),(R Z5270 u86 86),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1836,(R (R Z5721 u102 102) u117 117),Z1836,Z1836⟩,⟨(R u57 Z2939 57),Z7265,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4790,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),(R Z5386 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2190,Z6529,Z2190,Z2190⟩,⟨Z3570,Z7632,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z367 71),(R Z4886 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1398 28),(R Z5483 u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2321 u61 61),Z6820,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3830⟩,⟨⟨(R u28 Z562 28),(R Z5203 u86 86),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1659,(R Z5644 u120 120),Z1659,Z1659⟩,⟨Z2661,Z6911,Z2661,Z2661⟩,(R (R Z4244 u86 86) u120 120)⟩,⟨⟨(R u80 Z808 80),(R (R Z5295 u86 86) u120 120),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5753 u109 109),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3018,Z7366,Z3018,Z3018⟩,(R (R Z4538 u102 102) u117 117)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z4809 u117 117),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1197,(R Z5413 u117 117),Z1197,Z1197⟩,⟨Z2237,Z6734,Z2237,Z2237⟩,⟨Z3642,Z7714,Z3642,Z3642⟩⟩,⟨⟨Z440,Z4938,Z440,Z440⟩,⟨(R u28 (R u20 Z1414 20) 28),Z5512,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6849,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3873⟩,⟨⟨Z621,(R (R Z5223 u86 86) u100 100),Z621,Z621⟩,⟨(R u114 Z1746 114),(R Z5667 u100 100),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u114 Z2694 114),Z7036,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z4316⟩,⟨⟨(R u114 Z899 114),(R Z5323 u117 117),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u71 Z2016 71),(R (R Z5783 u117 117) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3069 u127 127),Z7518,(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨Z270,(R Z4840 u100 100),Z270,Z270⟩,⟨(R u121 Z1276 121),Z5438,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,Z6760,Z2253,Z2253⟩,⟨Z3710,Z7778,Z3710,Z3710⟩⟩,⟨⟨Z482,(R Z4963 u120 120),Z482,Z482⟩,⟨(R u62 Z1507 62),(R Z5591 u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u121 Z2548 121),Z6867,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3994⟩,⟨⟨(R u7 Z716 7),(R (R Z5248 u86 86) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,(R (R Z5690 u100 100) u120 120),Z1820,Z1820⟩,⟨(R (R Z2874 u117 117) u120 120),Z7206,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4376 u100 100)⟩,⟨⟨(R u20 Z973 20),Z5345,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z5818 u109 109),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨Z3323,Z7579,Z3323,Z3323⟩,(R (R Z4712 u117 117) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 (R u20 Z981 20) 28),(R (R Z5352 u100 100) u102 102),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R u57 Z2089 57),(R (R Z5829 u109 109) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3341,Z7584,Z3341,Z3341⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4846 u100 100) u120 120),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u28 Z1300 28),(R Z5444 u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2258,Z6770,Z2258,Z2258⟩,⟨Z3721,Z7801,Z3721,Z3721⟩⟩,⟨⟨Z487,Z4977,Z487,Z487⟩,⟨(R u62 Z1516 62),(R Z5599 u102 102),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u114 Z2596 114),Z6874,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z4016⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5255 u86 86) u100 100) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1825,(R (R (R Z5702 u100 100) u117 117) u120 120),Z1825,Z1825⟩,⟨Z2885,Z7225,Z2885,Z2885⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4775 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1078,(R Z5371 u102 102),Z1078,Z1078⟩,⟨(R Z2162 u46 46),Z6021,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3445,Z7615,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z333 71),(R Z4868 u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1384,Z5466,Z1384,Z1384⟩,⟨(R Z2290 u100 100),Z6807,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3787,Z7832,Z3787,Z3787⟩⟩,⟨⟨Z535,Z5049,Z535,Z535⟩,⟨(R Z1601 u127 127),Z5623,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2643,Z6894,Z2643,Z2643⟩,(R Z4200 u86 86)⟩,⟨⟨(R u80 Z795 80),(R (R Z5277 u86 86) u109 109),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1871,(R (R (R Z5729 u102 102) u109 109) u120 120),Z1871,Z1871⟩,⟨(R (R u57 Z2948 57) u61 61),Z7274,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4484 u100 100) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4796 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5393 u109 109) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2212,Z6718,Z2212,Z2212⟩,⟨Z3589,Z7668,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z392 1),(R Z4921 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 (R u20 Z1403 20) 28),(R Z5490 u117 117),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨(R u63 Z2413 63),Z6828,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3839⟩,⟨⟨(R u80 Z577 80),(R Z5209 u86 86),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u65 Z1694 65),(R (R Z5653 u100 100) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,Z6957,Z2666,Z2666⟩,(R Z4268 u100 100)⟩,⟨⟨(R u65 Z843 65),(R (R Z5308 u86 86) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1984 7),(R Z5761 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7494,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4562⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4826 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5422,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2242,Z6743,Z2242,Z2242⟩,⟨Z3651,Z7724,Z3651,Z3651⟩⟩,⟨⟨Z459,Z4945,Z459,Z459⟩,⟨Z1461,(R Z5522 u100 100),Z1461,Z1461⟩,⟨(R u80 Z2489 80),Z6855,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3878⟩,⟨⟨(R Z649 u109 109),(R (R Z5235 u86 86) u100 100),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1787,(R Z5673 u100 100),Z1787,Z1787⟩,⟨(R (R Z2741 u54 54) u61 61),Z7084,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4332⟩,⟨⟨(R u20 Z926 20),Z5331,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2023 71),(R (R Z5792 u109 109) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7547,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 (R u20 Z988 20) 28),(R Z5356 u100 100),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R u121 Z2117 121),(R (R Z5835 u109 109) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3375,Z7598,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4851 u102 102) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5449 u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2262,Z6793,Z2262,Z2262⟩,⟨Z3737,Z7810,Z3737,Z3737⟩⟩,⟨⟨Z491,Z4986,Z491,Z491⟩,⟨Z1553,(R Z5606 u102 102),Z1553,Z1553⟩,⟨(R u118 (R u114 Z2605 114) 118),Z6879,(R u118 (R u114 Z2605 114) 118),(R u118 (R u114 Z2605 114) 118)⟩,Z4024⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z5260 u86 86) u102 102) u109 109),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1829,(R Z5710 u102 102),Z1829,Z1829⟩,⟨(R (R Z2900 u54 54) u64 64),Z7246,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4781 u86 86) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,Z5377,Z1088,Z1088⟩,⟨Z2177,Z6081,Z2177,Z2177⟩,⟨Z3505,Z7623,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z344 7),(R Z4873 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1390 u92 92),Z5471,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2306,Z6812,Z2306,Z2306⟩,⟨Z3805,Z7843,Z3805,Z3805⟩⟩,⟨⟨Z544,(R Z5194 u86 86),Z544,Z544⟩,⟨(R Z1605 u127 127),(R (R Z5629 u109 109) u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2648,Z6898,Z2648,Z2648⟩,(R (R Z4210 u86 86) u102 102)⟩,⟨⟨(R u80 Z799 80),(R (R Z5285 u86 86) u109 109),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5735 u102 102) u120 120),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2961 121),Z7284,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4500 u100 100) u117 117)⟩⟩,⟨⟨⟨Z141,(R Z4801 u100 100),Z141,Z141⟩,⟨(R u71 Z1172 71),(R Z5399 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2220,Z6723,Z2220,Z2220⟩,⟨Z3610,Z7700,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4925 u86 86) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1407 28),(R Z5500 u120 120),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6833,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3859⟩,⟨⟨(R u80 Z585 80),(R (R Z5214 u86 86) u109 109),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u65 Z1701 65),(R (R Z5658 u100 100) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2674,Z6978,Z2674,Z2674⟩,Z4286⟩,⟨⟨(R u65 Z851 65),(R Z5315 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),(R Z5766 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),Z7499,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4596⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4831,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1242 57),Z5429,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2246,Z6751,Z2246,Z2246⟩,⟨Z3671,Z7728,Z3671,Z3671⟩⟩,⟨⟨Z472,Z4950,Z472,Z472⟩,⟨Z1487,(R Z5530 u100 100),Z1487,Z1487⟩,⟨(R u57 Z2518 57),Z6859,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3882⟩,⟨⟨Z657,(R (R Z5239 u86 86) u109 109),Z657,Z657⟩,⟨Z1805,(R (R Z5680 u100 100) u109 109),Z1805,Z1805⟩,⟨Z2825,Z7154,Z2825,Z2825⟩,Z4344⟩,⟨⟨Z961,(R Z5337 u120 120),Z961,Z961⟩,⟨Z2042,(R Z5798 u117 117),Z2042,Z2042⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7558,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,Z4665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4748 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1038,(R Z5361 u100 100),Z1038,Z1038⟩,⟨(R Z2131 u109 109),(R (R Z5847 u117 117) u120 120),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3386,Z7604,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4856 u102 102) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z1342 28),(R Z5454 u102 102),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2274,Z6799,Z2274,Z2274⟩,⟨Z3756,Z7823,Z3756,Z3756⟩⟩,⟨⟨Z503,(R Z4993 u100 100),Z503,Z503⟩,⟨(R u63 Z1566 63),Z5612,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2620,Z6884,Z2620,Z2620⟩,Z4064⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5265 u86 86) u102 102) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1833,(R Z5715 u102 102),Z1833,Z1833⟩,⟨(R u57 Z2933 57),Z7262,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4464⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4787 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1102 u54 54),(R Z5382 u109 109),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6357,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3528,Z7627,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4880 u109 109) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1395 28),(R Z5478 u120 120),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6816,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3827,Z7847,Z3827,Z3827⟩⟩,⟨⟨(R u28 Z554 28),(R Z5198 u86 86),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5635 u120 120),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2656,Z6905,Z2656,Z2656⟩,(R Z4226 u86 86)⟩,⟨⟨(R u80 Z804 80),(R (R Z5290 u86 86) u109 109),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1931,(R (R (R Z5747 u102 102) u117 117) u120 120),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7327,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4524 u102 102) u109 109)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4805 u109 109),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u20 Z1189 20),(R Z5409 u120 120),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2224,Z6729,Z2224,Z2224⟩,⟨Z3615,Z7707,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4934 u86 86) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 (R u20 Z1411 20) 28),(R Z5506 u120 120),(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨Z2454,Z6837,Z2454,Z2454⟩,Z3863⟩,⟨⟨Z599,(R (R Z5219 u86 86) u120 120),Z599,Z599⟩,⟨Z1712,(R Z5663 u100 100),Z1712,Z1712⟩,⟨(R u20 Z2684 20),Z7007,(R u20 Z2684 20),(R u20 Z2684 20)⟩,(R Z4302 u120 120)⟩,⟨⟨Z859,(R Z5319 u109 109),Z859,Z859⟩,⟨(R u71 Z2010 71),(R Z5779 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3058 121),Z7514,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4622 u109 109)⟩⟩,⟨⟨⟨Z267,Z4836,Z267,Z267⟩,⟨(R u121 Z1270 121),Z5434,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2250,Z6757,Z2250,Z2250⟩,⟨Z3691,Z7769,Z3691,Z3691⟩⟩,⟨⟨Z479,Z4957,Z479,Z479⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5588 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6864,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3966⟩,⟨⟨(R u80 Z689 80),(R (R Z5244 u86 86) u120 120),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1816 u100 100),(R (R Z5685 u100 100) u109 109),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u63 Z2836 63),Z7202,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4364⟩,⟨⟨(R Z968 u84 84),Z5342,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2053,(R (R Z5811 u117 117) u120 120),Z2053,Z2053⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7567,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R Z4698 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4771 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1072 u86 86) u117 117),(R Z5366 u102 102),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R Z2157 u46 46),(R Z5866 u120 120),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3425,Z7609,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z329 71),Z4863,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,(R (R Z5461 u102 102) u120 120),Z1358,Z1358⟩,⟨Z2281,Z6803,Z2281,Z2281⟩,⟨Z3762,Z7827,Z3762,Z3762⟩⟩,⟨⟨Z518,Z5016,Z518,Z518⟩,⟨Z1582,(R Z5617 u109 109),Z1582,Z1582⟩,⟨Z2634,Z6889,Z2634,Z2634⟩,Z4096⟩,⟨⟨(R u80 Z788 80),(R Z5272 u86 86),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1837,(R (R Z5722 u102 102) u120 120),Z1837,Z1837⟩,⟨(R u57 Z2940 57),Z7266,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4791 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5387 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,Z6677,Z2194,Z2194⟩,⟨Z3575,Z7639,Z3575,Z3575⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4887,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u28 (R u20 Z1399 20) 28),(R (R Z5484 u109 109) u117 117),(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨Z2401,Z6822,Z2401,Z2401⟩,Z3831⟩,⟨⟨(R u28 Z566 28),(R (R Z5204 u86 86) u117 117),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u1 Z1663 1),Z5645,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,Z6912,Z2662,Z2662⟩,(R Z4248 u86 86)⟩,⟨⟨(R u80 Z809 80),(R Z5296 u86 86),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5754,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7367,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4540 u102 102) u117 117)⟩⟩,⟨⟨⟨Z194,(R Z4810 u120 120),Z194,Z194⟩,⟨(R u20 Z1200 20),(R Z5415 u120 120),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2238,Z6735,Z2238,Z2238⟩,⟨Z3644,Z7716,Z3644,Z3644⟩⟩,⟨⟨Z450,Z4939,Z450,Z450⟩,⟨(R u28 Z1417 28),(R Z5513 u109 109),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6850,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3874⟩,⟨⟨Z628,(R Z5228 u86 86),Z628,Z628⟩,⟨(R u114 Z1758 114),(R (R Z5668 u100 100) u117 117),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7044,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z4320⟩,⟨⟨(R u114 Z910 114),(R Z5324 u120 120),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u71 Z2018 71),(R Z5784 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,Z7519,Z3071,Z3071⟩,(R (R Z4638 u109 109) u120 120)⟩⟩,⟨⟨⟨Z271,(R (R Z4841 u100 100) u109 109),Z271,Z271⟩,⟨(R u121 Z1277 121),(R Z5439 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,Z6761,Z2254,Z2254⟩,⟨Z3712,Z7780,Z3712,Z3712⟩⟩,⟨⟨Z483,Z4964,Z483,Z483⟩,⟨(R u62 Z1509 62),(R Z5593 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u114 Z2589 114),Z6868,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z4000⟩,⟨⟨(R u7 Z719 7),(R (R Z5249 u86 86) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1821,(R Z5691 u100 100),Z1821,Z1821⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7216,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z4396⟩,⟨⟨(R u28 (R u20 Z975 20) 28),Z5347,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5819 u109 109) u117 117),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3326,Z7580,Z3326,Z3326⟩,(R Z4713 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25210 ok25210)
