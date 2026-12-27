import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s41397 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490121) (lf 6125039693076896153626) (lf 90117)) (node (lf 15235113123) (lf 1026937269984591896) (lf 15235113123) (lf 15235113123)) (node (lf 55530505183301) (lf 8265123228703135580212) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134604257418382426148) (lf 936836691678330912) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1155211) (lf 3482023) (lf 7305766427282834440228) (lf 1155211)) (node (lf 11879653543) (lf 123155772080156) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 8412670162993851039802) (lf 1679437) (lf 1679437)) (node (lf 62129856929895) (lf 1071944679626637320) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10134659219) (lf 918828891312324652) (lf 8191237178713918963774) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 131952670539816) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1080987069898670224) (lf 131956831289446) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986798647) (lf 7453160222693544607756) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590957989897410068490) (lf 954857684640038936) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 8043699245025388494892) (lf 1531963) (lf 1531963)) (node (lf 122060489244874) (lf 8855464092651374805076) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178785) (lf 8781370836397368541204) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204359) (lf 3473749) (lf 7453376403172240179226) (lf 1204359)) (node (lf 95119098552453) (lf 1144034160575987736) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172895966150788) (lf 116560447045686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400242012120989734) (lf 936857582399258694) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 8191147093527231856678) (lf 7527046280383705464964)) (node (lf 8633913991695816810634) (lf 8043735265026314502172) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 936861435992506508) (lf 14227767368) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507192058031) (lf 792726996127137800) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 83418980732527781374738436) (lf 15033491552) (lf 8781650087062056714310) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 8265105207707556298792) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 1026937269984591944) (lf 14698569875) (lf 14698569875)) (node (lf 17114710206) (lf 7674566187574735667212) (lf 17114710206) (lf 17114710206))) (node (node (lf 1279038238836817932) (lf 1080962874132037656) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 102816351084699) (lf 8634085127377715462188) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364418591) (lf 9371981935014948159574) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522857) (lf 8781505944386189901844) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2483134469) (lf 3277151) (lf 8191210140623480274976) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 8264898035527627112476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 963883583311200390) (lf 8855355989767643299894) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1974501) (lf 792714901499052040) (lf 1974501) (lf 1974501))) (node (node (lf 1433745) (lf 100064618266648) (lf 7010555475006696325162) (lf 1433745)) (node (lf 11611234469) (lf 94569274638376) (lf 11611234469) (lf 11611234469)) (node (lf 14027448519) (lf 139651667968076) (lf 14027448519) (lf 14027448519)) (node (lf 62129722499121) (lf 1071961172301299720) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 47830836387863) (lf 756690501989793816) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187605) (lf 8486313016404165951532) (lf 3557187605) (lf 3557187605)) (node (lf 52232641372183) (lf 1035951066443415624) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260681) (lf 7674728317161321299980) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 1026922976333217816) (lf 2080595991) (lf 2080595991)) (node (lf 11732696719070564040734) (lf 112162266251316) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1144037465621446862) (lf 9371999954911015813216) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3424565) (lf 7231844335302459260950) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1630343) (lf 3457383) (lf 8781650066171335786528) (lf 1630343)) (node (lf 8486322024707362447494) (lf 8412526031313100505116) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 99740291179273090748661770) (lf 126456320278586) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857656139978) (lf 936831191234035720) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 3288604689) (lf 131950455947288) (lf 7453340386469849055280) (lf 3288604689)) (node (lf 4228243495) (lf 819747495990444072) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 123159932829786) (lf 62127843418185) (lf 62127843418185)) (node (lf 1007667) (lf 6051198665889813790732) (lf 1007667) (lf 1007667))) (node (node (lf 18143619768329) (lf 819747494782369816) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841255) (lf 116559775957036) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101255893) (lf 8486457149184428113996) (lf 15101255893) (lf 15101255893)) (node (lf 3195157) (lf 6125012668180596998164) (lf 3195157) (lf 3195157))) (node (node (lf 123156108116112) (lf 117653516124184) (lf 123156108116112) (lf 123156108116112)) (node (lf 97322144410151951708749891) (lf 1053941275965325364) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7181492323) (lf 720657312494387220) (lf 7181492323) (lf 7181492323)) (node (lf 3244351) (lf 7453250300183650320406) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 155659) (lf 3260747) (lf 7305631313796454940698) (lf 155659)) (node (lf 29140078370853) (lf 1144030862041055256) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681079912863791333380) (lf 8855419039062914973748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789637) (lf 909817292937314340) (lf 15369789637) (lf 15369789637))) (node (node (lf 1155085) (lf 3473779) (lf 7453367401470543560740) (lf 1155085)) (node (lf 32438747504683) (lf 131951865233436) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388872717) (lf 8486484160886587736122) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324327) (lf 855774093314916360) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10403111059) (lf 1026919680415924276) (lf 8191246185913173721150) (lf 10403111059)) (node (lf 97318524526761) (lf 963862685005971496) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107603027) (lf 139654083887216) (lf 6107603027) (lf 6107603027)) (node (lf 1007707) (lf 6272586616372495335436) (lf 1007707) (lf 1007707))) (node (node (lf 120409073868947) (lf 1026915279751708696) (lf 120409073868947) (lf 120409073868947)) (node (lf 11585104751532957909034) (lf 8412670155297269645356) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 999919527894007962) (lf 9371981933915436531796) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293473) (lf 7453232284685629177876) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1335435) (lf 3408215) (lf 8781587012478017601562) (lf 1335435)) (node (lf 125905692565637) (lf 1035953265466703896) (lf 125905692565637) (lf 125905692565637)) (node (lf 56629748359235) (lf 125356540198966) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040911047) (lf 720652908340805640) (lf 16040911047) (lf 16040911047))) (node (node (lf 253969) (lf 3408255) (lf 8781505954281794551846) (lf 253969)) (node (lf 26941055131685) (lf 9371900838335818137628) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 15301640264) (lf 1695823) (lf 1695823)) (node (lf 140203773485263) (lf 855780690384781320) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117110136283283) (lf 15436144742) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282405043) (lf 8486511172588747358248) (lf 12282405043) (lf 12282405043)) (node (lf 1531287650685304900) (lf 1008923970718318664) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3162371) (lf 7453232280287582666764) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 954863182198259736) (lf 86322065875085) (lf 86322065875085)) (node (lf 1532061) (lf 8855464070661142249516) (lf 1532061) (lf 1532061)) (node (lf 105785658223678075989245982) (lf 8486529214475047567450) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260715) (lf 8191237155624174780436) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 7674728328156437577760) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 7527046286976412385308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466157489704943750) (lf 8412724203990356328502) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131956832239784) (lf 909808493555515400) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 1433735) (lf 1138712) (lf 8781505956480817807402) (lf 1433735)) (node (lf 97318390243469) (lf 8486276985408123666472) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 125358553464916) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792527724592) (lf 999906875724562440) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 84023517438318590189256710) (lf 10469212184) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170901) (lf 819749695013699628) (lf 12148170901) (lf 12148170901)) (node (lf 12618104422856248573974) (lf 1035953265466703944) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3195149) (lf 8191264172823892541452) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 13690830872) (lf 6375596055) (lf 6375596055)) (node (lf 140200551866543) (lf 123157382692916) (lf 140200551866543) (lf 140200551866543)) (node (lf 193520556818512) (lf 9371999957110039068772) (lf 193520556818512) (lf 193520556818512)) (node (lf 3178809) (lf 8191075027137100775446) (lf 3178809) (lf 3178809)))) (node (node (node (lf 40133852274697) (lf 3441003) (lf 7674593222366639472676) (lf 40133852274697)) (node (lf 2751782949) (lf 100066027552796) (lf 2751782949) (lf 2751782949)) (node (lf 120410416455883) (lf 918836583665827898) (lf 120410416455883) (lf 120410416455883)) (node (lf 1071985919098699946) (lf 765696601867108360) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879456909) (lf 85771235688476) (lf 7674728336952530599984) (lf 11879456909)) (node (lf 11879702695) (lf 8264979106917989695528) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 131956025983066) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 111830139851395718072385586) (lf 7010429357724455305228) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797333) (lf 918826688060915736) (lf 2214797333) (lf 2214797333)) (node (lf 104465887019174) (lf 125355869110316) (lf 104465887019174) (lf 104465887019174)) (node (lf 15034138836) (lf 8486511192379956658252) (lf 15034138836) (lf 15034138836)) (node (lf 3227927) (lf 7305604288900155785236) (lf 3227927) (lf 3227927))) (node (node (lf 1335331) (lf 128649974579224) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 8855355988668131672116) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 720658412006014998) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 7674638250666331865110) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3490125) (lf 6493992588950267789338) (lf 548883)) (node (lf 88253503491431971867082756) (lf 1035945568885194776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377247941) (lf 8486529193584326639668) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909249589412) (lf 855777395541000234) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 7674755351953225105444) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 963856087936204828) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12249124497688531386380) (lf 8634085135074296856634) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 110621361578709332567638062) (lf 936838887815544840) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161240211) (lf 1053944576715079738) (lf 8781587032269226901566) (lf 14161240211)) (node (lf 132503030833297) (lf 1053934678895558696) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430150867) (lf 1008918473160097864) (lf 14430150867) (lf 14430150867)) (node (lf 2089087) (lf 7453178237092054122508) (lf 2089087) (lf 2089087))) (node (node (lf 8043618171440365453450) (lf 819754091852234776) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325099) (lf 9371909854331165917228) (lf 12819325099) (lf 12819325099)) (node (lf 69825498701915) (lf 8412697199984778100822) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309861) (lf 7674611227969055965204) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597603) (lf 3359067) (lf 8781388857392947822624) (lf 1597603)) (node (lf 8412490009117514285188) (lf 1053968763756265496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630687883331) (lf 139650191573046) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143526567) (lf 882782497342062600) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385035) (lf 3539327) (lf 7453376409769309945894) (lf 385035)) (node (lf 59926403964941) (lf 8412724189696705167388) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449747535) (lf 17046683720) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762366017742) (lf 936845484885409800) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 810733704834072708) (lf 112159514787912) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550856883) (lf 8634112146776456478760) (lf 12550856883) (lf 12550856883)) (node (lf 14295916741) (lf 1144031961552699464) (lf 14295916741) (lf 14295916741)) (node (lf 3252619) (lf 7453250294686092181516) (lf 3252619) (lf 3252619))) (node (node (lf 10805813397) (lf 1035927976698888216) (lf 10805813397) (lf 10805813397)) (node (lf 102266662387868) (lf 100067638165556) (lf 102266662387868) (lf 102266662387868)) (node (lf 140202833862863) (lf 9371999951612480929882) (lf 140202833862863) (lf 140202833862863)) (node (lf 3457325) (lf 7674755343157132083220) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3391845) (lf 7674737335355692335136) (lf 13221666949)) (node (lf 127005338443943) (lf 8633850931400998748188) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120437257) (lf 8855464076158700388406) (lf 44535120437257) (lf 44535120437257)) (node (lf 58830516477995) (lf 738672804676943880) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187857) (lf 116557292929048) (lf 7453376411968333201450) (lf 1187857)) (node (lf 1433647) (lf 98967321215016) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 139652204838996) (lf 16040845519) (lf 16040845519)) (node (lf 16174948529) (lf 936859778536783880) (lf 16174948529) (lf 16174948529))) (node (node (lf 118209782145171) (lf 963856087935844376) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 102266124582956) (lf 1499191) (lf 1499191)) (node (lf 14967038151) (lf 1053968763756265544) (lf 14967038151) (lf 14967038151)) (node (lf 3162383) (lf 5903633724897170210836) (lf 3162383) (lf 3162383))) (node (node (lf 53328528777233) (lf 15033171992) (lf 53328528777233) (lf 53328528777233)) (node (lf 139650796044462) (lf 131953475846196) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101321425) (lf 111058526748680) (lf 15101321425) (lf 15101321425)) (node (lf 3359035) (lf 7010501420816051503126) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605864921497911300) (lf 3260783) (lf 7674611236765148987428) (lf 79791760605864921497911300)) (node (lf 2751782921) (lf 7822257242551085383708) (lf 2751782921) (lf 2751782921)) (node (lf 129207314784459) (lf 1035930175722291258) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742765) (lf 747685501624123400) (lf 7315742765) (lf 7315742765))) (node (node (lf 14027202705) (lf 11275427880) (lf 7674737344151785357360) (lf 14027202705)) (node (lf 12819226795) (lf 112161460944936) (lf 12819226795) (lf 12819226795)) (node (lf 132505178595533) (lf 128657893703776) (lf 132505178595533) (lf 132505178595533)) (node (lf 15168323762) (lf 7674512144379207122956) (lf 15168323762) (lf 15168323762))) (node (node (lf 32437673631771) (lf 1035920280117379096) (lf 32437673631771) (lf 32437673631771)) (node (lf 3691421737) (lf 139649520484396) (lf 3691421737) (lf 3691421737)) (node (lf 50033349713947) (lf 9371972922318135263308) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162395) (lf 6051252713483388846100) (lf 3162395) (lf 3162395))) (node (node (lf 11208532131) (lf 963882476215304216) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 9371900851529957670964) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 909811795379175450) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 8781505945485701529622) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 7453250302382673575962) (lf 1138821)) (node (lf 88255274414894044227608580) (lf 1008926169741606936) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1026937276964839618) (lf 8633913996089433210934) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 65427854647335) (lf 909831586588475454) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 112710479093893) (lf 3391869) (lf 7231916401692590342182) (lf 112710479093893)) (node (lf 102816082649251) (lf 1080949679992668188) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724082829) (lf 9371972912422530613306) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735787) (lf 891803990382395400) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46731190542357) (lf 14228185172) (lf 7674755370644922777670) (lf 46731190542357)) (node (lf 8855234388183685070992) (lf 8265096200508301541416) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698602707) (lf 1080976068271767624) (lf 14698602707) (lf 14698602707)) (node (lf 14093884496544902529086) (lf 7010483400919983849484) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18143888236557) (lf 954862082686615576) (lf 18143888236557) (lf 18143888236557)) (node (lf 12550758555) (lf 8855419034664868462636) (lf 12550758555) (lf 12550758555)) (node (lf 69825498701903) (lf 8855446079352376918102) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260711) (lf 7674638249566820237332) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 8781415878990712094752) (lf 1409359877)) (node (lf 1368103) (lf 6346436651858344083484) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 1053942375476953142) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892581) (lf 693635708220506120) (lf 1892581) (lf 1892581))) (node (node (lf 647215) (lf 92361661284363) (lf 8191264187117543702566) (lf 647215)) (node (lf 11068532857727317475340) (lf 8855464061865049227292) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989319) (lf 123158993305676) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762097385646) (lf 891817184522125320) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7822230220957683957892) (lf 1144034160575987719) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824083) (lf 7896017206044386557996) (lf 12550824083) (lf 12550824083)) (node (lf 117112082825364) (lf 1053962166686400584) (lf 117112082825364) (lf 117112082825364)) (node (lf 3482023) (lf 7674638245168773726220) (lf 3482023) (lf 3482023))) (node (node (lf 2214846491) (lf 102259413696536) (lf 2214846491) (lf 2214846491)) (node (lf 11732412989545260630046) (lf 7822257255745224917044) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 140202699579599) (lf 8855464099248444571744) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244337) (lf 7453178242589612261398) (lf 3244337) (lf 3244337)))) (node (node (node (lf 319495) (lf 3539301) (lf 8191264183819008819232) (lf 319495)) (node (lf 127005875364007) (lf 98966515908636) (lf 127005875364007) (lf 127005875364007)) (node (lf 1477224663142137864) (lf 117660227125306) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 131407411962059) (lf 855766396733407240) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957261) (lf 125353386082328) (lf 8191264189316566958122) (lf 5435957261)) (node (lf 7449485359) (lf 8264952085320225423400) (lf 7449485359) (lf 7449485359)) (node (lf 53331750412361) (lf 126458199326806) (lf 53331750412361) (lf 53331750412361)) (node (lf 974947) (lf 1071971067906097160) (lf 974947) (lf 974947))) (node (node (lf 117659959222406) (lf 1053928081825431576) (lf 117659959222406) (lf 117659959222406)) (node (lf 3691307031) (lf 8855274919476792344620) (lf 3691307031) (lf 3691307031)) (node (lf 122609976631447) (lf 1144042956669141064) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293455) (lf 7453160227091591118868) (lf 3293455) (lf 3293455))) (node (node (lf 10625756950164884652048) (lf 16107044888) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4765294659) (lf 963869282075738164) (lf 4765294659) (lf 4765294659)) (node (lf 123709957996704) (lf 738667312957390860) (lf 123709957996704) (lf 123709957996704)) (node (lf 3506491) (lf 7231871356900223533078) (lf 3506491) (lf 3506491)))) (node (node (node (lf 106507) (lf 3375473) (lf 7453277329477995986980) (lf 106507)) (node (lf 3288670217) (lf 112160655638556) (lf 3288670217) (lf 3288670217)) (node (lf 8634004080183119200394) (lf 8412634134196832010298) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315693645) (lf 891800691847462920) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812111379) (lf 1026913083346157608) (lf 8781587024572645507120) (lf 1812111379)) (node (lf 16040583343) (lf 123156577386536) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353681) (lf 128658162139236) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523800679) (lf 6051207673089068548108) (lf 8523800679) (lf 8523800679))) (node (node (lf 85231410240267290920763402) (lf 837764092583575576) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1405152774043533336) (lf 1053936877918814252) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 122610245066955) (lf 9372026965513663807564) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 7231844334202947633172) (lf 3293467) (lf 3293467))) (node (node (lf 11476983971) (lf 1080976068271767576) (lf 11476983971) (lf 11476983971)) (node (lf 55530236715075) (lf 8486466143189543338036) (lf 55530236715075) (lf 55530236715075)) (node (lf 1876069) (lf 891800695001890848) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 7453376400973216923670) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 6272613645666841002010) (lf 155653)) (node (lf 8338730055520019054755) (lf 1035944469373550616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 8412697181293080428596) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604253569890156580) (lf 999887086058979360) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1269899) (lf 3506545) (lf 7453340379872779288612) (lf 1269899)) (node (lf 11879653541) (lf 125354795368476) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921925) (lf 9371900854828492554298) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574827) (lf 747687700647411720) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10403094675) (lf 12080701492) (lf 8781532989073698357310) (lf 10403094675)) (node (lf 91882494582086001678942224) (lf 139649252048936) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080987069898653840) (lf 139653412798566) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7986667575) (lf 7674521151578461880332) (lf 7986667575) (lf 7986667575))) (node (node (lf 102814874558611) (lf 963864884028997656) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576115755) (lf 8412634126500250615852) (lf 34638576115755) (lf 34638576115755)) (node (lf 122060489244826) (lf 9371972926716181774420) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211553) (lf 6493992585651732906004) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335431) (lf 3490133) (lf 8781541976481743814682) (lf 1335431)) (node (lf 125905692598437) (lf 1053965465221333016) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276964839556) (lf 117659958689846) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040911075) (lf 999913474338046032) (lf 16040911075) (lf 16040911075))) (node (node (lf 7527046286980976582794) (lf 3539325) (lf 7231979452087373643814) (lf 7527046286980976582794)) (node (lf 8633913990596238000266) (lf 8412670146501176623132) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114362968260748) (lf 14362001480) (lf 114362968260748) (lf 114362968260748)) (node (lf 140203907735759) (lf 882798990016725000) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 83418980840614172431630340) (lf 15033171979) (lf 8191291228506517274698) (lf 83418980840614172431630340)) (node (lf 3691421747) (lf 8486466136592473571368) (lf 3691421747) (lf 3691421747)) (node (lf 8043744303020015894674) (lf 1053958868151468104) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114579134) (lf 7010501415318493364236) (lf 17114579134) (lf 17114579134))) (node (node (lf 1279039888305586188) (lf 1144013269854748696) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 855786745484361882) (lf 8855446056262632734764) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 105784551419033653416149022) (lf 9372026971011221946454) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162411) (lf 7305793440084505690132) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 8781505950983259668512) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 8412471988117571960860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035941177349128326) (lf 7896161326730020814902) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175112361) (lf 855765297221763080) (lf 16175112361) (lf 16175112361))) (node (node (lf 1695889) (lf 100064886702104) (lf 7453277332776530870314) (lf 1695889)) (node (lf 95119232770189) (lf 7822194198753371848744) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 117661971955796) (lf 14966989007) (lf 14966989007)) (node (lf 1657386792662171728) (lf 891820483057057800) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 47832447000599) (lf 774704900767711256) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557072917) (lf 8633886968994110799916) (lf 3557072917) (lf 3557072917)) (node (lf 12618104422856248672326) (lf 1053965465221333064) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293449) (lf 7453376395475658784780) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 1053944574500093976) (lf 4228112411) (lf 4228112411)) (node (lf 96114251522628260181950494) (lf 116560312827956) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1144036915530088654) (lf 9372026976508780085344) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3473717) (lf 7305631311597431685142) (lf 3473717) (lf 3473717)))) (node (node (node (lf 22541666164741) (lf 3506535) (lf 6494001601647080685604) (lf 22541666164741)) (node (lf 8486322024707295297670) (lf 8486313007608072929308) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385855918090) (lf 128655343566906) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 130857656139946) (lf 999881586956746760) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5436088337) (lf 139647037456408) (lf 8191210149419573297200) (lf 5436088337)) (node (lf 7449468967) (lf 8412535045109425029160) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 125358956118106) (lf 62128917192781) (lf 62128917192781)) (node (lf 811091) (lf 6124985642184786214924) (lf 811091) (lf 811091))) (node (node (lf 2214797335) (lf 837761893560287256) (lf 2214797335) (lf 2214797335)) (node (lf 105015642841239) (lf 117659287601196) (lf 105015642841239) (lf 105015642841239)) (node (lf 1761493) (lf 8634031101774372962380) (lf 1761493) (lf 1761493)) (node (lf 3227925) (lf 6272586620770541846548) (lf 3227925) (lf 3227925))) (node (node (lf 15033704604) (lf 123151745351704) (lf 15033704604) (lf 15033704604)) (node (lf 13356277955) (lf 1080962874132201524) (lf 13356277955) (lf 13356277955)) (node (lf 6913024067) (lf 738671711003901972) (lf 6913024067) (lf 6913024067)) (node (lf 3277119) (lf 7010555464011580047382) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286731) (lf 3342667) (lf 7453205266386399789082) (lf 286731)) (node (lf 55528357437477) (lf 981902372551442456) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111747289283) (lf 8412724202890844700724) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789605) (lf 936838890701586468) (lf 15369789605) (lf 15369789605))) (node (node (lf 42334217805837) (lf 3506547) (lf 7674728330355460833316) (lf 42334217805837)) (node (lf 58827831877675) (lf 139648446742556) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928820162573) (lf 8634058113476532584506) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438324303) (lf 882795691481792520) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013723795) (lf 12214919222) (lf 7674755366246876266558) (lf 12013723795)) (node (lf 132503030849709) (lf 1008898681950765096) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933443) (lf 954875276826345544) (lf 5704933443) (lf 5704933443)) (node (lf 1007675) (lf 7010456379322219577356) (lf 1007675) (lf 1007675))) (node (node (lf 837755303000948874) (lf 1035922479140667416) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 11585104751532957909018) (lf 8486457131592242069548) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 8855491114249139077204) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 6494019607249497178132) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3424599) (lf 6125057710773940551712) (lf 1597579)) (node (lf 125906229436549) (lf 1053967664244621336) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630151028807) (lf 126456051843126) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911015) (lf 738667307118723080) (lf 16040911015) (lf 16040911015))) (node (node (lf 385041) (lf 3441023) (lf 7305793449980110340134) (lf 385041)) (node (lf 26941055131661) (lf 8412697168098940895260) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 15435874376) (lf 5436465227) (lf 5436465227)) (node (lf 140203773485231) (lf 882802288551657480) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525670533) (lf 15435874315) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550840499) (lf 8855446054063609479208) (lf 12550840499) (lf 12550840499)) (node (lf 1531287650685304852) (lf 1026938369496236104) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3187075) (lf 7010528436916257636364) (lf 3187075) (lf 3187075))) (node (node (lf 10537361557) (lf 981884780365135896) (lf 10537361557) (lf 10537361557)) (node (lf 1482925) (lf 9371972904725949218860) (lf 1482925) (lf 1482925)) (node (lf 123710025195735) (lf 8855464095949909688410) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309867) (lf 7453376399873705295892) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 8191237162221244547104) (lf 11074117765)) (node (lf 96218610196643) (lf 7822194192156302082076) (lf 96218610196643) (lf 96218610196643)) (node (lf 44535120453701) (lf 8634085132875273601078) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 936830091722391560) (lf 1925227) (lf 1925227))) (node (node (lf 1695879) (lf 9060286488) (lf 7305793452179133595690) (lf 1695879)) (node (lf 11879686285) (lf 8633850937998068514856) (lf 11879686285) (lf 11879686285)) (node (lf 16040714443) (lf 126458065109076) (lf 16040714443) (lf 16040714443)) (node (lf 16175194321) (lf 909835981346619400) (lf 16175194321) (lf 16175194321))) (node (node (lf 84023517546404981246148614) (lf 85766739034136) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 99517816152213) (lf 7822239236948668891180) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967038163) (lf 1053967664244621384) (lf 14967038163) (lf 14967038163)) (node (lf 3244301) (lf 8781559983183671934988) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 14227767320) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833775) (lf 125356405981236) (lf 140200551833775) (lf 140200551833775)) (node (lf 193520556818464) (lf 9372026978707803340900) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211577) (lf 6125057705276382412822) (lf 3211577) (lf 3211577)))) (node (node (node (lf 40134926082057) (lf 3457387) (lf 7010528450110397169700) (lf 40134926082057)) (node (lf 22542605918217) (lf 7822239228152575868956) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206509478091) (lf 954865381221662778) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584194667) (lf 792718200033984520) (lf 7584194667) (lf 7584194667))) (node (node (lf 14026940557) (lf 954848892238331932) (lf 8191237171017337569328) (lf 14026940557)) (node (lf 12819243183) (lf 8633913988392851816488) (lf 12819243183) (lf 12819243183)) (node (lf 101553901283135817486237712) (lf 139652607492186) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859795) (lf 7231790286609372577804) (lf 1859795) (lf 1859795))) (node (node (lf 1677893641) (lf 963862685005709336) (lf 1677893641) (lf 1677893641)) (node (lf 104465887019158) (lf 126455380754476) (lf 104465887019158) (lf 104465887019158)) (node (lf 1794139) (lf 8486529206778466173004) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 7453178241490100633620) (lf 3277079) (lf 3277079))) (node (node (lf 2617548835) (lf 131948912115736) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 8412670159695316156468) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 738672810515529750) (lf 15369789603) (lf 15369789603)) (node (lf 3457347) (lf 7231979443291280621590) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 7453223280784909303834) (lf 548899)) (node (lf 88255274414894044227608610) (lf 1053959967663112216) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 117111747289221) (lf 8634103146174271488052) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 909820591069544490) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787525) (lf 3187075) (lf 8191264186018032074788) (lf 112709673787525)) (node (lf 90068884532267569981440010) (lf 1026906483658915868) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249124496039062568972) (lf 8486529196882861523002) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 110621361578709332299202606) (lf 999889283538255880) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7748434236364146507923) (lf 1105992) (lf 8191246189211708604484) (lf 7748434236364146507923)) (node (lf 132503030800529) (lf 1080956277062434856) (lf 132503030800529) (lf 132503030800529)) (node (lf 14698586323) (lf 1026932871938015304) (lf 14698586323) (lf 14698586323)) (node (lf 69826975227999) (lf 7674539165976971395084) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 981886983751221386) (lf 837768490630152216) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819325083) (lf 8412697176895033917484) (lf 12819325083) (lf 12819325083)) (node (lf 53332690001999) (lf 8855419057754612645974) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162407) (lf 8781415872393642328084) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7453232291282698944544) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 1080990361923141656) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687948871) (lf 918834384642572342) (lf 56630687948871) (lf 56630687948871)) (node (lf 127008828350631) (lf 909804095508938760) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385031) (lf 9060286475) (lf 7674737338654227218470) (lf 385031)) (node (lf 26941055082509) (lf 8486511165991677591580) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 116561923440716) (lf 5302214727) (lf 5302214727)) (node (lf 9372026984762366017710) (lf 999895880608120840) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 954848892909928580) (lf 119856096297032) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388643) (lf 98967589650476) (lf 12282388643) (lf 12282388643)) (node (lf 14295916693) (lf 1008926169741606984) (lf 14295916693) (lf 14295916693)) (node (lf 3293443) (lf 7674611223571009454092) (lf 3293443) (lf 3293443))) (node (node (lf 10805813389) (lf 1080963973643681816) (lf 10805813389) (lf 10805813389)) (node (lf 1564735) (lf 819754093060210740) (lf 1564735) (lf 1564735)) (node (lf 122610245099727) (lf 9372026973210245202010) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522861) (lf 8191264177221939052564) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221798021) (lf 3424613) (lf 8191246169420499304480) (lf 13221798021)) (node (lf 127005875314855) (lf 8855211860285916020764) (lf 127005875314855) (lf 127005875314855)) (node (lf 1477224663142154308) (lf 12482838586) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 109412288176133265261609034) (lf 747680004065902600) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1140957193) (lf 116557561364504) (lf 7674737340853250474026) (lf 1140957193)) (node (lf 3288719403) (lf 7822230227550390878248) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 119861129461846) (lf 1712209) (lf 1712209)) (node (lf 132507124760752) (lf 999910174259494920) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 100065692762246) (lf 981870486713761816) (lf 100065692762246) (lf 100065692762246)) (node (lf 3691405351) (lf 7527109346167288709164) (lf 3691405351) (lf 3691405351)) (node (lf 14967038103) (lf 1080990361923141704) (lf 14967038103) (lf 14967038103)) (node (lf 3211535) (lf 6272568606372032331796) (lf 3211535) (lf 3211535))) (node (node (lf 53328528744465) (lf 15301640216) (lf 53328528744465) (lf 53328528744465)) (node (lf 139650796011694) (lf 139650057355316) (lf 139650796011694) (lf 139650796011694)) (node (lf 15101321377) (lf 111058929401864) (lf 15101321377) (lf 15101321377)) (node (lf 3391803) (lf 7453223278585886048278) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79791760605869319544422404) (lf 3285391) (lf 7010555471708161441828) (lf 79791760605869319544422404)) (node (lf 3288670245) (lf 8043618171436002656284) (lf 3288670245) (lf 3288670245)) (node (lf 129207314800843) (lf 1053944574500208698) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194661) (lf 792721498568917000) (lf 7584194661) (lf 7584194661))) (node (node (lf 936845490254913676) (lf 92368037019688) (lf 7674755358550294872112) (lf 936845490254913676)) (node (lf 16040452267) (lf 116559507521576) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353741) (lf 131956428636256) (lf 132506252353741) (lf 132506252353741)) (node (lf 958565) (lf 8191020978444014092300) (lf 958565) (lf 958565))) (node (node (lf 50031738724379) (lf 1053934678895296536) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691421721) (lf 918828887084433452) (lf 3691421721) (lf 3691421721)) (node (lf 12765696389844703002698) (lf 8634112166567665778764) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195163) (lf 6272613642368306118676) (lf 3195163) (lf 3195163))) (node (node (lf 11476967587) (lf 1008918473160097816) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 8043744285419708792884) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 738678308073668640) (lf 15772442819) (lf 15772442819)) (node (lf 3227975) (lf 7305793441184017317910) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 7453277323980437848090) (lf 1204357)) (node (lf 99517145063587) (lf 1026940568519524376) (lf 99517145063587) (lf 99517145063587)) (node (lf 954875284410613892) (lf 9371783759039157452854) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13208400242012121219142) (lf 936853183950094398) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 112711552835717) (lf 3416479) (lf 7305703377987562766374) (lf 112711552835717)) (node (lf 129205167022243) (lf 8412634117704157593628) (lf 129205167022243) (lf 129205167022243)) (node (lf 112713566560397) (lf 8634112156672061128762) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090831) (lf 909818389160312840) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46732801155093) (lf 14227767307) (lf 8191264204709729747014) (lf 46732801155093)) (node (lf 1080961229026328720) (lf 8412670153098246389800) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134467) (lf 1144026463994478664) (lf 14430134467) (lf 14430134467)) (node (lf 14093884496544902398014) (lf 7231844329804901122060) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15944730714125) (lf 1008905279020367896) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276715) (lf 9371927868729675431980) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909938767) (lf 8486529212276024311894) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309863) (lf 7305766418486741418004) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3162463) (lf 7453277327278972731424) (lf 2483101701)) (node (lf 56627600613411) (lf 6641584557038233780252) (lf 56627600613411) (lf 56627600613411)) (node (lf 98531217821735768159698950) (lf 1080963973643829302) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974503) (lf 720657306387382280) (lf 1974503) (lf 1974503))) (node (node (lf 81605370723245044590002182) (lf 92368305192984) (lf 8781559997477323096102) (lf 81605370723245044590002182)) (node (lf 11068532859376786243596) (lf 9371972895929856196636) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731143) (lf 125358016593996) (lf 7449731143) (lf 7449731143)) (node (lf 9372022478413690945710) (lf 909831583300042760) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954862087519248516) (lf 1053967666459263076) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 6863008549520194945170) (lf 8043591158634331406380) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 1080983764853276744) (lf 1761367) (lf 1761367)) (node (lf 3178761) (lf 7231979437793722482700) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 954865381221548056) (lf 2214846487) (lf 2214846487)) (node (lf 11732696719070832541742) (lf 8043618184630142189620) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1008928926708973774) (lf 9371972933313251541088) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3260721) (lf 6051252714582900473878) (lf 3260721) (lf 3260721)))) (node (node (node (lf 581639) (lf 3359079) (lf 8781559994178788212768) (lf 581639)) (node (lf 6715398561535624495238) (lf 810733699665920028) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 119859250413626) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 882787994900283400) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731785) (lf 126452897726488) (lf 8781559999676346351658) (lf 2214731785)) (node (lf 3154468903) (lf 8486313014205142695976) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434569) (lf 128657222615126) (lf 62127843434569) (lf 62127843434569)) (node (lf 974899) (lf 5534689831825006821388) (lf 974899) (lf 974899))) (node (node (lf 18143619768341) (lf 1080949679992307736) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307680295) (lf 9371783753541599313964) (lf 34638307680295) (lf 34638307680295)) (node (lf 118211661586583) (lf 1144046255204073544) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326223) (lf 7674521155976508391444) (lf 3326223) (lf 3326223))) (node (node (lf 10625756950164884619280) (lf 17046683672) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5033730115) (lf 981883680853655604) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 855760903269236748) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 7453232285785140805654) (lf 3522875) (lf 3522875)))) (node (node (node (lf 221195) (lf 3408241) (lf 7674638258362913259556) (lf 221195)) (node (lf 10920688686960707141640) (lf 116558702215196) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8634058124478226456714) (lf 8855355991966666555450) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7315693613) (lf 909815090625380360) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812127763) (lf 1035920282600914984) (lf 7305793463174249873470) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 125355600674856) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069898670284) (lf 131956697071716) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8523800663) (lf 6272568601973985820684) (lf 8523800663) (lf 8523800663))) (node (node (lf 85232590831888008332066826) (lf 11543085080) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 171527438237736) (lf 1080958476085690412) (lf 171527438237736) (lf 171527438237736)) (node (lf 122610245066907) (lf 8412679184486756958292) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440925) (lf 7305631310497920057364) (lf 3440925) (lf 3440925))) (node (node (lf 12013854883) (lf 963886874261880856) (lf 12013854883) (lf 12013854883)) (node (lf 46734412128323) (lf 8634040095779488186420) (lf 46734412128323) (lf 46734412128323)) (node (lf 55531981545509) (lf 891800695404544032) (lf 55531981545509) (lf 55531981545509)) (node (lf 3408201) (lf 7674737329858134196246) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 7010483408616565243930) (lf 286725)) (node (lf 1351717) (lf 1053958868151468056) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 8486484157588052852788) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 747687706351681572) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1400971) (lf 3359091) (lf 8781505953182282924068) (lf 1400971)) (node (lf 96768366002340) (lf 126454307012636) (lf 96768366002340) (lf 96768366002340)) (node (lf 44535388921869) (lf 9371909862027747311674) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574823) (lf 765702099425329160) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013707411) (lf 12080734260) (lf 7453376422963449479230) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 918826688061177896) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 131957099724906) (lf 1728595) (lf 1728595)) (node (lf 1040507) (lf 6051225687487578062860) (lf 1040507) (lf 1040507))) (node (node (lf 120407060603027) (lf 981879282806915096) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576050203) (lf 8633995055385167888428) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489179290) (lf 8634112170965712289876) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244321) (lf 7231862348601457147924) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597575) (lf 3539285) (lf 7674755346455666966554) (lf 1597575)) (node (lf 99517145063557) (lf 1080987063388209176) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 119858981978166) (lf 1630279) (lf 1630279)) (node (lf 15504007367) (lf 666609712007053320) (lf 15504007367) (lf 15504007367))) (node (node (lf 7527046286980775231620) (lf 3359103) (lf 7305766428382346068006) (lf 7527046286980775231620)) (node (lf 8633913991695749628042) (lf 8486457122796149047324) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 112713499443340) (lf 14630469704) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203907735727) (lf 909820588183601160) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 83418980840616371656237060) (lf 15301927012) (lf 8781650092559614853200) (lf 83418980840616371656237060)) (node (lf 3959857203) (lf 9371927866530652176424) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 1080980466318344264) (lf 1744981) (lf 1744981)) (node (lf 140203706269886) (lf 7453223273088327909388) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 88521223397525) (lf 12214255640) (lf 88521223397525) (lf 88521223397525)) (node (lf 1532085) (lf 9371954890327439704108) (lf 1532085) (lf 1532085)) (node (lf 105785658228184424664121374) (lf 8412724223781565628506) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195179) (lf 7453367392674450538516) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 7305793446681575456800) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 6641602571436743295004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 8486457137089800208438) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876137) (lf 882786895388639240) (lf 1876137) (lf 1876137))) (node (node (lf 1433739) (lf 102263909990424) (lf 7231979454286396899370) (lf 1433739)) (node (lf 11611234445) (lf 7895981175048344272936) (lf 11611234445) (lf 11611234445)) (node (lf 16040730831) (lf 119860995244116) (lf 16040730831) (lf 16040730831)) (node (lf 1657386792662171696) (lf 909834881834975240) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 47830836371475) (lf 819740897712504856) (lf 47830836371475) (lf 47830836371475)) (node (lf 11363716796102272647188) (lf 9371756731943835041836) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12618104422856248672278) (lf 1080987063388209224) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326217) (lf 7674737324360576057356) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 1080966172666970136) (lf 6375596059) (lf 6375596059)) (node (lf 105015911309487) (lf 117659824472116) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 9371981942711529554020) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 7453205264187376533526) (lf 3506485) (lf 3506485)))) (node (node (node (lf 40133852209157) (lf 3359083) (lf 7010510435711887654948) (lf 40133852209157)) (node (lf 1384489) (lf 8855247889082935050268) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385788735498) (lf 131953878499386) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857655943338) (lf 1071939182068416520) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 5436219409) (lf 810733704162213916) (lf 7305793455477668479024) (lf 5436219409)) (node (lf 7449600047) (lf 8633895973994342301736) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192777) (lf 126458467762266) (lf 62128917192777) (lf 62128917192777)) (node (lf 811059) (lf 6272559594774731063308) (lf 811059) (lf 811059))) (node (node (lf 1677910025) (lf 11274616856) (lf 1677910025) (lf 1677910025)) (node (lf 100617327796375) (lf 119858310889516) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843415) (lf 8855392030659290234956) (lf 1843415) (lf 1843415)) (node (lf 3162391) (lf 7010456383720266088468) (lf 3162391) (lf 3162391))) (node (node (lf 123156108116112) (lf 125351037042712) (lf 123156108116112) (lf 123156108116112)) (node (lf 13624713411) (lf 1144013269854912564) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 891794098334777364) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 7231916392896497319958) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548875) (lf 3391821) (lf 7674566195271317061658) (lf 548875)) (node (lf 55528894308389) (lf 1008923970718318616) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840311491) (lf 8634085131775761973300) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909316706469) (lf 909818392046288934) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 80999653353768227677749252) (lf 3539315) (lf 7453376408669798318116) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 918820090991411228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928551661581) (lf 9371927876426256826426) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438291535) (lf 891802890870751240) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161207443) (lf 12483387450) (lf 8191264200311683235902) (lf 14161207443)) (node (lf 97318390276241) (lf 1026913080728682536) (lf 97318390276241) (lf 97318390276241)) (node (lf 6107619411) (lf 963882476215304264) (lf 6107619411) (lf 6107619411)) (node (lf 1007725) (lf 7231817308207136849932) (lf 1007725) (lf 1007725))) (node (node (lf 981870491076804746) (lf 1080958476085461016) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 11585104749883086422042) (lf 8855392013067104190508) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690034775) (lf 9371999948313946046548) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195173) (lf 7305676346494193844244) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3473751) (lf 6493992592248802672672) (lf 1335443)) (node (lf 6641602578041397330052) (lf 1080989262411497496) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687899719) (lf 128655075131446) (lf 56630687899719) (lf 56630687899719)) (node (lf 15503777959) (lf 765688905285599240) (lf 15503777959) (lf 15503777959))) (node (node (lf 647185) (lf 3473791) (lf 7453367402570055188518) (lf 647185)) (node (lf 59926672416811) (lf 8634058096983858167836) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436465223) (lf 15704342600) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452495) (lf 891809487940616200) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117110136348821) (lf 16107233392) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170915) (lf 9371954888128416448552) (lf 12148170915) (lf 12148170915)) (node (lf 12544308434414017740820) (lf 1035945568885194824) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195139) (lf 7231889365801174908940) (lf 3195139) (lf 3195139))) (node (node (lf 10537361549) (lf 1008906378532012056) (lf 10537361549) (lf 10537361549)) (node (lf 1482909) (lf 8855491092258906521644) (lf 1482909) (lf 1482909)) (node (lf 140202833862875) (lf 9371972930014716657754) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326251) (lf 7674737328758622568468) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 8781532972581023940640) (lf 13221601413)) (node (lf 100616656707747) (lf 8043555121041219354652) (lf 100616656707747) (lf 100616656707747)) (node (lf 40136939708425) (lf 8486529194683838267446) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930564976683) (lf 693636807732150280) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1695919) (lf 9328721944) (lf 7453367404769078444074) (lf 1695919)) (node (lf 11611185293) (lf 8855211866882985787432) (lf 11611185293) (lf 11611185293)) (node (lf 14966972615) (lf 128657088397396) (lf 14966972615) (lf 14966972615)) (node (lf 16175194289) (lf 936857579513495560) (lf 16175194289) (lf 16175194289))) (node (node (lf 84023517546408279848181766) (lf 918820090991050776) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148056213) (lf 8412535047308448284716) (lf 12148056213) (lf 12148056213)) (node (lf 14430134471) (lf 1080989262411497544) (lf 14430134471) (lf 14430134471)) (node (lf 3260685) (lf 8781587004781436207116) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 14362001432) (lf 1318945) (lf 1318945)) (node (lf 105015844192430) (lf 126455917625396) (lf 105015844192430) (lf 105015844192430)) (node (lf 1585320401457250336) (lf 8855491124144743727206) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227961) (lf 6272631657866327261206) (lf 3227961) (lf 3227961)))) (node (node (node (lf 79790579942186610048679940) (lf 3162479) (lf 7305676355290286866468) (lf 79790579942186610048679940)) (node (lf 3288670247) (lf 102265050841116) (lf 3288670247) (lf 3288670247)) (node (lf 120410282221763) (lf 981886979388538938) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742821) (lf 909811792090447880) (lf 7315742821) (lf 7315742821))) (node (node (lf 11879587985) (lf 810740301231980584) (lf 8781532981377116962864) (lf 11879587985)) (node (lf 16040468655) (lf 9371783751342576058408) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298454544) (lf 125359358771296) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859763) (lf 7305577262904345001996) (lf 1859763) (lf 1859763))) (node (node (lf 2214797321) (lf 981877083783626776) (lf 2214797321) (lf 2214797321)) (node (lf 100617260679318) (lf 128654404042796) (lf 100617260679318) (lf 100617260679318)) (node (lf 52232909905947) (lf 8634103159368411021388) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293463) (lf 7674539170375017906196) (lf 3293463) (lf 3293463))) (node (node (lf 2885984291) (lf 139646433034264) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 8486457135990288580660) (lf 14161600707) (lf 14161600707)) (node (lf 15772475619) (lf 936831194120192022) (lf 15772475619) (lf 15772475619)) (node (lf 3227973) (lf 7305766419586253045782) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 7453232287984164061210) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 1080981565829988376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311429) (lf 9371999930721760002100) (lf 125907840311429) (lf 125907840311429)) (node (lf 56631493189671) (lf 909820591472197674) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112710479126669) (lf 3219847) (lf 8781559996377811468324) (lf 112710479126669)) (node (lf 129204361732267) (lf 1035913683047874588) (lf 129204361732267) (lf 129204361732267)) (node (lf 12249124497688531337228) (lf 8634103149472806371386) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 110621361574202983892762670) (lf 792724797103849480) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1220629) (lf 1138760) (lf 7674755369545411149892) (lf 1220629)) (node (lf 797232803100295312) (lf 7822338313941447966760) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14295916739) (lf 1035940071326974024) (lf 14295916739) (lf 14295916739)) (node (lf 69826438225983) (lf 6051252709085342334988) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1286173) (lf 12080021528) (lf 1286173) (lf 1286173)) (node (lf 12550824107) (lf 8486484153190006341676) (lf 12550824107) (lf 12550824107)) (node (lf 69825498701911) (lf 9371927891819419615318) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211559) (lf 7305703368091958116372) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3440987) (lf 7010528447911373914144) (lf 1089541)) (node (lf 8412526040113556504708) (lf 1080992560946429976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 954863182198407222) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 936825693675814920) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385055) (lf 85771235328024) (lf 8191246172719034187814) (lf 385055)) (node (lf 59926672416781) (lf 8634085118581622439964) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989323) (lf 117661435084876) (lf 6375989323) (lf 6375989323)) (node (lf 8855513644349823500462) (lf 1071953475719790600) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 954862087519248530) (lf 128652189450312) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12282388627) (lf 810742495758942252) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 1026940568519524424) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 7010555458514021908492) (lf 3318163) (lf 3318163))) (node (node (lf 10537312397) (lf 1144014369366392856) (lf 10537312397) (lf 10537312397)) (node (lf 34638576148511) (lf 7822239241346715402292) (lf 34638576148511) (lf 34638576148511)) (node (lf 140202699612375) (lf 8486529217773582450784) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178801) (lf 8781559987581718446100) (lf 3178801) (lf 3178801)))) (node (node (node (lf 73735) (lf 3457381) (lf 8781541979780278698016) (lf 73735)) (node (lf 127005338427555) (lf 9371720694350722990108) (lf 127005338427555) (lf 127005338427555)) (node (lf 1477220814650114056) (lf 112162668904506) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 109412288176133265261609002) (lf 765694402843820040) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 2214731789) (lf 117656804573208) (lf 8781541985277836836906) (lf 2214731789)) (node (lf 3288719399) (lf 7896017203845363302440) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412365) (lf 123159664394326) (lf 53331750412365) (lf 53331750412365)) (node (lf 958547) (lf 1071967769371164680) (lf 958547) (lf 958547))) (node (node (lf 117657878806662) (lf 1026906483658555416) (lf 117657878806662) (lf 117657878806662)) (node (lf 4228309031) (lf 8043618180232095678508) (lf 4228309031) (lf 4228309031)) (node (lf 14430036119) (lf 1144040757645852744) (lf 14430036119) (lf 14430036119)) (node (lf 3244303) (lf 7010438369321756573716) (lf 3244303) (lf 3244303))) (node (node (lf 10625473221738958618640) (lf 15435874328) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1144019321196298414) (lf 918833285130944564) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123710025113761) (lf 666609718516678668) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440955) (lf 7674584207470803320854) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760605869320014209030) (lf 3309935) (lf 7231916400593078714404) (lf 79791760605869320014209030)) (node (lf 26940786647049) (lf 9371783744745506291740) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314768067) (lf 1080966172667084858) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584194637) (lf 855771894291628040) (lf 7584194637) (lf 7584194637))) (node (node (lf 1204243) (lf 92368305455144) (lf 8191264192615101841456) (lf 1204243)) (node (lf 12819226791) (lf 117659019165736) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556881) (lf 139653010145376) (lf 123709085556881) (lf 123709085556881)) (node (lf 958549) (lf 8781316788803793485836) (lf 958549) (lf 958549))) (node (node (lf 32437673615379) (lf 810742494416699416) (lf 32437673615379) (lf 32437673615379)) (node (lf 3691323417) (lf 963864884029227052) (lf 3691323417) (lf 3691323417)) (node (lf 12765696389844703002650) (lf 8855473095452583051340) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244315) (lf 6493974571253223391252) (lf 3244315) (lf 3244315))) (node (node (lf 12013838499) (lf 1026932871938015256) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 8265105214304626065460) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442787) (lf 855771897982861344) (lf 15772442787) (lf 15772442787)) (node (lf 3260743) (lf 7453367393773962166294) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 7453340374375221149722) (lf 1335429)) (node (lf 125905692565667) (lf 1035947767908483096) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878448541828) (lf 12214403126) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13208400242012121219110) (lf 891820486613844036) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 6346382602072256233604) (lf 3441021) (lf 7453277330577507614758) (lf 6346382602072256233604)) (node (lf 6862972516324592599178) (lf 8855355975473992138780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724033677) (lf 9371999934020294885434) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090799) (lf 936839987327189000) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46732801187861) (lf 14362402902) (lf 8191291226307494019142) (lf 46732801187861)) (node (lf 1080961229026295952) (lf 8634031081983163662376) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134419) (lf 981901273039798344) (lf 14430134419) (lf 14430134419)) (node (lf 140203773386943) (lf 7305631306099873546252) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143888187405) (lf 1026919677798285336) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276699) (lf 8412724198492798189612) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451415) (lf 8855464093750886432854) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326247) (lf 7453340371076686266388) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3211615) (lf 8781442900588476366880) (lf 4630585349)) (node (lf 56628540153895) (lf 92369446043676) (lf 56628540153895) (lf 56628540153895)) (node (lf 118211393151171) (lf 7822338321638029361206) (lf 118211393151171) (lf 118211393151171)) (node (lf 16175128745) (lf 747678904554258440) (lf 16175128745) (lf 16175128745))) (node (node (lf 1187979) (lf 94567328481304) (lf 8191291208715307974694) (lf 1187979)) (node (lf 97318390292645) (lf 8634112140179386712092) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 126457528238156) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 936853181466918920) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 1080989264223535204) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 8264952087519248678956) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 1144034160575987784) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211529) (lf 7453340366678639755276) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 963872580610506776) (lf 4228128799) (lf 4228128799)) (node (lf 11732696719070832541726) (lf 8486340042399976734772) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1144037465621479638) (lf 8634112177562782056544) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3309873) (lf 6493974572352735019030) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1237127) (lf 3408231) (lf 8191291205416773091360) (lf 1237127)) (node (lf 8486285992611741450374) (lf 8043591149838238384156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 58829979623499) (lf 123157785346106) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411765419) (lf 891795194289242120) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473609) (lf 126453166161944) (lf 8781587021274110623786) (lf 3288473609)) (node (lf 4228243499) (lf 9371756729744811786280) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192783) (lf 131955757547606) (lf 62128917192783) (lf 62128917192783)) (node (lf 1007715) (lf 5682263784414951669772) (lf 1007715) (lf 1007715))) (node (node (lf 13745439023113) (lf 1144000075715018776) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307581975) (lf 11543314476) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 8265096220299510841420) (lf 122609976533143) (lf 122609976533143)) (node (lf 3522835) (lf 5903651739295679725588) (lf 3522835) (lf 3522835))) (node (node (lf 123705863938193) (lf 112155286896664) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 1026919677798449204) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 909804098395127820) (lf 6913040483) (lf 6913040483)) (node (lf 3162431) (lf 7674593214670058078230) (lf 3162431) (lf 3162431)))) (node (node (node (lf 352267) (lf 3441009) (lf 8191147092427720228900) (lf 352267)) (node (lf 97318121824421) (lf 117658213859356) (lf 97318121824421) (lf 97318121824421)) (node (lf 8634058123378647646346) (lf 9371864826031473524794) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315497005) (lf 936836688792256520) (lf 7315497005) (lf 7315497005))) (node (node (lf 5570256915) (lf 1053934681110429736) (lf 7453367415764194721854) (lf 5570256915)) (node (lf 1450033) (lf 126455112319016) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 139653278580836) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800631) (lf 6493929530858903093260) (lf 8523800631) (lf 8523800631))) (node (node (lf 85232590957989897477251082) (lf 94562832187416) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1405152774043533336) (lf 1144008871808401452) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 122610245001371) (lf 8412724220483030745172) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490077) (lf 7453205263087864905748) (lf 3490077) (lf 3490077))) (node (node (lf 15235080355) (lf 981901273039798296) (lf 15235080355) (lf 15235080355)) (node (lf 55531042021443) (lf 8855401024664405458996) (lf 55531042021443) (lf 55531042021443)) (node (lf 59930162274341) (lf 909815093511405600) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424585) (lf 7674755344256643710998) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 548869) (lf 3244363) (lf 7231844337501482516506) (lf 548869)) (node (lf 55528894275619) (lf 1080980466318344216) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926090784102505085681668) (lf 8634058110177997701172) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134604257418382180388) (lf 891802894427799588) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 1663115) (lf 3391859) (lf 7305793448880598712356) (lf 1663115)) (node (lf 1400875) (lf 128653330300956) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 8412697184591615311930) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856897103) (lf 792723697592205320) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14161191059) (lf 954862086377865268) (lf 7674737351848366751806) (lf 14161191059)) (node (lf 11216124826914795094032) (lf 954855485617012776) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5839167571) (lf 139653681234026) (lf 5839167571) (lf 5839167571)) (node (lf 1007723) (lf 6125012663782550487052) (lf 1007723) (lf 1007723))) (node (node (lf 120409073885339) (lf 1008900880973791256) (lf 120409073885339) (lf 120409073885339)) (node (lf 32439015923739) (lf 8855355984270085161004) (lf 32439015923739) (lf 32439015923739)) (node (lf 120410617757850) (lf 8855473099850629562452) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277089) (lf 7453223277486374420500) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204363) (lf 3359063) (lf 8191264180520473935898) (lf 1204363)) (node (lf 125906229469349) (lf 1144037459110920216) (lf 125906229469349) (lf 125906229469349)) (node (lf 43435608825923) (lf 123157516910646) (lf 43435608825923) (lf 43435608825923)) (node (lf 15504007335) (lf 693631310173929480) (lf 15504007335) (lf 15504007335))) (node (node (lf 139275) (lf 3383707) (lf 7453340380972290916390) (lf 139275)) (node (lf 1417261) (lf 8855392004271011168284) (lf 1417261) (lf 1417261)) (node (lf 114362968211596) (lf 15033172040) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203773485287) (lf 936842186350477320) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 117108525670547) (lf 15301959780) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959873587) (lf 8412724196293774934056) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 981902372551442504) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203706269886) (lf 7674584201973245181964) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10805813403) (lf 100060390408216) (lf 10805813403) (lf 10805813403)) (node (lf 1532077) (lf 8634103141776224976940) (lf 1532077) (lf 1532077)) (node (lf 105785658228184424395685918) (lf 8855446081551400173658) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244331) (lf 7674728321559367811092) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 7453367399271520305184) (lf 4630814725)) (node (lf 88859811120685952419553286) (lf 94568469331996) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035945575865442438) (lf 8412679167994082541622) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1974441) (lf 891794094777597960) (lf 1974441) (lf 1974441))) (node (node (lf 1695883) (lf 1105944) (lf 7453340383171314171946) (lf 1695883)) (node (lf 11879686309) (lf 8264916056523206393896) (lf 11879686309) (lf 11879686309)) (node (lf 13893198023) (lf 123159530176596) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792661942320) (lf 936856480001851400) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 84022336846697872777953286) (lf 837755296490422296) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170917) (lf 100067101294636) (lf 12148170917) (lf 12148170917)) (node (lf 12618104419007622332438) (lf 1144037459110920264) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178765) (lf 7674755338759085572108) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 589848) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866551) (lf 119858847760436) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332689952801) (lf 8855491123045232099428) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522869) (lf 7674566193072293806102) (lf 3522869) (lf 3522869)))) (node (node (node (lf 22541666230281) (lf 3391851) (lf 7453232293481722200100) (lf 22541666230281)) (node (lf 26940786663461) (lf 9371756723147742019612) (lf 26940786663461) (lf 26940786663461)) (node (lf 113813212455107) (lf 139650460008506) (lf 113813212455107) (lf 113813212455107)) (node (lf 129207784521898) (lf 720660604922314760) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10805715085) (lf 10470121500) (lf 7453367408067613327408) (lf 10805715085)) (node (lf 11879702699) (lf 102265856147496) (lf 11879702699) (lf 11879702699)) (node (lf 62127843385361) (lf 128657491050586) (lf 62127843385361) (lf 62127843385361)) (node (lf 679987) (lf 6493920523659648335884) (lf 679987) (lf 679987))) (node (node (lf 18143619751945) (lf 92363808899096) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642742935) (lf 123156845821996) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843413) (lf 8412724216084984234060) (lf 1843413) (lf 1843413)) (node (lf 3211543) (lf 7231817312605183361044) (lf 3211543) (lf 3211543))) (node (node (lf 15033704592) (lf 126450682888216) (lf 15033704592) (lf 15033704592)) (node (lf 14161584323) (lf 8633995059783214399540) (lf 14161584323) (lf 14161584323)) (node (lf 15772459235) (lf 936830094608564244) (lf 15772459235) (lf 15772459235)) (node (lf 3350935) (lf 7453277321781414592534) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 6272631660065350516762) (lf 286739)) (node (lf 55528894341157) (lf 1026938369496236056) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 9371954894725486215220) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369543845) (lf 909818392448942118) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 8191246171619522560036) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 954848888547246108) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124497688531386436) (lf 8412724206189379584058) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 110620845065368920025317422) (lf 909817289648668680) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013756563) (lf 102263910105146) (lf 8781560010671462629438) (lf 12013756563)) (node (lf 132503030833321) (lf 1035920280117641256) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107586627) (lf 981896874993221704) (lf 6107586627) (lf 6107586627)) (node (lf 208915397509228) (lf 7305604284502109274124) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 981886983818403978) (lf 1144008871808172056) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819325107) (lf 9371900847131911159852) (lf 12819325107) (lf 12819325107)) (node (lf 53332690034767) (lf 9372026969911710318676) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227941) (lf 7453250299084138692628) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3490135) (lf 7453223284083444187168) (lf 1597587)) (node (lf 8412526040113757855906) (lf 1144039658134208536) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 56630151012419) (lf 131953610063926) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407143526599) (lf 792710503452475400) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253963) (lf 3506559) (lf 7674728331454972461094) (lf 253963)) (node (lf 24741897609229) (lf 8855419025868775440412) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 16107044936) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452463) (lf 909823886718533640) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136283269) (lf 16107266160) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170899) (lf 8486529186987256873000) (lf 12148170899) (lf 12148170899)) (node (lf 1531287650685190164) (lf 1053959967663112264) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3227907) (lf 7305676342096147333132) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 1026920777309929496) (lf 88521223348365) (lf 88521223348365)) (node (lf 1417373) (lf 9371999926323713490988) (lf 1417373) (lf 1417373)) (node (lf 140202833862871) (lf 9371981937213971415130) (lf 140202833862871) (lf 140202833862871)) (node (lf 3375405) (lf 8781541973183208931348) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074183301) (lf 3375461) (lf 7453376406470775062560) (lf 11074183301)) (node (lf 100617059377319) (lf 8412490002516081475612) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453641) (lf 8634103147273783115830) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 720658405899026440) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 927837190414745734) (lf 112159514787864) (lf 7674728333653995716650) (lf 927837190414745734)) (node (lf 792728653582860428) (lf 9371720700947792756776) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 131955623329876) (lf 16040714439) (lf 16040714439)) (node (lf 132507191877809) (lf 999907975236206600) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84023517546408279781031942) (lf 954848888546885656) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 99517749035156) (lf 8633895976193365557292) (lf 99517749035156) (lf 99517749035156)) (node (lf 14430134423) (lf 1144039658134208584) (lf 14430134423) (lf 14430134423)) (node (lf 3293453) (lf 5682272796012252938260) (lf 3293453) (lf 3293453))) (node (node (lf 53328528777241) (lf 14630469656) (lf 53328528777241) (lf 53328528777241)) (node (lf 139650796044470) (lf 128654940913716) (lf 139650796044470) (lf 139650796044470)) (node (lf 193520556703776) (lf 9372026982006338224234) (lf 193520556703776) (lf 193520556703776)) (node (lf 3277113) (lf 6493992586751244533782) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79791760533807327459983364) (lf 3244399) (lf 7453250307880231714852) (lf 79791760533807327459983364)) (node (lf 26940786663433) (lf 837755297430192156) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206375243971) (lf 1026922976333332538) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315742797) (lf 738678302235164680) (lf 7315742797) (lf 7315742797))) (node (node (lf 14027071633) (lf 11275395112) (lf 7453376415266868084784) (lf 14027071633)) (node (lf 11745452199) (lf 11274879016) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 126458870415456) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 7453151215494289850380) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 1008898681950502936) (lf 1269787) (lf 1269787)) (node (lf 104465886920854) (lf 131952938975276) (lf 104465886920854) (lf 104465886920854)) (node (lf 52232909840411) (lf 8855464088253328293964) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 8781343814799604269076) (lf 3326231) (lf 3326231))) (node (node (lf 2886000675) (lf 954875276826345496) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 8855392017465150701620) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 909811794976522266) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 7453340372176197894166) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 7305676349792728727578) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 1144031961552699416) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377182341) (lf 102266795671606) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 909831586185822270) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552868493) (lf 3375485) (lf 7453250308979743342630) (lf 112711552868493)) (node (lf 129204227498147) (lf 1053928081825792028) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724082885) (lf 8855464078357723643962) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192090855) (lf 882796790993436680) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 29139004497941) (lf 14227767303) (lf 8191291225207982391364) (lf 29139004497941)) (node (lf 1080961229026328744) (lf 8412634124301227360296) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14295916691) (lf 1053954470104891464) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902529118) (lf 6272613637970259607564) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 18143888236565) (lf 98960878764056) (lf 18143888236565) (lf 18143888236565)) (node (lf 12550824091) (lf 8634058105779951190060) (lf 12550824091) (lf 12550824091)) (node (lf 53332690001951) (lf 8412724221582542372950) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227943) (lf 7453277320681902964756) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3473755) (lf 7453250305681208459296) (lf 872488965)) (node (lf 8412526040113757855876) (lf 1144046255204073496) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217785703672605851654) (lf 1035927976699035702) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071983720075411622) (lf 675621309442588680) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647199) (lf 92368036757528) (lf 7674755353052736733222) (lf 647199)) (node (lf 11068532859376786292772) (lf 8634103132980131954716) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731147) (lf 119860458373196) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762365821102) (lf 882809985133166600) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 954862087049461892) (lf 1080976070084001868) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12550824099) (lf 7822230229749414133804) (lf 12550824099) (lf 12550824099)) (node (lf 14295802005) (lf 1035947767908483144) (lf 14295802005) (lf 14295802005)) (node (lf 3350935) (lf 7453277316283856453644) (lf 3350935) (lf 3350935))) (node (node (lf 720662262378037388) (lf 12482723864) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823216705591) (lf 102266661453876) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612367) (lf 8634103170363527299168) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211569) (lf 5903651740395191353366) (lf 3211569) (lf 3211569)))) (node (node (node (lf 188423) (lf 3506533) (lf 7674755349754201849888) (lf 188423)) (node (lf 127005875298467) (lf 6715425576528734748700) (lf 127005875298467) (lf 127005875298467)) (node (lf 1477224663142154248) (lf 116560715481146) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 109412288167125515646877738) (lf 792716001010696200) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 3288473613) (lf 123154362794008) (lf 7674755355251759988778) (lf 3288473613)) (node (lf 4228259887) (lf 8043591156435308150824) (lf 4228259887) (lf 4228259887)) (node (lf 62127843434573) (lf 125358687682646) (lf 62127843434573) (lf 62127843434573)) (node (lf 1007735) (lf 999913472794427400) (lf 1007735) (lf 1007735))) (node (node (lf 963870385950048390) (lf 1035913683047514136) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228309015) (lf 8412553061706957799468) (lf 4228309015) (lf 4228309015)) (node (lf 122609976631495) (lf 1080992560946430024) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260687) (lf 7231799298206673846292) (lf 3260687) (lf 3260687))) (node (node (lf 87046200935750735069642768) (lf 15704342552) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1597507) (lf 954862082686779444) (lf 1597507) (lf 1597507)) (node (lf 15101206689) (lf 666609718919331852) (lf 15101206689) (lf 15101206689)) (node (lf 3473723) (lf 6494001593950499291158) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1138699) (lf 3342703) (lf 7305703376888051138596) (lf 1138699)) (node (lf 2751766537) (lf 10469572636) (lf 2751766537) (lf 2751766537)) (node (lf 8043708269824413548682) (lf 8043699252721969889338) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194605) (lf 882793492458504200) (lf 7584194605) (lf 7584194605))) (node (node (lf 1543675923) (lf 963862688294420520) (lf 8781560002974881234992) (lf 1543675923)) (node (lf 16040452263) (lf 119858042454056) (lf 16040452263) (lf 16040452263)) (node (lf 132505178579089) (lf 126459138850916) (lf 132505178579089) (lf 132505178579089)) (node (lf 958517) (lf 5682272791614206427148) (lf 958517) (lf 958517))) (node (node (lf 50031738740763) (lf 819749693805658136) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557105689) (lf 1026915279751938092) (lf 3557105689) (lf 3557105689)) (node (lf 12765696388194831515674) (lf 8855491109851092566092) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3277083) (lf 7010483405318030360596) (lf 3277083) (lf 3277083))) (node (node (lf 15235063971) (lf 1053954470104891416) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 8412679166894570913844) (lf 1613893) (lf 1613893)) (node (lf 8634112179769926238370) (lf 855771898385514528) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293511) (lf 7674728322658879438870) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 7453367395972985421850) (lf 1597573)) (node (lf 125906229436579) (lf 1080983764853276696) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276495052932) (lf 112162400469046) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13208400238163494748198) (lf 936856482887630916) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 7526974222789667537028) (lf 3473789) (lf 7674638259462424887334) (lf 7526974222789667537028)) (node (lf 8633859947400709554314) (lf 7896161312436369653788) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114362968260804) (lf 13690830920) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203907735783) (lf 999890383049900040) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 83417800140907063963435012) (lf 15033171975) (lf 8781587036667273412678) (lf 83417800140907063963435012)) (node (lf 1080961228892078224) (lf 8043744278822639026216) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14698569923) (lf 1008922871206674504) (lf 14698569923) (lf 14698569923)) (node (lf 17114710238) (lf 7453205258689818394636) (lf 17114710238) (lf 17114710238))) (node (node (lf 1279039888305635348) (lf 1035926877187244056) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911211163) (lf 8486511174787770613804) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451407) (lf 9371972927815693402198) (lf 69825364451407) (lf 69825364451407)) (node (lf 3424553) (lf 8191210134026410508308) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1409392645) (lf 3244383) (lf 7453340377673756033056) (lf 1409392645)) (node (lf 30239724199971) (lf 756690504137375772) (lf 30239724199971) (lf 30239724199971)) (node (lf 127008023044291) (lf 8412634131997808754742) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892521) (lf 765693303332175880) (lf 1892521) (lf 1892521))) (node (node (lf 1187975) (lf 98965375057944) (lf 8781587019075087368230) (lf 1187975)) (node (lf 11879686315) (lf 9371999917527620468764) (lf 11879686315) (lf 11879686315)) (node (lf 14027448523) (lf 131955086458956) (lf 14027448523) (lf 14027448523)) (node (lf 62129856716849) (lf 999903577189629960) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 30238650343447) (lf 1080992562758418538) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557187621) (lf 8412526040109193527340) (lf 3557187621) (lf 3557187621)) (node (lf 65427317907527) (lf 1026943867054456904) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227913) (lf 7453367388276404027404) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 981886979388424216) (lf 6375612447) (lf 6375612447)) (node (lf 11732696719070832476190) (lf 12080185396) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1144037465621479630) (lf 9371981940512506298464) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3391797) (lf 7010483406417541988374) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1368199) (lf 3424615) (lf 8781587015776552484896) (lf 1368199)) (node (lf 8486322021408760414342) (lf 8264952078723155656732) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99739700883462732043010058) (lf 125356808634426) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129207851638955) (lf 909809593067159560) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5435957257) (lf 128652189450264) (lf 7305766433879904206896) (lf 5435957257)) (node (lf 7449468971) (lf 100066832859176) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 139652339056726) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007699) (lf 5903624713299868942348) (lf 1007699) (lf 1007699))) (node (node (lf 1677910037) (lf 810740295393411096) (lf 1677910037) (lf 1677910037)) (node (lf 65425170161703) (lf 112161729380396) (lf 65425170161703) (lf 65425170161703)) (node (lf 999917328870719638) (lf 8412670172889455689804) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3178773) (lf 6051225691885624573972) (lf 3178773) (lf 3178773))) (node (node (lf 10805805200) (lf 116553870278680) (lf 10805805200) (lf 10805805200)) (node (lf 6644359235) (lf 1035926877187407924) (lf 6644359235) (lf 6644359235)) (node (lf 7181475939) (lf 909804098797781004) (lf 7181475939) (lf 7181475939)) (node (lf 3211583) (lf 6494019608349008805910) (lf 3211583) (lf 3211583)))) (node (node (node (lf 614411) (lf 3457393) (lf 7231979450987862016036) (lf 614411)) (node (lf 11342766245) (lf 119857237147676) (lf 11342766245) (lf 11342766245)) (node (lf 8634058124478159274122) (lf 8043735281518988918842) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 999887084514967560) (lf 1957999) (lf 1957999))) (node (node (lf 82814444134824463330082835) (lf 94567328710700) (lf 7674728344649111994430) (lf 82814444134824463330082835)) (node (lf 62125695672361) (lf 128654135607336) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080978823360118928) (lf 128658296356966) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7986798679) (lf 7231799293808627335180) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590957988797898440714) (lf 918828887084204056) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 171527303921688) (lf 7822338316140471222316) (lf 171527303921688) (lf 171527303921688)) (node (lf 120410684874907) (lf 8634103163766457532500) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522845) (lf 7674566191972782178324) (lf 3522845) (lf 3522845))) (node (node (lf 12013887651) (lf 1008922871206674456) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 9371909858729212428340) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134604257418382426180) (lf 909815093914058784) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3457353) (lf 6051252716781923729434) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p41397 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x225440252c9810a0b9c067447b810e11ea963c35504910c4618880cea4071c542d441498176480c0a447f381761d443aa8893111e1cec3f9806f000e10d223fc08708fd4b1602f82e9019d4af60e1807b25794b0e2e284eca5830d548e752bf86ba1e6a95ec0fb25770d7491e52b98526003c0bc52b78d023562048c03701214ad692087a6a56312ac02a83dd25614ace02a92b1889e10da956d2ad01754abe40984eaa3af475c05d52ad8eaa4904038473380aa00ec0f6873305251d6e3ad80baa55701540b08148a553193c232473180aa1cc2933c16124cd4a9e3a880baa54b474412152a382ca1e6a947d28f0175221e44d88870dd14a86368831ca53f0154135803b00d94a761c283b8a53749043dc5299a39201d294bc3e308814a560b080db04de0b543cd51df8d7a0c723cdc0552422210c3cd8241001e00148ef521180aa1d0c3b69210a3fb47f412352938e2a0f02948c0bb07824a3e3ab87e390e61f8a946c2c925171b4418c52898b8e02ec8f1d1e303b54a1e1538314a50b03ec0e0807d070a0d740bc926f2507481c3ba528190861eaa93fc0cd0a0149f602e855302a949e60e1807b24f11fb644787ec8ff31f9c3fc527b8d9a0c7293cc3b902f21f944218778a4ef1d4c05d5275a4860752939c05501a602340379271a4821d2a937c0fb028d0a361c2828ca4db14342c68574a387017c8e1526b85d60f42934c07d05191f4e44d87d2a4cf015406d81bb03aa051c932d2070f09498e43987a8a4c3023492fc7ab10861d3a92ec0e905920c5292dc62d088d496604080e9059248a2399c7ab002a210c399525785d2096a8e1c2e9238520ce44d88328eb31d6405d5255905e2134457481d913620728bfc7a322fe0c02929c24f06d11c6e37d85950e35471e07391c6a4a31314067524f86860842926c4d10b7d47ae05d91eb0f49492e44987a2a49307bc30b8248a48f02ec8fe91cea48b223c3cb52438f0a4906447873ea46b01641379234a47f05840ea523d80ae02ec901814e8fa3229c3e8523b81de48e62eb81e6a46f1e949068302a46b00e40365233912a1d22918d1cb06054506374870f22822212917c71b114b1c3c8a088a4a45b44cc42751d98dd24764427522b81d648a6025809ca44f01f402c81ef243a0a3c3ca9201912a1e928fed2010f2d1cde02c921c8e6b1fe405d87370eb51cae3c9879b0e561cd439d87f723f948963aa80ba8e6302ec3a887550e561cc439d87f323fb47f40385223911e1fca910c7932439487e3cd88430fed48760f78242a43706bc0ef521987ba150421d521780ae00dc069921582ca47da909c05701ba09e40b280bb0ea21d5439587310e761da4908c06d0006051a182c3050175483e04683010e92483644a87b6a417021c904c4bf019d47fe8ff80baa40f223c3b4520581c24732901c7692403223c3aa51ff8eae45dc0a343058eb20c143dec7350f7947f60038436a38f02040d791c6a3f71f243b2c8930ec947e602b803b01b605848fbc06d239302ec8e4873aa3eb21cc3bb51dba3b61e4a8f9c1c1028d47c64498792a3df22543b947ef91261fba8f6c0bb0ee647ae44a8752a3d301f416980e123c9475e8eb8758a3cf0164136824103aa1e4c4498780a3cb075405d91e3a3921e020c7c083031d478608081528ed71dac4398798a3bf051c03691dd8eca476e449873a8ec322543b051d9914e221211bc085046d459e0439166a3af09048eac7350f35474e45488679136219a8e8c79b01761cd43ac423785e20a82117c22f003a08da8e7c1ef0481473618091cb81761ed48e4c8930ea1471e024809ca38b017c17a91c383e2096a43fc05f05ea07c412e47398e7221fa8e0c58b0bb146fe00f80310459064e0418192a37b1a7c39051bb83f607f437851b989ca17228dbc1cf0b9546d604a84a6a36705cc0cf47bf91361efa8d8c647062946be37f842d0a8546b62a4816508ad46ae1e880cd0b8146a60fa8032a34f1bf438d51a5903a226c42347c18e0a1c6a0fbc70f03ee1f028d1c4f70da546863bd881f9122207a8cfc81b1063229c418519d8a86466e40d8827914e209a8ccd1950de1465e44887c0a32b00b401785f6a3270804179829ea3230bc414e518f85de0a7a8c6c411093d462e238849e8a071c1438b86c3114a229c43c44fb89f6030c28151898dea141c2945187803600bc20d42c183e60b0414e51858aba155c089518386960414098515587d645528c0c087098e0fac23f517f91261ed28bec4cd0aba16ea3eec8930fb945ee06181e0a2f31fd48bbc8730ed545d622191738c4a1bc28b8c0c7019600ca8b7c67322db1bcc303916b8e1e214c0fbc891113907d60fa81f70de145a603084c70881459e264847ea2cb13440675163820e148a8b0c4c30b7520ee449883aa2bf0404099515d8baa456e2618500a2b303b418d515785da1ae28aac087098e11da8a6c08707ca45328a9c4c122a301841f18442a29f175426185bea29b125c25f8476a297130422051498456087c01951478e12117433791458ae6450e38788312283229c44b513f85e60a8289ec1f90539214644d8850a2771c2433e9139856e1ec638787b11102227a89bc70908ba15da89ac635225944ce45388a4a26304440c6512f8a2a145c019512d83f20bbc131512b8e1216342868572a253137c893c42d08a5) (ReplayFast.packedGroup 6 0xa7a150c08505411e4e042913c85470214151444380c2110a0acc05d02b1027e040809e813b020404e40a38102028a0abc05d02ad055602e81548ee3020c898418d810606320c5c083031506460418190888b0184222444780c2111a220c06108811da61f591688ea7017c8964749835e4c1a39fc2f924a102ee3b480bb0e7e429a1dfd2f51f39054e13780e1037207bc03d82d500b203e40b38197007248d439d88930e521dc43c987a3002a054c1df450b8242142c8a0473fa5ea3e7480e8ebb21c2431c02e81590e7e07142a9910c8e7f00e413780dd01f207bc03d82d500b215542a991050ea644320a9c17b243a473c14785e30a1e0e1c38082ad228102ee3b4815323c20b5c05d873f202a39b47889019201609bc03c82ab03de0a3c90692b88e7f070c39f80590e923a94798903701ba09bc01b819902da48a693a806c8e9301ec16b838503de0a4c3a4826f25391d462aa8f428e930b5c73d92c11c651cfe03d82d7212e3a6c8198f29070a03740cc8037055648a205dd31520323cc475292f51f1e05ac0cd90971d4a09bc06e8059038601ec01c82d7246a1cec39e873f1126225444787510e921ee405d808f060e120425486bd09ae4bec86b4753897202ec95287510ea6224c44a873b0e5a01c42148014a62b0b5c03e9315202a39b478881ef01ba09bc155917fa2fe0a3a98ac07d25ea0b5c0e18385263607bc14987a7111e4c5298ece49033638ca98dc07d1e523e2415580f903360a44931817882a7054c8f0d01b213a1e96861807b070a0b840f787a4877f01ec07c819702f1054e3b483bf2032425c75281c302a640dc8f092f51f1d4c4e2f98032a5eb0404974522b893a13fa8f0c0dd02ce065c93a923482a7425c02e815302023e3c01c801b02b2039c1378059038601ec16b80dd010215542a990d121b212e405d91cd0ea20a9c44980a10e7601c4227844d21ae127486643bf8ed24c241df47a585261e9c4479312877f4c6c1df8e6d20160d540b689a48f2f06f413780dd03de016403e82d70102059c91a873b0e7e224c44787510f461e143dc80bb051e076c0ea8307054e0aa426e8195202648ac81243bf80ba1e5c8f083be8f2f0b5c03e81ef070a0a4c3d288950ea61e9c44787970e7e1cbc0e1805901f249bc0cb8e7b01ba09bc01c80bb243a005403884a90c260f5c2148443209d0efe16b807d03de0e1414987a5112a1f7c3db87530f4e223c3cb81c300b2017472480dd04de02ec90e8307077e12a430986bd0d0e1c447da86b901824bd40a9531b85ae017474d9015206603740e18385263247847c4531982ce065c98bc77303a94c5616b93138f2e01641aa92f9239d4c4606e9234a61306cc983c0e703bd4c060738081059a027297ac0f500360e1403e82d701020a4c93787a5032a225404e87b725ad4ba602e8152a583035c15581990f5701f41c282930f56210c3a7926f0006023295cc2d7252d4a763d3888f0f2e016416b92c0a52f0384180528f851e1eac421874f25b20232937c07d03860e149838178a4c3171c85c477380fa1e1c3c18873112a1ea43b992b8a41b48343d25229a4c20a42910c1c300b20d7493751618baa45823b4c769260240728f1c0dd00da00f487e807501020a9c050849d2216478c227910d220a018426685512451112602c922908921cec309889324414636018802f046a463409c522980da00f494b90fca3c74ba42e391e28eef008401784428ed34bd4984909d212e3a6c80a8fdb25ee05722cdc07d01020a4c14881ed054e48a4833415d81f6070c06e8055070a01f416b815d030205e40ca859b21721da40b0903301ce07823b4c1c300aa0b5c9378769111e1f8494e459b8b3648f40a7859f0eda1f941e1459b8b3a166c94783c282bb015403e87750eee223c43987690f5249bc148816102ba0a9c81991c71f114c2697a92f726114c3e2eb8500a6130b8402c93091cda406c80c8fb901ba09bc03e81ef038e4a548e7879b20161e5c0ae888f1ed61e9c8e382a7051d4c26170807b03864c241c281ef05261e9444a87df25394c2698490c283c3174c0f0530d8ba6078a985c06108914c2617081c31fc23a94951c26f25454c1e9318292a60b16fc2e093038a32161a931d2630eed4bee07784fea5eb4bd498081c325ee4bec84e90971d363f6c16b827901ba059494e92110fcb210c3f252fb83860b8497c92fb1d5e3f9c79b816501a61e6a97dc2e103864bec7f08ea52547037495152fb85c201640e1929d25f6473a97cc26d25f14c0685390e11d763fbc16a80dd04de059497fc1c125fb0d643cd52fb8f2e223c3f052f984e23aba97bc35506ae3f6a97ad015203a39b480d8fb905c209bc1ae80dd02ca071c3cd480b8fce202a979c8930ee14bc60178420a5df020c97252ed805e006c20f52eb83e208c28f5d1eb052544fe042913e8ae315c48a052c780b24b1a974c0e5095e02ea3abc75701754a1602c9284a5cf03c426080cea5cb03c4970c4c3019d1d5602a80bb00aa1d443aa8893111e1cec3b4806d25c2051a971c6bf09d54b86132835104b54b7e03e923ca5bb1fbc39d473580aa01fc39a92b0a5b747bc3f852d9832a077a92dc05f24b54b5e1538300a5ab14dc0995265a4ca076a969c3dd255147f68fe80baa5a30b6c8e752cf81e24b22966cdaf085a34f2965c7f1100b)) (q (ReplayFast.packedGroup 6 0x40dc0e1819904da3a9401b816d23c11e5e44b84d79096172215ac15d04da02ec0ae87a52032109c79880d7218e070c03d8e131c2a0b5402c8ea5006e0ad43ca91d523e2135c91987430eb21ed4837807109520c1c2cf84db011e435c24087df01de13f215ad0c71e620dbc75282d506a20904123800f03d641bc2cf82b51f1e0da40d89134856b035c0e1807b05aa01640b582b523924c422cfc1950336483c7c744d7806e035c8ea874300e247c43da87950f1a48cc16a81eb0566085404883030cf21004270848f1022225a15ac03701ae0b548fe82b503861e5c39d873d0e864bcc3ee92330f7a05ec1e0808f060e1be4346859f09ae140a3cbc79700e11e960ae82d5084e02ec1a881ef0f4a3c441559219051d1e960f782d50f4a48663d3924504da0902901d24523251e96149828f070a0aac79e442782ba109c87087a5203513660b09190884f057405d84d92032431c75281c3084e40dc0b38f8f02da0d4413782d52432090400281eb2406478290cc0dd0f3247543c3874303aa4a7c901c195241e41ba213c36f218e070c03d83510e923e3c07c842703d6478e8378e19809606cc98047df8ba6175c86c84af21ad1e5e2548613085643442aa8446884f1d247c7803901ba09bc16a805904821e548ea87430eb212a4038872d07ae109c90b90d08b334c443a48f8e89b3057416a805901760d4403e81ef2406166475d8e171c32407481f826f01ba06e40a991931f3a1e543cc91d524021e1c3a18759051e0aa48418049241e06540b680dd23c601d40eb80eb09b2442a2ccc1ef05aa0d442cc826f1cda0e148e7829324021f7a2ccc1ef00fa0b5402c835123261e543cc91d524021e1c3f18293051e0e141548e6d2016404c06e8797110206f47b583c11f721d64080920f032a07642cc927d204d483e89a8368a40707bc16a8351241e3aec13791930f2a47549008743051e0a9c8e392031f39485e2aa8440a41f0d4497c81ef05aa464c3ca91d524021d0c149828f070a0a9c73691c71ed6480e0b59310a31b485c14947cd81f22282148d21f086d057605d8351202a429c84b909d070a0b740ae8f2905560a443d487e3239d057680a90a70386425c16e8385213a02ec1a880811d3603740ae8fdb00ba483c81983b924061f843ef8f890f9a4804024810105260a440f4800f03da0a9c019927920ce06542cd80a501d6463419e816d04f20de2907d307241e06bc7c4520fa41e4c1a90bc7a90fc60ee2907d01501f20b741c2819524f1478e02a91e28eab017c3aa520383724c628f3c0e123cd45fe169917e8f570b743d5518d803e46328fec079241d47e602c92a4a3e701648fe51a78e0a48ba8bac06122e91cce03e87328e6b12cc39a472b80b61caa453c1bb23f1228e03c921691430b74937428d80fa0a3244fc07f2551227603f92d2913712f4901489985c24af244ac05b2491224e25a9218912301e4939488f80c24b9a446c1bb255522060dd929490ef12b4959409180f2024243ac2db244d21ce38291a680e30154038406d80aa01b2039c05500e501be02a806e80eb015403a46578e0e195a32ac7070ca9194e38386528ae71c242b946038de6180a302c6f30c0905e603d817884830164120428f80fa0a3a0bdc07b02f5060603d8180886f016c21b408d80f20232230c07f08c110d602d84348877016c21d443980b610e20bec07b02f9091602c824484930164124424380b2090a123c059048d053e02b814e8297015c0a5414d80ae05320a3c057028d117e03f845e88c701fc231408f80f2023a1a2c6f7068914be37a852e8a5b1bd4296452b8dea14aa149c07d0525119603f84648e2f1c1438b43898e160e222bbc7090aed15d63848574871b1c2c1c6438b8e160e2a294c6f50a511c663828718852301f4148417f80f605fa303c6f30c0d17fe37985fe8c031bcc300485f9122217a415c89110551ff644887fc8f3f22443cf48539122214a436c89b1119203644d880c802b223c00a47cd911e1f323c7c88f0f1d1d8e4478762909b224c953472991261ca2401c89310d91fa6449880281ff1fa407f47db8fd21f6a3e3c7e90f8d1ece3f487b28f431fa43d0477f8fd21dfa425c84d109520e64268838905f21344174823909a208a408c84d1021200642688008efb21343be43e191020f82435c88110d521864408860901f220440747ff91021ffa42ac88110a91cbe453872e90cb229c432485b914e216a3f3c7e710ed20663f388189087210c43a479190861e42420c87310811f3e43987ce8f0f21cc3c3472d912a1cb23c6c8950f191c3e451870e912f2284387488d91321c3a445c8970e1d222644f870e910b227438746e9911a1ba23f5c88b0dd11d7644486e88e5f221437443e18fd60f8207fc75d01fd005639780148e5b1cb400a47298e5200528f0c0db00aa48a28e7c38503860b741dc416780aa06e406e816704de00e40cb9228a3270164968519181f6015c8f9518f8982496a8c1c05f24ad45a6384926c8e371c1438d515d810a464a8a5c085231d44f60429190a26b013c8c142c1810a0b02898c061229544b6077915c88ef021c23b40a581020292050c08101411e8e02f913484b7017c12d4479810e11e223ec08708f9098e02f826284bf017c12f425d80be0972130c05f04c10a9604282a4853b021414e429f810a) (q (ReplayFast.packedGroup 6 0x4d747245301a602076a9aec10125d204c41a8833d26b74b448c953598f9e1e629abc26d0102038416a805923d2075425487850f1249143de8737060e184c34386bd1daa0be499a80cf0e3a03ac76984af1da14d5638e9334a6a70d648c8520f855e483a8afc03701a6457a9a8c32507114d3e35e86488ac340542b09096a69b1574220534b81d60b6c0f78059006a00f4873849d01420a9c14788750f4e4804309924124ee454c03a842b21dd4d1e01c80db037201ec16d806d0e764d1c06092d4a693130427e5339a67212b403090eea68f037c16d805900da1cec96a884d01924ce241cc8390ae54d163e8888aa643034406180752642113c7d5934387c6154422053418062107299ec84d0eb61cec3fc933c8a17142c805533f83ea08c299ec071000e10d299dc541029d4ce625484b1266f033c17c90f6a55f2134957533585f21ae2999c4a91f6212c494a8fb4a63712bc76a871d1da54c0606082d325aa1e02959c35107994a9e98083cca51f199c2f385f5046943862b0826d0a151d461f1930a8e9f0a9c050450b8ac207bc16992b301ba142c3a78f1f055600dc14787a724824c9c036474f8a164acc2b080bb251e030407780dd03de0b4c3a892a7263643841558037051e48dc3d3928124821d3c03884e10121438602c807d02ca3c0497a810106a249f48c98f49248a4382953c1ef05a64cbc15592a724960a3a953c73b0e8e037415580370122023491b8071033613847d8475181ba07bc16992a70ea21cec8f8924b04820a3c1a882ab25ea4b023a8c06d00ea00dc9608f470202113c3a88154a54f0b4c95393098e764b560f792d4a54f0374988806d006e3bba947c50b2566158405d930901ba07bc02c82d300fa4a3c99981651e024bd4080835102aa49f48c985551e9247549538f42a66707bc94780dd26323c9402792c125ea04041b1835102aa464c8ea874300da00f479f91350a9e14dc378860d083d4cc62ae930aa613142c959856103de4a3c777930906a2464c8ea8743265e4c42984c56103de4acc947850b265e4c22947c0dd05a601f41558037251d4cbe0b58eeea61302ec0ef83a9079a0be433289d68a174acc06e856105a64c24285932780fa05ac7be805902ca3f1408092e902aa49f41a8855520b2464c82781c51bff4754952450ba6124acc06e856101764c64817850b253a3f146ff9326a5ab47c4925925b8482496c1494dff8202012c9748351232647543a1806d1bfe00f404a92d5208d4c9e94e8fc502024c6481780dd05a64c9a996c2a7265706d404e532780ba012c04081ef25d205541a8836323261e548ea92010e860a3c0368075054e00f40509047093a44d482b8033089e07d42a6904ea4c71c742e14dff80da00f4823860f0a6e108a6fec17924c60a4a285d30925664c64817804b1bfe37f406e856103de0164169807d01763df407c931100721cec39e91f124961ca43b082410e6e0a3c14985e306a21c0415382ad070e4c9c2855329a5d200b411a864504594c9e1c0819502e2027442680c101d60f5482b84b1095e416c38e9058a64b07d411a5323a48201c2990c0dd262201b401e8fa4a633037416982a924314ace2b092b32632035c719531983de01f498c8e32a63f1c741e8531b83de01f47a39319855645fa959d2b31cf54c5690187a6a6030be438f52b38e924aca97dc5c503cd4b9e1ec8436a5a71a4476a52d18f321f3c1bc52c1a53a3c0295ec07d0f4a45fc1558f24a46f0b4c91b828ea56b4a747e252b39c920ad470c8e8ea55706cc04e52a98e3a0be41e952a7838a4a9625c8758a53b0d648c9876b23214a5617c80cea39301f48bf4561a392158293cc82f0fd549d64188572a4e71d948c8526f81f606e43a58747240e4bcc0a3925f82f2496e1a8921d87020f328fec8310b1e15ca2b0c5612066038474d91fd00aa03840dc82d300fa05b43d29067009649247c4925b054e497c01e90ad243a065404e80eb216e48ac03a926d8e761d043a1884d0f0e1ef40ed84dd060d48760b6805501c20b4c8f481d509521e143c487bd060e1af490e924100e94876025922b2439497e02a80e105a601f403691e10e761d043a18195109a1e1c3de809d03b60c1c07584dd216d496e169807d060245fc3dc800524af490403652498372065c01c91e0a46b03ac917c49d014148ae22790b1245314dc307922787c6107a90ed0b701d648aa90cc1ed00760a3c95a806ca3fb3ca40cc82ab05a601f48fe800522fd483e02081ed22bf023492f828e8f4b01f4154920e8ac302ec3d291c91e52035c15582d30ac23e240cd803f23f9228e0b5806c8ac33ca474d80372432419c06b82ab05a6489c06080ef216e228c7ed810102aa15840ca808d0e96490490e80708ac3013c0f1856122bd228e01b81c102ca228c70a84af09620d4485c90bb0e3a0f4a913c03703be079c0ca808d0e964904036807102ca3f6c2eb810102aa42dc90ec555089e42c290cc0d7055601f4907c1ed22fd472613c8e9aa26b0fa41f386f0a1c3071425792249c2b01b48ee91908f4b3a6c13c87a51c32419a3d2c2b50e923e2215ac2d3055201140aec1ed06860a3c108878f0f4d02ee05d815d056a406c3d290c28fbf229438b47a5a1c207bc16e838506a20a4c3d3924525f20902213c19b0f990ad6213815d056a1e9480c90c71e62) (ReplayFast.packedGroup 6 0x57415386d106353abe17592e49bbf06e498b4ddd87b210d234dc69b019d1e0e29d81548e933e2405dc2cb238d027e04f909d2036430c02c82db00f602ec75792f902da05940b5903b1fce3e5c3a492f502023cdc1a8927d02aa034c8c990f50aaa47540e292a521dd0ab63f3879c8177027c80d807b2186427416d805901763abc97c929d1fce377c81d81b901b60ab479b8037033201b439d873d0e822134919878725aa12a404781d7018212042e284d509fa43ca156c0db037201ec16d805901021e0c07590f3268e3e5c08092e902aa0d4415692468f07020406d81b900ba01ec16d80591bba43bc3c1884d0e7601b403a934b089e43ca6eec08101b606e403d82db00b2407c879934b0fb201b487b873b1bba213280fc0db037201ec16d8059268e4ce47cb8759020247548c983510aaa055a7dcc10102ad377e861929d1fce377c06880d31e6e3d2e0d981de9bbf07bc03d82db00b2377c79b803700da1cec39e91f1249648cc3b09193051e0d4415792f520f23e5c07c819b0e52048404783d70a4a12041fd90e71bff014c20d4ddf80ba07bc16d80590102039c6ef86131bfe43d4285815321ee185c8774dff81ce020403d81c51bfe12a425e93369bff49dc42692010e760a3c03682a70072471c7cb4ddf85b621d439b82a723aa471c3a18f97007201b26eec2db016e12f49a590f500da054c39d861323e21cda3ecc05d0e7d1ee630984428f0712a425d93368e9f055401784408ac3075c04792330f050ab625684af21de157487a4045808a02861a1811e813f02ec2b0805905aa028480c807b04da027c75280dd02da05940b590371fc23e3c3a492f502023cc41a8836302aa49f401b854f0aaa436437890d1038a12e43ac884d23aa1cec120807103d6113483790cd009e182c29b8167a26a107a04fc561014209b480c82ad206e06e4752809f1e6200dc0cc91e0813f016416a807b04da03840dc92ff1fc2059c7c7874f21ae0ad404f474f820249f486c84af2511027e07080eb013e06540ea91e10f1200f43de90cd0602127624e874e813f03ac04e809f054e127418090cd0f7200f492b4353a68a0e22156c0a1055a037475242ad817615840509019055a3cc43ec81c506a6436241cc4d126a90ff61f1844086a709b475282d525fe3f841a9801b24f90d4e1368ea5006e01b439e876124661cec8f882d525fe3f841fe824103d2003c0f5906f10720d4c7c748399d4a00dc0cd811f011a0cf4153822d046a190c307912d251e433486b845113d11f661368ea5006e01b439d91f105aa4bfc7f0807b00b2213441c801b02aa4ba43ec8351048d20e602c82d500f609b4752803700da1cec42684a923e24bcc97f8fe107fa0904123800f0c261f640aa802f02024c2c7c790d1033612b425c817b21ae43642b591608fb31f6486c84b90aaa43423ecc6130952157486884ad0976435c86d86cb26a90ff6752803700da1d0c3de873d0ec20d4497492f501ea3e3c0cd811f06860ff483742ad8142158480c82ad01751a1e1b186f08b33133499843e187c21d72156c2d504da3a9497f8fe100ba020407382b5055a071486c850b21b616643a493070e761cf43a18f8f032a47c43b087bd01f200e408f834320de0ff412386130c2e054c868450b85f245920a9c4cd02a513762f3866687fb0cf41a892d726510ad603d8059006a0124025804d00da3e3c83790cd0e7a03e40f583430ec21e34396812307fa085a156c0e701020b5413692ff1fc2017403d8059076616643a493070e761cf47c7819525e621343b080f9007205ec0bc84a9023e048428480cf06820be41c490db0fb212f441c40d7a43e10e2050c56103de028415580d700fa09b48bf40a18ac20284788826d055a0ad4285816d1cd90ad63a48f6b02d639b2156c56101423c4405d82b509ba06ec0df8fb9204e39b41568353820249f2156c26d03de038403e917f055a0b541d98f6b26221cec8f8924b23260a4c1a9838b0fa237c46f7888a89bb038413687a52026012c0f7807d22fe0a9c73684dd1ed64cac06080eb204a4c840368075007a113c80f92292041137607082d500b200e498891e10e761d043a18195109a1e1c3de809d03b60c1c07584dd20490ad60508f11201615843a48f6b04da0ad470c901282a7157422340a180fa158416a80590176438407081b9014209b40a9816302d23c04777810125d2055493e83510aaa3d248c98dff1e85054e13681ef01c24af46ef8ddd03724b0471981531dde013c343819526b91a1e13680e105aa01648f481d50f0a1e243c092450f7a1cdc18386871e960be496a40a1a1c2158405d935702da09bc0dc80e103de01f498c80a100924ccc8bf82a72656030407591e726424c040368075007a113c7fc810102aa49f42aa911a9ff33f4c7fa92291ff1479e13781ef05aa3ff408092e926ba0d440ca91e6a65701249955243a486075a999c26f25394c8616a9308a4db133422040a184de4c640dc80e103de01f416a8059253a059c8bf8f591f0e0a9c02e804b014203ac7d893011f6649b4990530181c2171c98040a181020274050819523d24784999803d093a3e929abc1b901c201f416a805904da4d5c0b181691cbe392408092e902aa49f41a885551da6464c6ff8ecaa6af038413687a51d1e012c0dc929d1cbe01749ab8195032e)))) (q (q (ReplayFast.packedGroup 6 0x1f402c80fb1bfa0e041e683d106a246448bb875709624c6a346c2eb05b607bc03e805912e639ec0dc868d04ca0c5418e82a70d9a1b441478ed51da21dce90084b124ed1a364b98e7b03723f6c72f805d05d61a3471981990ee51a360dc868c92e70b6c7ed8e5f00ba0bac96c901f1c66483c747901b05b63f6c72f92d900ba407c719920f1d1e0bac141831d0d9a19944b941b18362077a80fc2eb05b6020470c80cf1d1e12a4134817d038a3b4c28584cd1daa3b2c30b88750e6e0a9c3ce831b0fce405635e868e9fb70bac16d81ef00fa01640e09353253a1d9c8bb826524021d5c14782a706321b343688ed509623b42450d29d1fa51eae1d783148ee7135401382eb05b607bc97488b511be0d448c9879524020a3c153831b05121d2634c86648d1b020426a458f85960c6a26ac0cf095205f2213c1b903823f12144c3a907a105f616d81ef00fa01649128759248a4a0492d40fd81420b6c0f7807d00b2027c07e80e901da03c47368ebb1cf638cc7068ed1070a06643b98dfd05261d240eb800324021d1c93b84d5011d03f673680a105b607bc03e8059013e0a242138e0d0b1e37446e98ebb1cf60e1445087ab0ee60a4c07e82b103ae1ea490091f524ee222c8fe817c8b1f066473d442785b607bc03e805925b23aec1c281c3084e1eac94282931c920a9c72f87a70f52480497a92450fc649dc1a882490786464c34682651daa0bb418a428981420b6c0f7807d00b2027c1448fdb1c1a3aec7198e7b070a4a1404087730526397c0eb87a9240201742e291f524ee05f4254856b0b1e3b4c8be80cf1d960bb425d8ed49fb70a2405081ef1d7638cc45080f924363922794c35523250a2614480a105b607bc03e80591d7638cc1c281c301020a4c3d39201240e49dc91084a91cbe383e02e80ce91234d4c7f74289832a028404f82891c660b2c4484e0d838606e481f4891832a027473d8049032e3922144c09f05da0b6c0f7807d00b2079414485d51d763b547698385038612f48f54289813e0bb403e8ed11d760a2476a474d870a070c1aa918c85130e140e184b123d5028604f8e0d202a383c84b8e9b01423ca401b80d320420bac80f9025206606e43a682df21763f6c06180f1216e409c03788910e761d04158828925e61e1c0bc817d03ae03f42e39144a04f114422790ad21620f8c31484429fb70b7c85d81b901a600dc7078e0d214e1cec39e874125e648cc3c3808d03ae0a9c1588289063605e40be888b0d9e03f441890b70b8e15ca3a6c09f202a425c74d80a11e52408481290330372407c17580d3006e015403d920f20ce1d3407890b71fb601bc39d873d0e8221349198787011e13540eb4fdb81a600dc02a903b08a2113c7c490ad216203e4029860f07c6427420e87470902023a3a6d097013e405474d80a11e52408480f80d3204a40cc0dc803700aa01ec3a6873b0e7a1d0442692330f0e12a404781d70902171426a84fd216d1d360dc901f05d6034c01b805500f601b4853826521760c54153915f011a003c3a3874d25e621343c3817b097a12ec0eb856b217242c42e2917d24de3f6a812c09f202a425c74d80a11e52408480f82eb01a600dc0769027204a02e416f90bb214e1cf43a292331032023415382af0636419c35e86cf216e40ec97d84eca04b027c84b80a11e524094810502781da405474d901f05d6034c01b8f8901f2409405a82df2176409c853c06d04ca49ea812d015204a3a6a84ed2f300f621340bc84b1095e0e0485d931f2171409e39d873d25e648cc0bc828901194096076901f05d6034c01b920f20ce409439e9233011a3cde1538f36a04b03b4036901b84ca406a810ce9b01423ca40698037212e405404f90a705ba0e140e19021241e1d243b1877320ce1d1c39d8265011a023c03782a7090240947c4903b216e409c078903303ae171418a80cd09f9409e74d9097214e0b740508f2901a640849079067006e40543a4873b00de1d8c1328747011e023415390251f1206c4813503b809e114491590aca04f3f9c04f50258e921d7c07c8427023e04840f4833d07fe08b402990aca04340540508f29013e407e0ca81991fce40ca80dc2c706293f9e07681de9f2f15ac0c04f3785060c526efc5d503c9166e390914e81433a6c04f80a104ca166c175827724ba419a2cdd015212e3cdc81990a70b363a6c06d8dde9e6f06cc79b459b8142027c74d81950b353cde74d80a1013e166e92c827720cd028604f80e901023a6c80a9097014240cc06d859b0ec6429c1758f37007600e48338f89036a496279bc0db0372015403d806d0e761d04920876525e61e1c0eb8f371fb603ec92f84d89e6f017406784a9244a0b7c85d87d90a16498485b47638e921cec0368003000a22823a4c38505ba4bcc9258733001e0a4a2cdc0e9032a065c7c4804907f30b2c04e40a1813e03a474d9097202a166c1fc90a705d63864833803b014202ac06f90b70e9206bc79b8f888e93175c0f240a180da1cf43b081df035e3e2407c80a087f33a6c1fc81af1f1203e401c88a10e6607a40f6877520ce1d8c02582c9023e0cf4141822c8e670e140e181788b37027c07492d887f33a6c92c9067007603a416e83850b361e9c92080730e92166c3d3878f007607b407c834302ba1ccc10b82a707f2027402690ac9bbf0b741c28dde9e6f) (q (ReplayFast.packedGroup 6 0x4502224c26504d24a3474743f9815a02ac06887a710de0a3c153831b0d7a1b3c96942c985d63864747826925aa1d7c96c8170856b02840f7808d01560ac63a68eba83af07bc090417f9d761f347244121870a0d5498a8292823f39240cb8e7a81fb1a8c38f408d81fa027c05082b10892047c7c7901904e20484798803700da1cec3b293531fc204040bf873d2466023415387410f0e0b2481b81b903ae0ad407890d70b8e49f486c42b58e76200c17582b506360c5401580c70d7a18f436686d10886436c86b90d105c612c430b868e8593040417580ed0636077c0aa81e7051216bc366871e8243047c7c781b502410ad60dc807b00b21cec3a092410eca1e1c9a981d71fc2017470784a9244a0b8c86d87d90a16435c2e390d882ff40640ca81211e6206647f39036824309c480c80e9056a0fe208fc2710766406417e80f9007201b439d873d25e648cc3b0859902e2047c090834105923cc4046808f0cfa0adc3d787d110620e240bc817f038a167e284857285934064138803900da1cf43b0859902e241bc39d876526a63f8492082eb00f6016404080e924b20b2470c8e0f206e12a40dc922505c60c6c14486a321b51666138803900da1cf43c6819503363cc407482b524b2027483782a703d6493a224c2b101fa406470980a1013e0bf486382e1038609c41aa92ff084e3f84837828308920b841388355084e41bc0e18e1305fa03e401c806d0e761cf497991f1246609040f485991e62066c2cf459984e200e4036873d0ec203e415a82c924b208b40ca833d023d11267c784491e6200dc036873b0e7a4bcc8f892330482003c2cc859f811a05ec89d808e8b33167c97a444985c209c41aa842720de0b2492c91c7032a40dc8f081d5000a1e149228240884f07ac94f91db04810ac607e8ea482eb133c221417181f2011207ec0a1013e03f40b88175084e3c4413882b0885f03c495042b1806e37c46f783b305b607bc036873b23e2492c8c98293051e0c9c1c582b12689109e1388175084e1cec94f806d202600e492c81b51ed5109e17583e185b64b520bac27107c207140dc82eb05b607bc03e8059085e11242138f1f20b200dc036873b23e2492c8c9873705260d44309838102ea0f54394871d07ae416c30b8599209d1356266930a88931354217c3e10382071417582db010210bc22492d50e7601b403a8035007a00e41df805d0d1a3abc2f1850e8d1b386484945e381d20204175844f0bc6383c70c9093099a42322f1cff91eb1143e70c9090889303a404081c5037202dc17582db084e416402e8e0f0a163abc266905b20ae413c30b844f0e561cda217c2eb05b64c2494f43e184e20f840f782db08920a3c15382eb261210ba0fbc1f7068910be036842f007a00dc01c8f3f1dde0a0c307834d045d135617582db01da4b5439d806d006e00e40d88eee885f4a7c03680371e490f8613882db07c21cec0f7924b05260e048f8919306a20fee17583cc87c309c494f80e905d60fec92e808107c10fee14180e901020bac1f0c8a100ba13520d7c26b035d0efe70c88a0835f03a416d81ef00fa0164132925d062a0c7415386d10d9a0a3c8488773212905c607e8171013e02840d7901d04e23c4401b806d0e7647c479441afa03a0efc13881bd20160f8439d929f00da404c01c9259035e3daa1f0c2db03de47c49259193076a0a4a1dfd01d077e402c13880e905b607bc1aa91930f2a1e648ea92010f0e1d0c14781d500da0a9c0ca803501390efe80e82db03de09c41aa91930f2a47549008743051e01b41538039238e3daa0b8c0fd01420b6c03e8059013e05c407480ed01e238341df8f3d207e442c01b8271253a49240368fef1f3a1cec080927d109a12bc88643bf9c1a0b6c0f78385052609c4224417181fa028413880fd01420b6c0f7807d00b2027c7e983bf03860f8479e803700da1cec39e91f1249648cc3b0919305260a3c1a8817102ea0abc97a808f0e52420c7ce848107ae048429283fb1bfe43f21f0c1c31c1a0b6c0f7868d238e3e7407c803900da1cec39e924b0ec20a4c0b880451c32420a1dfc09f014203f47e982db03de01f402c842f08920a4c3858385070e385c79e803700da1cec39e91f1109a48cc3b091930e6e0d4438083bf25e60f82224c2db00fa01643d392012482491493b806d00ea1cdc254803d006e10ac3098f3f22a23d0a217c09f014203f47e982db0a1e1a34217903f24924cac7ce442f8102017416d81ef00fa01648e38f9d01f200e4036873b23e22134394873709520f5c21780cf220a0bb4224910f0aba12f4886450f85b607bc03e8059070a1d8c14981950f4e480492c9241248a49dc94f806d00ea1cdc254803d0856184c844915121190f8607c819b0e5205ec04781210bc610bc28783fb07c13f4e16d81ef20363fbc1c28763052606543d39241253e01b47e980371fb5406e16d92fe9fb74964780468d854e0b2490c908281fb028404f80fd0d1a39b24b9c6a90e3d1a3617582db03de01f402c868d018603a407680f11c6639ec7688199037225cc72f8fdb04ca406c93b87592402210c149828f07020a9c1e883170e221af436692d2a03712c425684af1daa3b2c76986290d9a1c748ab4fdb83720b6c96a817d0f0212c425684af03ae3b547658ed30b8a157438e85c092e706e417582db03de) (ReplayFast.packedGroup 6 0x33a448c4cb0d6915de284857690eb0bc41cf83d48f9b01643fb922323aa489400582428f5f01fc25b884c8f17020407380ce8f0b006c11647738c3a1dc6430875c8ec70e141e1475f88f611fc1f284a68e9b03bc6ef4713839607247f1468d81be034c06e8f388bc710dc2ccd2dd00e1163e266855702ba15ec0ee85ba8adb03bc970450f80ae15044499179029d127616b83b8889317b4330442985ae1d643f283b887bf00f4226843705634b7403741d985da1b3c0ebc4c50d69074e08492e8835f16cc0bfc5190b0105c6084818a82bb15ec3b8412185064a2a071c357028d0366366831a8177183c20e409f8316063c088858080cf0aa40f69236808b027c0228067212e3a9405d816d206d035e39d807081773a9480c807b04e205940b58fe11f1e040497a815524fa14ec2aa854f21b243440e284b901763cc401b80d901a6035a06cc0ed089e48e486b40d780b201c439d87ef109a10d417083d707b2431c866836300a214dc3788609083d01a603d805905c2070c8eb4067808a027c0b8812101a202b406c806700d2036c06f80d301c6402c82b8f1f010205740b281af1f8a40fc08082eb0fb2383c82d84c125d2055482783510a76185c06b919281c748e47a3921b03b1036673680d9024202b405480d102e20b6c0f78045013e038c0eb8dd11ba639ec15880d503a60bac0b18e330892397c040805d02021f6475792e902aa223c76a8ed306a20d8c29d854f1d96464c37886170f2a1e643ce85db10ea480442087e70526168c2d3868f070e15b438986772281038e06c81211cf6038c76840d98242034491c812101a23b4406c81df036638ca090c04502fe04841ef816d20150f7e090817f02e20f7c02243f98bea4c4a1efc2db04e205b49934289851212bc25c91188513448c256911a836318bc378415d82d605b47be412182fe011404f812102d605747b54121813e01140b8817f02ba04820d7c2710361048607682db02420bac0ef81e7032a0a240d7932f241e0ebc18a816b05063e1a0ecc16b1f6106be0ec82eb0102383c25485b1035e07140b58fb2835f0bac0d7817c83b305940b58f5882430b6c090816b1f3905fe0b882db03de016403e8045013e05fc7368e7b0372075c0ec80f10562058c1758e5f020249f497481551da60d442aa8ecb097249dc3ac920123aa0a3c8c98895054e099476a86cf063107660dc82db03de016403e8ed102c6397c080927d02aa3b4c29d84af0b8e49dc426875724021e0442082930b4605cc0ec43bf86ba473a0ebce7b02d239220d8c2db03ad05fe04f81b102fd0b26175831a836303b491c417f813e03b40d8817e85630b6c0f782b082ff027c076817105b607bc0228ed11cda39240af8e5f00ba3f9c0ca817f05d6407c0f38e330ba6483c7698e8f058e0714257831504ca05f20b8c0451d3605c40b69032842f0fbc1f686f082e3011474d809f02d63e240aec0ed0361047e3fc8434814f0eb409940a180fa0b741c291ea811b48041494045813e028404680d10156011475280db01be034c81b90d71e6202ec8f180a705d61b442c740a784d607ac7c790c706860d549688240808b0234068811f01b6034c022900b1e963c42022c08d023e034c06f80db015a02a405580d10142027c0538f1f1e8e01140ae8f3d05d609c4960810125ea05541a881df03ce14ec8c982890b8a17543cc87111e9221042d3415d83de0e1414987a7240e49149108f0125ea0d44091c271232501160908f3d05d60b2477780f902423cf417581ef25aa1d7c0ef81951bfa01141c08f25079a0d448c9879524023cdc147412184e2075a053c08d023e037c06d80d10142027c04080a7009209c409082eb0176415c95a87d9111e416c1ef904e8243029c046811f01b602840f780ab0246048481f412383de471c153828f0f4e481c922919306a24bd497b8890814f023408f80a1013e0fe413882eb0102037c06d81ef014e02ac068805902463df482b80f900724ad43ec888f20b6413c30b873710ea1e54153872d07b2411c026922e82470bac04080df03de02ac06892d50e761d7c3c58429007201cc091815d03be0a241df805d0fb23abc38f415d85d602ac96a80f90ebe05740ca804482bb03440ef412381f2143c0b8834302ba06540918217054e100c04e804d222910a617580811f623864447929d1f0e3eac7ac803b0fb201cc7da844d0c2e3e9443a804d09390fe6046811f01be036c05081ef014e02a40558059013e0fe481f8f7d20ae0e1407c8039052637f43d381952482491400a925907ae40bc13580730e6e10a430982b5209d0fe604680d11e950ad62608442823f39b404680a1013e0ad417585991c66036476882c9023e16640688e3301aa39ec06c8ed105d607bc94e8e5f25ea0d440ef91930512491438883f88b33047c17580d10b3211241348ed11d1e038c70c8e7a8b33012404082eb01a24a7472f921b1cf6038c76887d9111e3b5476583df8c2e4cb443a411f85d607bc05480ab023e392498e8e3301f203646fe8ed107020f341e883510e220fe4922919305930994217411f85d607bc05680a9015603440408dd11ba6392407c82c9023e39ec6fe80e3070e3b44224929d1cbe01743ec8eaf111e3b547698ecb0c2e1cdc43a87950f3a47bc3fc87e702f61a3c34a859d0ada19dc389843b07be))) (q (ReplayFast.packedGroup 6 0x174132863f0c8e14049809317223a42cc7fd8ecd06b223041b7871d03ce447c82882e30376036c3cd5301819602fc2809300a62f236c46ac8cb085a2352983d3072612451439080c926224c4c98ac3a507994c4e02f805d06520db2988c8c711de0ddc4815309817e079c97f88c6a60f032c05f86470c8a140447b930183ce4bfa47bc8f711954bfe02e92ff1cc2058c73e52ff82da05947e348f791c2235c46c8e7b11a123ce47b842d11e54bf611992fb875608c297cce9704f2426297bc06104da09c47564e7ba43639ea93cc6ff24f246ba979c507235e17244138844a28b032c05f9144a5e31d043fa844f086a001c037449d837a1272970c26d060d4b7616a91f8a5b3059497e472b8e56090a96bc6eb0dde080a96ac2a5074e0a7a969c1eb25a30b8c12152cba646205a203c4ab0906117c20387ed8fda201a960d17108854af631690a6a56b030c060871d0d754a961f28476a3cb06f48f240f981f2066c0bd52a18af6064a94ed1bb04b54a3e1d4809ca51b15bc0c040fb838203ec0a7528b80ae07243ac52898a364a161f986f0a4df15f48aa526185b6092292fc1c7029d06be23481aea4bb105c0278610835706ac09d525b899619641f98478a4b322244358652906f21ac41b52578ebe128a927c16f071526764ce924f12aa046c551524f822e0474500499d933a298408c8beaa49301740aa8027019d48e602f825d0052033a8ebc08b23ad48de34f871ea467144437852218cf24882917c4032457177c2ff52298a3216047a3855ea44310042ff521b8ce648662018f388a4f1b8c2938604a41f21ec364520d88e212928fec5dd0cf217fc247881110ad47ae33e808b092b22244078494a3d316442b951e78d02178432951e382da173a8ebc1a3234214b28cdc01b25e1463602680a4a2ff214c43e517d90da1b7c295506586ae41928b2c7010bc245021a9c6f5064e0edc1a951618416181a8afc4e10d85455e2ee86f32281453e04380830b093c0e8a78f0309063bfa8a7c485090e3fda8a2c6cb0a0144ee31f8262a247138c3cb511ba03a172a38cd1330e313c66043808509ba020401580191e3144661db8faaa22b1fac887c8230a51443641187eaa21719fc38c4f19883e129277bcf171e320e1477b507390aa1f0a79acf7103323b8277bc08101063bdc78c4f23855e0aa479a49099e460aac83948ed91da082410788f891db23b41058908a20b021c04084f309453d8e04380830b5a161278bc0851ec63c5c0cc819b1ee53c5e7b18081010a3b940cb8f16a023142429548eb810e020c78348e591ca23ac45f811d11a523ae08c8117120d239645a88e5023623aa807c703028604642a2919b0a553ede3e388249e9f020404280831e0a403c15590109e0f144c2c34ef79e0e0d747a78fb7033a3bda87ec03700d9400631186f09ec3009c9744f078102020c8008f61033a3c1a87bc8890e721b0a3ebc86b0fad4336444900390aa17fa7b1c081010a020c7849003033a3d8a802c86b0ca924fe4528718927b021c042874886a71c2c1a9493b927619cc336893e927724ec335893c9e3302040418f0b9e1643347bb819b1e313c2e7859004a1eb140425150f38b2215d2877c08701064c0a789c19d032e3c4a870c0870102128a86dc739111143667658528a1af1a643694f6590a221b436e86009e173d940ce8f0aa19b065c0cc8ee8a18f0bbc0fc825ca18747740a34b1585d207c413e825c960f2c6c58a8401160d42ee36c86e30a8542e638286710d1221b4454905886a719c41458352a16f07fc10086f0a16320cc42385caa15b01f41698758a14f07c413f825ca13b12cc1ee843b2596119284bc5d30b811ca602c81eb0e51425625b83dd0c2e10ea849c6170871424607d8148a11b3d2c23f508980fe12d4426508385c2072c912506784d607ac108505b873e062a82cc6f90e31415e07680cea09f133c22350478da2130427f503f85ce0af40f9829ca07700bc7f7912f026540de3398f8e9cdb146473650338bbe1812817c05302cd409e24284831dd50ac61588434a04b133c38f502181de039c7784599895a113c2cc84388c5f15441f7871f0c5e110a3d6c7e70f59407e31a8262a03b212c44b501b810a0bc406750198cc64602809c0f701f63b72805c10f0325052602b81489ff3014c0194fef8bde1bc27f1c0c301821c7435b4fe185a60c0490692689fb70b4c0f682a9051d3f4e35f83069f8b04240ab4fb58aa23ece26684469e8f131c7a3431f873e0bc41e64317863e030418b4fab85161a0c8644f9d89fe17627c7c5dd0c013e26283852a9f0f18747bec85b109d3dae2ee872e9eb3212c4574f4b8a32160a09dc103031504d609d801b02693d2637988889e8f0fac221442390a621a220cc419003e108a7a1c8890e721b2279fc04d09360f9420d4f3d8b22172a79cc81d10a217fc37185289e6f144c29c4f1f86520d3a788c4710b0d3b5620886109da714ac765c823112d3aee2f386609d3711c42c04e8f8efa225a73dc8470b9139b60c38582834320943bf81a09cbf1424724c835103e14aa70cc2f107a1385e09585389c2717ac2f480329c1b134c2e443118a261602185c30b062137fe6ef85d89bfb1a9435180cf1bbe37c627c85d89bdf1a940674ddf83ba033a6e9c3f7093d374644583250fa20e32450c4c309f2) (q (ReplayFast.packedGroup 6 0x496638385df0cda49629f4c6cb0e3d4f9e25f8500a7cb11fc25f84a6a7c7073c80e538f810e00cc098938ea6a74d4c5414d918b2a364270bc4131c2d4f8629c810302614f7e08e919ea7bb00bc00f8136a7b7007c11953d7804a4f5a9ecc51b00654f5e065847ea7ab0fcc23f53d3878e1c9a9e8c30b0da54f3e29693cd9046215a9e5c4cb05e60a94018847ea33f44ac8cf8f88a79303bc28053c7880635629e2d28908fd4f0e2ee86732199397e72f91e8a783139480e53bfa28647a241bc83723d14ef643d86c2a243167489053bb8df21a1438b53b9a3d234e29dad3b51b154ede078831ca24310b489053b58d0a36129d9cb0106e230ba6a9c6830d12354a9d8c2e11e454ebe34186891b0d4eb608e811b12b94eae1f8802f0abe4a2419892e8a3d314248f453a9a2c61bc29d3c51d0de1417682e8e7ea74b14740a8855ea747047408d8948a743014c20f539f89e61d7a9cec4cb0da536263408d88a73710b430d510d864a44329ccc40323114d869b08d56a72f110431b4f6b8dfe3daa9cac415272708a430853918d0a41629a9c1cf13a54c063828f42a5e307e417782a49ba31c2c6e846b785e61ada06ac7050e0e305205dc053017502860e180a0807f035401f52e18df24c0296cc0df25e14a8e16b92e09e4709c496c440787b6101a484cf23121147f620091fc9fa703947e9508380b2420a2ccc0df0b31143e0e4850e8ec70b743b148a385aa4a8a39ac0df0e6900e601c88a2a51b0714946522f8cda48ba833c03b20cd424e25d9092a08f03c4823532f85d6415a807c507201d0486078812081c7071c071428d85ba0a3244fc4b7113d2276259889c9137072c44d489585be2252449c05b1125479e0299352a06719b4819515d8cd6479a80fc2f7203d02460698090a1a7189c997474b85e21d2a867c65b22b91e4e17787929d4f434c867844d1d4d4e3e1f28538a71b185c395538b830e16129c4c4d105e6033a9a1c4cd26854e1e27185c8a70b1c144445383830e4d2a9c0c33106d14dfe08d8f88a6fb21ec362537b84164de633d8f8ea6ef0ba413047f38fe6000400682b0a6eb098417b82e90da54aae07392aaa6e707c412f53718ce617fa7eccfd904894dbe06e872aa6db1bbc1b651c384fa470a9b5c2a925714da626582f30cba1ad2395cfd90e554d9e268871d0b7d49860f79260a6cb16d47a55363a6c64d9433a86731ad94d969b18dc70cf235da9b1c66b0cde19b46b752b7a6c24adc6aa53618d0a1a0c6a8535f880a100c582535d8ce6181c9abd17f0d894a8608892a0a6ab07ac1708240a6a70a0c15e860f03e608c29a5c5130b054d1e3789135268b17c4019533987c644c299bc62902e9452e0fc914aa6670b841aa91f2a66305b406d806c94c31c7c1e84a43899215f42df4a3b8be611bc3304a39947228ec522820d149d28ee104820b14c128e651c8a43041e28ea3d5c0ed0f56077a359c1f104c51ac635880cd0d653e1e2ee90370d0a3e1a997c6eb050246ec996c2e904b94a0e9418180a657013404e53298cf217fa968c61725a14c9e2258ed6a64714242944561908e173a01fc03f0ac13b460f58ed0a03b40742e75321832a416a98fc5d10ad616ea98ec57d03191d2e1c882c081c306ec07081488e8f49a494090ac847f0d4418f40f78a461bc2047c03f00f203dc0dd808f01aa1d2c3a39207002a213411f8146811f067406a808ea63700840d38393031515860ce8560a6331bac29c4e7d9cee39f42258e78a62f032405f82bf06354c262258e60a60f0d7444053018d0a186a97bc3a903194afe06e826f05aa21340a4873b000601b285dc1ef23f11cde16d8736884f09ac21347b78f1a1eda768c26725b938d676884871c69412685d861aa08b41142279048a487490c94f505da0ba113c82951658bbe19b43005161900a1e528a2c5dd0bfd449617092be9e1f3b7c0dd8eda8db71b6c804819b1e391b6e0ce81971e1d150e37386db0a8542463b281469c7711c43304e3983824242713ce271c7638940cc8e389c4f389c714819b1ccd389e0ce81971c4d42d6107867b0c0d22de48988b72142191c85a50bd8686180a85ac92109ca24b2850d0a126224c4c48550a1918e0dd44774fd9802600142f14f51864619c48b24e9f8cf64582722c507235d23ce03088f31c6f113c47bc4511f4523ce03088e39c8e112c72248db80ba236a46bc6732235230608d852e87bf0f641ef48b7819601748a288b7118217042b1931711ae236e46888db02d223860b18e3691b7017446888d99c9e057c71d48d78042005c46ac133075a04da468c16d02d605947a848cb84921dac0a748c1916e017498b88c102ca05b47e448c180ba398c0b18e7e916f236c8a2805f00ba009400b88d50ac6235c47188cb11a21be42e4884522661f0438b83b30d0a0dbc47088c10c8e190445b88d9083e08f420183571fb1235646d91450196018402f85c111ee191c46a90bd1d3e42d436890a104f223ca46ad14511b6032c2e088f70c8e449436888d525ee22da892c0611dae447413888f291ef184c06580c9017e018402f85010d7242f488e86172249236e8a280cb017e017c46d863f0c7618e445b850111ee158c2e08ed704e242f226bc7c109ae22ba8a2c0c9260e4c0498893132612451498a8720a62f02fc0f353018ac6032c05f806100be) (ReplayFast.packedGroup 6 0x11fc018802f003e0fc49c74d1781aa144c2c18f51074e19045c7863b1a2d36d68b5922a9a2f345c320845b17961bcca0292589a2f18ec06a86f70e0e2224435888510a64e0c28985830c82345a6cbca8b039e276a68bc39708b61bc47c0801d27c20fdc9158cfd283233da673c20f041a2b1a5d7c591175d310e2f886f0986b0124074809c982b03341e94c13841a2b22606c59d1b2d301e3368671149d2e3e33693ee97170fdc08a853890d321a442f861c94bf144c3e2c053009e14e206ac0d5199a190460383a7273a03543e2863b08b6297c33f86f724b2332252fd1b114be1bdc383845b171e2e2c338942b11152e3e37b8b8e980f18ec06a939d0f8a0e9c8d88beb0cda1bcc22d8bed180e297c33f9420980f1bcc22d93ff17e12f9e344941923a641625d5c3310de12df619883a28c87137c650447ba832474c5d740d58c8603543e2918108b603f423d847f27560ea45e78cf119ce336c9ef8a86967f19ec43646438c8611ee3e2847a956b20dc9154ab3880648bc41bd10f10ad190e41b87c50c8520de06a87c52302116c1d380fd07521c7c23f867f275620dca174ab1841e083456048378dea4964541811d106d297e23f83e527ae021c39283c9019e13dc36980e9094d023e02c808e906f33b466b919f19c503563e280d508f711ec1d38b7c81ab19043e2883701aa116c1d38a5f07521c1437a8ab5155a294455b91e90cf6450a52fc3a9157d297620284031a2d295608d852a949b19ec5b64a39880614a241bc0d50f8a0e9c320883708f62df241bc3a908b62ac4336883714aa177c33686f50c8e28e45598601109e2cfc5264a558dea295241bca5f14ce297441b942895631c1c37a8ab115762aac5d58a4e88f712fc23d4a4d949a505c5554a559576505c52a4643874e190a5d7c6890df21c5a5d0c50921b12e7e1a0914081ab1f141d3864301a92e5e442919710a62d0e1a286e50c012cfe41891e888f713cc23d40d5832a2cfc22d87c5074e1bd406a811d16861c148d8847f08f600c4017801f07ca08d409c8b9f09e633e45cb867b041e222c7c2883108064ee46a14b9f8e0a047422d8b7d19f22e5c37a867b041e22148cb881f068a1b9c2954b97823a2e5c72f8ba096fb46c461a847a96871bd46d88dc9175e1c24107867b110a465c40f93c72805035637a845b180e035460a8c1316862f9c33d888b106247a46218c0c967f0e9c3e28643273a0e9c59f87c516fa310c5cf4c358bb246c423f8c35273d2e7e08e86f508b636d492c8689282e116c31d8b9f1cbe2e526dac7070dea116c9df867111162194a0c863b1b52397c6da53bf9726397c5ce4bab8ce24efa5bec3a7167e04743e28b7d1755310e8d88c4296fb1bd4383866d110a214c9f6922f041e2df25d5c7070dea36b45d585090ce23b4a9f7c67116d14e763e2847b25570e9c8d84c458232268a621c47f273e13cc2ec8c35803e4aaa59fc7070dea2cfc3369422967f1c1c37a87c5074e2cfc442881f0c8606546018509133a14aa59fcb3f0c874e74321847e97cf03545f34be1a802215a567c20d159d2d2e2ca87168f8b0e9c5f0871f0cfe1f149f78ccd27ee48dc22d8b4b16c2332c6508cc30ce2178438094249697116c5a58c45188630d433885e10dfe5096216865310d2217c30d47c58c821f129f7d3651ea30e4c39147c597c20ea43e28a870e3e19fc1d4845b0dea496454147c597c20e9ca18845b1ea2047437a923719f22db467f867b041e1774a1293ef0f893d4637a871f0cfe4fdc91b87230726160c282870724b22da467b8f51185150ce19187010e5d50c65e7942f8dea48dc22d871f0cfe2cfca10d25928412cfe3368671167d50b62f0868927352f863208be0a8572194a0c8cca97c32f841d38bc3199a33245b086f7282d2e2e5c493ff17152f863208be0a853506431d8a62a1b31bd486c4bfb8dea2fec44b4ab38bbe19b431d86011566213c4329418a84f046c4a54be1874e2f8437a8cf916da19ec3238aff1a0e1c1444288530c764dec67f5425868a1b9c29593cd0c014dfe1bb897a97f7208c9bf4be1874e2fec5f0541b89e617625fdc7070dea2fec38386f508b62da4338888910d619c467e94190c7633da5fdc66d110a214c917941b16b92f8637a80d5284a2d0c609867b110a214c40f8be1080646245fd85191e960e5c37885db0bfd509606a942517955016a028bd2a84b19b437a9423910a214c9178bbea8431c1c60885e1111221ac38f867f0ca5507e02580a4971f2e3ca0b8d82a50b0fc4942541d82de160a8d8c0c32361506e37a9417841e4fb2a06c66d2819502e3368405282d4e76018801f2815190e06680c3273a190c18a54198bc21a2432954178bbe1c1ca095415880a4ca2a09c88510a64ca2a08c7c70689503ea07867b0cf22e12a07cba70cfa35b2a06c6710cde2e0a8d8c0cd23624e725f3c6f51686304c5f3867d080a022c249c8971022124aa05c3f307ca1844321822ca81341cc1a2540790ae21643e388232807500c1a254058d122f32a01c6e70a595006411852ea7ff1a2492c4f8187e617da7b7cf6f1f02066477a53fd82de3d2a9cec4bf27394fee29081890b054fe625f84788f8b1f143e388230e1e1b7c29653f7878e1c8a9facecb0a5d4fce2029188a7e3165488d53ef880632b29f6c7070bbe19b49f5d16b0c01))))) (q (q (q (ReplayFast.packedGroup 6 0x15c6384857091af1bcc46b51ff80ae47fa214c1bd0851036617680d8a487036c921552586aa4d5290fc617212a487c12342918c2e0a44968552388a200f403752d98f321d04036800504850ac60b092d9089e45dc446801100060ac271cc07b1c712cfe3798b3e9ecb1bcc7b255219042215474f551f80a2461c099551d8e3e546e17c8722aa331abc390551780a2106a6f7c0ef24a11a8e3518deeaa2b11a42c051a18a12046429591a12365544e1769056aa2316b42ec550f8b2221caa86c04d00a206daa85c6630f2618daa84c081010e1292a83c083010e161aa82cf47056a127aa81c15106d95406a5d93a6a9ff020c0439305229d53f6376836aa9f7093c1e854f987a20daaa7bc25d06dd53d60288136a38316543cb50c189a6470283cc69d29d21b4a15bc28b056d41be2d58f4a993b1c2c3838c9c991b1c243858c8ca0d7103c28a85389e571a5c3314f259e4a41e4155906e921324248608f2b056641aaa70c08729c153ce2838d26a9e352eca7554efa6061614a76c4c30b81524e0c29492a9d7146437854e3819a538aa74c2e705da198aa73c2e7053953961758314a9c7030c18a4785805a1e12a70c3e50065537e066829c851312d414454dd85e20a92a6dc64f051d53661f88476a9af05541b65439a99a4e9ca1c54d58cfe198aa69c2f504b94e769ce8586a9a30be435d54cf899a110aa66c3290de143c66128591184d43a675890e9089a43c2a64c521030a5324a65d3e10b0d53262c0858308f206148b854b599c24c8c6634adfa96a2b7aa63c36d298b043437854c381820f429fac6f527e95306333869d053952fe196832f006552ee19994baa92b017c0649494a97b2e6c3695235809a48d25d2c54f0de12e6e06080c30d752e465d28b9b0b1a2e42a5dc335006552e626184fca96f3ab42a08e56a96b0edc57354b385ee097295fc059257d52c626f85cea80b50145e754af8a3a0cd437854ad8a1a16748d754ab8dde0da26e8c6f71ba152a62709126a8d3309ca3489d0a8bf517c50c859d1419529e510858d142d529619d86f08fe7016c3f954a398ae0edc61054a1a32e2b42082c105020e1bc2a4fc0c303cd527619a8368a2fb1bd48be549b86ee276aa4cc1e7036d525e0f780a0a92b01741e8836ea92714842c154918a3e11e23afc6830a05119e251875f08ce459a443c505110d3fde2018db49fe73fdc72d844f1fe5523e06083d2a91b0f8c22246538bbe194a6c9c5090a0e364a58fc507163d522e38287071b19334e284850719a54e6e340939aa77b21449de535d88064d72a11d42311151c5e37d92550e2d522606185c2a90f476481b5483880a520aa42c3c90d4b1a9439054838806343a6fecdfd0e3d520634093eca8ff13d427780cea22f1c1c88b53458bde4d12a3ec40b0a7151ee288853900a61074a3cc0310461495692a8544a8ef1b9c2ba5475827a0dbaa39c21b044a00ca7f7c68327d9146e28d8feea8e34f34991546f8b721c7a9f6c67b0de621b444593ed10f6219436282a928b91d1e1698746a8db039435f82d924612b3e1078acea8d710142018d189a2310146885275a4ea213a38cc71910f134462018d108b471d5c42085a2a8d30dd457c54678e46514c2dd538f880a4e3aa32c06b281e3a7a895c80110ad2b3e5678b44a16342c489552eb809e4baa80ec4e32039518e8d29322974f2e9c33586710cda2ea2a30c5910b2a364aa2fc5910b2a282a82cc59120b151762ef86549b6b1c1c6da545b88064c8aa2cd17f0d91515e2018ba09cf7139473d50059112177c802545586ea2652a29c72128a31344391544f8b6e11a42c254218062148a9e3d421278d3c1e0c38f06a89b1fec22c540f90ae200422c540da81a503aa25c831109d512610b930aa88f1bcc9f65445880a4c8ca21d3cd0c0d51062028ab4a87f1384247543d818617028aec45b22b950ee33f858b0e3d50e628d9148a86f04340ab543591061722a18c2ff15e550be17f86c4a857146c378542988b6374aa12c8790d85508e4188574a84320d440f9322a82f16549dd48839096220aa01c4e309be32baa00c4e309be34929ffc85b10f14fbe17f8af8a7cb1a0c37e8716a2fb1724423881d22f94f862648478a7bf162c2e453d7823640429e3c5090ae94efe00e803108354ee62f286f09b631c1c6d850f38a1243ca736c5b51cd94eae27282ff1e854e7e17f82b6a73b13242e050f58102021c05e80c721e94e3e28390d8a70705541b752ab899247a6265871ea3a717843408654a363058c2a2519f866e0ce40195197a32e0dcc1bb8adea32f26941b88964a2874f942525137894a03ac280511d984e0dcc4e85117911620c489b510f87ca11e25c2cb850cde19c43358b86a0b316546694f85899e11027a8c2a90d8936c638287091b612e863848ba09daf16542e444918116124272fc20f22d935de2ca91b6975b10b49704b85970a35dc33e8bac9b930f9423e4b858cea19dc5c24ba79b9219dc3398ba69b93371c33d8bac9a2f012404e4ab7a22e44742268ed681ab372406a85671a2e2f3c06a93831a2e190454385130b060e4c39183a702de33c455b8a4d19f12ade37b8d070e0a225c3be8ab7022e275a55bc19f039e275a3bdc77b0efe465c38786e10689294655b867b14a1345e68b8dc99b9203526c8c5911b2137269eb83a92556) (q (ReplayFast.packedGroup 6 0x3b943c990c7054e0994a3655ff81ca0b6438a8ee905ea389485392ad0cdf09d4770449387ba0f646ea8dd70cde124aafecee7167b0b640728265089e4e3477186bf04fe3b8401d8b3d00e157ee2a98158abf344d401955f78c2e0f6425d843aabeb0e441d7913cabe7033c35180fd09861b4a645c707191548fe5178abb1b0632648d08dac9f9f30a41db8c5e9dfb15343784b71968e2d441db8b708aaf155c8dd4ef981b648fa525ca4b055e0aa477e4a4b9df20aac7e74a4594ce28224bac9752be6292c08d8a44abe7045c08c8b3692eb26044a1811d12e9322e384870b191557c60b681651f813ec68138fa6890f57c47d884871de157c624484831ddd4b2e16b92ac988b037c9658c44abdf05840a65529899e54a431a8031261557b62d880fcaabf120c622864f102a201423053ad86a22252622c4832abd298e4ab8aa50236298a533d3ad188a299a724d5eb12c90e6e378839b0ccd15ce2848e490ae557ae57c81cf14793c5e2df8f17019d57a6087818aabcf2b445588afa91c319e45b948d991a2238446c55e586e6271aaf1c357134953fe00e8031083d445e3379116a4b302f40f24fff89c6173a7b9d5dd0dd6541a784c509023214aa488c28b010e0204042808301163cc4784845d02e6244247cc8fd09ba23e2208c4112a113dc61d681de9ed305541b548d591d6009c00c88d49e2f031ca7f4e3f8102020c0db80851e2e38fa7afc2af05563e0a7a9c6f324b13c5e0428f171ee63d4c0b088b49e6b3cd47af4f159e2a3ffc0cd8f709d0b031c47585670ac616ea36dc6db1ed138ae74295e31c560aa471755e385560abc74355e1818a0f32aefc08501060f1c5be490d870a2432aeec087010a199a96dc537083d3a8644992db25193a167168e8505663a8219dc031005e0cea98cc41126323b52aedc02f0a3e57660c58586a7272a24545939115091376042808709b94a6e20b9392a4e317ac10e8ed499cf16d438f4091a4e202424c8c991135204744a24c0b8afa16ea59ed29b060d09160f5826b04892b6656c8c0b04162cf2593cce7173a082459355d7893203ac25f84feabab47642ff55d38e7601b2ae8c2630509573e2ee90cc9b6b19b46da54a78b7203f2a2fd2e9005a098a513d45f294e289a8e5c0e52395573637e8705076e24faae5c5ed0cc557262f686a70cc5570e31b95c32b8f0d8437855c58aa21da2ae1c2f525390fc61f8857908fd48ce1b694c724660552ae0c13b0b0d56fe85b829eab7b46ecade5341803a4d02adec2f506c2096aaddc04901495406a808032aa271344a8955b98d4e1c7aadbc67304ee09e4a2cd4590c0d56d626884c908914ca602a805700b639723dbc0dd05a607b401d82a904ea0c043db8210a4ab561c13a95888fdb1c7c75787208f831bec92a87c088130f6c23087ed081149d628485df080a4ca422e9274a33b4624283919cab670edc1938388ab631bd437b8998ab5f0c4c12e8f2b8bda3caa081c103020e160a281c6850df2140aad6c4f3093d1a5e34b8448ab570b8412355a99a0631841db8c2aa71b12ec9c654518d62514435a55a785e60a92803c4c1088d3c6e37a886c9e1b3c340cd81971e353c36786819d200d3da67b48eecab4b3d9c0cc8f789ed33dec0cc8f68ab47193c49a55878076561aad0c03b00dd567e13792d8ab3b00b4098559b80561072accc1050261565e85b829cab2b0e7c04f559389924a92ac8c62b04b9563e3de8300ab1b183caae558ba16e44f2ac4d29b0601561e13a806cab0b19dc3398b76a21f12fc8875583831655f600d957c91c305a40e688d111c1560603e807b1e11472e16c91cb1fa53f860f682a91fc155fe7738ee10f4a3b92abec02f083955ee018802f067644d2932c1bb24c955e60dd816324cb49940a3557780fa0b4c15491ccaaeb0b4c1834fcb86aa3f2aa9ac3592a6955ce0fc82ef04b555c6174831caadf04240aa556d898e0fac985556b801a004c8fc55698b2a29f64e681cf14f9365e6cb8cf4aacf0f949f05565897a1a52ab1c5ad0b05558617b82608d670bdc359555f895613aaaaec0530469556e37585830b0e0fcc9f05559899211da9dec683277a4592aabc4e108021b0c8bf9328a6b30d54a92935906f53e1e7c3835524591dc63b8861aaaab129c280846b0949554e43088acaaa311d42c0522da72248b481b554f90da2172aa6c0e5095e4732aa5c05329c105fe2da817ea00b1bcc80253e38e164f8a9b7c2d526dd482604180ef24114b8e07292e2a55b01549565549a376097aaa3c62d22a108b611683a5227955160f8825a82470d640915543810a0bbc067554189660f7421a420185420a741008660a63b042498e533b83924cea35bc65d0d6d54fe2f38662a6231a6433152ff903a1fea490c921262124b646383731215248605f81e7118e248406580bf0c8e24b428092ff122554f606e8070aa77100c7d352ff89ca4bfaa9cc4bb03d60a428b4c17322d154de192838aa83b50740cf553586ae4292a99c11d0a5d54c628c85b50abd54be376836c8e531c2c192872e81af00ec39480d6aa5b1504158552b85e642dc96a55298c6a52ca7c3c6f91f0d3f4e16c8fd28ec7070c3b148a386b2228a144c58b0511194e3368652a8bb19b4a2e53cb8cba4f2a915c66d245532363828c8c993b1c1464e55278202055281dc0312075) (ReplayFast.packedGroup 6 0x3bc481080f11dbe3b9c13a88a68fe3030c0fc81fb0be2310c1f8c66307e1008e7708edb0a823bcc0f480290046033c26184c91de23bbc712814587ba016c01d92b10e6a1fc40a2872cacaf18ac0fc8ee503e23b8429d80310052008cb288eed0a823bcc268850b0e3a4b0cb2ad0972c1a03cab29c1f91dca07c4770853b006200a401182df1dea593c2858ef30a823bb431a9651899e4c2ab27c2df1dea0b4c773862b2585593658a964784ee3b82346c0ed1c1d0eee13282f709a60a0413f862b1c4a3b9c770803b2c8e3bb422784ad2bfe1cec3a1924b0fba1fbc3f487bd09da38943468ee705ee1ae435a87110c963f6c772875326d20d4477783dd2a8211942b5964d1db60d9c77482d707760c041c082a70f25593629d805f0a823bccaa185bb0ba603cab23c03b0c56134c26791512c8e3bac32584512bfe1cec92587e91fb63b949b48eef090e592e25583db08c159261408ee6ac8f0bdc26786b4ac8b18aca5956438c563bd2b20c3571db558fe176927aac7b085c221563b8c523bd2b05c0cd0e221c54b058ef281cb0bbc772807d05d23b9c17b8ef500ae0b4406680e509621afc3ad92770fce47bc34786930c9e1c4438a8eef1de6170c2b5857d1dba404c856c385030110fe77a86bf0962039430982d1019a14ec21f8edb00ae071cb1b8ee305de3b9485688430d261c54b1cc5511de558de0e3805706ba232c912923d248a003c12448cb8012002c465521785ea443c771443f887e485a96ec07d03de4abc96e563585a20ba41758ee31dd207bc1ae80fb84921dac07d56339dea030425884bb097a12dc7788eed1de63bbcae591810b5618ec8ad5631837606f4b17cedb2c5b0d9c77454c582165312b01c1ed05b609ac1214f8581e23bc425584ad095e12c47778eed1de63bd41f5855d1f09476e8ed8070a587389401d80ed1dbe03c477880d1018206ec0b096031dc64b0c25584ad2c523bbc776825d04c655b413283510a7601b48ee95eea587034471280ed1dbe580c7718161037600ec03e80c301824b0c776962d04ba098c132835100da229c39d82dd0eca3ba40a683610a765122961c0ed1dbe38940b081bb00fa01540788ef101a2030c22782b10a82568429d8ef30e761d14920884d1032584416f8ee91dea20e438e86bd25861702b16c0310186110ab14c4ab095a12bc7778eed1de6155cab6560383760b6c79155af82c249a69748edaa43b0b4c154921d24d155d629d85412c053f160e481c51f894ad608786f101ea00bc016813d010614ec17a805f0c620974131826506a258a4772962d02961db43de8175274a142c41c92b501a21af4ad795751dcd58b676d962b82ca3892b14c36105ea07e41cf82a50cb653ac9d38192ac4f1d94b13835106ce3b6c0b2814cac4f18ac3a956258b0e170ab11cf231dc5588632582a4ac3f003c1214fd9889e3f6430986cd0d71574e1a883672ba63b6a1dec71106a20e041e383bd1dd15876227961b8ba23bc2b0cc3812c2f06540c55615837a01f416e875723ca1f8c0ca91cf07723b741c0818aac27197496a561180fa0b74912560f8c9655fa967c2d505b63b9c9678ee4ac1b131438e960b8ba21702b04c27921a63b9a7fcd1351ff1517e02f958700da3b8401a81f1007a00cc89a8eeaa597154cab74fc59db6074c76e44ed8b2e016c77380e504ea00ec038873b0fde47c42768ee305aa07ac76882411dea0d4426884cb1de63bbc84495410392071429d8edb1f8a3b72276c5971dce039413a803b00e21d1440c87430f7a1cec3f784a909da184cb038ef509a2132c7798eef00fe550429d85411db6517cab783671dba3ba40e192caac0f3b9c13a80e505b257f435f90c706060aa477244ed895203949588eef09963bd435f826784ce13b2b02d0211c4a165c13a803b2bfd580e0ab8edaac030e041ea55ff81be01c2a36c2d71dd14bf60f892fc8b2f113c71244938cba51b2133c44f097621dc958843909263bbc2cb82671de51eb616f828f0f5a1a3aafcc4c907e1574e0b19190a8db452c1d392f0a17701f485d457b80a606fc0de81bb03723bcc7748edb1dba130c2e8855300ba020c08485bb1f8a15ec1b181f52bf14b660b692d90f0e3c8c0ea8edb032a4c741aa8ee927c201f403d8ee51dba042482d53e1909a47e439d800526614c7612391f323e20004ae952e386b247ca957c26f1c49443e7128ed181ca0b8c1378b3d889e4e32451c497221d21be24b8eea902b15f48c0481385aa47e476881ef1dc21d2c77248038396070c779857d1db90ab64518eda811b12040468ee90386071c76e8edb0afa4c7408483a90325023626480a9016a1c7441c94d107a21af4325865d070213ac772808d1029099e25682ad10de200c9118813086e4b8c1eb801307b212041338eea855b0b6435f80e5095a1a3c349864b0e222cf421b9223102e13b42e28a4305592cf61eb91670afa0ab676e81c303823ba476d82f506ce0f4a133c2d90d7e12b4ac993e10afa192c76e80bb038607047708ee91db62cf4771861704ce1a3c1568242967b1afc07283671c4a09e459e80672ae63b92249c3dd1dde0f647758011000e00341eb82d90d7e0394256805b0eb61d5c3ac92af10321f9c8fa9281090213b42e284930d1e1a4430986170e223b8caff8ef32b26290c2b58edd0176060477083811fb6))) (q (ReplayFast.packedGroup 6 0x1c9c2b78715259a3652219c02d04ba18cc776805b02123b748bc83671dd2070c085810d0de20d4403d8015252e3bd42198ef1095a1d643f281c3002a00b48e783b91dca0e0432d95a68867042476e917906a20d9c77486331dda00b412e92971dea099402d81c302a201ec00a8021004e37bc76f8e2502da27544e68433085a4a6294bc26500b6070c03d80150042009c01684bb0eb21f943de92911de254a4067902101e23b7c7739297093a0a9c8e78381053a3b92a94cef10386005426192931de54a467128939850257f2319c1091dba45e41b38ee90386042c08686f102a20d4403d8015005e18ccb28956d26163bd477784a9098213347788ef30b121c9cb37856f0e2a24e4948546d8c661bc29d3c46524c70e04b105179821a042c01680ab04c502ce13f8ee08157189c378401585a202cc77a802d002a02ac315826281634cec0a3814f1de614ec2e085d32cc102ae0598ef5002a18ac19a835101663bd4058801501560b44016825d04ca0a0477382d305ae3b94774865b06ce1bc476d81111dba38940b28e150076452e8538ee0816702c400a82d1005a19fc16c8ee70166112480fc28104b902ce16c8ee7002a0b4401680b30502096a059c0b105be3b9432f82d91dce0b9477480b31dda005405c80b501560b4407a802d06a20cd41b386f11db614840888edd203e184c712816507be051c7759177229a479c3a08ef11dc2113cad0501f84ba2c541328ee11c4a00ec0b28e14816702c400a80b31dde407c8bc8ef4a03f00bc016901f0c6a196419a914aa2f30b4400a802d22f218b4131517981663bbc26380b105be3b9432f802f066a578a059c0b1002a116c059833522f23ba41b392631dea0b6477390d30cc1498e76d802f0c6a594428e92b5022545e619a80b1002a00bc17282dd1dea3b9431a865b22974e9cb284313873e3b72059c45b01620054168802d04c6407c22440b1802a02cc77a82df1dca4bc417280b08167005416880f5005a02cc26284cf09a2132c7788eed1de63bbc189826306a2165c8a58edb0a824cec8bc9540a29700b400a82d10626098c08683671dd254aca944ea1866a04241b38774862718ac00a40b3802a0b440108027005a033c05982a51dca0b4c773862b0d6a0c4c12e40b3804e0b4401080cf002a00bc00d802d233e02cc31882630d6a097435d8313078e51b477346318c621bc2059c02f004e008400d919f0702005416880f5005a043429081110a3a3b6c23f8edd1dde02cc30986351dda1dd475092631de51dd61d3914b074502ce13186bb078e4b545be40159dc60b8416d8ee91dca0e4477182d51dce009c16880151c4a0b847748021265e3b7cb3c8ef105b63b941718ef5017202ac017802d054a196c1e68e19066a4e9c38e96770d4e3bcc08696511db654b477640159dc60b8477482d1002a0f4416d8ee505c202c61c88ee8802b0b8c77a84cb1dde133c77683dd09a23bcc16d8ee505aa3b9c1708ee9016602c416880f5005a1aa414f82a5057a0e041cf8ee11dba07ac9468775002a00ec712567985c63bd426292ceacef196c378508d899619648465675acea07ec0fe8efcaceb00c422256598c9e3b9207dc2e30a82185c07d564d896212ec25b8ef11dda3bbc043888eaa7b3b7c0688ee702c206ec1a882f704f248443f283bd23c2051c8bb87412b0e3b8431590a6a3c305840dd80f50006404cb0b91e0aa530b747724011838e490402b966f2c223b9439d87ef0012004442682e105ae3b8c7738e252a520a0486355298c2618d443b8eeca9b7071c02b966f02c24eb49dc873b24821fbc3b295ef028e14ec004801121063bd4a948eed095a21dcb088613218e3b929dcd66f2a463bac89a806f089e3bb4869862d1dfa11129d6c1c700ae59bc0008007000600ec0a38ee10ede481c58a87f90c2621dc77686351dea420e25882e5244901a602c81ef00fa59bc138835500d2464c76e92452106584477981c725963b6a090c2e702414946137953c8f4f0bb4928473185be1cc40e581bf1dd23b7c175844f2cde1eac132938d05023b8a398c44f2cde12ec02d82df00fa213439d87a70e62185c7718b151dc200ecb2680708e6301f416f84bb0f4e016cb37875923aa1d6c3fc844f0e62596421c8edb0a76593477193ad02b11e9e02d966f0eb61fe422786130e62596421c82651db614ec0aa8159005a006c19a810d04ee4ee477082c704610c6616f94da851f59bc3098e25089e59d477182e905022c54863923904ba0c647708ee509a213240f482a700763bd477782df0c9e0a3c3d3924104ee01c2b3ace250c2612b4b37805b0c2e3bd426882ed0d6a20e43258ee92cea4b240678ee5010607bc0508edcaceb0b8402e8edb038e3c8ab39d1d524c159c62aa8edaacdf037c712566d84e21caa6eec44b1bb959ae25c8eed097a12d499bcef51dde0fac99b4121857a04827cbc2a508fe0e047cb40dd81ba3892b34c2d305524a5a92ac0dd05ae49541dc82a705523b941c08792accf111c77656658c5a0972b31d2bd1dc159860b18edeacbf12ec77a565d82da3b7ab2dc4bb097a12dc7768ef32b8a3bbab2cc5410871595e39d876501c5594e15e8318abc74e9c22047f1abc63ba20a2c3fd1dd5008e0fc8ee500fa07c47708edb2ca60bd42a08ef303d2184cb2b8ef50976008c3f88eef028a) (q (ReplayFast.packedGroup 6 0x28477484331dc6042476e810d002a03d4017930b0c261934b128ef28ae306c477a84331dc6185c60c41b183a2009c010817d019e03440508ee908663b8c02c81091dba01ec086810b002a00bc2b88ea10c96202477781b10f761bc432d83d31dca0d440a881ef23261e549229201100a489414981770c6506c6085810d1d42202477785710c2606c460c8eec9d4315c40be80a11dd20434085900129a130660e88027004205f406780d101423ba42198ee302123b7400a80f50966193477987e303723b7c81085970e5638923f1c07b23e60d44afd464d80b201ec0e291f30eae0d448fa83d507024a322b8c1d1004e00840be80cf01a2028477484331dc601640848edd00f60434085801501ea00bc01687110e3a1bc477981c50ae23bbc25a856f0eae1d643ad91f510824754405928d0b520e0429d8633054a3b9495991928c67192c2f684652ca20f7477645718cb242321adc26d1dcd05f60be81d188663654771417d88663b8c2b881d11dca12a40508ee902123b741ad8eed099a131c2678ef31dde3bd40e2864f02f90d6e3198ef108663b8c2b881d11dca07bc254805902123b7403d801501ea37546eb835b1dea13442658ef31dde07142b7859707ba1d5c912875b23f247d4911880b0c2a1864946954108ca0e1c29e864d22810d6e0f784a902123b7400a92d10c2e1e7485d87f9038a0d6c77983dd0fb3132477746338ae2074477284a90186028477484331dc6042476e8015004e13043ec84c31dda3bd47798617038a42ea2b8d66f1de2389406d835fa4763b7a0e8c4a908663b8c0848edd002a07440e28ef309a213342618ef51dda3bc471286170b2e59b20e8c4a90186028477484331dc601640848edd00f600543ab8759244a1d6c8fa91d51086488c405817b1dea074426384bf1dda3bc430b835b00264b4413292af1dce0d7c32591df0d1d0d7e016839105490d6e43b8e2483a3042476e807b002a12a42198ee300b21d5c8fa875b101605ec77a9225244603d40168eef03a20a941c0928d1de613342618eed1de2185c9588e2483a33bbc77a84a900f6005402c875b1016489491187591086192c75d81d10ade3bcc26684c31dda3bc430b83dd0d1e10dc270846083a312a4017801b08ca118c1ed8481083a3baa0bdc4a901ea00b426784d109963bb47798eef0ade4a341ee93a6814310cc771805902123b7403d801501ea00b40e1817b09aa18cc8fa80a10952133c26884cb0eb63bb47798eef101615bc94683dd070a074423240a182f604340859001004e0084067863323ea05ec26a81091dba070c2198ee3021a042c07a802f005a1eec8bc80a11dde3a8496a91671dca15ac85640a1805e05ec26a81091dba01ec00a81c308663b8c02c810b021a009c01080cf0f761d6494086330fc647d407a802d1baa306496a86bb1dca1c440f783850ec60a3437880a103020d7c1ad85db0ce215c260cc0590c961bc432d8c18a2f305ec26a81091dba10cc771802f021604340138021019e1eec31991f501ea00b477991791dde4a341c28ee52cee4b528bccedd1d4242362c1847e9d430164325865d1833525c77247bb8f763bcc25c84b51dda3bbc438d651211a1bc23ddc68b1dda12b477887bb09663bba3ddc87109ee496c378468b8aba5942319c17b09aa042476e81c308663b8c02c807b021a042c00a802f0eae1a2c7798633095a12ac7768eef0aba06c4ab64633805e042c086817b02123b740e1807b002a10cc771805909aa1d5c013802109521a2c77987bb0f3200b477892e51dce389413783070d7a18cc77684b31dde21c430987372c263b92438c6b510131964378468b89723bb4319c1b102e91356010802701a259bc06784c51de105ee0848edd038610cc771801501ea0084013802d1dea1354068966f019e3bc426084c3097e3bb47798eef0c2e1c542b7817b10e22024ab2889d03a3192c96a8ee482f759bc77884c31de612fc777856f015a47d4420817b0b4a06542e281d122f63b7a26acef502123b740e184331dc6016403d80150d1630643ac922523aa488c26a853b0aaa3bb430b843b00264b1a26ac1091dba01ec00a81c308663b8c02c8c190eb2210c8ea802f09aa3bcc3198617088a3bb2319c71508663b8c00a802d2aca192c96a8ee524c20d4431944d588663b8c0848edd00f6070c60c802f09aa3bb430b93331b2b09c47124c198216042425e84bb096e3bcc7768eef230a55b2319c1091dba10cc771810b002a00b496a8ee506aa18ca345c6131dea042476e81c3076610cc771805900f60434085801501ea00bc00d802d0de217b42f292d51dca0e8c0f783850d160a3414982a70c9e3bbc3d48757217647d41328181046215ac770916704163bcc393871519311ea60858109005e12f425884bb1de63bc4776918522611a2e03d801501ea1ea490091f524ee060425d84b70ad63bb48c08eee8c67070c1d9805900f60a1c1c29261074630643cc92450fc6489434587628867042476e807b021a042c00a917906a20d9c3788ee9038618cc776805b0866094c31885ed1dea3a8497884bb1dca0e146ca87590fca473a6cad2f11dca008401380d12cde033c77884bf1c4a3bbcb04864f15d510ce3198eed22f20d9c774815102123b740868021004e10cc068966f019e3bc425f84c509863bbc2c48ef51de6) (ReplayFast.packedGroup 6 0x33c77a8ef30e3a52223b1c0a11db6070403d801524263892182c6951dce039417a830501423b6c0e0807b03a23bb402b80150c563bd425d827f1c4a2134770873b02ca561a34ac02d0d2a0a048c1469580f6028476d81c1002a039417a830500ae074477686951de212b43ab917701ea0d44ae9933b1dbe3bcc07685d303cd1a5607282f5050210ba182c61303a23bb40508edb01ea0084013802d01a259bc06e80cf1de23b9c26184bf0502460c7798eef06a2143a072c0a1005a039406e830481cb028401680e5060b3b9c1409183066a0daa072c0a11db6184c774862b1dea070c02b81d11dda12ec0e0801500f61d643f280f5247a14ec07285411de6210c01687331dca05e41c0829d25e20a9c32595b50d2a074477684bb01423b6c0e0807b00ae005438883050d7e586c2e0417983a23bb40508edb00f6070407a8015247a1504779805724ee47bc21481791dbe0654986473383a23bb40508edb00f6070407a8015247a1504779805724ee47bc3998385032a10a49868ede81cb070417780e51dca3bc4b0587628b5302841ac8eda83a307440508edb0b5212f23dcc2eb05e23b9c77280dd04de42ea2d4c62d0b511ea61388ee28ef33ba480d8ee48eef028476d8021004e1dda2d4c02f0b52110a3bbceaf01e23ba4962835d1dc51dae35e86bf10723bd2346c03d2cde31142758eef090249ba345c39f1dc916a60e8835101423b6c01680cd04c612f61ac8ee283a307442668ef301423b6c25481c909823bc4b3780f5002a131c777807f2c5647fa0e8ce2503a23b9c01784410a3a14ec22180a11db603d42a88ef30392053c8bb816501ba184c0508edb002a567c771946d0c6a043c77a8edd097a38e20e8c5a91de200bc22184410042009c0e880f1111e1e9c96496328b5300bc22096392cde00bc22186130882147429d80a11db6005407a81c9095e48f403d88cb1dba3b8c087946c886710cc038457184de4944219c005048107460508edb01ea00bc0e882e905d60b9c7718ee91dca1104221853b0c26497c1dfc76b24c107460508edb002a03d40178021004e033c06880ed1c4a3b7c0b081bb23fe01ec76e810f022245d20e1c0a12c8106c6a36844282fb13342638ef30ade3bba084c7790fca0efa050c01501ea00bc084810b021a3b7403d80a1036205f477a82ed05f20bcc17b8ee71dd23b9477180dd070a01640e881c31dda1a2c77988711dde4a3425a91ec838702840be8ef505da3b9c17b8ee304da0be477482f31dca3ca4050817d1dea0bdc771805902123b7417c8ee905e63b941c281ef05da3b9c06e81b1019a01ec00a80f5005e1e54922920123de489414981810966192c0e141d182fa3bd4086810b200105f6050817d1dce0bac17382e91dd23b9477181d10f2a10cc309835524c110ce0e88795014205f477382e91dc60bac77482e71dca10cc7768355112910ce05080cd0eed07460848edd014205f477382eb1dd20b9c772838505d23b8c0f781b1019a005407a802f240247bc14981810c96193c0e1c56b08fe3bba0bec17d1dc6389413c81091dba028417a8ee905de3b941c281c301ba3f8405941c382123b74050817d1dc60bd477482ef1dca0e14712810b04f20e8c573417da55e03740be8ef3097a06c402c81091dba01ec00a922524461d648ea81c31dda185c96891f300260d4421d853b02b1070e05080cd021a042c017917482fb00bc0be84b109763bc43dd8eec82fb016406e81b10142042476e807b021a042c00a802f0eb247540be8ee90362042476e807b01420334017934d1dda185c999417d819a0bc477281ef25a205f477641b18142033406081091dba0434085802f0042009c0e281b903863bcc76f8ee90a164cbc17a8ef51c4a3b9c771817d1dda3b4491d8ef082fb15748b9930a8143042476e802f02fa16a477680a1038a4d3477940a1804e00840be80cf0ae23b7c81081b11dea1a3477384b103a203440508ee908663b8c0848edd00f61ee4409457183623bd43d485708f771574898457182123b740dc87b90ae23bbc0d88ef503a2009c010817d019e03442198ee300b201ec00a80f5005e00b43ab875923ea210c3dd90bb0d2a3b943258f968f7316a4776817d005e1ee23ddc1091dba06e40be85a91dda00bc38887b908663b8c02c81091dba01ec00a8027004205f406780d10eae47d42b88eef03a20284774810d021603d401791f321760d4477283d5070206042b5847f0c9b197c37845a98ae23bbc0d88ef503a2009c010817d019e03440508ee908663b8c02c81091dba01ec086801501ea00bc30b84bb0c9a3b7c0dc87570eb21f8c8f987cd23f247d44218ef3211a0d44009864b08761a542ce87112c0206022b8c1b11dea0744013802102fa033c06884331dc601640848edd00f6005407a802d096e15c438885a91dda185c3268edf03721d5c3ac87e3217647d44218ef31dca4a3493186948c9b034481086338b2e4e3471245a982fa00bc22085710e2206c477a84b7004e00840be80cf01a210cc771805902123b7403d810b002a14ec8c28ef3038a15bc3ab88410b5115c60d88ef5096e009c010817d019e03440508ee908663b8c02c81091dba01ec085801501ea15c4776863302a246141ea8ef3070207148f6928c8c6715c477681b11dea12dc22d81d1004e00840be80cf01a2)))) (q (q (ReplayFast.packedGroup 6 0x15c17a8ee9038e1d6c405814b109a1e043ac87e5019a03d405d8edf0e66071c29d85bb0b86171438881db02860f020a5c0e51dba0744776856b0afa227477740bb81620bbc772807d002a0ba477380dd01423b6c02b82f51dd2071c3ad880b05ee3bd406681791de6039476e81d11dda02ec29d85d3077e16ec777856b113902ee71280b105d23b9c06e80a11db60bd477481c705de3b9403e82f71dea03040bc8ef301ca3b740e88eed002a03d4016923d06a2097c0f095fd030a166c77840b182f23bcc0728edd0222043c0508edb002a03d40108027005a060c05880bb1dea18c40bd84d104c6033c1a8923d038e3ba438e92b50b52522205dc0b1017605e4779818303a23bb40508edb01ea00b4712844f0386184c21c87f50ff245dc3a284d504b60d440b2814a89ab0744776844f01423b6c132830582ca01d20e1ce2503a23bb401684d4816302ec0bc8ef301ca3b740e88eed01423b6c00a802d0a76070c0a080b11dea38940b08edf0ba60efc77787352522184c12e40b181423b6c0e18141028605e4779818301ca3b74088810f03a23bb402b801501ea00b4318817b09a2098c3ab91770161070e71281d11dda028476d853b017605e47798183002a03d40168305038606ec0e38edf1dd2117c27445a983120f42274cef50176039476e8111021e0744776802d0de2189c26ac93904b9117e268871d212d0efe2648c0a860b0744776844f02f23bcc0728edd005e01fc0008eef00de13242be84770e8a16ec24088190b8a13a20e1c05723fe1d6c3aa83510ff2001c131861310ed02ee0bc8ef30306039476e81d11dda028476d8057002a03d40178021004e00b4778856d09863b7c0dd8e2502c2070c29d85d10b7615ac2be8eef00fe0f7493b8755100a00f401d845f1dd63b8424080ba838705e477980e51dba074477680a11db6005407a81490fe601fc2268eef1dd615f48a641838042009c068966f019e130c7784179805a05e4771818305ea070c1a8825b060a0374b24430581ca3b742c5818303860d4401681791dc60bd41318111021e18c41828ee500fa3bd4309825b01423b6c0e481d11dda150402b801501ea00840a4875b25221fe477888931dde058c9048ede860b1c7c43a41c382f23b8c0c182f501423b6c0e481d11dda15040728edd0222043c00a80f5038648f403e807f1dca3bbc1cf864d25e1070e01680dd060a0efc773418382f23b8c0168ee90386060c06e8ee705d20c141dfc613203d060e77481d11dda03d40508edb03864cec3b787f9240e05e477181c90a82039476e810f00ae0054016923d2c220034772843b05de184c1b5826282f316a40bc8ee703a23bb40c18ef50c2e0efc0508edb0392150400a80f5060a232c91e43bf83a23bb40508edb01ea0b9c1758ee51dd20d741df933a830705e477380a11db607240e88eed0a82039476e801501ea0bb426a817b247a1ee41a8835d1dbe3ba407683cd0306077a0bdc0e51dba00bc016807d00fe3b940bd8eee8f7305e477382ed09aa028476d81c903a23bb42a0801501ea1cca0bcc1791c491cce0b181488d2b185c95780fa82f303740bc417b89961974152818908fd05e60508edb002a04260e48f2281f71f34ab5843a81cb042407d8ef501ca3b8c0508edb0382005417684d51e463892084c0a11db6039477183591dce04240728ee303a23bb40508edb0042009c0bc84a9095a033c8108e2511023b7a0bccee702f23ba406e80fb1dea028476d81c100f60744776801501ea0084013923d0a76150477984d10a161c74b2a41798212037407d8ef501ca3b8c0508edb038201ec0e88eed00ae00540108027005a1a5493b875911321ccc0bc91ef100a1f9429d85411dca0e04779817b054a033c325865d1dde0f74232856b29121c441e0469583a23bb40508edb0042009c25484ad019e408471293071dbd042606e80fb1dea039477180a11db607040e88eed01ea00bc06682f905e63ba4772835d070a04243998181097212cc256856b1de63bbc778847f0d56174492640fb81ca3b8c0508edb0382074477680150c2e12ec3f180fb1dce037434a8e2506ba1ee477440fb8fc603340e88eed01ca3b8c30b80a11db6070407a82e705d63b9477481ef2c6a0e141ae80fb0a76225434a8ef30f2a59bc8f78ef1263e06023f1c1d11dda0394771861701423b6c3f1835906091f8e0508edb01ca3b8c1ac869583a23bb425d80a11db6070400a807b00ae1d6c3fc875923aa0394771861701ea47fc287d1f30492004c21b806b1c490c160e88eed01423b6c07a8021004e0344b3780cf1de2130c25f8ef30a1e3bba072c02d01ca0c1406e8ee705d2407a182c16f01ca0c140508edb0d2a0bbc17a82e91dca3ba477383570e651a5634a8ef500f6028476d81c1002a015c0b780e5060a1d5c8bb81d11dda03d4016826304ba0d4419a9291247a4cec0898ef10a763bcc29087bb89861d8e2e885ba8d2b01ec0508edb0382005402b816f01ca0c143ab917703a23bb407a802d05ee098c1a8833526763bcc26880b181621c741b5430583a23bb40508edb0042009c01684a9097612e42568ef51de63bc417b8def25ca098c067833502263894290851d2a7a5222072c16f03a23bb40508021004e00b407282f50d2a3b9c182825b06a20cd408985210a3a1d8c25484bb0972) (q (ReplayFast.packedGroup 6 0x53c76d82d504f2015406e814a829f0d64440414b80fa005493e92e91de60d44b3581bf248d044677382791dbe05b406080dd0c56429c35c86b51dc2192cac3957f0e761d4c3ee83512c6254f492a962e80b31b2c262850109fe3b9c06e85d10bae3bcc76f966b037e053c771805904da0444309817b02960be41798ee91dca0d54901961082971ad40a580ce82f701740bcc2ad1c49053e77380dd00be0bdc31592392a8609fc35a82652c1d044606e805905aa09b496c8e2481cb1b2c26280f10222184c31586291c4a3b8c776805509fe140413885d10bae3bcc76f966b037e036c0b683df1dd6125c77780e500fe3b6c9f0805d259d044626280f105da044477181d90d9613fc28085d10bae3bcc76f81bf1c4a039476d805d011a052e2b38f1882230a0491c40e581b63c8c96782db262e3b92070c0150f0502c6174825b06ce3b6c0b280b11dda0974309862b1dea59341ef966f017710bc77840b185d25992056d5f520b502a60c98edc811b03c43d340639c4a02b405b80b9011a028403182ed25c9028600a8029003200ac0438eef09663bb431492c0811b017cb1140639dbe389477380570952033c0468ee300c63ba4054953d0142228431586b881430d4476f8e2500ae02dc25485c10b7e028429d856b0a32404c76e95ef0ece1db48f787e50f7a06048e783811dca565c1538279257102a671281610fe1028625485c114863bbc2598eed0c6a155c12e86470d71018e76f8e25011a3b8c25480570e3a02842e0806314863bbc2598eed0c6a155c12e86472669018e254871d0b8214ec02b8161015a00548098edd00c60e0444683d522ee0d843a0827928bd0286450862b1071023605680b701723c8a031c71d016e12a42e093670a7615ac941888c80af0bdc17c8ee3260e3ba200ac02f03a23bb40728edd021e044400a84a9097612e42598ef51de63bbc2be880908fd00560728edd01423b6c00a80f50042009c0bc8ef300c602a405d8ef502f6134406780571de240849778edf1dce38940b080e080af02a40bc8ef301763bd40bd818300c6028476d801501ea015c76f81bb0e65015e0a580a901763bd40bd81791de6060c03180b11dc6074477680a11db6015c00a8021004e544c2cb8e251dce4cf404687f70ff247543a28571027e01d2046c1d11dda02c47718597004e008405d8ef502f23bcca898ee7029638949b7861301423b6c00a805700c602a40c1817b267a13440728edd005e550421a8eef002615f40468476829702ec77a80b11dc605e47798021004e052c76f951306b5052e05481791de6060c03181d11dda02840a78eda817705e477980a90306018c0728edd03a23bb40508edb004202ec77392ef1de2052c76f814f856238920a5c14b04ca02a40bc8ef30042039476e80bb1dce4bbc778806301623b8c00a81d11dda185c013905701da165c71284c929c60c74849826b1dde1af43fb8ee110860af4b2c868e829702a40bc8ef30042039476e80bb1dce4bbc77881d11dda02c47718183002a18ca05dc1d11dda02c4771861702f23bcc054818300c6028476d80150042009c95780fb03763b7c2b68e251da23bc2054c06301623b8c0e88eed01423b6c00a80bb0152052c77a86172c6e3ba417582f11dce3b9495792170e6e3bc43ce87f9212a57dc777914d1dd502a6066806301623b8c0bc8ef303a23bb40508edb01ea02a4b3780dd1de23b9c3bb82ed05ce053c77a8ee50eda185cb39414b80c602c477180a11db6005407a82f905e63ba477281c706ba4b7a05dc06301623b8c0bc8ef301ca3b740508edb002a03d42be8eef00fe02ec0a58ef505f23ba40e392ba829702ec0728edd02f23bcc2be8eef0ad6018c0588ee303a23bb40508edb002a185cb1b909d1dd2193c1788ee48177033403181791de6028476d80f5015259bc06e8ef11dce1ddc17682e7029e3bd47728767100a052a031c0b11dc605e477981d11dda14ec031966f01ba060c7788ee7019a17443bb82ed05ce16ec77a8ee50c2e49848b0814a80c7074477680a11db614ec0588ee302f23bcc0728edd002a008401380630376071c76f8ee908be389477a80bb0ada3bc42cb8271271902ee2e980c1019a16ec0c281e480c7028476d80b11dc60d640318ee901423b6c29d81791de6005407a80bb03863bd40bd845f2cc247fa031c1d11dda028476d80b11dc6015c00a80f506ba02ec0e18ef502f6489493b91ff2482491426a842d0862018c11dc4331c49018e0588ee301423b6c02b80f504761cb40318e2489ab028476d801501ea47fc02b9225248a488c0588ee303a2143c77641c3817602c477181791de6039476e81d11dda028476d8057002a008430b81c3244a47cc9119245255e0924773801325de10dc2cb8ef08387074477680b11dc6185c33f81791de6039476e802f00fa01fc4958ee51dde13242be847f0cbe18da05dc0b11dc605e477980e51dba0744776802f019a02ec03e807f1dca3bbc179857d08fe3bd432f86170c6e24aa05dc0bb1dce02c477180a11db6015c00a9225248a070c77a82f31dca4abc8c941c383a23bb400a8617255e091a05dc0b11dc6074477680a11db6015c00a82ed05ce3bd4772861700fa474493040b18162039476e8111021e02aa058c1791de602c41778ee505ee3bd403e801505d23b9c06e80a11db6) (ReplayFast.packedGroup 6 0x59bc00a929f02ca0e0a06bcee70196018405d8e2500b21b442608ef52592140477282df01ae3b8c0f780db04ca0a0c1218ee123e200ec39d93310bae3b7a06dc0cb0982035c771806125923b940f786d100b23bd405d831d062e0bac1538ee901b61e543cc920110820c641468eef1dba1da429d8f471dea1894ae59019102a15ac44d8ef281b7042471240d785020ba431692388197035c36880cb1dc60a04ab840cb81ae1b440658eed1c4a036c77780e11dd6113477680cb01ae1b4406d8eef01c23bac1ec80591dea365407240e1892e13fa06dc0d70da2032c71280e101b604869878ede81cb12ec148953903de3b840908ee481c301fc06b80591dea0b8c77684bb0da2032c05d8e25002a365439585012c3a175c7798edf037e47cc07d83512ae9035e0658eed01763894778966f089e12b40708eef2562488c40b80e51dca02149628ee3042a1af436684eb1dea409c17180d723ce09ac77040e5850e03847778eed1c4a3bc422780cb051e3b8c14090d301ca4b1433495a31de90a3e05d8e2525621fdc8ea810984e21cda070ceed1de212b4712844f2cde032c05d8087258a3b8c070821502123b9210ac0bb1c4a0b9c964831b063a017415e82651db63b841ac83de82130b6cb3640ff85ce594a070c0cb010e4b147718ef11dda38943668ef505c609c406bce252cde2cf2065c0bb1dda032ca7182a70176032c25480cd1c4a58fc217831d1dea3bc435e82bf058e3b9477081ed0e621eb4779864f0fb1032e06680cb018e3894132828305023b84771803b01ae3bd4969879d23e21fe439d80d91de24b9425f8ef31dde224c84a80e11db5036622795fe81af389401d801500b213447788ef32cde1664227957506a20f7a05dce25002a37546eb80bb1dc60c5413282831dc200ec0848eed0c2e186430a8ef500b21b3406c8ef1054e59bc22784ad051e0854aff8ef30e761cf43f791f10fd21e34a9290671dd20cfc23284cb1dde01fc1ee954101ae14f42a095750eba1ba41a8886b01fe464c21944658c2e3bd417686130d6a192c1f082bf1dc9042630981091de2411c8a98f4709490426712831505063b8401d826501763b8c309966f08ca12a426684c7099e3bcc7778ef505c60f6c77583e3088a15540848eda87b7134c2288487188a0f6caff86810e761fa423044659c4a0c541418ee1007602ec77182650c26454477584512bfe1cec8f895251dd20bac2184433a8ba15bc232438387063b6a18ac0bb1dc6184cb1f8ef50c2e3bb47a383151de2411c8a984a4862b10cc17382bf062910dead78ede886759bcb1f8ef501763b8c30b8eed0c263d1c77784b700fe0b8c7128ee503de102477583e322a21114a6794e31de60a9c18c9281251659c2204c64f09a612dc01e8451090e0f6c204955f0bf24d3a10ac26b03d600ecaff82150f221d0a218c061019e00ac22140bb85020ba405d86130502431c77284331dea0ba491c84311dda3894869844f0e623bcc26486671dde193c7128b151dc20a0413b8b1088670a04174927a88630ba40e843df848a00ec8ed43d5a37609721dec2a9060507660ec818a870b472c77a43838aaa05521adc01502a90c1e256844b25cd08ee7768ee305aa016cb3784a9002a443c77a84cb09a23bbc779807f07ba165c1838759109a48948ea873b244610d4aba835104750c1e00a81c91db6038471295410fee1fe48ea8745029e10ca180c1bf1dbd07a677a84cb1dde1344779859707ba01fc0f4805b2cde12a400a8dd51bae08e40f881f91dc23b9416982a906021d6491287472502488c7ed8435086e1944aba853f0a7a15043b98edb070658b2180cfc5055b07240e5962e83a30a04b3a9664814305b406d835100aa00540e88ee705d25854b2680a11dea3bc425684ab095e3bb47778ef30c6a1544ab641d584ee3b843158b14814303c417484a92c9a4b140508ef483a30a1c0b682fd03aa09940e841d9870212720eacee51dce0ab4774830706023b9c1568ee902da58c406e801503a2094c12789b713aa0e1476e818b032a07543c487bd03b10c1e7748ee501063b745be890c855b0b4c03e816d2c620d4406e801505ea0d9c1b082ad1db6484c183945f1176094c46e430789520d4439d87410eca1e1c0a3814d03b6478429d85c50b260f1c2e08ef2860305b41a880dd002a0e04198849d0fc24904a2f42ad84f205b4b1881cd06a2037400a836706c23b6c90887bd03b23b9471f945f0e761d043b2878723223be49908edc83b3184cb34914a83a33b9c13c8964838703b476f816d03860a049bb41c3962a3b8401d80ed1dbe03c4778805501a20304b18827700da0a04920825d218e58a47729611258658ba0c1c1551db5053e1a892e88297179c308411180760b6406e938d00e23b8c39d805f24960b647ed938d1dca550c77140e585ee18ac91c405981ca3b9c36584c509a6016405e80bf0182408476f8e2502223b8c0a78edb02963b940c181c3037e06f47798ee90aa658320e1c2d504f2037433f8dd51bae070c775803d26621d0c3de8301060e19dc87b41c385aa05b406e8351084e3b840f9827900aa005402994e100663bbc1f1807f1dda12cc98e91cd0eb2184c15387e50d720ef414e41839dce3b7c7128ee3029e3b6c0bdc01525d1052e0728ee709a601648108edf1c4a131436581111dc6))) (q (ReplayFast.packedGroup 6 0x71c0e581bd1db63bcc76f81530aba44b42ea91bd0b8102ce0388eed1e8e184c0598ee900e23bb43b4805700d203740338ee305aa14ecb1b9670816701c477683eb0982015c030806900ce3b8c06e901b1dca44c47a3861325ba1554ae28edb03923bca02bc0b31db612a40388eed00c201a4712965b1dea039477984af096a3bc4777920b1e8e015c350812081cb596c77a80711dda1544070c629209d02ce0388eed002a05542ae966b1de501c600a8071016e02ca038c01500e20d44934807100ce12f2065c351002a04fc9344071819601c47788e2500d203740338ee305aa09bc06d80591dea1cac2268eeb048e1e743f380e501fe487c77784bf11460384325901481ff005429d8141030503960338ee300e23bc406d8e2500d209bc16a824723e21cec3ce87e70ff2032c06e80591dea1cac2268eeb002a109c0368ee1000e15ec21d8edf0a76055476d81c91de6130c89690970d7a1c4434940cb802a02ce05987830195036e30b80ba8197036c25984b91dde032c77940db80e23bc403480671dc60b5406e86950175032e0388ef109863894065844d2c3a21bc27e40cb80e23bc403480671dc60b54712826f01ba4e3405dc0591de902ce034806702f23b8a038c42500d2019c77182d51c4a09bc06e8ed10476113c2568ef500e23b9404282f3019e017476d80b3116601544269225255a4cf439d9245000a01d40a182408167071c05d8ee880e3019c7718e2500d209bc7688ef5084a08ec00a80711dd20be405980bb1db6383c0418edd038a49f477940bb85f207040dd8edd1dbe020c98d80ce8167019c77181ef00fa12b4712844f00d20b5413780dd00aa00544269225267a1cec922853b00ea09040a1818280e3019c77181ef00fa12b4712844f00d20b5413780dd00aa00540389225267a491429d824106ba060a038c4ad1c4a113c03480671dc60b541378015038e3b6c03882410f3a47c439d9251000e055429d811e80e3019c1aa8ee280cf01a4712806705a20bdc77a80b31de2036c77680710c2609e405d40719c4a01a406e806705a20bdc77a82ef1dca02cc77880db1dda113c0388ee105fa57f4062801502123bac01e82790196389206dc0b31de2019c1778ee505ee3bd416880cd00d2037471295470c5a3bac7a3803d08a23bbc07f8408819703643a187bd1fa502ee17e8e252bfa1afc06d80e480e300ec13a82a92b1201c2059c06705de3b9403e82f51dd20bdc77a82d100d238940598eed0c5a463c15a8f4707de3bbc25b864f017609fc9b9835128560d9476d81c7242502ee77280dd1c4a3b8413a87a48167019c1778ee500fa0bd477482f71dea0b4403480dd1c4a015425d80cb01663bbc45183e5092e4534325953f083a200c02987591dc24a047ed40b380ce0bbc77282f71dea01a406e82fd0c9e02cc132827f2afd02ce03382ef1dca0bdc77a864f019602ec062806901ba0bf400a80b32afe042602f81f100a6183c9b9803304660fa41f394cc8197019c1778ee505a201a47128eeb007a113406580ff81ba3894132827f00e23b843a182a92b1d032e7128eeb089a01a413c8aee8177019c17b8ef509760bbc17a8ee905a20334062805f00d2037471286130c4e094412c825501763bbc0658eeb007a0f6422680b30bc5032e0708f2b114502ee77a84bb1dca01f417e8e2508b6193c33480b315ca2c442268eeb01763b8416782a9159502ee06e8e2500aa0054029860f1ff208cc118832b054e2bac1da91cc816709e4712406780be01a471280bb1de2482c77780b31dda09e403340b381763bc402f84c1019e00ac31682b480cf02ec778805f00d2116c0658ef30986550c0678ee500b23bd4327806700b23bd426180691c4a1404b0e8111016623d2033c0591dca037435e80670cca3b8413f88fc819702ec7788069002a016477a80cb05b20f74259807f01ba389402a8015244a1d6491187e501fe224c21d8edb2aea0d9c1a892931dd103fe16c80dd1c4a01543d7873b0c26429c770958724765972065c2ad039249a205dc06905fa389405d8eed0196184c3158ef52bfa0b6435f80db04f2039606e8e2501b200d4003803d007621dc7758ee10fee183c0f887bd04620a9c18140db8d7e12b4712844f01ba1cec3a287ef1032099a065c0bb1dda01a417e8e25214e3b8401d827501b21d0c3de9607019609740f49238819702ec776806905fa429c7708e2504ea00ec06c87430f7a581c77a80dd07761af406b80cb1dc9035e16983bc8197017c03482fd1c4a13b4aa140bb80d2389400a862d1f6a3bcc25780bb1dea59d416c826306a20ab47a38eef00fe484c1c140bb8c5a133c21840699dce032c0348ee305d218b40e840699c4a09c406b8ef11dce032c03080bb1c4a036c77080ff1dca1cdc3ca9201021203947778087019e0bb41758ef51dd212c403440e581b63b8407f8ee51dce02ec39b87952402042407280d71de2032c0308e2508b612ac0348ee905d6033c47d86250c5219a477a864f11f904260f780e51dce032c06684c7099e3bbc77a9287063103fe07280d71de23b9c06580611c4a4b2407f91e7098e1af47758eef007a114462240db81ae3bc477380cb00c202ec06d8e2481cb035c7788ee70196018405d8e2504ca0a0c1408ee11dc6036e06d873b23e2580c9698ee51dea133c96440db9c4a) (q (ReplayFast.packedGroup 6 0x48943c09207002601c60038edb038e015c0688e2500aa0054778902101e23b7c77384d908523b74b0c8ef88027001c76d81c71c4a0d4400992131dcd01a6aa38eec80cf07c47fc401380ae03447128055000e3b6c0e39225240e0d4400a80ed03863b7c129816109b2536c76e83312c2e4792006c00d109a48948ff873b248a000c007952300de0924775844f0c264544776400d80ae03c477880071db60344712807d00123b940a391e722ee3bac3a095228017001c11c836e800f015c712800701da3b7c0b68071002647c402b800701e23bc41ad80d101860304712817b06a2019c771800d04ca0c348c980691dca0cc400582e305c23bd477490cf078e1bc47ec855b1dd9002e0338ee3002647c40bd8351001a09948c98ee500ae001c034807101da3b7c0688e2500aa0904005884d270206e4189400d80ce3b8c7128271001901c602b8f85000d00360338ee302f60d4400991f10fba015c00380ed1dbe03c477880d11c4a015400688b9232649047728069070201c477481bd2b560b8484183c30c26213477a8711173612ac32e8eee80e30d6c02b800701da3b7c1cf81b70aca3922034c0671dc6004c8f8817b06a2464c772883b00ae001c0768edf01e23bc41ad853b01a2389481f8ee1084e4d547c280b505c63ba477a94c30e3a1c4477985c70b4d019e0bd835100261f7402b800701da3b7c71281c306ce58c4774806707020ee4172964280cf389402b800701da3b7c0bd83671dd2028477281c304a640fc770827712c9004e02b800701da3b7c0788ef106b6034471280150e76004c77185550a9e3bb48dd844f00ce460cad7826500e9019e02b800701e23bc40768edf06b6154c77985c700263b8c3c080d11c4a05b4b1881da80271cec7128271001b015c00380ed1dbe03c4778835b01a238942aa8eed089e05b403a400786b6032c00680070e7647c43f78ee700ce3b8c16a8e2504de0d6c29d80150aa63bcc25c84350026053c120400d800e1cec77380671dc60b541ad853b1c4a113c77880db0aa600347794007802a4ba477380671dc60d6c29d8351000e154c779400785aa38941378057097201a40df8edf2042165c06c8571000e047c3ce406980ae0344712805501f6036c778844f00e1019e773835b0a76015c06880bd1c4a015400a92e906ce0d9477482d704f2019c77680690e76517c93e816d1de63b7c25c82ad2042165c038d33d00020362034c0671dda3b9c00a92e906ce3ba416b836506b614ec03486130c4e003437885591de501a63ee8e25002a4ba413c83671dd20b5c1a8805701a2030402a90a71dc249f477984b9055a55dc84483c11dca3bbc38a84931de9019e00a92e906ca0d6c02b80c30ab6085c0d8405984fe096a006c4b90fde015c0688e2500aa10e421d844f001a4084180884c80af00540388eed0166015c2668ef303923b6c06e815480af01c47768e2500ce3b8c05980571db6071c774806120363b94072873b23e2048a02bc0dd00b23bc402b80711dda018403480671dc60b54712826f002a055c1a880e50e7647c48c98241048e3b940028613010a55b43a880cf1dde3bac17983db1de9039606e80591de201c47768e2500d2019c771826f0152051206ec0b300e23bb406e8edb039258e206ec0710197155477640b380b23bc402b80711dda018403480671dc60b54712826f01ba02cc77280cb1dd600f422880a9255a1cec03f800b23e23bbc12084c720360d5477440cb81663b9404280591de2015c0388eed00c201a40338ee305aa389406e805507c6032c912807f1dde131c80d80cf1dd20bcc072843f0ed103960388eed00fe3bbc2639150819702cc772808500b23bc40388eed00c201a406584432036033c2208ee905e610fa065d24500ae01c47768e2500d2019c771826f01ba131c777807f0196111430980ff10263ba2065ce2500aa01a406e805700ce3b8c16a80711dda131c777807f24ee47bc13780cd01663b940658ee901ca1c441e98e1906a20e041cf82411dba003c0be818081cb01a40338ee305aa0374712805500ae01c477684c71dde01fc3ad87e704de016477884cf1dea1afc91882a7019a02cc77286910c961534adf40cb80d2019c77182d501ba389402a80711dda131c77784cd1de642243da80591de2133c77a86bf254502ce02c8ef100ae01c4776806900ce3b8c16a8e2504de037402a807d21764894309924101523bac1f18175070902a601e84512bfd016602c80711dda13040308e2500d2019c771826f01ba0424072901b1dca02a430991531dd600f405988072482491403680cb232502ce0388eed098202a4309844307ae401c0598eef1dea018408480e520363b943278057002a227c230856b09024d240908ef3037e071476f8edd034e0632090c55d0baa3c3a088c1bb1dbd02a60598eef1dea01c477684c100c20424072901b1dca193c0338ee303de015c03482d51c4a09bc00a87370f2a1e7490088050fce0a4c34783810d7a13fc24084630ad605dc054410981663bbc03f80711dda130402b806100d2019c77182d51c4a09bc06e8109217603fc3bc410980d2019c77182d501ba02cc777807f1c4a015402b80711dda09bc3099153200e3bac01e855523ee3b6c0b0835e81ff015c03480671dc60b54712826f01ba00548f9835106ba49a2072cee90982) (ReplayFast.packedGroup 6 0xe000805701da3b9c16b8ee905a63b9416c8ef505aa3b8c05a80071db638940018eed00161cecb13853b0a82117c779400b80ae408471280ed1dce000c776844f000e3b6c06883048007000416b8ee905a63b9416c8ef505aa3b8c05a80071db6015c06880c3017a389400a86350f460d84a2481650a76517cb13873a8003001c76d805701a2389400080b70016000c0349020801701bc7738e2504de002c7714003800201bc02b80f300263bbc76f80551dda001c76d8e2500b23b8c001873b0eca47c43b48f470a76184cb0f888c8027001c76d84b7096a008a001cedf00b23b8c0038edb1c4a0584037805701e63b9c031800100aa3bb4068806d0026000c77591532672184c29d959f22ee223202cc00100aa3bb402b80c12cc6001c76d8e2502c201bc773806300ae034406095870e761d0c92587bd00e23b949b580591dd101c6031800100aa3bb43168752801701bc77380011c4a002c337406f800202dc0038edb00ae034471280f11de201a6034962280c7000402a8eed06a2018c771806f096212ac99b406f800e3b6c02b8e251de240840788edf11023b9a031c35100aa3bb405b80071db6015c0688e2500c63b840348ef1204203c476f8ee702c2561c39d8765029a14ec8c7406980aa3bb425784b11de63bd431a8fb480c7015c0608055257a3bb202ac0071db6015c25684bb09723bc481080239dea018c779400b83e2015c060826504ba4af4315965f1dd9002602b81f104ca02fc05e8e25002a0d847fc82791dd602c4773400180ae02fc05e8e25002a00040058ee300120994006836104f209dc7738ee103e2003e03380b11dd5003613280071db6015c06880c11c4a096c13091c51dc209d477380f101da18b47788edf1dda008c1584009800e3b6c7128165000e3b6c02a811100aa01a43a187bd0e761fbc92580071db6072477981c11dba00040058ee3001e00247738057002a4084037836100e23bb403a8ee100f60034772407b80ae03447ed80d70c961af435f8fe31de901d602b9021018202fc05e8e25002a07c40338eeb08a20c1c1ec8613086a097429d95fd08be3bd2038c057000e3b6c0e48ef303823b747da858f28d901be02b805500d21cec92580071db6070476e800100163b8c00780091dce030418f8ee500b23b8413f91c480b307b490e40558002002c771800f000e3b6c02b80d11c4a01548fb8003007647fc770835100b1003e00a807d00f63b9476e800d83f202b2005c0071db636540058ee103d6003439d91f106b20902006c00b1dc2389401d8d95000e3b6c02b80d102ca01b2005ce25000e3b6c0b2800b1dce365400080071db6015c0608e25001a003c0e081c903763b747798edf204201a439d874523e220640378eed1da23bd4954871d06a20f448c9868a80df015c0038edb03763b7c81081c91de6070476e8d95000202fc05e8e25002a163c03780711dd61a3435f963b0ed501c602983e3235101be02b80071db606ec76f902103923bcc712845126863baa034c057000e3b6c0dd8edf2042072477980d11c4a548c03a8eeb0b2e4d0c776400f80163b9c6ca80071db6015c06880c31c4a0154426922523ee4afc39d9245000a14ec03a8243085a184cb33400d800e3b6c02b80d11c4a01f403d80af1dca3b7411f879a8017001c76d805701a238940768edf03763c8a004c0071db6015c0768edf037603c477880d10186389402a884d23ee1cec001803d00ea0524775844f0a760ff47764001800e3b6c02b80d10186389402a8ee9038e000477380f101da3bc476f816100123b8c1ae8427001a3b82004c0071db6389402b80011dce03b476f816100163ba406891c31dc200ec00788a700da0024b2b400f9c4a470c770803b00ae001c76d80ed1dbe05840788ef1038e034402a8265230655cc0fd8ee52c2249049dc400180163894000827504de01bc77081f11dc5000602b80d11c4a01540038edb1dd2071c0009225248a481c42687810e76002c06180131dd601a4771835d224a47cc2b880a100e2184c032800f01b2497c776853b0ea101a60058e2500d200ec770805983e2015c060805880d3001c76d8ee9038e389402a805701a2000490a40139c4a00f4034400180163ba40038edb00ae02fc712801500fa01fc00080091dca3bbc0098ee103e6552c775806f00d21cec3b2816501c502861ae824080df015c0608e2504ca09bc12d8ee280d3015c0688e25002a02a40369021086d004e7748e25000e3b6c0b28e250012001c76d81c700ae03441ab80b28017001c76d8ee9038e015c06880bf1c4a00541a8800b1dc6004c03e807f00123b9477781f900de3bacaa58ee100d23bc481080f11dbe3b9c0b080b280d3005403e8ee503f201fc7778057017e552c770807b1dba00241a880071db6030c26980a11dce03cc034873b0eca497c29d83fd1dda4cec77985d3077d01a602b80c32c0a01a2059c14723ba561a050c0071db6015c71280ed03863b7c129816104ee22e2037c013001200041a880071db6071c02b80d11c4a028477380f101da3bc476f845102c2430c03740a1802601ec76e800906a2001c76d81c700ae389400a80a120423b7c0b0814724ce1db40ca87e503b102861a880071db63894050876502ca051a050ce250e7609e4054401386a2001c76d81c700ae03447128055109a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27e226bc3af07564a6cacc44bd86da0daca7d825a89770c241868f16891b0f04678448b8ac612ec3208675075615945e883a7075e19d425d8c650a3212c431c86452452162c6678675075e0e9c9d9825b066a1bb4aec848b023604744ad448b875e078c1d581350cea12f4246881d09a2211c10286111e7e000446c848b0b92289226ad25b0b0113462978fb704dd133e7db8344899b14649b295e90de1131e25892288983062c83744bd8a5e12361fb848d0c220b3400044bb8cea19e41d58cfb0c8e12d65e589d306ee2bea258c55302e23d2a256cfcf19f912ae34c8ce6895316e4812410b8216055a24ec6732b99043e0878190892744ac229448181de1cfa15fc6f9057d11fe1b8945488cb1bec5a5446388da576a15bc671056d11863398502885300b4214445f8906592a224c4ad1bb9001e0788006887f132c35b443b80f2560221cc02b207510de37a9114886b0cd4a6344338cda5102218c70727d910be3828fee82b719b455a408f82b6023a214c01b2991109e3839480881319e4a2243fd867a2b3a1f5c33318850f8e1f183ed0a710f7e6938d3d0b2a34ca1eec7692672128a1edc04f23510f662be916687a7175c29c856887871bb409f426185ea09821e0c9d7039e2a1a1dfd12b22510ef62ca84d68777161c0d684a2877321b4272884721ee50ec2e443b58b22135a1c2d2210802503a1c1c6850521071e21681c6870319d489140ff8cea03fa1b2c25704050d8611c861e86bf1bd4769431588060c549cc435d849e094c35a435b82e6508a1abc44b060d02de37a80b6867719dc442431f8de6177433c916b24410c667d688f71c8d0c569e685fe816b145405a947c86270f2c39043078bba186a182c09708cd0c0e20285070232475a180c51314be4cfa177c5ad0e3d0b9633b939e85bf0d3409a42d988320b4620f804d09450b1e300907304dd0b0e3368a4c857f1784344861c857b2a0c3398a888577033c2db86a90b0a160404f86eb27a61c9c18f8668856b022c3d882ba82130bfc08442b18d4e1122156c6f30dea3482150c4712b82148409980510092483214fc5dd2776554c97042938cce198417986b885231c64361428f8d0a018a0dec53703790a3602892da8087010c5258efa84fb03b40f342758676085a137c3250689099e93e872284b70dac1b682f507a90956142825185ea098a124c1e311b1091e188951d112109161949438848716d428c8e9a8483217c970423f8cf6083c42887bf168508ee00886eb1e2107de37b811b04761bdc08d81f684771b9c769422d87f2199a10ac4ab090a118a0fcd46b1a4a10046b241f3822e046c53d41ef8bba1bfc37441eb8b1a1e5a0f4c66d1fed076e9ca94f0801f179c008814b241a07cc02582c3001d0766315956083ab16c40e8c6ad0e3d071e37f882710b641220e1c8a90fa620cca3b838a8173132405c41c19d8e1214762417b9e063fd20bbc17702f62c5a0dec05127ba107a021c08914963f341598fde8083271c1ba8c1c806f00dc02080431d1506c610b844083070074016813283030bd41e6417d8182077a0bdcb0702ee0ffc586417980a2059a0bbd35f160d05865318161023204744cf41619406045c5f64153809a059a0a7d2a70e4505361db8cb080ab0a2c02a4107820e4f620a4c6550fae0e220a2c13b2605050674791b2827f085c222412380620a7415182f3147504862388748823f17d40084111805a006c11841098cee1a149ab937a81ff138c36140fb8cda4012072cc0315ae2cec9bd8c0481c71a6439040dd8d3a1a6a06dc4130a71035e1d283d081970e94a6140bb859e0e9c9e584a281730f9423f40b782323b4a05ac02f003e04c2059c0b30232046c53240b3954e045c5f740b18c5a3d1a057c0870992033a056c58d216102a60548f5b02d63982054c15f02ca392a050c58d1b4501ee6d394611b6501d6017847680e301c47e481651cfd01c60b681631cc501be377836a80d310b43104067a832178443440638ce61774361917f0bfd016602f806680af03c48ad40558cd6474a011c6810d85005614595b2802700cc2fa829b002311c4333400f813a0304075918b053d003624f84a5001703ac04e4009934a276c1db89b6800f0bb4367831a80071ac435c84cb0ccd0006004835100163b8c0038edb0002015c00191c31dc2593c77282812ae5000e0018001001a015a004c0030002015c004800d9dce03cc16c80ba8013002c7718001000e3b6c02b80bf017a389400a800d1dd20024772964f1dc2470c0f8827d06c2003a004c00d1dd2002c7718009000e3b6c71280031dbe058402b80d1002a07e40568edd1c2a00d401d8ee104fa0af4116400d80ae03c4778800b1dc600240038edb1c4a000c76f8161000202e405a80d105ca4eb477a806d0e760044848400b8012001c76d8e2500063b7c0b08001016a015c06880c1017e005416a967905c60b8416d8ee71de23bd47748ee506b248448ea800b1dba0e7c82d903f032a3b8492183af048a171c15086131de60f4434c88388017001c76d835900020b6c772805705aa3b9c0048e2500063b7c0b080d11c2a00f401d8eeb23ce3b82004ce250f52000471280091dd20b5c1728ee703aa3bd2004c0010172389400680092c8d000e00080b900ae38940768ee705aa0b5c7718ee90006003413a80091dc1) (q (ReplayFast.packedGroup 6 0x18ce2ee820d0c0518c66068dba8c5316442c68d308bc70d6483243fd87fa2b74105820d16890d9e1b382508b6716cc2f1462192fa2d241b98b348c3317cc23a86688c2b02cc4ad811d1341178e7c58f930d7e3e422eac5130a4204ca2d9cf5f0001142e06384730b0a161c28586eb0cd116ae078850083471bdc3bd81a28b5310145f094148b4f128c995849e8b1f462497f84528af721142e445758cea222a2b6c5dd244113f62d68722828314342c69278813716a40a0856501360ebc1d384fd18ba33845408cef0ac6331c284811d0ada33b432285a713a115b62ee856d15f2083413787c310aa180c2018ca68adb177465384030a5a208442a93710c8e33ca27ec09b075e16a40a083a709fa29fc6728c5b0ac6331408e856d19c615d457b8ca50bba0474201852f10422154323937119d115d62ee820d04de1f0c42a8603080632922b6c4fd013616a4322858e89fb0e9c1d583af09fa15ec2b2809b0b52158c62b81731396045c0e781e3026a15b22adc377139513f61d383ab075e026c2b285a90ab613f40b985090e121bdc9d189491da60ddc51e86470c8a0af227eca6d09fa404440e8847136e073c2e7837718a62b9c272864718c9156e284852503c604d42ad93a3103620c43e8857521e6162c0c78f5d1b2e1c8c1d9953714da073c4db455ba7ae156c80845a98aca026c1d783ab074e158c5e18bc714b22f245db85991329166e33991568b33073c8d045978e121c2c5dd45718de636d20a0c59b0b3215c42cb85650756050408e81170ac6272a0a0c14113a218fc2d3c37715f1050637b87090ac618ec31f86390ab2225c0a08823039e40444e5459b8b2e0eac1d3859b0c7631922cdcc530d7a158c31f863918ae1564a2b8c5e8b33165c1d585630c7618fc31c8559177e2f2ca2b8bc28b2f18fc04d83ab0b272f1c2c7caf706ee273a2bec4e527c515c61d783ab0ae115ee2b18a7a8ae3296431f894906ee28f22b6c18f1eb9155e04484a48aa30064acd453f8b1616443918cd08a7b29dc08b89c68a1f179c37844fd94da2edc08b89b6897b2a245e8811713b112ee04082ce892b299c5228aa9022e2fc223dc6ed0dd60544089425394da2a2c1db8a6881a7034c87e41db83b614fc4c941db822e04645dc409b875e0e9c2b284cd074e0eac1d7809b03b6094c2b18c5704a629b462a8c6718ba1c141658c5284a7158c385847b04a629ec3858a7914ee25241ff811b27e9094e37b870b0e1e225c3bf882310961254a9984bb04a6272416589c6897732e41ff8ca6892b331c4e586f727c6190c659447b94b22f045e48bc3177e0b2e78d88470dea0ffc26f93f50b9e067424a4253839e04648db850f033d076e1d383ab075e14642b184b10aca04d40f18253097a12ec31c864524521ac42c588d9116e076c165857d2bd21bc4304849f094a025c8ad42cb8b1606bc04d8519075e4c0c165845b08f5076e1d783a708c61464a83857103b50b2e1d781e3074e0f3caa480091e160b14165809705f63c5a25dc3a707560ebc12984ba88f7255c4ac847b12b912ee2b281e30ac604d425884ba897b15940f18563026a12c432084bb91b256c44e989c7139607a44eb448babd246640c542538aca158c0d785192a0e0ebc1d38e9b1e2211c42c595e9031622dc378801b0bce059c906918b058a025c33280dd0a01088637a86f715a502c610b9174813702c41d383af09621544245809b016216cc2d583a7075e14f426685192a0e094ca4a84bd097657a4110930281370ebc1d3848b0aae02c425885b30b56162c29e84cd0ac61464a8388b70ada0c2c45b83af03c60eac09a83a708c6541c31d88d9097a57a4a5d8f11013613f41678053094e1b2c4eb866d133a28a451789550d123dba2b6c5570756156626c8673096913665808bd106ee2762245c55701620e9c1d784b10b6616ac29e84cd0ac6122c28c84d90c76156226cc3ab075e04d426c81e3074e162c45b84bd0c921bb4199856d1e2e52e483c88d913ee19b44fa456d8182530ca7b44d9875e078c32388d909b108861d39495075e118c23894bb09fa026c11082ce84a7094ca4a836f06da530c28586ed0c6d155e1d383af096202c42d5856309160eac09a81e30ada118c2ab456d874e0ebc258853d099a146431c856d0ae31bb425e456d816216ac1d781e30756158c09a858b116e0e9c258853d09161464a8381db0aaf23644e440b18a7a14641d783a71e9605c42c0855f0aae02c41b74559997619cc65f45578a7a0ebc1d38f4b02e213341e882f52bd20db2266c5190b6a339c9b284cd0b02132c0b8862f0abd14f61d384ed074e0eac1d785630aae0f3c29e8bd3176229645e183b70aca04d44ca81e3179204640e78f768a7b0ebc2b1855914d230844d28565183a309c0e7853d0b16172c423881d2a66465c201855d8c8a30a229ec48b183e0e9c1d784b10a323a6c91486390a7915662ac83af074e12c4914863f232d15661d583a70aae16ac2ac91968ab704744a445598b16191c2ac8d090ce6191467e4559876e21cc457884b06e644744ec91b9138d155e60b8bb706e626da29fc53f14e2046c4a3453f823a045c4dd453d985219b4616450f8b164ff2281ccfb0cda341227ece1925e20dba275c4eb145a19b451a44ed8b6a053a275c6730cd628aa274c28125e20b3a26cc9f50ce6) (ReplayFast.packedGroup 6 0x1f4434b817306b615dc2c5845b0e3e1c8c33f83b321ee0e2c26986e51ba617fa34bc3ad14ed195642986e30c0112ce2ed866288bb50a432942d985b2127a0ffc1ff193d0ac638c8858852f005caf688a127a101f6178820100fa562a0ffcca103fe0ab465482b1194a101433c845d052e18ec6a842b1880a19e434c84b301c61c7c32383b30c420a1c17883cd0caa0ac442788570fa2208c1c486e70a510ac62028679282a451430385db161e083433082b117bd19566368c7128e2451231ec3ad152518863a48773262112ce8de869f0bda1a5c8aa807d0c7a570a158c32900fa1bc20ffcc9f03fe0ab415884b31a3a520c6da8d3889670ac4259845d194115d6a008d1e89670ac40ff93631a462974284800f21b10ac60ff936309660ab46908d4b1a6a14246a6800f0aea445c8a387d110ca05cc2c582b1152512ce6398c6f18d631b422ec40508ba49d4a1d87328563195414583af16ed07fe0ff807d056212ca1f9c02d284101f6a6c807d12e50a5e00795ce83ff07fc8aa92ab08ee0fcc14b84b38966327a14bc6f10d4e18dc390863f2b7907fe0ff8297193d1866107811b058d0a5e14b84b3801e12cc6548ca1090a10145d042978bda1a9c33441ff850e07fc15887210e4642dc355865b0b160a7437883ab01360ebc19082971a1e31a468c8d1317aa1cc45464297801e12cc24282ad052e1864310800f0a121014396835b18e91cb6396800f06b631c2396c00f0e8518660078a91151e2a6454a85750a0e3daa14bc297152512ce69a8d1d1a7634dca41874283ff0a1c1d981ff2b160eac15884b31a1e31a468c8d130e622f52259c2ad090a186469a8d1d1a7610142594619890a0ab414b86190c4331ac3968bd68c3310142598c750e5a2f8a259c00f11161d0c3e88c7126a22f7a14bc48518de1cb45ee41ff85e20a5c14e820103fe59da14bc3b3050e0ab40078297075657d45378a8d1532296c9a887d10ae9121633a86791a99004e205841300250f5e04984a28537105c92e8538811f11c400886650bda20e2007c00f0e0a32c2007c789001e1e1c071400f8ef21dbc1eb858b0b5a1e0424283a9177e003c047870d194e327c53b9403194204748be400f802e0ea426e85e70536003a242c08f19421e1c39086a70ede1e441d38781177e32bc36f8b5d195232ac53b820f023a40dc9e6852a87c711c400895950b090f5e3c387228537004420a829b072a1ab21d0c0170d42554401941a38b5a1bac2c0865905dd023e3b781a3011e0ea42b381e30ac6006c0aa88d9138d0cde289871f0e464d2c1888659073a1bc2047c789002e1de428981a311d61dbc04785e720d6467c378408f8ede1de428988eb034614e419b83a7002600c41eb840b07ca0f8c1f483a9231a0c442c385ad2596078c5d587770e7e44d41318749065613ecaae808f0c420e840d182488743265c10789e4811f378c6ec8e091c0e38147058df31bd612cc242808e8027005c20e8f110312004a19bc0170bda1a9c37883370672467ca7086190742161a1e0c3f90de1068e3bc8567022a1dbc38685370f220f041d2804f00921e240a5920d074e2d744e38bbf14ee329c6548c9f0116073c10781a287831de42b387910ac61dbc47585130f2a1bc41e081890b0e1e2432f878707450f060f1876f0e0e05541fc89e91a5e0f046f4814318720f1ca7e479586720cac098479187521dba1fcc01707f10f061e08d428f131c1c65647878ede0f1c60e876f074a57945df4783880a32823c0c3a50edd1dee00b821b28e617cc356447388e60aea3bcc70919491dde1e486ab0e411dce2f995588edf1c2c629476d9e96074c914476b828637a2168c2d123151956391871f076619fc1c486e50ca91d9ea628154838307047184765889a42ba3aec5e127351d6e0b18e648bc7178c7e58fd08eb3141c1af4755889a41423a8c50715651d1620185dd27320f4e9e6937080c31ad438f405f8dde14e2012c8210ce6009202ec6790bba504a012c5dd20050086a9a8fec802f428403089030c8a24b449280611206244c02f805d004a008400b936d124215942b388c7026e246420f811b11b623cc1e9953a80c3018447793130e8a242a05fc26d1d0d0186030834d017d1d1e727844d1f851ceeaf88e5b0193058c73b40bf918e02fc7b888da80c3018406480bf00be0a141d5831a87c30f8439d40618e8e159448e891300c2009400b85670c8218ec32388c71232107c492892911de01ac201842d1d851d1e32388ef0e8a242c98989208e8b0dd446340238cd6008a3a1c6f327851cfe37883a12b2d1cde330866705e6565a39ac67522bd1cce91584238846194a395cb2715b1066e3958f34832f065c0cd81991efd065e00081971e411cc6339872d82e63742395cf15033a065c78247198f660ada2bccce919e6163466e407d8af21324a6c407980fa01e403f8f308dd344bc29c46bfa856540235bc50d19891ab637886a18a42147c019417b9e0605ec78084891ff91a6e39085c28d2b4edc06685aa83df1bdc106941103dd09ae2ee882110aa1ffc430860308aa09ac30f46938cea1004a1f46919b7236742ca8dca8d1f10b436d468d8ba213ea345c16502be390a337cf5502d63962328c793046e0da2327c08527110e761ce95e88c9b34546b084031ad5190e078963e8c6b41c479382ab20f5))) (q (ReplayFast.packedGroup 6 0x32946558aef194e2d741c58a76858f07bc020c04115dd07be323819e824303fc0cf83af195218ec0f783ab0c8e314c1828121177e32ac577853d195a1774106866d058d07be31d83af0756191c2b18c53001e328c6528bbf19562bbc29e850d064a07ba182cbbf19562bbc64f853d0bba083433c82c685e316ec0a742978d321c7c1828699127a038c31082f1052d0c162d883048f871e741a7407d81c61c7c03e86208f7f5144390419f833e03fc00785630ace32a46578a771946271c65386f30ce6073c88d858b0b1a1c7c3918ca50a260cdc9a58247073a4002263c5b5098d0c26184830d019d079606081e48f7b18ac31192328913030c0ef448387f219a20bdc17b02ca07060e08e350906122471947b986ee0dd45d947b58b7207423d8c31d059d067e1d4819e8f5f11c4783419f875a03fc0078ca90de61ea46298915195e271c5df8ca70ce60c941d78b5d041e0ddc2b18aef194618fc65585dd206e067c163884f0a0a14340b48865194a015480e8cad193e1eb670b8f1108e206141fc8736848f091c38f47a98ace03fa374c3cb2a3107fe2ab942682b703a405140ff9952056c07f81ff177e191c577820d288e32b407183c706e2307200bc0170dd1193e00b864e8d5b005c35646a1802e1a8235fc0170d7d0f6e00b83da8a17005c2854481802e1202116c017045902be00b80ae820f005c08347a7802e37fa3d2c0172689037600b80dc8f47005c905479d802e3fe2046c01701191e6600b92948f2b005caf94791802e384a3c5c0170fd91e2600b94e0848b005c1224787802e52fa3c0c01728fd1dfe00b94ba8ef3005ca394773802e467a3b7c017268d10e600b84388e93005c80d473f802e4cba185c01706151cce00b8dde8e33005c8a440cf802e033a019c01700651b9e00b912e8dcb191c57746579f463ea42a08f568c33219c42e415b99420ab46548caf0c32329c0ad8a77138e073c08c8673001e02dc44b88d70a0a14243be858b283a329230cccaf01fe0ea44e38ca90ce60ab40078ecb14ee04647c485651945155e08e8119132d11ce2f9942a857710144ee42b9aade0daa137c67b0ce62dea0ffc3a501fd056e1d480ff994211cc07f81ff04de32a4629847301fe07fc15682bb0c8e1b9431d8ca30a0e1b9c6568aef1956177c37f815b07ee18645ae828b04164dec427885910ca1ecc32b82b908b6155a30cc00f075618648868bbe8dcf141c007866d0e322a5c6a88b1107562f3c192811d03dd1b961568ca905761b94686940b1a5d1b962838c9f086632b2329c5ad2ac652442c242bb9952314c23980ff03fe048431d86470dce0ab400782bb0756327c5778a77177e101408e820d09a118f62028a8c88e732841d78c53055a32a423983ad0e321b92239c2ad03fe03fc65483af001e12ac399863b0c8e194c15dc2bb110a214c40f863d26f605dc8a242bb8ca6003c5b9938f16e90a5600b85ad1ec637f2090c0170d3224f4238812108e61ccc14a830b23460aea399c69908e2048410082f101c51b9e33c8c9e88e7005c06680c308e5194e33d88e08c7b34549f98d2c85cb1a6438f426f8b6a48dc26341498d320bba07fcca1195e052413780ff03fe0ab40078ca90ce61c3c44488970f662154411861916ba0b94577863f1956109c65682430ad10b96339820b05ca511c3008287195a176c008461994ee0eac5df84cd023a3e24651426f995e0ebc62982ad001e5614654870f0f8e0eb4137419f8bba1bfca434149995e07fc62980ff195216b439183b30aca0ab400786730292067c4f08a91016e222c3e886e6833f005c2d682ef0cfe54747b189c714ee04647c48821104a21ac3bf947f2a2207340cf816f0b0a116c2388653195905260ff8c53195219cc2d6872307660bbc33f83af075a271c5ae8149177e177430c414996ba2efc65583252b7232b42ef828b0291121604f858481ff32bc242867303fe0ab400780ff0b1616b443688470c7a342c9c38d1e8c7b003c15681ff01fe121433985b5110a207c64f93f3194503fe15681ff18a6121431e800f0ce61c7c33f886d10f6327c07f8ca68c7b15946508723076619cc007888b0fa21b9c86c84050c7a3432373c5050dce493cab1463d801e221440f850727e63b4c4ee811b02321ccc5ea448583fe0ab40078d211a9a344c242886d108e18f42c585ad270e34fa31ec00f1a2612146a6886d10f61c7c33f863d01fe34fa31ecd13090a003c2b28d2b13ca141c5fd80b70c7a2f72399c3ad15191cc613c8e968d470ca40d8438ba2d2512c9bd41ff99421cc40ff8c53194a329c53b8599138d07fe00b873103fe0e2c27995ed0e660ec4182871f2a3a506c34c878b24ad0c1600b910509e60c2c3698699060a1a8a399c38b0e6232a46528647075618ec5ae8cab15de29dc4e3937b279a3c22398cc53195232941d78731064a2d7410789c70a12046c2678a548e630eb45df472d8dda0cb4071913d26210a9615295a705e21c8238cc67b0cda2de20d0cf09023206822bbc5ed2a150e2e65081ff055a314c1c58577195e32a4ac286e5801e1c3c3e3826f96ba2efc107826f0236271a2bbcca5195e0ab41c58ca9055a15dc0b986730a12003c445835b0fa2162c39183b32a6e2efa2bbc3af14ed0e2e1c58ca485630ac48b2438b995232bc3398509001e222444588551062) (q (ReplayFast.packedGroup 6 0x403c68642f38832107c1f28a3b0be6199c1798b72807b0dfc3e7874106f22cf4069803c96e70e9414e449d93d6279c4f686850939269e68d8d0f0b3a3432241c4ff098a1e8c06384828cd3413c334449d937227944d389eb093a27b25b2c0030cc52d3676493271d9d22ce4598c3e807b00f41ac8efe926b0bcc14e49338cc6199404383f892230144440490f80a2107a47fc359169923a649a8931121e23fc474891112650de6138935b06f21f3c3a080d31e5a11447994a678c1e2d4a3b2d099089a426a1efc76507bd284e5098a0514ce28aa5a9d479083d2d3e017801f0265256e4a2895d27ca256a5a6c37926b61f2472a92731cd129265a98b8114922dfc8d0897e95d709e413b827120c518a67468e9108963a2a1efcb4d1d39067e0cf83df0c52351a54ccd4515d62a62211c42322c92d3674b844b1d312d2e13887658eca114422790aa8ecb1d948594b499d56112c7564b0da56e2c32213c42713d52d160b183591ce12d0e0b28b3b1fe503260648ff2967b0dfc3e7874100da034c06f8f45089a3d0259dc451089a3fea593c4e5159d0286341829080f7028403d4b178dda0fd258acfb3209e1c7a213c9e712fa109c4f24a4589c20e124e0c119161d18665228989145218644e04b1199020a2c5c446198c320152587c40317c248ba586cd531ab52c1e17f8f1b26f901ee6cc8dc30b3a01ea575cc751ab630ec0e18d3a81435184050807a95bb356c6928c3b18ea0d4c5bd4ad9885a1dc2567d4350d912b2e37981e8957f0bb435a4ab58e160d7a558c40328864e62556c051051a00bc0994a97993a222c89993c1189636f464889931b81195633986f504160cec32a80b695231bd44448855080617fc37190d895172f8447e4a87a6c23562538c4e114c529be27083ff0b1d299e2838a670fae436420189e894cf2a5ca2b8aac94cb04642d4c5dd0b51298e1ff8a5f885a163a52accc1196e32f45d78cb894a32d945b08509086511e652585ad05de121426584790ca62936017818a94970f1c27e445d90a2219c22e922a948b28b43ae8a289243144c49083e50b0d290e19884630efd27de3858f4293eb0bdc390405f80be0d3a4c9c3b727211e0e200878292e732cc9918cb6927b0cbc1968611081a10540194939953e2a942168a8e925b1434477492b87ee3cda494c0bd018a0c6a35bccd30d6d249638385df2ba9248628994cb269524768b384a092330bfc5b147879abe138c6be438d881e1e1a0f9d3a303e6272a193c12b024e1e4200aca8318be225400a832707120e3467e83b302e613f467149159562579c1058b32922704645f042d785ae5532405cd851ac615b46914615901604ca059c6150166281a486cb61199e332c02a8c5680471394011490b89ca359a0ffc55703fe296a426c3ad074a29b2208ced50822213498c490398a23134627875d188d1ca69a98cec86af1a041ab80228c5f12a431744c98dee1ca21f8c4c907e123f6339914491f70bac8ac48f78e0e2f3a214c02f085123d60718d4e82170d8c08541eb8e1207aa033c68900cd03ee38380fa91e719e4aab48ef8dee50ca470c26926b1237633993bc8ebb1bfc3ae48db8092450a46bc04909d20a123fac7ef08f204ec3fa439d8dde0e74ab148cb80a21082463c403080227ba45dc6f1226a14d4a8b48b98dde145c28a8779069d22de256867b16e122ce2018c3c915f528c66840d7818a035a453c6ef28fa0cb43ec80db0f0d1ade35b8cc288cb1a0c232435b8a1a16741ad48a58d063712318cd910c6119c6385870715d519b63388b4d0cda2d3a338c6710cf6313a451c40523d522861618b8f19f1227e6038a50913b0ecc885489b8e0a1c1c55f48998e161c1c64d439d8b5a0e74391401596d233e400a8c5e912b2da467c828b18bd224e0c9888f8b5a053a28ec51d0e3122361d283ce903307c412e460d8c1a206226ac6eb0b5a13541774881820a04ca086c10d06d521de385870718c521d6376825a90e705fc92d8ce68d4b0f2c3524871914a1192437c7050e0e373a434c15f202121362f485eb0fb1210e37686eb2a4e096a41dc4a7075a0272419d0c72966198a412c15104b5207e3858c82903314c43784817882e1e4240ad05919dd204e27b84f1019d202e8ca810490131c2c86c4807a32a52ba401d43d0b4d1fe6018801f0461188638586208fef01bc1ea46318c6236923fad34b09921fba3f9c2010cc91fc679b958326951fbe28995c08fdb030c2df47e98a261bc23f3c3cb019d1f9608885228fc70f140674439803e10e23ecc12f0fb11dd6251858101261a8215cc33127020ae43ba47e19be2033a0a9c49f02a6128a3eec3db0a711f3628987cc856b19f415a47d9825200ca3ebc507016d1f4e2ce850d06d20db41d9813d0f811f3652f93248f5319d480e46218e0e3252267c43529ad0476283811d099e14aa2bac77f0de10c162ba8d0a858f073c7ff41c3876e543c2c88173038509be33d8e5e833f0f7c2c8859d1a51053613795851a99048660e814d18a503fe85b82a281c7067c07f8121058e0f1c8de80e30ace158c19883c728ce144c5d591951ed107be37990cc824303fc0cf81ef058e0c142898121060214f419485631e3e18ec094815504b50c1607f819f0f5232a40f78121060a14f65df8aef07170ddc4e34305875a158c31d8c531946) (ReplayFast.packedGroup 6 0x3ee4004876b167e221442e88530c36451433f83f7126602141fc86610ed203225c9c3ab0c8a19f431f83a5079e0eb42b183ef03c61fc43f68c1b111644cc4ee834f0dda0cb41978b930182028c0c58f0b272527761d68645074a18fc2b187f103c6106427d83cf0f6e4bd44ee47f184a622bc3c68119001110f66e495670fe10fbe7a3817507de10f41494217842e45c4a244c878d42160a640c6b1141e279450d8a2b145a28bc51488a5224116a64e989cb139216a44ea4c7b99be33f46688d090e8a340a3a3c7471f811d6e345816d0eb51a2e8269055089a3a02337c68b0cdd31e67f881651d8131d6862907f055e3cea639d4e705092e1e5c38c41180e0bdc14247cf93fe15cc50c463180f61f3c916863098df22548644be78bba186c7be8600962f32046c18d7f1f562e2240ac815275e4ed210ccd8b1b0e2f9c6c742138dde2c5a002c213000a0862636c2270295149e44493f521b221542934b838be6048e0918b8298b30a4c0668bee970f030406186b88cb71ac41fc865b018a2e1a60fc5f3183d3106176831a96231bcc58843b799be308c1db8c589727191c31f8bee902b363c6c48d8c8fbf1c143ef47cf902a1f3a326c607172640dc202864c961b2c341ef4b7788ea0fd2481c6f30ae236149e18d8a90d73b04881845122211e362568c41115e0484ad480738de6100c8a2885710a6208c29686df110900ee01d80730e7a1e34108906703da42a43a990c880ab19ec33c8b5e802b2e9c64e88850e1e222442f87db10d600546a48d4b18de2ddc02a8d4c802b00544814c6ba88e45b45ea88e1080617746c24a5d8de62214a23916d10a629744054c698bba332a633c8b718a256a2631d0b916ed2c4637a8e11162235fa625c35f202253ca5d7cabd288e238255ec6f3110a214c5ea8f8f0bbe2af46de880b059635ca3c3c6f50f0e386a53ac121095a56a46238c4a8d271a4c5d791451ad1022e382870b1bb629d463e808b16b524d633389350cc128060a587890e6d263e4c5898d131248b44c7495b8de61bd450049598b063c2c2c5895b12b1306e0f186f30e5237d23b5c1e30e0a1c2c6cb8cdf0ed6306a3f6c1e30e0a365c6fb45bf8b7e1fb40668c0698ab1bacaee86e698a719ec628c5dd17a902b639486311b3e36b40568dba936b410c0b18ff0936726cc4d889af245a26d2620c6730cf231046bc83b718f5313e0af80088c33283c30c8a2c989b0f3c09082ad1871312e2ee85ff0ada31262018cb2988f21547a445c38b8617624aecf610102020c46c80091e1622d24a3ca91288e28121a9c3cf03c600243a08f0b129e25744ac894706a62512622c05722b60a14060913a988745b42564c3d944e3afc880844d221130ee0608262987330cc24e49dd89f60f3c0908c3313ba277c27189e5080a43fa619cc3302da058c72c4c339f7e059473a4c2d9952327c6558a7714ca32825eac6f327d5252e1e787b7019200220bac44302ea3d1c06687f291470ab400784fb11b22f54271897d13ca2774451894a983f53043304c19805e2fb2606c009079e078c0c88f0b1291302e1e7819904a61eda603c31b2ba13016315866298071e4c1424b9980121eda334c44729be19a25c9c6071f1e10146ba4b8d88ea1fba5abc6a928dd293e33b867313122d5c5c48b93173a1664527437b86f6117a5acc98d14a62d645c68ba30b322e625f8c7090e16321a5f7c29d16c92fb623a95d887071be41c14ba9abba1afa5c3c5f3126645c435c4b8388de199a4c3c6f30dea3602452c681114926169ce858292f336048088daa92631c2c64c467d8cfa19dc33a8673170519f64988ba90cfa35ba498c6790cf62e1a40ac8151b5e16346d047cf902a36fa3e5c45f131910ce28384328f9328dc4d995cd13891d064bb894312f2261c4c281c3131d117e33b867b14590dee33b867b157236e464b8d810b3236aa032c3df06f61f2c3e487cf100a47c43a091931d4e269c22f8ea32196019406c48e19a9635446ab922d1ab123360438081119a05ec498403d87be1edc01e88e10c512f8663c8c3f1ada2e0c1a98d7097af28040bd8d5e97ab0c1405489de9777344468f4b9b97362ea25dccc49191e36dc5ce91191b752e6e5cd8c50976707e45d784010806139405489ee96ff10042018b7e975f10042018d5c95bb2b746ab4b9b9b9636046e38353192d03265a180c8971f43d41fc4b8181d6129247fc8ff04ee09c48344b7ba5ea157a47fce9104d23a721bcc3df13d20d641bc88fe96f328b42018a0696eb14dca8f4b538c4a3bf2512c05316a51476378942b0a391ede3db8a25089a114488347b7a1fe3adc22790fa83331b6c713844d1e1a00043db81991ecd2dce9528292969738dc7d3844d1f592cf625c84af1d99238e228844f21c9210e4718e4a890f121c7d88fa48f6f3de42268f7a8c6b38ac31a8451089e439486587b7210d18d671590e91d4e1edc31a45e58bca210a4bfc989131a1a4c4bf44e393d6277427189e2944b3ae42258ebc934f269c51284e113e519a63b4866896771da48278eba961b0d644f4cff3167627a20e2c1c5039239321bccb4306f1032673e80c902c627a69848e5c807b0f7c5a18b4b0079109e21389e8951b0f7c1368b4b1d5a43a42258eaa950f2d2c31449f9961a2a1a4d3c4df09ca27e21bfc48502f6269c6198a8d1a16)))) (q (q (ReplayFast.packedGroup 6 0xcbc0ab83f70cde08641c644ad8e6e2fbc24b846b08e2094a245c03b0006191421fc3ad076f159c5564219a2d608621c6c619145508669159145146107a632283ab074a159c2e18418800708641a7832f007615940ab83a5075a0eac31f864500be0c5400183cf0dde03fc5888ba7193a1dac33784d3200e17442458583142632040f48815076d08661d583a5079e18fc01d8565075a19142b383150ed6134c1a4811500062e9c64e85d103062d3c15185f716221bc408285050a46121422d8218800718fc1d283ab00060b9e1a786ed065a252a100c40304022aa4550859d153d08062018aa5155224e414f40038076191431f83a507560eb41a485670aca0c541e7876b00060e34332879304020b9c142438d970e13142fa829280070f3c2b283150ed6045400195d7097e0e34375865f0ba2175c09d8fb90b0630cc646895b087e19344459133095a2a443ac8a0e8c9b117c3398988895b280c9c88a08887f26345bc8c74876f43dc3e4438d8cc60e343c984ff01e20a121c6c6630f26228c1424315895a56a445788b7076e177418a40038cb2000c5c34203882e0e32001c43f0006092c10145c39706243a24dc8b90a7110f62eb8c3286a717b43c98c04857b1004624425382fa170a0e1c253050900ee1d283ab075a00ec102834d0436089c112843d21ea070c151863f057a19341a983cf0d622e6c63788a519f10d4e5d38c9d18d50af6151801707ee126c1e781e3174e0af4394889520690af61e78c1b193a222442a8605206617746e6848d152e23820e1c43d00760d1c112822704360d341d583ad074a18fc1a98167040a0af400782ad029a32a4444885503864834005918a83872a6481b8a9518e230dc69b8d550386350215ec2050c9a0fbc1e787b70016555490680c101de32340c78bef0332176c15e8bd51505193609084ad2b5222bc45b8f8f0806310c318c8570dbe208c51c4353874a0eac01d821b087a18fc1a38225044e0d3410283cf075a31541a983f70936158c2df86310fda089c60d916b0b7a078c11386f10bb617fc3948f77208239d40b58a268c6316f40f183cf0c623e7c820872902d219ec3a0463180f618c433b8b908b7f11c474d94ed1005126e09084ad2b5222dc7c7856310ae0edc0f18009100210b422a815911a110f601d8227043608141d283cf07560eb427d867d087a3274151863f0d6216fc24d8419175e2e6c6548bb9162e13945f083ff21fd126e1d283ad075600ec113843d069a086c11283470c7e126c89a841c8b7f319c256449ba83e13ec29c8f37002e145428b85110322031c92c88e92616302a21ec3ab0076089c33e83ad283e13ec112821b069a08141d283cf0c7e07941a987f101161e1c442885307de1edc654864d19410fbe0ba83ef0be619a21a9cc550a71079620e957d0f1217cc62c403b83ca43d421e834f0dda24f421e834f03ca43d445389870c7e1ac41d283cf075a0eac64e878d0dde03fc5888ba7065e0cb419e826506a62b744fc886d210a3e8476090c910f605ac7a8803a86a7196c64e878d174e222c899818b079e078c2b492e90cde0d4c981849b12b10d4e2df83530abe0134913465b993a1e340c583cf174e32740f1856925d2196c3378c451e96157c1a99505003e002a4c3c43d069e0cb437683ab074a18fc4a5cb8717de198ca748c0290d719cc33d8a528eb74f9c252421990da0d7c43d88150d86086221ec43d10d615a221ec86b0c7e0d240f283a5079e0eac1d68411025e04a40f18fb9087a2e9c3ad8c33084e14dc0f18fb9079e30cc3b5900729da04ec9a58c3c8eb712b43798121001256a43588fb903c614dc29986f10786252c3ad94ed02764d2c038807b0e2a1a046cb8a96887b43d41fc843d050a14dc451d4e904a521ae31f834903ca0eac1d683a50ac619140bc8b4f030621ac2fb86f11102146446d486b969e54140c182a110d616fc5bd486ba1ea1bac0838bef00920304aaa478d824212b445788b7152110f63a98b8f12660bdc5b24253986a0c6c07884a683cb0eac1d683a50c8a18fc0f28253069e1bbc197843d0ad219f464e83cf09f629d420c81e30cb64ba4451465b8d621edc4358555102a30cc54889d2887b14e42b1918d087a078c0ab95d911b23032129c65b04a615a23b5c7b7088e111406680c30062301a32dc2530c7e07943588645074a0f3c1d583ad03c63ee432d876b13f226d4213476b8cb60eb4129863f09f60e941e78b750f1a00c43b5478d875a2dd432d812f04a604a41a4863f09f60e941e782170f6d196e1d586450cfa0e94090863f095a56a40f28c9d075a1bcc4428853228a0fdc12980091f72078c1a484fb0a661bc41e180c884a70d240f2863f0c8a0eb42b189dd169e060c2fb8efc83cb0eac322867d0c7e13ec1d283cf075a2e4c129865b069e1bbc376832d065e2fbc06080cd03ca028c0c5808b1e1626145b985390f1a1e1e3798787130d1e3644591332725196e32d8b930ad1196e1d283ad0756191431f8b9304a60f3c0f18fb9183630e427d865b00624d043b5c4450f6d196e094812f0c3657743348bef0fb203345c68b730f6d186e1fc865b010a24ca129c25302420edcad4842d0c360d3c376832d065e19a45f780c103ca028c0c586da8c3704841db95a9085a12b42ee86f30dfe2dc433e84fb022a1e34097812903c6) (q (ReplayFast.packedGroup 6 0x30c178404390f621f442887fd0c0e117c229403d91b206645868944807300141a48005065a1bb437783ab0e4e0d1c39b866300be1aa495240058e22099419e83ab007215ac01e807d02f60454add8183169e232c3238b150cfa15a407185c509aa16b409d88810de21c8c2c28035044a141489e845b029e133ca9382810b52001426985d700e2010c6678cfb19ba34042018a5e808707040dd85dd16d6336465e8ccb008615043c1858e838333240e08cd719ee32ec1ff87fb2951070640e880d0a562e246af8491154500165a18e2b169a07143148b3d0b4a20fc3c7800504222dfc0f68ea282f700f401c834f043608942b484d51ec61ab20a3c22523361084015874080fb089c636951f069d00f601c803d025204bc21e403d8c8a00e42898c19069e3cdc112841c80730eac01c81152b7607040c18b4f22c601f447488cb007a1c9c37885db162a15a4071952706da09fc14086b70b52051c26985d702f606ec66783ef197d06ee0dd8cbd196a1d1465941bb948a1004af8417b999232ec66b8a6319ed051e4f4814702c62d0c7158a48828f03240bd848908ed00f601c81c1169e23a4465818304ca0cf47dc8b150ad2038c49e8251007a089409980f507c227a41498b0d019206ec0a391fb06f90f862e8814e807b070401c8b4f075656ec0c1807d11d23ee412887270ad2038c58a88cb067a053c2d887632ab2199441c803c86072a444798cb2838300e41d58129025e19140e087550c3201f40148085017a085c0ef952701c6154424181cd819223220e0c039025e04a429985670de20fe4af0946680730eac3258265069e081410d8227044a507c46187550e4e01f40c7849b162a09fc0b380e329ae0da4267802f0bb600e4384870b17e229cc4df8c8918ee299463f40398ad219f401c81c1033207345b78cdd13b232fc67d8303199d07065578aa7153a102455c403997aa32ec270803903322aac55187c3174100e624481df0bae11dc06883df090e3a9c0e083e10071126e461834f044e09fca6b80272afa126a461c3ab069e507c1128227040a230c58a81670ad2038c0ac818f127a066446c894d12a62554204894e91870d3c13f856703c605640c788d912ba578446188b51dee23124aec34f044a086c1d588b9022619824add5fb029d256678695a500010946131825113e9252e0cb900c927b174c0a74939a7d2176211bd13f046e1c8249ac3cd0f7d23a6a8b8c6c8e4f0a7489e80cd0d561a6c39348d1803e007435586a9053a11dc33344e3934e138a45dd1430092002c04e849f01864f5245bc6090de122be19482271e3e31b42f388ba81ef44d407b48a58dde1cdc1ce9593029d041e02885e709ba4efc8c381071401228e1a786ef099a1cdc5ab92a4912b4a240a9489180321eda29ac12f025214d2401c19911691fc6a6b9195099d0516a758f81028918d631a8b5f16d229445b647ed8bee4ea23e5c22504360ca45d4836d06d217cc0a880d70ef11e2620e957d0f12307a3e4c6a116ed1f0e1ff840315351e1e1e887868f6f00ac20f950882470fe4091803288eb1e4c639422d806611d4116478d825e04a430c478782aa53f23b5c32906d20e94935828480c316ec03047558796494a3a0c21b0d422fb43bc46698e0a1c2c36f8c7d07de320a330c3f900664a1433086670d560a7232fc6f10a720fa42fb45358c9a17dc01986f10a6a542232dc8b9002e1bc48ca87c28c9b102c942800c8c330fe43789233049a1b9a21ec8eb08790a8619482a108e20d3c10d89350dd63c4474d81710c3253f231ec5dd0c3916fe35085be890b13f42d682ef079622442424619ab16023a2fac67d10d9170e6dc8677173912fe384870b18b501f634c807c895b16b40d183e30e45127632687ca858f32cc1638a7a887f10fc33b867b19f510fe5b7867316d110f61fc87e8852739f482284510ea906be0d7847105250fbe20293cf28290dfe29b8aac86f73fac72c844d1fd90c6e3828a90862b012400542e7aa12126a001c64700050aee547863d15250a8e4ef82bb13c9086620189ca824319ec3398ba280770dec5278b588043017c29c821b044a315200ad4e90635000e1d283cf007618fc0018121002a19140f486b113f210fc7d085650ace0a8c01041e983d215943228567083208641a7822502cd08661d583ad074a1bbc376832d095900561d280030c7e00ec3228015069a159c2b282188547057c0ac8ff08433008409083cf011705643374021855a127200ac003075619141d281210c7e00ec1e780150d6227e42b284271d8231e40b58fb91f41005601d85670aca1914001863f07560eb41d282e7055a04841e78fb90276008400a843d093900860c18c4d0ba605f42c186eb17dd00567dc8b4f055a04841e7849d1866471c2e98489094e11dc1bf40038c7e00ec1d283cf07560eb400182050436089c10c8021193a2e9c1518565062a2c44635801480430e941e780030756086c31f83ef044e08941a3821902ce0eb401d834d0aca0c543db85d7040a25740ac843d136608943db800b044e086c102827f0042022c22fca0f085a28a2045c98f08be12fc90686ad0116176c5ea44bf991a122e54889ca8433159c01d40ff8f12128a001c3a5075a0eac31f864500761594245834f0dde159c18a80030dda0cb420c84ad079e03fc5888ba7193a) (ReplayFast.packedGroup 6 0x90c23185190bee1bc202fc2c90e4900061d680008073547435a402189c2242a000c3a500720004001832900420494038824f00870f44258836a80430004001864500720ca4010804300be051c1128614828f00e4000800306520084021805f0c8a1dac126824f169e17dc37883d10ece01ba021c00306523c7c10d822504fe010c1b686f102e2556a010c00100420d34001864706520eac3b5824f00fa0f441b581010f0d008601c800100060ca409f83ab0c8a191c33e8f1f0042081410d8225283e051c13f804306da0da4378813d02e20ecca61874b0bb6142c2c1858b212e056c300884f17aa209c382870b0dae1b7c2a28c8482b7056c0bd91a70dea1b543e08d7a82f71bec37c8d9a82b723d40cc8aba824b000c19494eb0a323c7c10d8227014a201c7c095d8814b000c8778f1f044a0ca43e5877b049e0544a7c4075885a2f9a021c6a101ae52aa01cc0010006029409280750306010c3228b4f0bee11f4323856509f60eac33e95bb022a10646468329299a2e94282835f102a2f5c48186f314ba17ec01c407180060d343b5404380ea0d3403a8125014a00040018b4f0306159432383ab0c8a0454646876b08ea01f40ba85db0086199422d80710de61bd466440718cfa04542fa88971112211c408885502b601c40fc817b185a0a8a0bdc8c708060b1c3494071912e208c0f184fb08321ca44bc8cbb0526407469f40438bb619f433f8071007319f42fa88971112211c411885502b6010c0fc90f700720a8c18282bb1e12520a021c72912f232ec0218fff1a7d056e9fa85ff199101d609286450832000400180a5191a0eac1948f1f040a0894323856500ea2e140f184fb04fe29741b683690e5215541d9923f052623841568c631a9104962b180a4821f0ca478f821b044e089432d40a58002000c052810f024a0052038c07105590056322832903060052092c0010006043c194812929ae093411c812f014a0eac3238645281a323410b85370ace13ec0f1815b0e521bcc2468d97024a21b442e88a9057e32ac2008a5482b716f43588293033e27e4830412583c6049424685710e5104962de904b0526067a087c0a50002000c1948f1f0436089c112864704fe0da4a6180d70cb60f4406684ff019a094c2b440a5814a0d340008003014a0ca43b5824f2a4e53e2083c10129f1029600080031e3e0ca4112807584fe0da43a583d1019a0be449980750cc9028e2ce87de80fb09341278bee8043000c1d588af1e3e086c11280210f120792000c3ab0c8e000201ac21b0cbd0006000833d014600d4322856301c6106427d823700fa0ca426380a52b76060c5a7834d0bee533477e8ba526da0a0431a40a5806a0004322856300fa131c64580a301c62e140528f1e80fb0004276807c814b081455e804280fb000401a80a30c8a158c645807d01c501961288285029e16e455f804587f61c8201ac001099a00d419487550002028c457856303c62d5c2398443014a060c14e841901c613ec1a8864b04ca0cf40c7810708ee0404133836700ca0112052c41901c613ec19487551e3e507c13f8283099a063c1b680f30332239c7074035800202945ab803525ea041e5a78443022a028c0f18001020e106407184fb019216a201ac001099a12fc00080a3014a041c0c781e30832038c27d867d008600d4102941f021e25640cc85551765043e53f8a7b081229e201ac00101460294083818f03c6106407184fb069e1bbc376832d065e1cdc128915525d200d2083c2270bce31b408388a2814b158c00040a38aca000203ed36300e24d8c021888b11122a444328855121a202a038c6f3008501b63a98c7280872a0c6648ced059632ea01ec7c9006500e65488ccf06062a446344001800200e401e832908f2010c2b4805f8fea4a143f74043800200f4002c329000900f601c8001007a223c2b487f50fde0d24942403d80720004322888f0ad23cdcac189208073000401c81e3007a0eac194875500be19143238b150fe2503427d87bf01c615a429b824d06ce010a02fc03d06520004002cf1f044e001201ec0390ad200f47dc803903c600043228647162a13ec9b180e30a6e010e0648293134e1ca437989d1139a07ac4e7403d875600e40f186450c8e2c540ac80e309f6063c03880a30086086c13f803d2afa15441a3879c8087191c1d5834f065a094414282c928cd00e600086450ace00e419487f1049a09fc00a834e807319140718567083200043239363162a322c0ac893d07c200e40c1825101922c344d48a91135d00e649e83e102b2063c32280e30ace106458a83ab0072507c13f803c80730eac32280e30ace24f41f08159031e106458a834f065a094401ac28502b600f200acb4f0fd9001613f87f0800300141a48001000a00541ce8568802b00042b48005021e0eac000832f0652055c1968251006a089ca0f8b150832005201ac005065a0ca412883ab0e4e043c19781570dda1bbc39b88a50cc645540a588d1014a0056071893d07c200f2000c005065e0ca40ab832d0dda1bbc132833d0a4a00e41ce8c1911d6078c1d583470692017caec803304a21cb41fb918d0406116c01a867d01c613ec46c8285134e062c17e94e7002a276433180d10cfe1b1c43d887d008620343fe897f08b201b439e876100fa00041578f9080fb0494789894a80e3))) (q (ReplayFast.packedGroup 6 0x330465894a919bd04863858aec81a757a44c240918122034a087c42d2b51041e991953315ad03d604080bd293102de2f380f6815b13dc0a940a5a836194a04ec3f32375023e0428081017a03143d8408989ba1c640a5407d805200ac2fb407180024cfa036c7f90fc9019e2e8878107961c8a032c66500bb1aac35480ce80af082c5ea40438a122c7a01dc40500b90056384870b16a9000631f8000801b0d3c0dd86f080030eb41d28000800b032458689a4800704842e1400180020054006827f00e10006322800d002a000c1948057155a0eac0028071049e045432385650002010c0a28c8d0076041c02484a72aaa134ca61806500ce1bcc44b879700da208c5489011194901b629f8cc480cf1ca44e98ce31506317c8d08cc880cb31746708cc70a122ad202bc5630009003600a800306520eac00286470aca191400080a51e3e086c112880721ea003200ac089069a00142b180890306015c1d583290eaa0a740008645024a2d3c1bf811501c6191c2b295050386005402480670c2900562b285630652049401d84a5094e116c26984bf00ca00542c5806d00fa1bcc3cb4015897e1c8c38f83670cfe157c28282110029019e01d811503c604cc4408151274a53f42c5871d0cca116c25f806500fa1bcc03380c909a61e5c036cce10ae6331a033c7cf00ce272a02bc089069a015a032cccf18ca27645448ce90b3233ca02bc3ab000a158c04481830c8e019400285630112060c0a3825125ea2d3c322837f0aca078c07186470002099419e824302ea063c0368285029e015c06483788113001432385650c8a00041d5808906523c7c266818f0436089487a819f0019022600286470c8a15942b181e301c6053c2c5855311b2272c4e889d31cf62762002c3a5000901f66768cc900cf13948be403589ca07aa00ac43f19c63324384835e800b0eb403e8035002a019c002856880cf0ca41d58645000204a40e094d6802b001401a864700fa000487a810f0ad1001603e803507560ca432886470c8a00042b380150d6200141db8071050209fc30a8049094e12942eb845b00ce27e42138b5d1c5605b48189039055240f2033cc9d174e019c54888151ea63332033c239174e33f467c8cf702f6019a00ac645006a191c2b3832900fa1fc4242827f002a3c7a01ac0350ad201f4001814f006a191400085ad0ba202241db8615169e012448e408980fa000c323814f0b5a322c0ac864507562e9c49e803501c6022410288d9128e0e32044c0030ba216c42d68001075619141a7832d0112495c128801f013a03a41424089a2ce174416c403580fa000c04480350a6619141bf812f00020eac2b38647069a0d2429a86f10c9a07f445d81c3050a091c060805710750226742814e806b000432288a7117200d203ec08900fa15a2044c00100fa023c323832921ea1e340478647000201f487a83ab1706111404483290c8a3c7c17388b9040a086c11283f70de216fc2ed827f191a0da4a618e1907a2033417c85010cca116c0d08c8d015a1bcc3018853087e2212056c5bd03c61ca4056905c80fb0224000808f0756191c32285670542323407a807100fa176c05b814d138e29dc65187d7194102de64680b70de610fc6238c7b0bfe100c53d8c5719860d6c66240b7991a2a0c21f89d30d6e02dc66440f58112023c1d580010c8e19142b382a1191a07a45c1844506523c7c102822504fe0db4267836902e2176ca6181df013a03d40d0c14d17aa32a207ac199150621ac3008857104603d4553945b155d03d6100916e811302242b48089011e191c194800121ea1e3404786470002022487a864501c62c5419483ab1e3e22e4102827f0de20db42ed81711e2206840f1872919c62a0c62f8cd719ee05cc2169008811319140718b15011e0ca43aa83ab06a200042e285671e321e040a992ab019e03440448f1f02f2060ca9384a713d2471c04982930cc203d4abc4089811200040478329095a19141d58647040a09fc26785db034310fc25f8bd48113000404783290eaa159c78c8781095a19140718b150756022478f81792a4e129c8e380c913a5022600086450436089417984a70112274c6718a8318be33240b981a0844f43a4101c8e31691023e1d580011706000c32280e30c8e023c37786ed06921cdc04388a7040615a210bc95514521a3c50742118de62a4487b8cce840724f40ac88d913a6272c4ea89d903f31d144e641e58e121c2c4df408f8c8e0004322808f0032542487a8567083d023e323800103ca15a40478129025e14cc5c786f0811f000c2b481e302b2191c000864511720d3c4ae82050436063c46c8e9b03f244f404741f9893a038c390867f13a627544d289cd0e0201d20f6d1af1379079600180010c8a159c25681e5069a05e40c19163028e094437884a5094e0a1432c878a83cb000c00084ad031e24f42b381590c8a038c58a834f0436089413f877905e61c9c46c80f502261bac33186ab0d520f342e287230ba2033c14989e9161a034493241c58f02128a0a2c0030652000478f876b049a051430a8b4f00a2236a083c1070265029600183291e3e029410d82251752186c0c7847a8383093429a41bb8bb608145ea4035806a0d3a006c6bf0066048c7c083e9001903de07b8610833f11ec35f415ba37609420a3cc3500920a1461d809c824b) (q (ReplayFast.packedGroup 6 0xec5e885f9077a049465f884719d2146423881af1d361bb42c58e0d02a50b5e6508ccb19a2333c25d8cc685430a3c2728cc68403191c03d8565000218fc2b18099040227643398237053e100c4e3429f8e0a1d0a11bc9ed1346100c23a41258a120492100c9ff1942281c25d8a088133340c4f38a330e0a19cc5488a0280f7191c000824d00f60a7c31f823705ae0d042b08201178a1c1401d86850ce61bcc3eb85b9054223f41fb8403193e2f6c04c8a5a8543213c42d82a1177d0806382803b0ce608045488ca28403046c34287050ce61bcc28387d70b7210dc1fb8403193e329453b8099a31648342e88099040115862488be50e8a2ffa248c11b1962337c201848d8a0e10de9e788fc8683177468486f906822ff42838be3085a100c37c87050bba14942fc803b17d210dc8ce858f064216742698c0908e2054a1a0c11b195e33742018507091a14b216bc2371a063404382867305ae149c5ef42d78236336465585070fae100c542852d075e20845b58855216908de16b8341092227344ca86850df21c1433985dd0a0e271c201823700e912464f68745142d0d062ee85250bf227ac5bc8a371342285438286f90a0e2a4421b849d064a0e9c4e242d79a06279c51982c58e0a149a14fc07b0c8e18fc0514125886e4c8c19f882110aa180a051c001024a0a7c1628cf50e0a028c653429f9a1233cc6578cdd08061242092ccef058a3402051c403068101ee323800104ca01ec31f85671942332c66886f912362f0c48b8ccf198619cc342842d054201d414f886110be083c2d088ad10fa4e4436182d70d8901ee31f86470de60c44092803500f632bc6538cb10ac2328a03dc647006a1bcc03d8cf50df233846798cd50ce61a14051407b8002191c01a85dd0b7a1bcc2b684bb00f633a466e85f517a115b63798ceb1a1219cc27281eb19bd123e32380350b7a289c24789d10bba191c00086f30ada165c25d89a1142a17d6216814106420cfc09f87d304fe423a2cbc6f3143e1584505456d8de6288451b87090ad900d66778ce519561bcc66c8d010ce600d22b6c67309ca1e5a188c6f31996333c6618cd10ac2331a092c63f0c8e1bcc2fc85f10622049464f8679195e329c658846b1945123e4f089e313da165c4f54125891e0c7c2b684010e0a215c4008124891f32e465f8cc10b2e32d2188c6f31a0633bc65e87050cf22224436880f108e32ac33c84df0802123c22d93df062117c628984211d363c44376943d2ade456c1b580132355170e41188c080771bcc01d45bf8dfe48bc7be942c8b731bec05145a9aa9e1d722cbc6f30ac319cc235449388060e321dfc401077e15b2162c2c50806124a11bc33f046d117622e885c8abf177411b4551864a249229fc851103a181c1a1852c8a6b48642b044bb89ca12ea293c6731521142e382881e83b713940ed45038ce613942e488830d8513b638583b8871b10b437f9189233a20842c58861071a1c7a162ccab09da328a032d20d08e2025c162806489db003c2fc80e30ce61bcc28386ff08d60afc5f2445f9eca483a011c45f004513a62ca829e857f177415f44d58096002a264c507173e1d6225dc6730de6126e382868521ed0d0666a88fd10ae208c427885b0bba1bcc28386ff05421cbc2968341181d124e33984798de60f4c44b88851046214c23c852889231be4216859523391236410882310aa11ea1eec76907ba1292242c49311f911f629386dd0dbe20dc302447b8de617fc301870d067e1faa23cc6e326e10f4e36e86df001e0f4c51c447588ea18c48a244758de64fd41a1852688e72f541a1835e88d71c14342887088bf4ffc3ae445389ca1654230443da10e422c2278628884f139446e42e7864a0b9a210ce9b1c760044a1e864e883b00041d8440b8a26261206dc0db043510260538f1e880b144c11f43f18de62e5a1f7c97b12ca4dec4ea43c195e6404457b42b9878e0ae2080c36d0202535a11fc851047e2e2c85a43bd90a22074294852f0dc642f21d0cb6124322d721c6c67f060d0df62fc891486f308e41b642b594f62d84659943105690d9e30f83b30a9208e4a3a43658652009c06b8f68846700a400c823286c7478c22c435b8bf219cc281432d8dce00cc1e0840b147611bc8278212864f021425d424d805a0ccc12694d6860b144c3d787ac8607000428c95c28403524c10042f3819a11ac17987f285fb16dca8a42f388d6131424f40af815e47a20e8c5b703a10bc601893da857f0afc8ab40578cf6015a156c70905590b9e2ee81408027144c009918a802b1bcc4368f650b2e083c00a42d188e20b4216cc7050e122c92165c67f08450b263828930858f026c1d842bf867e2f5215dc05d0e3e1c842d887e6855f15c4ae78cfe855b177449642a990aa4e12151c70b18a10a862ee8bac8517231c15142838dba19a20a6c5f10299099e37583f084a7013c46b424f81061f8211bc6f32ba9089605e8774843701c499241418e120502108c2eb0f5508068a783a083fb09fc27441db8df60ef20cac19503b507a652693f8833f53ac28c819e83af34141458b6e83871c7c0eb85d88383236445a41bb882e103c298877f116d04960928d088343141c264419f86c6157a0bdc6eb064e14e20a8c6eb10e9034e28980d30fd105361998364828f52749c14145a5e253741b441259a06) (ReplayFast.packedGroup 6 0x2a2425e8463039e17dc7bd87e904a61dfa0ebcbd10bf21f340eb8b6f041e41b20e3c5f901c61bcc27581c7048627641dc8a0d0b52288a121c70b0e0e270a0e3ccef146622641dc41a9885a1bfc28982471e6e385c2c59527024e00cc23683f50b0e54bc0d482390942187c2698863100220bc8d640478026191c00080470c7e159c0cfc6f3033e0b5c38281c70ce621b442e887b055e081c1fb87830d06090c87b8f530df20d5c269845b093e327a16bcd091962340c668874509222ffa0cfc5f909d6067a121cccb195633645e68403023648bc28393ce840f333467f8cdb195a2f3c201811b0919071e66e8ccf1a0232bc2df8d04808f004c02380358c8e18fc01a848f1b621bcc103835b19ea33cc6708ca719aa222c342859d038d081e3798db106b621b44548207048641643cb84e51946119465642438ada32c2103c86d1052342466e857919d21bec28691b127e1011e02380a284031bac37784ce8147191c31f80a30621011e31f85250ad6191c00986f3008e33d46798cef0e0a19cc4368ca719aa33c442e875c808f1bcc121867304021c1410382af0d06511c0238f5321ee139420342438de6342466e8d010df616541ad8d050d121f7a103ccff19b6114c65642019a0e337c65880231a0506aeab7840a833f1bcc4e589d713b627344ca87070bbe1bec264403b93ae271c4e889db139a165427286fb0ebd004e32380010de617e401d863f01c6004c2b285630356081c0cf82430ce60b5c2018cc50402331a16bc8fd10ae2004411884b068252d2121c5f919e6333c2018ce917a24f5c4108855228a10fc1d383af18ca1664544419f833e3402103c63f030906ae2b185f901c618fc3238001139627544ec84030ce611d44ca419f999633943399456830b16d4121817f0e4621cc7a3819e802717e401d80e3000206ac0c28567040e0b842fc80010076004c0c282070576159c0d5863f162a038c16b83f708060af46618067085a46d409a81f306310b865e1874517890b5e339914503da215c2e18cc2840f00ec0c28567035619cc2fc80e30c7e332c201820717423392103c5f90076038c000863f030a159c6658403057603440d58673002609941778a4b09fa068c33f83b3040e2fe45de85071011081e33984031e7221ec325811b11823184268881b064a083c10387d107120a1c8e480110d8e138465e4185835619cc009803b0c7e2c542fc80e300021bcc0c282d7062a0fdc200832d19720b845fa8c010dfe10b42868709111222142cd88611056150ca1d830685c317743798cd519c21bfc286870905c22a0408b82f310ae1fac19f903685e7143421686ff0efa20bc2a391af02c6162c8d993f718b90b8666a86ff07520ebc62e82f3064a0b843f5432d877212fc1e39466862b19cc8a288571002212c1a08cd503db19cc21681ec85c310b437f8801105e151c8d781650b16115ca8e84d3236a033a16bc185007615a40d58673002618fc58a824d0bf2038c32386f3025613ec16b83f708023cdc01e8cb92a4e078c27283b91bda058c70042d78ce6451442b880110960d0465c94a919a906160d58673002617e401d80e30c7e191c00086f319de06140958ce504031c241dc41858bf2038c67784e50ce61bcc27d8cbd0772100436e8e1f070a06f40b58de6825715a4289863f162a0934323800102563c440de84132ade0cb40c28248835717e401d80e30c7e191c6808cdd0356159c2498cce825700f409541ab8002191c01d85f901c618fc6808cdd03560b5c5e886ff040233a216bc00119e62f442ee86f30bf210fc67483a7057f05041928c648357191c01d85f901c6093431f8b15002634042b48cdd085a06ac1fb84011e6e00f465f806523160c5490641ab8ad2144c0008cf30bf2038c0f68679197e3c4421f83a7075e06ac0f18a89097a073c7bd41ed8de617e4ae791451c3a215c0de88011bca05ac22a415382ca1522009c24d0bf200ec071863f0c8e004c29285690576054c0f682bf080623f442b882326460e3450542bf880623f4428887b0576030c06082ef0b5a19fc39a806309a61e9c256874513e107b633984030002267c5088507174214fc50e887b05de16b433f87350d8632f426981ec82a7100c519838d1429004e12685f90076038c31f800102a619cc00985670576280c4fd89990bba1bfc15f820113f90afe17785ad0cfe23cc4f7806703db11c41124013807615a4339863f162a0934323800113aa07b44cd8a0d0dfe004c50c82018a1a1c2415f40138bf2038c506842d0dfe15a400983f7080200f44f9812b82560cda009c5130bba17e447e8485109e134c271885b002611c4788861f077655bcaf4837883db19cc2fc80e30de613941dc870b0dbe08041fb81ed0b164fdc0f2803d066d07b627285030b9219fc424872110560f1c0f6420191fa018c42b867f10964f7c38f412ba3164834075915a807b3cdc095812707f200f20a9c64713b101ee1d783048077191c03d85650a76000437982010c7e158c16b81530ce606bc0078cb119561774342803b193e2efc239874321ee14241fb84d3231632920d7c67308062e840d785dd11fa213c42b913310b62004425834119ea1be4342828f27224eec30e84db09ce248c48f81cb05c2168a1a0c4e506c506be1628d0282a733cc6578d010bba342437c87050806))))) (q (q (q (ReplayFast.packedGroup 6 0x90211fc40510f5074600984d90bf2038c27286490ac6156418b822f0de62b044b28ad115ea07ac57b81d10a260fac11f884710f61b0c33f87210e3e0f1c1e5913d0b16033c8db93870b9a28f4578816d012a38aa14fc0610ac60a7c00984d90bf21564120822f00e600ec152c4d9062e0ddc0358b3305fe3a1a01dc4e50de617e44e6803b13b616540f587050702273c2f889c8853f004c26c85f90ab2090437985f916062bbc57a8705084e13942ca81eb15fe0e0457b85f115e1090657c8bc906ee2742065c94906ee2962039c38b177d018600985f9040a032c31d824106523c7c1d6837f04fe158c5a7818300e61a9412e836906da154c030871f0d3217da039c073030619ec2fe8ac104e609a413b8e97265a3aaa039c11500e62d741058aee80e70a7c1058b6100e62daa090c70502410a86a828292853f2c0c18d8af284ff0ca42b4825384fe04a429991bb29ad032e06583ad0483004c1be40cb8196004c18b82050bf2038c324837d06520e9478f837f087209042b48183048613345a987b5079644f4ae493c504a6033c5c084fa8507060c13fc27f29a6040213fd52706d5032e00980cb074a0df2065c013062e08142fc829f0e56000c1948f1f022a0dfc3248439048215a45a982430196345c13f84a704a60a0c5dd93f51a3d0a7e0098317040a1bcc2fc837d06523c7c08a837f0c9210e4120856916a6090c0658d1704fe129c129828316ba082c7248b130f522c1213fc75b09f5094e0f18227052609cc724424386d60da43138ba484831f6429983ea846f100c23e42078ce619ec56641fd92de25ac4b88967077e25a2051c0a31cde05947dd41f9805a097421a41ed8fee0dba0e6d07d04f23a4a0d7ce6f04f240b20cfd07504f23a2a0bac03504ba051a04cc07d013102fe81582711cdd028e0b1816d1ca1026657580bf1d0501f6139826904ee3a52030c54f0d0d00d601683331ed1004e3238013018e031405e8087010200ac01380190052020c00085f9006a159431f92c12492159c09b841f00c21ad403e83a703fa051c10083d114c2161c07185d30f760ebc064880280fb17e400980350c7e000432380290056009c00c92c10ace018403e8565018a24a411a828501323d8c3df85232b8d02660098019006a191c00080290c7e00ac01392c10ace01842b2819e80c317e400c802b083e009c09b80bd018a031c2b29249010a00a478c848303f223344f488e502be0ebc45e88bf051608d4107843c806b18fc00980270002006405e8061075e04c404c8647018e031401585f90d6a07343238013004e000400c80bd00c20ebc09885f9013224ec0638087010200ac2808035083e028c47284a10a76121c49b8c9f035e233a030c63f0132004c32380c7018a009c00c8083000205d407a88d5026e158c030803482eb004c0628647018e026435a80bd0056009c00c80010bf204c40ba81cd8e3e3a148ad94cf040e038a0bac647002624bc00980270002006409880c50c8e031c04c86b50bf200a411a8929017a021c040802b010a140401a841f11ca128424385b3120100d604c801311d6158c01a40998026021c0138085000202641d383af0cce1bb40ba82c729ad05d613f8281064d026631f80130c8e02f40f380c7018a021c040802b004e006404180010bf207b420e80f511aa06f409b84a502ea140404c856301c6549c0e641ed818e031404380852bbe07b2103c41f11ca071a0fcc0bd0032031401380851e32120c0e388cc83db1ae433241d782e654da0e5c3352a05071e5a58842835311c474d85850dd61bbcab783e306d503eea04903681331ae43f98477006217cc5f74047841e01d2009c0010de617e43238013008e159431f80990ac6038c07d835b0352071c2018a9115961b7c47b8cff023610da0e3cccd0e0e0ee466341a986b6333c6808403228a215c41188c115962f3a07dc5f901c61bcc27581a901f6100c1e98a9081f727fc50287070771026600980470c7e159429d864704ca1bcc04c835b038e075c0d7800f196227e46558cad110a21b437c849b1ea603ec3ef893f0862177442f887b00fe0b740e592e10d8a016caa641af8de606bc668948b19960a8424d88850bba112c12041d786b6333c4378a91195d071e2b180468133011c2b28647002618fc00085f909d6158c04c81a9138e071c11b8403053d071e50484bb13fd06a64f58a07159628d2023c0130c8e00042fc80470c7e038c0d48567038e075c0f6820719862f1408d8b0e83db000400980470c7e17e407181a90ace071c15c88770c8e075c0fc8b1503da081c15e86810eba019c22e41f98a4e332a0ebccdd199e124c68041c78ace17e4071863f0572191c00084eb038e075c0fc89ca83af332c51887511421071e37985f9134228545038a35146627145bc86ff0a0e15420d4c0470c7e2c542fc80e300260ae432380010de6071c0eb867310ee0ee467785dd062a0fdc2008cb90352338462e8cf119aa2f2428683250d021bfc56c41a98ad218fc67785dd162a17e407182b9049a191c2898f3719e233543ae81a910ba5704433915c83af00043238013008e0ae431f85f901c61bcc66e8cf31a0217740eb8ce9057e2f420ebc0010c8e004c02382b90c7e071c2fc80e319ba33cc68083bf197e10b42b48b15049a0a9412385b718ca075c1d7830903c6) (q (ReplayFast.packedGroup 6 0xe94258412996ce27446538cc719de0eb433d84031f1e244c54041098212004c2fc856303ee18ec5b389d1194e33bc66a8cf50cf601ac7c7842d109e215c4138801295a115467083f702a5015603080750006042400981290c7601540078b5d18a632aa02ac5f9075a0e940f1823f0cf60b0c02a8b6112f6291c5c1840300d6073c152423f865218ec2b483ad074a078c11f86a5098e12fc151806b0542073c5488a7a854317e41508607057e215a150c5f907ee0af4409889505410afe411880108b2134c26f8973112a0a9673793a11ced0a8e4e583ef139e100ca38423f874a0afc2018ccb0a163142094c0750006004c37985f9075a158c0fb8129001e271c6588b5d194629dc33d82d6825301d41d681e30006158c03081090c760ca409482a300d619ec523823f039e04fc73c41f78c760ca435281f702222064a6b42a38006158c03a83ad00c2042431d8013025201ac16583a5054a073c53682a315090a961d681e30c7617e41528f65108e52c41638cbc85971bcc1658d03150a336438282d7839e4fc2165c2d708020fdc7c7884f10ae209c42582e105e6365c53e956902c61be416542f383c60b7426985ce85c329e46608d7719690b7624f956d05250b5e30388571002212c22a82d7085a340c6bb8a8485af337c382916c859710b42a442c78c76158c58a83ad03c60a9465a82b7885a39e2152c6a50ac618ec152827f09ee13c470788d8854b18ec2b18b15065209fc1a780db0a620a4a11fcb6b085a2d8a094c563075a18ec00985f9047e27344a483ef074a2c5442789b7054a20c48b48301139d042631d80130bf204244b78ac716162ca433d85dd1f1e213c42b885b104604a458c84030a5e04641d68a40825318ec59483290ac62c8437f842d0c3e08e4a6b812902220d3a084c63b0026042415b42bf8de611f4285916c856f2b044b28af315de2bf433d84031f1e215c411852f023209ee1d68a3c821318ec19483ad021107de13f8f1e82a709fc79b41098ac6004c2fc8ac112ca2bbc57e8a3d15ea19ec2ee8f8f0dfe10b4427885710b6212c30f8d7704722c0ca6b811102a5000e03a8061002607dc15f81090bf2000c5b38cf313a2329c66393ef00d6100c303885710b220043d087b308aa09ec212823926ba19fc30b8cef0c6e17b467882b713822132084c329002617e421f810901c615a432482c7199e100c3038857104628e4991850519d2400467342c789ca0b1c03582cb05fe117a084c5f9087e04246578ccf06363422084c3290212003c65089c716ba195434b410989ca0b1c03582cb05fe5194364840310f621f443c8cd110a21e7c3fe91330212180413d84571996176c36c8239084a0da444e863685972d841d0840328990b1e4bd89cb05fe100ca2c42bf83ee01d403080130bf20b1c07183a5057e2cac58c8ae908061c2c8b742c78026081c15f8b19165a0c6c58542bf92ca2bcc5778b01055f100c90d87fb108e0d020fbc0750652018400985f9075a07dc15783a50c920afc5b38cf318ba4fbc1588cf12b9217b43c99232857f0e942fc80e303c6004c18b83290de610fc15f806b05960b1c54481cf05ae0c040d742d798ca2a240f1818f19d205cc73342cb96de291c2be8b50857f27644bd89b709ca0bfc4fb42af8026018403a81f7055e17e4001832916ce33cc4e88ca719ea4fbc03587050de60cec5ea879f057d0abe00981f706521bcc2fc843f046e0abc0078caf19622d7417f8109227210bc5ea8cab050e1ef42598cac855f17e421f83ad06521bcc03582af058e2a2468481cf0e0a4fc42b18cdc858f139417f86c910f621f4428879f0c020afe13d85db047248ca157c5f9087e1bcc5b78a470afa0e945a84237938e27644bd89db09ca0bfc98041f7875a1bcc2fc820703ee038c1d28af912ca2c0451e857d15cd07de1d682070de607467248af916062bbc5808705278101d603080130bf208bc12081d10c7601d42b481f7053e19ec03982370d4a529c06782af06ee01ac5e18bcd08063e3ca32885709be208c5e0852f14724c8c08c8505178e032c7368ce7012a565c3668e2a855f272c1f7840310ae208c99189cf02fe12ac673845b0596275a11bc29f0cf601cc11b837717860c6c5e942378cf6272c18d89da83ef17e40fb80e3158225945688af315fa19ec08d8403280e3e3a0fbcac1160625945688af30cf61c140fb40758c76004c2b18237053e19ec03a8b150bf2038c11782a506ee01ac5e28bcd085a3a32152c5f901c627341f789d50dfe213c2ee842d10b6187c1388e8c853f4dfc59940758026090400985f9045e01cc11f837700d62f4c5e28bcd0df60efc03a842d178219fca028a3b088a3a3211fc9cd13b60fbc4ea86fb0b2a213c2ee842d2266209c42d83670e3508de31d80130bf208bc11b81538ac62c542fc80e31582259457a8afd0cf61bfc7c78075085a213c33f88270e3e162c0a98e8c846f004c2b1863b04822b04581896515a22bbc57a8afd0cf61bec2ca8f8f085a213c42c88270f8e15242a1815f0689074600980610de617e42ac81d1053e08fc071823715e50a7e03985f90ab208bc37982a5046e272a11fcb030e0a259456881f715e5074600982410bf2018414f80e30ac6074426c84e50bf2156411786f3054a27344ca897b03d60bfc4e7823f0d91074614f801303a2) (ReplayFast.packedGroup 6 0x4c14f8e9f109e215c400810701960ea40928121052a0b0a092c37700d60a945e2842d08a904864ca82a5139a26dc2ee86f90341041e2018e9f10ae208c105867b2a662ac45e2406d802a000c2b380130bf219241738073080601b41d7810682130ddc5e28bcf08662f02083c003001a00542fc80130c9201cc2b382e7080615642b2810705860bbc1ce8074820f1c140a0406d802617e42ac84d9045e0a7c18b820b05fe3a7c428887b01323a1c3169077089e1b2200ac0030ace159400985f9002a18ec01d8107075e0adc5798aef15fa2bd403684030bba141c21686ff1042206c41188550ffe209c23d84550a8e05944af41078026000c2b28567002a18ec1a88af315de2bf420185dd158219ec8a2884f10ae209c42d880110462bd4283842d0dfe449c722852d08aa151c30f830702d6037c0e481ee80db100ca99939915a9010e231806c802b003400185670aca004c2fc864900860ca403a82ef0756081c1d683a5002a2bca03ac6230c56133a00ac121002901b60d485d105a1010e00185f9002619240068567008613642ac8af315de100c16282c305de0e9c35386710281010e00185f9002619240068567040e2bcc577804305de292c35386711521010e577820706360b0a00aca91147e259c3eb8b08801b000c2b38565002617e4006863b00760054021806d00ea01cc2018ab3020e14a414b8821179e2154072410780da100c2948821103621544138593057e03945e294ad054903961bb863313a901d62b285f90026159c31d803b00da01d40718403053e548429440758aca17e400985670c7600ec03a83a90b260a7c384867b03fd01d60368c8d00ea0394201810717b503962fc85291042215474f80e50c662e5203ac075020e2cd45ef8be517b2265c9bd86f90b3a213c42b8827104621a42a241078de60ddc4be89e713da26e42ee937b0df20c948ec4075880614a4410881b10aa209c74f80750c0617744c58377168101d61fe820d054652b459c40438bf2004c00185650ace003431d803b05ce005201dc3ab00e90056001800d0c76159c2b280130bf20054021810701c6100c55985291042215401d829715fd00ee084812926f200ea083c0030aca004c006863b002a010c16c859315de2bf416184030bba0b1c294812510362b5441394ac80772b6c85a8ac8802b159c01d400d8006041c00683ab002613640018565020e003400a83af0026164c384867303fd01b6284850717e60ddc50540158006159c173400d8bf2004c32485670aca00540c7800d195e364c20185291042215474f8b6e801b004c19485f9074a003407181d50d4601b4645852680db1a9c2bb400d8ce6323435b85f906be04541a7806d0019063e00983ad074a0c5c6678ca1198a063c53d89cb18ae2d84035817305fe39aa00ac5670aca004c2fc82e1053e13642c9855904161c2417385090752005416180e31562100c5e288372169005614f842f05fe082c379801515222f5489c887b195a176c14394d50d890b9e2ad8bc285c3004c2fc822f0ace159409a829f09b2156418b80cb04160bfc7c181f317862f14558855683ff1bcc5488897104607fc62541078006004c08383ab0bf219241038b010ace0ca42fc8565075a2bcc02182e101c6100c294882110aa181c9b882050bb63c7c37881050872148a170c2d915220d7c51f811912cd041e00182e1075e000c2fc80130ace1bcc15b85930ab22bcc577870908063b2c08342e18ace004c103859315e61c245488aee85bb0ddc4e442b7819628f2153c0e3196109ae9cc842d0dfe09aa0fed3cd273107be171879a8077004c57940038076000c04d85688283436437181ee81231fecadb8458807700ec1d580028077000c00985f90076038c2b18241074e0b8435283af0c76078c58a8091019605045e2899500d6073c15b82a4828318ec2b185f901c61bcc1bb89d5136e27342ee83bf064a27240a089cf0a260bf4409830b019e025c07940918ac618ec58a83af03c617e40718e490122257c56a8adb085a39e40b581651ef6549c7e14091875e39242b1863b162a078c12085f901c62bd40488afd147a10b41df811715e23dec0de881305b9024658a85f901c60a9c379897112c607f42ee842d077e0c940a08e7912da024428982fd1e3a025c06742e18de617e42ac84d905960b5c2768bb685af0ddc27689b685970ee43858ae68077000c01d83a70596004c16182410c76158c1708bc505ae1bcc37d82a500e62f1c2ee842d295a0504416832110c20d843e942e180260b0c38282410de608341bb89c7139a27544db831f0b2a511c2ee83251392275c93c81410a0a273c21081ab02a10b2e1d3801304822b4400985630c762bd416582d783560ebc069c15101a50b2e3798afd15de2b9c1738af6858f1be437d8b228077004c01d82c396060afea4d8bd28077004c12085f90ab2136415f8563002613642fc855904821bcc01d8705177e2f1427291c080770ddc01d89c6857f004c3798563057b1c1444b884b15de2bd42728ed6854b27541bb8bcc8547304c5a042a18de611f211fc67309d907de579840315dd04a6094820b041e2b54569849315b504a6084820d166e2d042498b3882132b145648493158501d619483ad05060d3c030c11100ab535c43f8f688007018403a80030c760154084812882a7))) (q (ReplayFast.packedGroup 6 0x34c3208639062e136429e81cd0cee04ac09284d309c201bc0f641258d0a1be414886c3076621f40a3885f024904ae57a8bc506ee2732037c567024e190426c853d0c720734095858b00de1762095c6850cee4eec45588ad10561ce4722942f15e901be31c812b0752190426c81cd0d0a19dc29e8567024e04a40d986c5044e21e4047860922661bc43b39391076601ba0d9c6850df219dc38282ff15ea2b4457385b90a0e10b419285930ee206cc2f084a308e22bfa0bac03d0aca05ec01e81ab03a205d20f6caf105ba2f020e8c6390ace0ec41988011057105d60d5817b007a0b0c06985650ace190438286390252049c26c86771e3622a40ba81cd2776430424d417582fa05d41d99391039b0a9457e41ab82f606a600184b482f719140bd41a18182030c27a87a7236a162c1fb919c830b3eccab6844507da1602095d56d200e04aa0bdc03d0aca06140bd800300da191c31f8cd71992068447a8cfd075200f40018bcb0a0e000c4e98cf718be046c7c486ff085a1c2c192882110361cbc3ff88270bc239142a38cf90b16059415d951d08ae030c26987a68343000c21f819f97961c145fd89d2830b191c0bd8003007a18fc66b899d026a10fc0c288f519fa2c54664850706be063e00187090e163794671842d1496324a0c2c7050eb233220bdc567007904aea46849e824b08e403441218cee436ca1740b78b2a01ce2e48f59277500f60838073007a090426c80d30cee14f405b856302520ee4384870b0b2616d49fb82cb05ae2eda05bc03d00e6000c25a853d0c72034c12081070ad202dc15c84d909ca0484123858b10ee063a090c4e50cee164c64583b9031e1bdc2c68bc4816f18e40d0403d80e6041c001863f0c8a10fc6768cfb01c600f42b1806d07721c2405b8ce31cda061431040b783c61ca409a899d1bc100f63228003020e33ec676863f021201cc2b480030c8a041c21f80b7075218fc58a824d19f633b407184e5024200f418281bd09f655f40aa80a913a504865f883b90dee2f2a05bc63f162a000c3228cd7020e33ec67680e309ca078c3948125278207ac6fd8e01085a13ec4ea812b1b5101ce0018121096a01cc2b18639048204a429e80d3020e136416184e50cee1c149d5849b15f901ce09080d3020e13641208073025202da093c2e715e502de29e867705861c149d582bc8023179c0cf94d700aa431c41980b7029600449df40738006048425a8639020e01cc0908003096a0684093817a831f19dc567879705fe1bdc568417b820e04840398003096a063c40b817a831f021c3088055237e1bbc0c741278482136429e84e501a619dc16187050f0a049c98c84fb0852164c2de85911c461e5a0d0c5e7010e179c0cf814b237e068410087dc834307c4419419f805a20cc21a41218c8a18fc001810719f633f4676843f033e01b40908bcb0342171c24d8cf6824333b403687050241067e2b1819e83431bdc382886d11524eec67b419f8006041c67d8cfd19da10fc5e586f719ee11ac66b410999ee335c654802319f1041e00186470c8212d2039c1070c7201cc0838645048101ce08482c3056e136438280d30cee01cc2b181290a7a4f040e881cf046d04a637a82e70441034e14f8ac080e7042426c856900e606ac28980d302a22eaa039c2c303c6164c09485911c9201cc14f82ff164d034e0d580d2831f0a6c3bf412985861c142c985bd0b22380c88d41098c8a041e00184b519da18fc001843f0e52078c08481070ac601b409a899d1bc20482083c33100061ca40f1813f024a04a4001810682531c146fd800f1a0610b46cf41258dee37e46088bf7085a2f72084c003087e1ca4084856300da0b24090cca9278233ea084c43f00061ca41648bcb0dee041e88d8691278223d46a4846b1a5503d6113827304f218a205fc0bf04d209dc73840e584d20f7a06dc1cd04ee09cc75940cb974a0daa047c40d082a1dfa043c4170a62103c2ba406d8dea1bdc5f5401588721f62009c51101b651ea006c15d2375000e0018027003200a400985f9001a005497d8408802b159c475856300520ca406380c5004e0d94a6b85bb2b221c7a006c0030026006406380c5010200ac0138029010617e4119800d002a15940aa85670882107c09b806d00e6100c04391050c7609740a881ed013257741088109036e200a043c233017a0314047831d053e23b40cf4015801a17e40098003046602f400c8081004e020c00a813703ce03d4065819b04ee389a036c8d306ee241a00ac5630026000c4758593001a17e411980bd018e031401492490b76005431d825d02a207b49b6809917561b3453040158466031405e80870102021404784d9063a0a7c4768f4f05fe3c942b7907c801b000c00988f08007004c2fc80030aca159c006801500da0ca401d80750c760bbc07283ab075a0e940908107001e32bc5ae865514ed041e20185f9087e041a090c5f9093a041c201828b195e25f44f68043085e32b2083c6f308fa050410587050e162d6a072c003001a15942fc80130ace01b401d832900ea0bbc31d8015199e0eac668870500261bcc2fc83ad074a315c5b0820b05fe0ad41588043199901b600a80030ace1594036863b05ce01cc2018107075e03945e2826b0549039610680e52746501a083c0150006159c1738073080601b431d800d0aca) (q (ReplayFast.packedGroup 6 0x8d2009c6d101c9000e00180130c720052009c3290002004c00a84dd018e031405e802724720da406b94d70c820db42a980388007005431c8013020e005426e80c7018a02f404080770056009c00c80850052020c00186b5002e48e40e6831d09b200842b2824103ce140429e92c109ca00cc34088df179e0ddc47c4033a23e42fc86e8ed9205243e47a6905f00b610ac16d827103720aac90240218026041c00b81cd017a006406380c52472005426e86b5010200ac013808324924c2c0958147040205445d583d10e3e3a1429e81370ad210b42e986db036e070200bc645002b004c00189268027004c31c80170042004c00180010c7600542b283290a360eb41d5872903c604442b18ca927422d4c121829309f600cc1b68153174a17b404387a480670e9400092fd0c4e18ac1a9804b0606450a00bc0210026005419483a50486015417a86270c5653342a58a60802700840098015002e190402c4017802e0004027803280b300841d683a5002a004c1d58001062e005c19485650ac6078c5a7806903960db404c8133174a15542588e4900a2179c45d84fb00b101a601080150026005c1d68563169e060c0008565074a0eac18b8329218e05ec12e94b329a654fc06080cd01960dac64e8d170a02110c30484b122862e1403480f516ba27e46578b07194101a60f18e4900b30a4c5774033843e00cc1224017865200041a7821f045600cc35f40138042004c00b83ab002a0084194836d0a9e072c00080550ff20f6a02ac0150042000c0008565075a1ca40f180bf15f5005e01080150026158c19481790756008400092eb000600840008ca9002a159419483a5075a2d3c39481e3030605ec12e94b329a60334174836b0886154c0a9868b247e2bec0d780db04e609dc38a8ea88027005401083290002000c1d683a5069e0eac00987f90aca078c9d0801706da05c42a7855500d2086a00bc00300420004194834f075a00542b281e3074a4bf443f804b06d605c42aa8066802b005431d8016802b005431c8016808705dc39d401580420eb401080170652010c03a80550202005421c86270ad21bc4177916280ab010c00180210002005c19480750e420f2c071871f074a0d3c1d5811105821fe4a6b805925fa189c316804b0de2099c252868d00aa159c177852280ab1ca40f182928087000c01080170652010c08a8101002a0eac66483a50592189c1a986f1174e14141af4015802e0084194810104ae0052021c0210002005c19483a5069e0eac08894d704b20f447b4401780420eb403780210086000400b83290505010e0378021065200041a7860b00aa133c43f8042802f00042b3827f06520d3c10f822b0c1a005a043c04b228501be01e802080d3012c033ca83033232a2030c0010c9100f619480010076094c1948001069e0eac0304021821200f404d803d075e021c03786410ace00f4010812b039a136429e8127085a02d4034810d02f6051c1e580d300ce129c24f80972556033a034c021039a04ac21686ff010e159c093864109b20fdc3049189233a163c410858b09c2218438f951d03da19fc0fc808f00d208e4a6b40b5804204ac0438567024e141c0e6853d085a1bfc15b812900de190426c8135007a0b0c3828685016a0fdc1ff810d03da0e9c0a282050452182c0a581910766534c49f84cf0cd60c843bf8175023a2f3a0c8c3a706d60dbc19a8a4304ba0b340c8817d07ba1b6a0a5c12b027a55bc38b858b0b3a321c2c941458c22052c2ed86ed02a20f0c3588771028a55bc86a90231f5e0e1c0ca40b58d0a141c21686ff231246742c788211036168427387ff10c244cc413845500d24e449d88546810f00f404d803d00de02d408685eb032e021c9df4197807a01bc05a92710ad100e601c871e831f065c0c7900c833f1394979418f832e3c4c7b6417ba9a652cc3904175967611bc1094125824a2ada084c63900dd02d608480b50ad10426010806f007a04242b181bb0a72179426b40338dd617a401940e581ca2a1a019c77f104a00ca092cb4d089e1144889410d8bd6087430841098dd64a6c37340b5813600f2037c1a9004300f404d802080cb3cf48d290108043191c32280208087043437840218042000c67d8cd70ace18fc6648cf7008632ec0328a7111e901960018cfb197619d40cf8cd6808700f41d78003007a00841d38cd70ace3324283863f19ee33ec09a899d0a56206c413804319fa23d458a8067085a063c7228fad0b161d6436085d91fce3e52021c00319ae159c6648507133a14ac40d913319ee33ec0cf93bb0cd61674671804319f1008601e83af0c8a01940f1800319f6335c394806f0e2218fc27d88f519ee2c54010842d20a10196322803d00061ca40378ced0e5233ec07184e50b9e21243fe8cd703c615a431f80b5088a33dc216912720a20fdc09280650211049666b8ce30f761634829406f8006335c67e8ced0b2a33ec2e588452266505c31f8cf6807b00f40d5817b0aca159c320812b0c72049c26c853d039a10b403780d394de07b2037c06f007a05d403380d30b5a5444a8e81a7289e1cca069c17b00de00f40d580670a7a15940958639039a10b437f80d30c82136433b8b15062e159c093812902ea164c38481a105762e8443683f710ba089c3ae82ff15fd01be01e856502ea06ac0bd803d0586) (ReplayFast.packedGroup 6 0x544402f80390aca159cab186ef006e00041d2814f0022018201bc5ad001a544402f858500a23d8ca8e80cf01d61e0404d85650ece00dc52588d9132a021c3229196810f116c0db8b1509a6035c0718217010e06648fe894c806f0bbc2d6800d2a22017c2c293692ac6148437780511ec6547406780eb036e15940468037029d026e006951100be068c04f405f898a0bba028c5ad0206017c04d82e5014a02ac5a781350266014404480608157062c9a540a580be0294289811c814b026c0d1805f073a1bc204dc00d2a22026c2d6941b09de00e204fc1270d6a0bba04dc00d2a220bbc2628653001a16b409382ef049e1ad202fc5ad00be061c03cc003029d017e2d687230752017c001808080bf16b42c282ef001a049ca8884c500be070c2388f9c80bf16b40a480a4801b3d8c2d6800d00be07740d28585024e02bc094405f801a017c2d68567023a053a02fc39d0b5a003408193f7027613049a5813500020a0a01bd4d7214e0d3c16783b0801b000c2d68037029203f4391814f001a0e4c329403789fa026c02f85ad0e22171404f80c301a2077407780e701020e749fd92e90ace15941778b150072038c994864b095a068c1d384190de2089c4f481250c920e941328037073e19742c24037839215ac01b857f087601e40558b3d095e2d2c7a28ea7055625d2055c43b0b4a20f442091ef0eae0b4c80b80b501f23e3203cc1c9097215042d285a3107e0b4c9118ea70892113c751403780f20a242d2883f107a210492088050eae0b5416983df016a3a9c3598215006e434406c8ea4813f3d8c2d682ef0f320be426583cd2716077a02fc5ad01da017c27e83a707f5017e620805e813716b40a783a50c8a0512049d19729420dd45d8408792ae06644f340678c8e04aa024c00329260ea4449401b83d2027a006c00d074e0e943238641045d003632083a5015a036c323800d08da03541ec95f9003601241988b7d078a02ac1ea404981aa57e431d954880370e9c323801b074a021a00dc003003602b406d800d074a035423683d92bf211a41d383a9032e0124279849710261d3436586d105f60e3c1e491750b821bc42ed863b0ac617dc8ca801d0272066c44f889b17aa019a024c01b015a036c00683a501aa11b41ec846908b60ea40cb8647094e012495483a301360ce402880930d9a4aa433f863b020216d40ab80990bc62b942118ae2820305f435d40938d9a4aa497481008093006c25380ad01b600341d280d508da0f64afc84690752065c32386d30092339c04980ed0e420e3c378828d033618ec8ca815711b226544a283711281024ea4280ce80931b4c32383a70092523ca7240498036129c36980ad01b600341d280d508da0f641d481970c8e026c028809301da0122049c1e10093066c15b401b815a036c00683a501aa11b41ec83a70932024c024811f0da603a400d928e823f4aa41d1833925d1024e0068499015a036c1d280d508da0f64234819706622df41e387e30322024c074814d0d5a188c3694049874e0ea41d28647009203a461a81df11b204aa024c0ad01b60ea40068499074a035423683d9032e191c36992a90136024c02481e10203178c04c88d912c1037604c94a0801b065c31d800d102613cca4294ef072e0e9c0568647001a13cc409948529de0ea436586d107260bec001825f2a920074289800b02ce1292006c0ad0c8e0e9c1d484a30b4e030407486d301ba1a7c080937504ba07ec1e38723001a0e8a080c3a7015a036c1d483a50946169c07480dd0da61a7c0bf867f093e01341fb86470202047c38e839702ba026457d8ad111422b0457a86ff008e038a0aec15d179a0dc41b48c2a82bb2cc45648adb165e1c1c13740dd89460e9c05680db0752169c07486d3032a18ac06e811f8b024b5c11240dd8946127c02680ad074e036c1d485a701d21b4c0ca862b020206240ae83970edd036e2388f730476047c33280db0d3a037440983d6832f006447587b6832b128c2d3819181d252f2056c395015a11c40c895f9074e11b4adf82990de218ec2fb4191874a0352056c3a707520e641c880ad0b4e13cc27886cb0b0a1c8498240ad8732161c28983950159063e0018c208303000c3dc8ae082ef000c6184175800630720b8c0031349054e5058a1d13fa287c3a28a1a8233046408b8bb48257000c09541518062007c11a414b87560c5a0a2d197294211fc5d8412ba32e2652094c733024f16b4a8d82ee823b0e9409a40a780a2029ca7a41138dda14dc48840b18a9a02c2086c6f30ce6222a084c3cd0e41041e12582508203161c96b86a081eb1d24327869a81b7062411640d7892e13ec2b3841881a71bac3768112819714dca7a406d8de601b2020c01d2b39003e6578041177e1bdc001800f183a0dc457786450c7e32a41538cab0ce6222c062c6850dfa44cc42d939106aa18f2020c0030002010205fc003079d02f60ea86e9019d02d67168f2f089e3cca04dc7730745023e1d68fe6810f0df4af38bcb04122da200dc01b25d101660ec8058810b01d44b24083a14609c475b408181820f3203bc3f303e901d64bd82ff13b101be02e872080d32b7c581405b9232337202cc1810e41015600083ab0601012e0fb8afa80671eec0a7402da93e4f22014c2eb0e41008613095610e41005e713818f089e1b6a00ac02d0036)))) (q (q (ReplayFast.packedGroup 6 0x8431c80e309ca000c02a804300020114a2c892b006501fe0018055069a0262038c05900021a5413e8e611f8e05b44b2827704e23f548e18fdc80df2c04033c9d906ea30ba010c03700020084324405980b209b41388e5680b3394c13c8fd6808b3ac484f8fe904e205944b24021875a000c0218001004200dc0228059068e000402ec14b0131016637681e30002259446c834b02261842022c0010006008401b83ab062e01142b48b1500b20e941a784110a6e13ec04c806715dd016601b860f043e08ac30586f10a2a145c373917101123a1401c4045800200dc1d583170006010c01080510ac60114a98805d0132016202ec60b0de214742a583a52bc21c8a02cc1e3160225945778e4911b2139408a85cf108e20741e040518006014202ac001074a0162028c00128d10116254963c80870e944ad403b8832010c4b24037875a190431d8001006e0e9402880a10042011401d856702b20edc49e805d007f2364056403b8c8200dc1d28001008a00ec298853712b6078c1d588d912ca0264029821a807700ec26990d70c8200dc1fb803f0002017404c8b1b0ae22c72028c641006e0e9431d80010aca158c037805d0042011404c8050806f0e9401d84d30c7600dc0008055000600844ad8005127a019e001895b03c6001202ac03f0c762c542548555088615942b18b4f03c623644e5403f8c760004292803f162a18bc7da84a90aaa110c2a680670aca5334a8e8b4f07aa0cac0f1804511b225941a38098807f1494320863b000200fc1d2806f008a0174010809900aa15940ac83b7127a23644b2405d8c82000402e406f865205e48178f1e80a34bb402840558a4a190401f92ed074a01460008003014e256c1248964808b1b34022403f800218ec01d84d3006e000c0108641007e000c2b28159161a30a46158493184500fe000863b0076134c01b80030042078c1498e49151a1b340378720807b00f47558271213100f61368730807700ec365871f0da2190431d8001247600f401095fb007e0eb41d5837f11b2259404c8055144900f60008329007a152c2a9825a807f00ec00086cb0e3e48ec2e8863b1f6a00dc01095fb007e01c41ba807f00a21d1a03fc001075a3922038c0010c761b44320803712ca026402a80710432274a038c9d5047a4be201fc0010c76008401d86cb0e3e17442c586d10c8200dc01f8965135e26b404c80550ad226a42da85c90806518c4d540558d961c7c320856300aa1eea01fc6cb0e3e57ec000863b004248ec2e88fb50da2190401b88d918521cec201818f075a158c3dd83ab00aa026472480a2807700dc01d863b007e3ed400195fb00020084586807f0ba601c203fc3ad03c601c606489a480df0bac98a406781622c5201dc03b007f0e9403c403b8076162c1fb8641000657ec01f92ed0ad20eb42da80a7074a02a44db89cb1292273c0b993c680bb0eac512403f800218ec00180210c8214c429b83ab0152259447f805300e100ee320863b0002159c2d7803b02b20eac01083ad144a0edc05488ff12c9002e2b2800100ba002c01f907520f611342eb9077205a463c0b680ac807f1594000803f044e000c033909f04e225940b581651f32549c7f440678c5a4dca01fc5650bae1744001803f02da05ac0b28f751f723ef201fc003000227344b28271007e1fe4088913102ae1d941d291c500b200241bd90df0a82438a01fc001043e18e412f90070ec9002e02e85670aca17140008eb11d0e3aac2eb85d11ce63acc0df80670456182c1d68881001639047178169007e06741ff894e80cf000c3fc81112262055ca5b8e5702c6273202ec5650002080c070800300ba3a1c75a80670c7218b431287f902223a549cb926d02ae075460a8eb31cae3aa41ac871502ed019e0018b15027e111c1a5832f0656305472081571d52313c72b405d88a2037c83a805d068e04fa02ec0e121da1da487384b700fe000c00086130c7218b431287f9022242649cb926d02ae0b8c13881d5182a43ac7f2871325c5011e33d80468037021c057806700360e9c05f863f074e271c2b283b3075e00340f286730bf21bdc2b381530e1e2a443ed89bb03ae253a00dc067015e15942fc801b001a159c390872328a622442e985d10c7e0c2402e82cd24ae03cc037405d8612003405a8097050a0174067835d020d006e1d3863f0006271c00489d513b6006c9c840b5859e02ec27a80f4815f02bc05a8565130502d64e380670bf212742b3898103fa100c8a2863f131502be4b2800306e225da033c33d00cd02b604c89648157182408240a589ca02da051cac103c63ee4097834d0a6e03243a386d10016028c0b28e29056639ca050c63b0079027e00681928137000c88e40878006465a030c00115e9017e33580a080a305945a2404980a6299a01bc64101c5006e2ee86730d0a22a445588ad10a2217c39c88fd25c2112c361401188061d0a006c003001a07547b18565003604a41ce81b105de1abc06785ad0e4612040088567111e18e41d2862b0c7e4004071851f006e4e8406e4037951a528200dcf63001a075417786af0b5a56e439195110f02194c01b8393003500de00682ef1ec61abca88878103aa16b4adc80490ca5004607680f12a2100367b185ad001a5444177951d00221b3c27c8794802316b43918011072601e2008c5ad001a) (q (ReplayFast.packedGroup 6 0xa4067407b8ace008a03ac5670aca014400680030c7e010c14240738c7e2c52037c70912a21434037401b9312006c4c64071836e064c2b392ec80df25144a8895512ae0c8c381855e80d31c7c2d887212a7e1d241c8808080c3273400580610021019e0058af880bb1f1410d405b92ca01a46194059801601a202bc05700ba2f1c0018c250c8e0dc457b405780b2015c3228ce300b633a4382810d0c7e0314672405d800201660058af680ab113c007404b8806003e007800b0dc9011635e858d033e003a012c0252311010e04e8250803b00843c28077003a529201ec00b12c900ce2c884608047002c57980010022272a00ed1bf0f0a148a005c26500a2008c0058375000611fc03389db0e0a00cc31c89d50d0a00f44e586f502420072019c26500a2002c1ba89db0e0a274c019803d80160dd4132805113b6008c001806708fe003c1d285630ace00244e681db13a100ce011800300ce19cc00583750916003a011c0450042190400583750c76274c4ed89d50de60eac4bd867b05524dea00ec3ab12f5004e010888c801705d4001800b00ea2ec2005c3a50756007400580990096008c2b2807b0e22000c1e7826529c60c5c31d86410da2056422380e5075a3f9c1bf88d9001226c4216806e8017012c0118565002600741328567031e1c44001820500860eac02e803300e2541c0c281590016190401e87f902220f6c02c40338046007413285670096159403d804307560174102818f0e22000c1e786fb0b3a015422d80730c8256b40198083021e4672039c56500060564005405d840a159413280030c7618e4005811102ad0156011856500f6012c2ce85070df6000c2cf8573106a20ac7228545027a057c005863b136100ce1ff88b280270eac13280230ace007437586ef0aca012c0c78033027e004c021820500060154388800b007a0eb416f8058807b008c3208003007a2a3420183ff09e630fa02cc003079e023c36888d91731004e1328099069e0eb41d5891100260c5a019c2650c76017431d800300aa159c132820500860eac005c00300ce15941328317001601640198084803b008c2b2807b04ca159c0c7850700961c14001957303b2007431d86390c4e019c0398115031e000c1d586630cda0d7a039c5650ace007431c800302b2063c039929d00060eb40be88d900fb149c4d740738aca007431c863b00060564377834f205e0814aa291c3075a0eac0be800b11b2021200ec00326e6097caa4801d03f60eb41f985d5069d01be75c82712149012e0258045802201d44ca402380ea008c022804b80060084618404580961c140398265000601bc31d864100060eac6158c29008a2d1a03dc003184501ce00189a5000601ec272807d0c7200440108c31185601cc052858b21e21db4611404b80ea012a03ec00300f605c40088c290de619cc1d28c170afa0eb4534407b8006309a03ac265010d01c64e7800306ea3092023c6ff008d01ae046878a80b7000c6124057939e33ac0108010806b00d40bd814680ab153ca1b405180420126008812a80472654008c0490c8e003c02d805500220dcc5e889050092000c272864517961bcc33982af178601445e985630c7e2f1458a8159179a050c011842d179e3fec91d8fc303d6073c5e3807b14b10146272805700a1016e008837300b62f1400883730092003c5e880550ac619145e182af1795016e00883731782012402a86450c7e003c5e583bf1799015e3398685018a509202ac04900220dcc5e485650c8e1914007805517a22f2c5e285670e8a2f0a02ac01106e6014631f8bcc8023012c0088003010e18fc615401180ae012c008856700a2015437b800300b60124323809b182e30bc339857c80b7000c2ae80488023015c028804b0006021c60b8c210c8e19143858c2f002230a2028c04b00aa045c00180870c8e19146178c2900a2083c1d38b4680af0604323800e80ab015400183a914d1015602a8049000619146148647001e015c2b280031846159c3a28c2080af000c61740558006309c0248647001e191402a8003185e30a425d8c3080ab0124323800f0c8a012c37b80030136305c617823f1851014633983f10dc203ea025c003176101260018092808b177402b403b818249fa01bc991023229ac08d8a568043000c022834d075600841d2893d0002011402a856502b2159c0068037062e026402486490076012c37685ed0bde0eb40bc88ba80970084000856712ca24f4022856502b20eb4488804b0e7501260008021008a015401b831701322bbc1d285650ace00340248349020a03da024c0210aca18e458a893d00aa056401b86090bce001449a85d12a39011601080550aca056401b8001074a24f402283ab062e00fa022c021074a24f42b281590ace00dc000820511b225944e383ab062e01d4024800a80870eac024402985da00a2019c05b05fe050c5a340218006008431c80e300a200dc000806f09ca00cc4b283a515f62b9c379867327c609ea019c001006e052c01b80030042010c02a80510c72038c000806f09ca01c403e83a5008a01ac1ba816302be305c61486f30ce64f8c534807f025a00cc1368e3c80ff14d40c74045874a000c010805500fa014431c80e3000200dc03784e500fe274c33980451396100c90c8090808b00dc01983ab00e900ce2b1867300a2) (ReplayFast.packedGroup 6 0x9600e800100da008c283802519da33ec5e58045004e0c8c021804707ee004c67c870700ad004e00e84fb006a004a012c50700021774025802523122f44410881b10aa23bc3869144806318fc01e401b8002019c021400789f6138c0214005800201ac00d8567000a00040088049006226543228647092a058401b800713a500c600080490c8a191c03a401b8ace15940028001007a18fc02c948d0c8a00c4a7f8419075e557400d85d700864384034807300a901a660a873f04a90156000866f132a01a402a8e890686390a034cf9b0686420200dc03d0c7e159c02c864508320ebc00080310c8e0fdc00288d9132a006c1d48009136e55ec20f950d02de54dc3ea87db10a622c485a8a2d135e28bc4c98a2880b3016403b88d9007a19144e9805900ee236401e864700d2269402c807711b200f431f89d50002001402c807711b2265401e863f0c8a191c03a83431f0e276a03bc03d0c7e1914323811500eb159c2b2800100e9016601e863f0ace159400086450c8e016408a8075802200a4030802313a6141c025843713a9016601e863f0aca000402c8445075209d202cc03d0c8e19142e985670aca0004008802900c2265401189d3009619cc02c865680e70044038c3a9001101be00889d480d300040144067802200a44ca8027013501962d5828480b7012c147405986860a82028c5630046012c3398140808700040248647000200a4005802f13a619cc0218023009611e2021c0010092002c31f89d50ac601840218003134a1c044ca802f13a6177419186f70ace01444ed8b1502b238847fd83590c3e42cc42e888702b500be000802e8063032c05581bc8043030c06684c30041003e4ac86db001e389a009c0310025015e38086810bc2010c3b8405380962a2a01fc6f90df6336201ec001009100863d18016802744dc27d400b80220006001800b0002259401083a5079e004c2b1800b00a600f4000802300ce015c1d695eb03c639d4619816b03a6153cafd8065007d015e00580588027004c02b800b00a600044b28fb90115015e005800100ae259202cc02100022c0a02bc053007a19bc61981e3025a15a201ec05300060084446800300ae1594000803d069a022a02bc56700060e94010800100b2000c1d28021079e159402d83ad00ad016e000834f065e055c005866f12c9015e0008003074a00841e785651f72002c02d817d0002060c01083cf0756023c8e3829d12122b02029c3a500060084000805880a301844e889d909d2274a026c035002d011e8c492ff0019005e00c801680631aa4018871e801f11340074043885a003a01fc58300ad00e62c48056806b11c402b40318b6e015a015c18900ad00a600889d8804f1394007401f8c8e012200ec64700a100662898056802f160402b4015a696015a006d127001d001e05983431f0d0016010800d0ace15940078007002a174c00b80050ace008400a856524da4f7400f80310b621d3c7da80190ba6009c03986390c5a236411880ac8033005c003800f0aca003402b87090042000c02481590c8a0a043238073003201ea00bc0170ace00ac20c4017800e009c00b80c1003a00a499584a30052007400b8015004e003401080b90eee0ec200ec01d005300542e98007001e15942b3800d0042127c3b4800580d6001200ec565002a005c0608567000e43842d88021075200e402681b5035a007420f957b0fce0c4c17b8146803b005c0608567000e438400a85b1004e174c2b28029001a00743f380bd0c8a00d200ec1590c72010c0238645003a00fa023c0d30f2100e600a85d300420ea400b80c10ace001c870800d0946119c1f286ab057600e40348070802f159c00390e1002a174c2d8800d0042033c00b8095236a0ea4251846707ca00e40db807120164a842874039921e032c2f38104802f159c00390e1002a16c406785d30aca009c006802b00a201cc31f8647004204d4007805700720fdc9768155031a23644ca849d0006010c0378017009a03a420f8151050900e60108135038e000c0ac803700862c32017c645009100ae3228050802b014432280070bb2003402b807b0ace000c2b280510c7e010c323871f01c205643918007001e009c384802111f6005400ccb0d002201f44ec4015850a01dcaae4007800e000c1f04007800e159c01083a90269001e00185d1000e0ea40a740078ba21c7c01380070042009c2b385d10e3e175c2b280e10032012431f86450cfe003c00680030022010c4ca828509aa005402981991286255c4aa804712a100662e885d712721c8c2b28567004e00348a6802b00a200348a68027246a1744a8e85670c8a106420f8019038900ae38f84c5004200c4015802f003e44d41f383e92b1a042c46c80750c8a18fc20c80390736048a03ac6432c8a02b2029c00d25ee027a013c0270ba20e9c03c40278aca014c58a8639004e15940298b1503aa0084220863f05e1014e02983a7000624f2029c027059a0084029806b8c7e0122029c027001a15942b38077001e01ac02980058006010c0ac800480a7106402992ed01fd01ae010802704460122013c02100ea009c1868048804f01d401380c70b6201ac2ec83af0911009e2b38029004201fc04080490056159c00c841b0aca11040108027026e003c18784ff038e0ebc4724081a20a2244322831c80ff))) (q (ReplayFast.packedGroup 3 0x1c44018803d000e019c01480430ce600eca768013001200740128019002a005c010802b01ae14e4020813104c6013c0324025932a274c04d803313a90076005800d0e2200c40008995000a026c00380670052274c33980430ac653b403880138ac600fc1c1805f076a0134518400d806200f40028001001a0184323806f0ac6002c011800113a226544ed89d913a6009c029804b0086018c0f9803b0cfe0ea4084400d801626944ed803113aa00740028001004a27444ca89d913a6009c021800d07ee00d4009400d801a44ac47e4035855a16342bd4013800a00f400e803b00620064010801302b624d403283a700b9) (q (ReplayFast.packedGroup 2 0x1554017856325d24bb400d802d25ea074c0008011001203ac0db800f12910026000800700521594008802f13a6001400d803b03a6153c2a987a300721c24028400782b2001601e8645000e008c005803d0c8e0034018800513aa27444e989d9004e016a003c03d0c8e002c000899513a6001404d8563001a) (ReplayFast.packedGroup 0 0xc0028001003d00160038565000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41397 : (runProg 6 (evenMask 217) (s41397,get4 s41397 0) p41397).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h68 h76 h79 h94 h96 h100 h116 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u108 := (R (R u124 (R (R (R Z3120 u92 92) u122 122) u123 123) 124) u128 128)
  have u44 := (R u108 Z2242 108)
  have good : Claims4 f s41397 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3658,Z7294,(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z4862 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1724,Z5390,Z1724,Z1724⟩,⟨(R Z2582 u52 52),Z6331,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3830,Z7532,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 Z1003 116),(R (R Z4984 u32 32) u96 96),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1924,Z5545,Z1924,Z1924⟩,⟨Z2826,(R Z6792 u68 68),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z415 65),Z4212,Z7773,(R u65 Z415 65)⟩,⟨(R Z1203 u32 32),(R (R Z5124 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2081 u100 100),(R (R Z5644 u32 32) u96 96),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3033 57),Z6911,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z625,(R Z4774 u76 76),Z625,Z625⟩,⟨Z1447,Z5260,Z1447,Z1447⟩,⟨(R (R Z2342 u110 110) u125 125),Z5776,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3469,Z7081,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3712,Z7377,(R u65 Z25 65)⟩,⟨Z902,(R Z4882 u76 76),Z902,Z902⟩,⟨Z1763,(R (R Z5433 u32 32) u96 96),Z1763,Z1763⟩,⟨(R Z2638 u52 52),Z6635,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z296,Z3878,Z7585,Z296⟩,⟨Z1073,Z5013,Z1073,Z1073⟩,⟨(R Z1973 u118 118),(R (R (R Z5588 u32 32) u96 96) u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2858,(R Z6818 u68 68),Z2858,Z2858⟩⟩,⟨⟨Z462,(R (R Z4442 u32 32) u96 96),Z7831,Z462⟩,⟨Z1235,Z5158,Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z5666 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z6941,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4796 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1490,Z5294,Z1490,Z1490⟩,⟨Z2420,Z5810,Z2420,Z2420⟩,⟨Z3515,Z7144,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3754,Z7458,(R u1 Z41 1)⟩,⟨Z938,Z4914,Z938,Z938⟩,⟨(R Z1813 u100 100),Z5461,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u124 (R u116 Z2703 116) 124),(R Z6737 u68 68),(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3990 u76 76),Z7634,(R u71 Z321 71)⟩,⟨(R u94 Z1107 94),(R (R Z5060 u32 32) u96 96),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2010 71),(R (R Z5607 u32 32) u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2894,(R Z6855 u68 68),Z2894,Z2894⟩⟩,⟨⟨Z500,(R Z4733 u76 76),Z500,Z500⟩,⟨(R u28 Z1291 28),Z5203,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2207,(R Z5688 u100 100),Z2207,Z2207⟩,⟨Z3355,Z7011,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),(R Z4820 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1578 u32 32),(R (R Z5341 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2452 u79 79),Z5849,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3566,Z7194,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3789,Z7487,(R u71 (R u65 Z127 65) 71)⟩,⟨Z968,Z4946,Z968,Z968⟩,⟨Z1894,(R (R Z5516 u32 32) u96 96),Z1894,Z1894⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6759 u68 68),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4038 u76 76),Z7699,(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z5090 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,(R (R Z5625 u32 32) u96 96),Z2042,Z2042⟩,⟨(R u57 Z2944 57),Z6887,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z551,(R Z4753 u76 76),Z551,Z551⟩,⟨Z1378,(R (R Z5237 u32 32) u96 96),Z1378,Z1378⟩,⟨(R u108 Z2269 108),Z5712,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3413,Z7055,Z3413,Z3413⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z4840 u76 76) u100 100),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1680,(R Z5359 u100 100),Z1680,Z1680⟩,⟨(R u57 Z2518 57),Z6111,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3609,Z7232,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3666,Z7300,(R u1 Z12 1)⟩,⟨Z875,(R Z4867 u76 76),Z875,Z875⟩,⟨Z1735,Z5394,Z1735,Z1735⟩,⟨(R u116 Z2589 116),Z6379,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z247,Z3839,Z7540,Z247⟩,⟨Z1025,(R (R Z4988 u32 32) u96 96),Z1025,Z1025⟩,⟨Z1937,Z5561,Z1937,Z1937⟩,⟨Z2836,(R Z6797 u68 68),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z424 65),Z4292,Z7779,(R u65 Z424 65)⟩,⟨Z1209,(R Z5129 u100 100),Z1209,Z1209⟩,⟨(R u57 Z2089 57),(R (R Z5651 u32 32) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6920,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z644,(R Z4778 u76 76),Z644,Z644⟩,⟨(R Z1469 u30 30),Z5271,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2347 u125 125),Z5782,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3473,Z7101,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,Z7391,(R u65 Z29 65)⟩,⟨Z909,(R Z4889 u76 76),Z909,Z909⟩,⟨Z1768,(R (R Z5437 u32 32) u96 96),Z1768,Z1768⟩,⟨(R u116 Z2645 116),(R Z6716 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3882,Z7604,(R u7 Z304 7)⟩,⟨Z1077,Z5020,Z1077,Z1077⟩,⟨Z1977,(R (R (R Z5592 u32 32) u96 96) u100 100),Z1977,Z1977⟩,⟨Z2865,(R Z6830 u68 68),Z2865,Z2865⟩⟩,⟨⟨Z476,(R (R Z4450 u32 32) u96 96),Z476,Z476⟩,⟨(R u121 Z1265 121),Z5173,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5673 u100 100),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3317,Z6965,Z3317,Z3317⟩⟩,⟨⟨Z683,(R Z4803 u76 76),Z683,Z683⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5300,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2427,Z5823,Z2427,Z2427⟩,⟨Z3522,Z7149,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,Z7463,(R u65 Z66 65)⟩,⟨Z943,Z4926,Z943,Z943⟩,⟨Z1817,Z5488,Z1817,Z1817⟩,⟨(R u116 (R Z2715 u100 100) 116),(R Z6742 u68 68),(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4000 u32 32) u76 76) u96 96),Z7659,(R u71 Z328 71)⟩,⟨Z1114,Z5068,Z1114,Z1114⟩,⟨(R u71 Z2018 71),(R (R Z5611 u32 32) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6860 u68 68),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z515,(R (R (R Z4738 u32 32) u76 76) u96 96),Z515,Z515⟩,⟨(R u94 Z1320 94),(R Z5210 u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2214 u44 44),(R Z5693 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3373,Z7024,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4827 u32 32) u76 76) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1594,(R (R Z5345 u32 32) u96 96),Z1594,Z1594⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5859,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3581,Z7199,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z159,Z3805,Z7496,Z159⟩,⟨(R u28 Z972 28),(R (R Z4953 u32 32) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1899,(R Z5521 u100 100),Z1899,Z1899⟩,⟨(R Z2771 u125 125),(R Z6767 u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4076 u100 100),Z7707,(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),Z5108,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,(R (R Z5629 u32 32) u96 96),Z2052,Z2052⟩,⟨(R u57 Z2948 57),Z6892,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4757 u76 76),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1389 u92 92) u123 123),(R (R Z5241 u32 32) u96 96),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5733,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3425,Z7061,Z3425,Z3425⟩⟩,⟨⟨Z811,(R (R Z4845 u76 76) u100 100),Z811,Z811⟩,⟨(R u65 Z1695 65),Z5370,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z6175,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,Z7243,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,Z7309,(R u1 Z16 1)⟩,⟨Z885,(R Z4871 u76 76),Z885,Z885⟩,⟨Z1755,Z5403,Z1755,Z1755⟩,⟨(R (R Z2611 u118 118) u122 122),Z6457,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z270,Z3861,Z7552,Z270⟩,⟨Z1047,(R Z4993 u100 100),Z1047,Z1047⟩,⟨(R Z1948 u46 46),Z5568,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2849,(R Z6801 u68 68),Z2849,Z2849⟩⟩,⟨⟨(R u65 Z431 65),Z4408,Z7790,(R u65 Z431 65)⟩,⟨Z1224,(R Z5134 u100 100),Z1224,Z1224⟩,⟨(R u121 Z2112 121),(R Z5656 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3211,Z6926,Z3211,Z3211⟩⟩,⟨⟨Z650,(R Z4784 u76 76),Z650,Z650⟩,⟨(R u94 Z1475 94),Z5284,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2404,Z5790,Z2404,Z2404⟩,⟨Z3495,Z7113,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,Z7410,(R u65 Z33 65)⟩,⟨Z913,(R Z4894 u76 76),Z913,Z913⟩,⟨Z1779,(R (R Z5442 u32 32) u96 96),Z1779,Z1779⟩,⟨Z2652,(R Z6723 u68 68),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z309 7),Z3886,Z7612,(R u7 Z309 7)⟩,⟨Z1086,Z5036,Z1086,Z1086⟩,⟨(R u7 Z1987 7),(R (R (R Z5597 u32 32) u96 96) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2872,(R Z6834 u68 68),Z2872,Z2872⟩⟩,⟨⟨(R Z487 u76 76),(R Z4472 u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1274 121),Z5183,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2164 108),(R Z5679 u100 100),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3322,Z6976,Z3322,Z3322⟩⟩,⟨⟨(R u94 Z690 94),(R Z4808 u76 76),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R (R u94 Z1547 94) u96 96),(R (R Z5314 u32 32) u96 96),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2435,Z5834,Z2435,Z2435⟩,⟨Z3531,Z7158,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3776,Z7469,(R u65 Z70 65)⟩,⟨Z950,Z4933,Z950,Z950⟩,⟨Z1831,Z5496,Z1831,Z1831⟩,⟨Z2738,(R Z6750 u68 68),Z2738,Z2738⟩⟩,⟨⟨Z334,(R Z4010 u76 76),Z7667,Z334⟩,⟨Z1129,(R (R Z5075 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R (R Z5616 u32 32) u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z2923 116),(R Z6869 u68 68),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z535,(R Z4742 u76 76),Z535,Z535⟩,⟨Z1341,(R (R Z5222 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u108 Z2220 108),(R Z5698 u100 100),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3382,Z7038,Z3382,Z3382⟩⟩,⟨⟨Z773,(R (R (R Z4831 u32 32) u76 76) u96 96),Z773,Z773⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5349 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u108 Z2485 108),(R Z6005 u68 68),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3589,Z7206,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z164,Z3822,Z7507,Z164⟩,⟨(R u28 Z978 28),Z4969,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1905,(R Z5527 u100 100),Z1905,Z1905⟩,⟨(R u62 Z2781 62),(R Z6780 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4140 u32 32) u96 96),Z7713,(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),(R (R Z5116 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2059,(R (R Z5634 u32 32) u96 96),Z2059,Z2059⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z6896,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z602,(R Z4763 u76 76),Z602,Z602⟩,⟨(R u28 Z1396 28),(R (R Z5246 u32 32) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2313,Z5742,Z2313,Z2313⟩,⟨Z3441,Z7068,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z840 65),(R Z4850 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z5381,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z6271,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,Z7264,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,Z7337,(R u65 Z20 65)⟩,⟨Z890,(R Z4876 u76 76),Z890,Z890⟩,⟨(R Z1759 u100 100),Z5427,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2633,Z6579,Z2633,Z2633⟩⟩,⟨⟨Z291,Z3874,Z7580,Z291⟩,⟨Z1060,(R Z4999 u100 100),Z1060,Z1060⟩,⟨Z1954,Z5576,Z1954,Z1954⟩,⟨Z2853,(R Z6811 u68 68),Z2853,Z2853⟩⟩,⟨⟨Z453,(R (R Z4430 u32 32) u96 96),Z7818,Z453⟩,⟨Z1231,Z5150,Z1231,Z1231⟩,⟨(R u121 Z2121 121),(R Z5660 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3233 u64 64),Z6937,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z654,(R Z4789 u76 76),Z654,Z654⟩,⟨(R u94 Z1481 94),Z5289,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2409,Z5799,Z2409,Z2409⟩,⟨Z3503,Z7123,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,Z7433,(R u1 Z37 1)⟩,⟨Z917,Z4904,Z917,Z917⟩,⟨Z1790,(R Z5450 u100 100),Z1790,Z1790⟩,⟨(R u124 (R u116 Z2694 116) 124),(R Z6732 u68 68),(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3979 u76 76),Z7620,(R u7 Z316 7)⟩,⟨(R Z1101 u30 30),Z5044,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1995 7),(R (R Z5601 u32 32) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2876,(R Z6849 u68 68),Z2876,Z2876⟩⟩,⟨⟨Z491,Z4645,Z491,Z491⟩,⟨(R u121 Z1280 121),Z5199,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5683 u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3335,Z6987,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4814 u76 76) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1574 u32 32),Z5330,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2444,Z5840,Z2444,Z2444⟩,⟨Z3547,Z7182,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3783,Z7476,(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,(R (R Z4939 u32 32) u96 96),Z961,Z961⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5512 u32 32) u96 96),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2757,(R Z6755 u68 68),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z338 7),(R Z4026 u76 76),Z7675,(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),Z5081,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2035,(R (R Z5620 u32 32) u96 96),Z2035,Z2035⟩,⟨(R u57 Z2939 57),(R Z6877 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4747 u76 76),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u28 Z1349 28),Z5232,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2228,(R Z5704 u100 100),Z2228,Z2228⟩,⟨Z3388,Z7047,Z3388,Z3388⟩⟩,⟨⟨(R Z782 u32 32),(R (R (R Z4835 u32 32) u76 76) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u1 Z1663 1),(R Z5354 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6047,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3595,Z7219,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3826,Z7516,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z987 28),(R (R Z4980 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1920,Z5536,Z1920,Z1920⟩,⟨(R u62 Z2789 62),(R Z6786 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4168,Z7726,(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R (R Z5120 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2076,(R (R Z5639 u32 32) u96 96),Z2076,Z2076⟩,⟨(R u57 Z3029 57),Z6903,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z620,(R Z4770 u76 76),Z620,Z620⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z5254 u100 100),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2332,Z5751,Z2332,Z2332⟩,⟨Z3447,Z7074,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z849 65),(R Z4856 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1715,Z5385,Z1715,Z1715⟩,⟨Z2560,Z6321,Z2560,Z2560⟩,⟨Z3651,Z7272,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,Z7295,(R u1 Z5 1)⟩,⟨Z859,(R Z4863 u76 76),Z859,Z859⟩,⟨Z1726,Z5391,Z1726,Z1726⟩,⟨(R Z2584 u52 52),Z6337,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3831,Z7533,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 Z1009 116),(R (R Z4985 u32 32) u96 96),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1925,Z5550,Z1925,Z1925⟩,⟨Z2827,(R Z6793 u68 68),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4262 u32 32) u96 96),Z7775,(R u65 Z418 65)⟩,⟨Z1205,(R (R Z5126 u32 32) u96 96),Z1205,Z1205⟩,⟨(R Z2082 u100 100),(R (R Z5646 u32 32) u96 96),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3034 57),Z6912,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z631,(R Z4775 u76 76),Z631,Z631⟩,⟨Z1458,Z5262,Z1458,Z1458⟩,⟨(R (R Z2344 u110 110) u125 125),Z5778,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3470,Z7084,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3713,Z7382,(R u65 Z26 65)⟩,⟨Z903,(R Z4885 u76 76),Z903,Z903⟩,⟨(R Z1764 u100 100),(R (R Z5434 u32 32) u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2640 116),Z6677,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z297,Z3879,Z7597,Z297⟩,⟨Z1074,Z5015,Z1074,Z1074⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R (R Z5589 u32 32) u96 96) u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2859,(R Z6821 u68 68),Z2859,Z2859⟩⟩,⟨⟨Z464,(R (R Z4443 u32 32) u96 96),Z7834,Z464⟩,⟨(R u57 Z1239 57),Z5160,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2131,(R Z5668 u100 100),Z2131,Z2131⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z6950,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4798 u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),Z5295,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2423,Z5815,Z2423,Z2423⟩,⟨Z3517,Z7145,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,Z7460,(R u1 Z42 1)⟩,⟨Z940,Z4915,Z940,Z940⟩,⟨(R Z1814 u100 100),Z5464,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2705 116),(R Z6739 u68 68),(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z3992 u76 76),Z7637,(R u71 Z322 71)⟩,⟨Z1108,Z5063,Z1108,Z1108⟩,⟨(R u71 Z2012 71),(R (R Z5608 u32 32) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z6856 u68 68),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z503,(R Z4734 u76 76),Z503,Z503⟩,⟨(R u28 Z1302 28),Z5204,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2210 u44 44),(R Z5689 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3357,Z7016,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),(R Z4822 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1579,(R (R Z5342 u32 32) u96 96),Z1579,Z1579⟩,⟨(R Z2453 u79 79),Z5851,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3568,Z7195,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z155,Z3791,Z7490,Z155⟩,⟨Z969,Z4947,Z969,Z969⟩,⟨Z1895,(R (R Z5517 u32 32) u96 96),Z1895,Z1895⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6761 u68 68),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4046 u76 76),Z7702,(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),Z5096,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,(R (R Z5626 u32 32) u96 96),Z2044,Z2044⟩,⟨(R u57 Z2945 57),Z6888,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4754 u76 76),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1379,(R (R Z5238 u32 32) u96 96),Z1379,Z1379⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5713,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3415,Z7056,Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),(R (R Z4842 u76 76) u100 100),(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨(R u65 Z1689 65),(R Z5360 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2521 57),Z6115,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3610,Z7239,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3670,Z7301,(R u1 Z13 1)⟩,⟨Z877,(R Z4868 u76 76),Z877,Z877⟩,⟨Z1743,Z5397,Z1743,Z1743⟩,⟨(R u116 Z2590 116),Z6383,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z267,Z3840,Z7541,Z267⟩,⟨Z1032,(R (R Z4990 u32 32) u96 96),Z1032,Z1032⟩,⟨Z1940,Z5562,Z1940,Z1940⟩,⟨Z2839,(R Z6798 u68 68),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4318 u32 32) u96 96),Z7782,(R u65 Z427 65)⟩,⟨Z1212,(R Z5131 u100 100),Z1212,Z1212⟩,⟨(R u57 Z2091 57),(R Z5653 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6923,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z646 u79 79),(R Z4779 u76 76),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R Z1470 u30 30),Z5272,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2401,Z5783,Z2401,Z2401⟩,⟨Z3488,Z7107,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,Z7398,(R u65 Z30 65)⟩,⟨Z910,(R Z4890 u76 76),Z910,Z910⟩,⟨Z1771,(R (R Z5438 u32 32) u96 96),Z1771,Z1771⟩,⟨(R u116 Z2646 116),(R Z6717 u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3883,Z7605,(R u7 Z305 7)⟩,⟨Z1079,Z5030,Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R (R (R Z5593 u32 32) u96 96) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2866,(R Z6831 u68 68),Z2866,Z2866⟩⟩,⟨⟨Z484,(R (R Z4451 u32 32) u96 96),Z484,Z484⟩,⟨(R u121 Z1268 121),Z5175,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5674 u100 100),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3318,Z6973,Z3318,Z3318⟩⟩,⟨⟨(R u94 Z684 94),(R Z4805 u76 76),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5302,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2428,Z5825,Z2428,Z2428⟩,⟨Z3524,Z7152,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,Z7465,(R u65 Z67 65)⟩,⟨Z944,Z4927,Z944,Z944⟩,⟨Z1819,Z5490,Z1819,Z1819⟩,⟨Z2719,(R Z6743 u68 68),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4002 u76 76) u100 100),Z7660,(R u71 Z329 71)⟩,⟨(R u94 Z1116 94),Z5069,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2019 71),(R (R Z5612 u32 32) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z2910 116),(R Z6863 u68 68),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z517,(R (R Z4739 u76 76) u100 100),Z517,Z517⟩,⟨Z1322,Z5212,Z1322,Z1322⟩,⟨(R u108 Z2216 108),(R Z5694 u100 100),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3375,Z7026,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4828 u32 32) u76 76) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1597,(R (R Z5346 u32 32) u96 96),Z1597,Z1597⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5861,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3582,Z7202,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z161,Z3806,Z7503,Z161⟩,⟨Z973,Z4956,Z973,Z973⟩,⟨Z1900,(R Z5522 u100 100),Z1900,Z1900⟩,⟨(R u62 Z2774 62),(R Z6768 u68 68),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4084,Z7709,(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),Z5111,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2053,(R (R Z5631 u32 32) u96 96),Z2053,Z2053⟩,⟨(R u121 Z2961 121),Z6893,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4759 u76 76),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1390 u92 92) u123 123),(R (R Z5242 u32 32) u96 96),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z2295,Z5738,Z2295,Z2295⟩,⟨Z3427,Z7062,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4846 u76 76) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z5376,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),Z6179,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3627,Z7257,Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,Z7314,(R u1 Z17 1)⟩,⟨Z886,(R Z4872 u76 76),Z886,Z886⟩,⟨Z1756,Z5404,Z1756,Z1756⟩,⟨Z2613,Z6469,Z2613,Z2613⟩⟩,⟨⟨Z286,Z3866,Z7554,Z286⟩,⟨Z1049,(R Z4996 u100 100),Z1049,Z1049⟩,⟨(R Z1949 u46 46),Z5572,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2850,(R Z6803 u68 68),Z2850,Z2850⟩⟩,⟨⟨Z436,(R (R (R Z4422 u32 32) u96 96) u100 100),Z7800,Z436⟩,⟨Z1227,(R Z5135 u100 100),Z1227,Z1227⟩,⟨(R u121 Z2115 121),(R Z5657 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3228,Z6927,Z3228,Z3228⟩⟩,⟨⟨(R Z651 u79 79),(R Z4785 u76 76),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u94 Z1476 94),Z5286,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2406,Z5793,Z2406,Z2406⟩,⟨Z3498,Z7117,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,Z7417,(R u65 Z34 65)⟩,⟨Z914,(R Z4895 u76 76),Z914,Z914⟩,⟨Z1782,(R Z5443 u100 100),Z1782,Z1782⟩,⟨Z2655,(R Z6725 u68 68),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z312 7),(R Z3927 u100 100),Z7613,(R u7 Z312 7)⟩,⟨Z1088,Z5037,Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R (R Z5598 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2873,(R Z6836 u68 68),Z2873,Z2873⟩⟩,⟨⟨(R Z488 u76 76),(R Z4484 u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1276 121),(R (R Z5195 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2166 108),(R Z5680 u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3325,Z6977,Z3325,Z3325⟩⟩,⟨⟨(R u94 Z692 94),(R Z4810 u76 76),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1553,(R Z5315 u100 100),Z1553,Z1553⟩,⟨Z2438,Z5836,Z2438,Z2438⟩,⟨Z3534,Z7160,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3778,Z7471,(R u65 Z71 65)⟩,⟨Z952,Z4934,Z952,Z952⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R (R Z5509 u32 32) u96 96) u100 100),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2740,(R Z6751 u68 68),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z335 7),(R Z4012 u76 76),Z7668,(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z5078,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,(R (R Z5617 u32 32) u96 96),Z2030,Z2030⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z6871 u68 68),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4743 u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u28 Z1343 28),Z5224,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u108 Z2222 108),(R Z5699 u100 100),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3384,Z7041,Z3384,Z3384⟩⟩,⟨⟨Z776,(R (R (R Z4832 u32 32) u76 76) u96 96),Z776,Z776⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5351 u32 32) u96 96),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u108 Z2487 108),(R Z6007 u68 68),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3591,Z7209,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z165,Z3823,Z7513,Z165⟩,⟨(R u28 Z981 28),Z4971,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1911,(R Z5528 u100 100),Z1911,Z1911⟩,⟨(R u62 Z2783 62),(R Z6782 u68 68),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4142 u100 100),Z7718,(R Z386 u68 68)⟩,⟨(R u71 Z1171 71),(R (R Z5117 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2070,(R (R Z5635 u32 32) u96 96),Z2070,Z2070⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6898,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z609,(R Z4764 u76 76),Z609,Z609⟩,⟨(R u28 Z1397 28),(R Z5247 u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2316 u46 46),Z5743,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3443,Z7070,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z843 65),(R Z4852 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),Z5382,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),Z6295,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3645,Z7265,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,Z7347,(R u65 Z21 65)⟩,⟨Z892,(R Z4877 u76 76),Z892,Z892⟩,⟨(R Z1760 u100 100),Z5430,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2634 u52 52),Z6581,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z292,Z3875,Z7581,Z292⟩,⟨Z1067,Z5006,Z1067,Z1067⟩,⟨Z1957,Z5577,Z1957,Z1957⟩,⟨Z2854,(R Z6812 u68 68),Z2854,Z2854⟩⟩,⟨⟨Z456,(R (R Z4431 u32 32) u96 96),Z7820,Z456⟩,⟨(R Z1232 u96 96),Z5151,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2123 121),(R Z5662 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3234 u64 64),Z6938,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z657,(R Z4792 u76 76),Z657,Z657⟩,⟨Z1484,Z5291,Z1484,Z1484⟩,⟨Z2412,Z5802,Z2412,Z2412⟩,⟨Z3505,Z7138,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3750,Z7438,(R u1 Z38 1)⟩,⟨Z921,Z4905,Z921,Z921⟩,⟨Z1791,(R Z5451 u100 100),Z1791,Z1791⟩,⟨(R u124 (R u116 Z2697 116) 124),(R Z6733 u68 68),(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3980 u76 76),Z7622,(R u7 Z317 7)⟩,⟨(R Z1102 u30 30),Z5046,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1996 7),(R (R Z5602 u32 32) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2877,(R Z6850 u68 68),Z2877,Z2877⟩⟩,⟨⟨(R Z492 u76 76),Z4680,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1282,Z5200,Z1282,Z1282⟩,⟨Z2189,(R Z5684 u100 100),Z2189,Z2189⟩,⟨Z3351,Z7001,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),(R Z4816 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1575 u32 32),Z5332,(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨(R Z2449 u79 79),Z5842,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3548,Z7188,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3784,Z7478,(R u7 (R u1 Z101 1) 7)⟩,⟨Z964,(R Z4940 u100 100),Z964,Z964⟩,⟨Z1871,(R (R Z5513 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2758,(R Z6756 u68 68),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z339 7),(R Z4030 u76 76),Z7677,(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),Z5083,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2036,(R (R Z5621 u32 32) u96 96),Z2036,Z2036⟩,⟨(R u57 Z2941 57),Z6884,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z547,(R Z4748 u76 76),Z547,Z547⟩,⟨Z1352,Z5234,Z1352,Z1352⟩,⟨Z2230,(R Z5706 u100 100),Z2230,Z2230⟩,⟨Z3390,Z7048,Z3390,Z3390⟩⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4837 u32 32) u76 76) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u1 Z1666 1),(R Z5355 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6067,Z2507,Z2507⟩,⟨Z3596,Z7221,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3827,Z7517,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z993 u52 52),(R (R Z4981 u32 32) u96 96),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1921,Z5539,Z1921,Z1921⟩,⟨(R u62 Z2790 62),(R Z6787 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4172,Z7769,(R u1 Z398 1)⟩,⟨Z1177,(R (R Z5121 u32 32) u96 96),Z1177,Z1177⟩,⟨(R Z2077 u100 100),(R (R Z5640 u32 32) u96 96),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z3030 57),Z6905,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z621,(R (R (R Z4771 u32 32) u76 76) u96 96),Z621,Z621⟩,⟨(R (R (R u28 Z1416 28) u32 32) u60 60),(R Z5255 u100 100),(R (R (R u28 Z1416 28) u32 32) u60 60),(R (R (R u28 Z1416 28) u32 32) u60 60)⟩,⟨Z2334,Z5755,Z2334,Z2334⟩,⟨Z3454,Z7075,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z851 65),(R Z4859 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1717,Z5386,Z1717,Z1717⟩,⟨Z2570,Z6323,Z2570,Z2570⟩,⟨Z3653,Z7273,Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,Z7298,(R u1 Z6 1)⟩,⟨Z864,(R Z4864 u76 76),Z864,Z864⟩,⟨Z1729,Z5392,Z1729,Z1729⟩,⟨Z2585,Z6351,Z2585,Z2585⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3833,Z7538,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1017 u68 68) u92 92),(R (R Z4986 u32 32) u96 96),(R (R Z1017 u68 68) u92 92),(R (R Z1017 u68 68) u92 92)⟩,⟨Z1928,Z5558,Z1928,Z1928⟩,⟨Z2830,(R Z6794 u68 68),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4264 u32 32) u96 96),Z7776,(R u65 Z421 65)⟩,⟨(R Z1206 u32 32),(R Z5127 u100 100),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2083,(R (R Z5647 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6918,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z632,(R Z4776 u76 76),Z632,Z632⟩,⟨Z1461,Z5264,Z1461,Z1461⟩,⟨(R (R Z2345 u110 110) u125 125),Z5779,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3471,Z7087,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3715,Z7383,(R u65 Z27 65)⟩,⟨Z904,(R Z4886 u76 76),Z904,Z904⟩,⟨Z1765,(R (R Z5435 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u116 Z2642 116),(R Z6713 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z298,Z3880,Z7598,Z298⟩,⟨Z1075,Z5016,Z1075,Z1075⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R (R Z5590 u32 32) u96 96) u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2860,(R Z6823 u68 68),Z2860,Z2860⟩⟩,⟨⟨Z466,(R (R Z4446 u32 32) u96 96),Z7847,Z466⟩,⟨(R u57 Z1242 57),Z5171,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,(R Z5669 u100 100),Z2136,Z2136⟩,⟨(R (R Z3261 u125 125) u128 128),Z6953,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z679,(R (R (R Z4800 u32 32) u76 76) u96 96),Z679,Z679⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5297,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2425,Z5817,Z2425,Z2425⟩,⟨Z3519,Z7146,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,Z7461,(R u1 Z43 1)⟩,⟨Z941,Z4921,Z941,Z941⟩,⟨(R Z1815 u100 100),Z5468,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u124 (R u116 Z2707 116) 124),(R Z6740 u68 68),(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3996 u76 76),Z7652,(R u71 Z325 71)⟩,⟨(R u94 Z1110 94),Z5064,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u71 Z2013 71),(R (R Z5609 u32 32) u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6857 u68 68),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z506,(R Z4736 u76 76),Z506,Z506⟩,⟨(R Z1313 u30 30),Z5207,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2212 u44 44),(R Z5690 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3359,Z7017,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),(R Z4823 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1590,(R (R Z5343 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2454,Z5856,Z2454,Z2454⟩,⟨Z3569,Z7196,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z156,Z3801,Z7492,Z156⟩,⟨Z970,Z4949,Z970,Z970⟩,⟨Z1897,(R (R Z5518 u32 32) u96 96),Z1897,Z1897⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6763 u68 68),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4060,Z7705,(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),Z5098,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2047,(R (R Z5627 u32 32) u96 96),Z2047,Z2047⟩,⟨(R u57 Z2946 57),Z6889,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u28 Z554 28),(R (R (R Z4755 u32 32) u76 76) u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1381,(R (R Z5239 u32 32) u96 96),Z1381,Z1381⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5714,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3422,Z7059,Z3422,Z3422⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R Z4843 u76 76) u100 100),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u65 Z1692 65),(R Z5362 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z6143,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,Z7240,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3672,Z7302,(R u1 Z14 1)⟩,⟨Z879,(R Z4869 u76 76),Z879,Z879⟩,⟨Z1744,Z5399,Z1744,Z1744⟩,⟨Z2596,Z6425,Z2596,Z2596⟩⟩,⟨⟨Z268,Z3841,Z7546,Z268⟩,⟨Z1044,(R Z4991 u100 100),Z1044,Z1044⟩,⟨Z1943,Z5565,Z1943,Z1943⟩,⟨Z2842,(R Z6799 u68 68),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4372 u32 32) u96 96),Z7784,(R u65 Z428 65)⟩,⟨Z1220,(R Z5132 u100 100),Z1220,Z1220⟩,⟨(R u57 Z2095 57),(R Z5654 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3181 62),Z6924,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z647 u79 79),(R Z4781 u76 76),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R Z1472 u30 30),Z5274,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2402,Z5785,Z2402,Z2402⟩,⟨Z3489,Z7111,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,Z7400,(R u65 Z31 65)⟩,⟨Z911,(R Z4891 u76 76),Z911,Z911⟩,⟨Z1773,(R (R Z5439 u32 32) u96 96),Z1773,Z1773⟩,⟨(R u116 Z2649 116),(R Z6719 u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3884,Z7606,(R u7 Z306 7)⟩,⟨Z1080,Z5032,Z1080,Z1080⟩,⟨(R u7 Z1984 7),(R (R (R Z5594 u32 32) u96 96) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2868,(R Z6832 u68 68),Z2868,Z2868⟩⟩,⟨⟨Z485,(R (R Z4458 u32 32) u96 96),Z485,Z485⟩,⟨(R u121 Z1270 121),Z5177,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2161 u46 46),(R Z5675 u100 100),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3319,Z6974,Z3319,Z3319⟩⟩,⟨⟨(R u94 Z686 94),(R Z4806 u76 76),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5307,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2430,Z5827,Z2430,Z2430⟩,⟨Z3525,Z7153,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,Z7467,(R u65 Z68 65)⟩,⟨Z945,Z4929,Z945,Z945⟩,⟨Z1822,Z5494,Z1822,Z1822⟩,⟨Z2729,(R Z6748 u68 68),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4004 u76 76) u100 100),Z7661,(R u71 Z332 71)⟩,⟨(R u94 Z1119 94),Z5070,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2021 71),(R (R Z5613 u32 32) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z2911 116),(R Z6864 u68 68),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z518,(R Z4740 u76 76),Z518,Z518⟩,⟨(R u94 Z1331 94),Z5216,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u108 Z2217 108),(R Z5695 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3376,Z7030,Z3376,Z3376⟩⟩,⟨⟨Z758,(R (R (R Z4829 u32 32) u76 76) u96 96),Z758,Z758⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5347 u32 32) u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5863,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3583,Z7203,Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z162,Z3818,Z7505,Z162⟩,⟨(R u28 Z975 28),(R (R Z4966 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1902,(R Z5524 u100 100),Z1902,Z1902⟩,⟨(R u62 Z2777 62),(R Z6773 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4128,Z7711,(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),Z5114,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2055,(R (R Z5632 u32 32) u96 96),Z2055,Z2055⟩,⟨(R u121 Z2962 121),Z6894,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4760 u76 76),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1391 u92 92) u123 123),(R (R Z5243 u32 32) u96 96),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2308,Z5739,Z2308,Z2308⟩,⟨Z3428,Z7063,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4848 u76 76) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),Z5377,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2544 121),Z6215,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3635,Z7258,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,Z7326,(R u1 Z18 1)⟩,⟨Z887,(R Z4873 u76 76),Z887,Z887⟩,⟨Z1757,Z5414,Z1757,Z1757⟩,⟨Z2629,Z6471,Z2629,Z2629⟩⟩,⟨⟨Z288,Z3868,Z7556,Z288⟩,⟨Z1053,(R Z4997 u100 100),Z1053,Z1053⟩,⟨(R Z1950 u46 46),Z5573,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2851,(R Z6807 u68 68),Z2851,Z2851⟩⟩,⟨⟨Z440,(R (R (R Z4424 u32 32) u96 96) u100 100),Z7803,Z440⟩,⟨(R Z1229 u96 96),Z5138,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2117 121),(R Z5658 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3231,Z6932,Z3231,Z3231⟩⟩,⟨⟨Z652,(R (R (R Z4786 u32 32) u76 76) u96 96),Z652,Z652⟩,⟨(R u94 Z1478 94),Z5287,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2407,Z5795,Z2407,Z2407⟩,⟨Z3500,Z7121,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3737,Z7425,Z35⟩,⟨Z915,(R Z4898 u76 76),Z915,Z915⟩,⟨Z1787,(R Z5444 u100 100),Z1787,Z1787⟩,⟨Z2658,(R Z6726 u68 68),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z314 7),(R Z3976 u76 76),Z7615,(R u7 Z314 7)⟩,⟨Z1092,Z5038,Z1092,Z1092⟩,⟨(R u7 Z1992 7),(R (R Z5599 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2874,(R Z6838 u68 68),Z2874,Z2874⟩⟩,⟨⟨(R Z489 u76 76),(R Z4500 u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1277 121),(R Z5196 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,(R Z5681 u100 100),Z2171,Z2171⟩,⟨Z3326,Z6983,Z3326,Z3326⟩⟩,⟨⟨(R u94 Z695 94),(R Z4812 u76 76),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1565,Z5317,Z1565,Z1565⟩,⟨Z2439,Z5838,Z2439,Z2439⟩,⟨Z3545,Z7162,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3780,Z7473,(R u7 (R u1 Z89 1) 7)⟩,⟨Z956,Z4936,Z956,Z956⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5510 u32 32) u96 96),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2741,(R Z6752 u68 68),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z336 7),(R Z4014 u76 76),Z7672,(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z5079,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2032,(R (R Z5618 u32 32) u96 96),Z2032,Z2032⟩,⟨(R u57 Z2936 57),(R Z6873 u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4745 u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u28 Z1346 28),Z5227,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u108 Z2224 108),(R Z5701 u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3385,Z7044,Z3385,Z3385⟩⟩,⟨⟨(R Z779 u32 32),(R (R (R Z4833 u32 32) u76 76) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1605 u79 79),(R Z5352 u100 100),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2489,Z6029,Z2489,Z2489⟩,⟨Z3593,Z7210,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z166,Z3824,Z7514,Z166⟩,⟨Z982,Z4978,Z982,Z982⟩,⟨Z1914,(R Z5529 u100 100),Z1914,Z1914⟩,⟨(R u62 Z2786 62),(R Z6784 u68 68),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z387,(R Z4144 u100 100),Z7720,Z387⟩,⟨(R u71 Z1172 71),(R (R Z5118 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2071,(R (R Z5637 u32 32) u96 96),Z2071,Z2071⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6900,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z611,(R Z4768 u76 76),Z611,Z611⟩,⟨(R u28 Z1402 28),(R Z5249 u100 100),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R Z2318 u46 46),Z5744,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3445,Z7071,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z845 65),(R Z4853 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z5383,Z1706,Z1706⟩,⟨(R u121 Z2551 121),Z6313,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3647,Z7266,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,Z7364,(R u65 Z22 65)⟩,⟨Z897,(R Z4878 u76 76),Z897,Z897⟩,⟨(R Z1761 u100 100),(R (R (R Z5431 u32 32) u96 96) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2635 u52 52),Z6603,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z294,Z3876,Z7582,Z294⟩,⟨Z1070,Z5009,Z1070,Z1070⟩,⟨Z1963,Z5583,Z1963,Z1963⟩,⟨Z2855,(R Z6813 u68 68),Z2855,Z2855⟩⟩,⟨⟨Z459,(R (R Z4434 u32 32) u96 96),Z7824,Z459⟩,⟨(R Z1233 u96 96),Z5153,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2125 121),(R Z5664 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3257,Z6939,Z3257,Z3257⟩⟩,⟨⟨Z663,(R Z4793 u76 76),Z663,Z663⟩,⟨Z1485,Z5292,Z1485,Z1485⟩,⟨Z2413,Z5804,Z2413,Z2413⟩,⟨Z3506,Z7139,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3752,Z7443,(R u1 Z39 1)⟩,⟨Z926,(R (R Z4908 u32 32) u96 96),Z926,Z926⟩,⟨Z1802,Z5454,Z1802,Z1802⟩,⟨(R u116 Z2699 116),(R Z6735 u68 68),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3984 u76 76),Z7624,(R u71 Z318 71)⟩,⟨Z1103,Z5047,Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R (R Z5603 u32 32) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2878,(R Z6851 u68 68),Z2878,Z2878⟩⟩,⟨⟨Z493,Z4684,Z493,Z493⟩,⟨Z1288,Z5201,Z1288,Z1288⟩,⟨Z2200,(R Z5686 u100 100),Z2200,Z2200⟩,⟨Z3352,Z7003,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),(R Z4817 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1576 u32 32),Z5335,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R Z2450 u79 79),Z5843,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3550,Z7191,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3786,Z7480,(R u71 (R u65 Z125 65) 71)⟩,⟨Z966,Z4944,Z966,Z966⟩,⟨Z1879,(R (R Z5514 u32 32) u96 96),Z1879,Z1879⟩,⟨Z2761,(R Z6757 u68 68),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z340 7),(R Z4032 u76 76),Z7681,(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),Z5087,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2038,(R (R Z5622 u32 32) u96 96),Z2038,Z2038⟩,⟨(R u57 Z2942 57),Z6885,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z548,(R Z4750 u76 76),Z548,Z548⟩,⟨Z1358,(R (R (R Z5235 u32 32) u96 96) u100 100),Z1358,Z1358⟩,⟨Z2233,Z5710,Z2233,Z2233⟩,⟨Z3410,Z7053,Z3410,Z3410⟩⟩,⟨⟨Z799,(R (R Z4838 u76 76) u100 100),Z799,Z799⟩,⟨(R u1 Z1672 1),(R Z5357 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z6077,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3606,Z7222,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3828,Z7519,(R u7 (R u1 Z206 1) 7)⟩,⟨Z997,(R (R Z4982 u32 32) u96 96),Z997,Z997⟩,⟨Z1922,Z5541,Z1922,Z1922⟩,⟨(R u62 Z2792 62),(R Z6788 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z405 1),Z4176,Z7770,(R u1 Z405 1)⟩,⟨Z1182,(R (R Z5122 u32 32) u96 96),Z1182,Z1182⟩,⟨(R Z2078 u100 100),(R (R Z5642 u32 32) u96 96),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3031 57),Z6906,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z623,(R (R Z4772 u76 76) u100 100),Z623,Z623⟩,⟨(R (R u28 Z1418 28) u60 60),(R Z5257 u100 100),(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨Z2336,Z5768,Z2336,Z2336⟩,⟨Z3456,Z7076,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z853 65),(R Z4860 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1720,Z5387,Z1720,Z1720⟩,⟨Z2579,Z6325,Z2579,Z2579⟩,⟨Z3654,Z7278,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3665,Z7299,(R u1 Z7 1)⟩,⟨Z873,(R Z4865 u76 76),Z873,Z873⟩,⟨Z1734,Z5393,Z1734,Z1734⟩,⟨(R Z2586 u52 52),Z6375,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3835,Z7539,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,(R (R Z4987 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1931,Z5560,Z1931,Z1931⟩,⟨Z2831,(R Z6795 u68 68),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z422 65),Z4276,Z7777,(R u65 Z422 65)⟩,⟨(R Z1207 u32 32),(R Z5128 u100 100),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2086 57),(R (R Z5649 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6919,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z635,(R Z4777 u76 76),Z635,Z635⟩,⟨Z1464,Z5265,Z1464,Z1464⟩,⟨(R (R Z2346 u110 110) u125 125),Z5780,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3472,Z7089,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,Z7385,(R u65 Z28 65)⟩,⟨Z905,(R Z4888 u76 76),Z905,Z905⟩,⟨Z1766,(R (R Z5436 u32 32) u96 96),Z1766,Z1766⟩,⟨(R u116 Z2643 116),(R Z6715 u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3881,Z7599,(R u7 Z302 7)⟩,⟨Z1076,Z5018,Z1076,Z1076⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R (R Z5591 u32 32) u96 96) u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2862,(R Z6824 u68 68),Z2862,Z2862⟩⟩,⟨⟨Z473,(R (R Z4448 u32 32) u96 96),Z473,Z473⟩,⟨(R u57 Z1248 57),Z5172,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,(R Z5672 u100 100),Z2145,Z2145⟩,⟨(R (R Z3263 u123 123) u125 125),Z6954,(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R u94 Z681 94),(R (R Z4801 u76 76) u100 100),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5299,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2426,Z5820,Z2426,Z2426⟩,⟨Z3521,Z7147,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,Z7462,(R u1 Z45 1)⟩,⟨Z942,(R (R Z4924 u32 32) u96 96),Z942,Z942⟩,⟨(R Z1816 u100 100),Z5475,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u124 (R u116 Z2710 116) 124),(R Z6741 u68 68),(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z3998 u32 32) u76 76) u96 96),Z7654,(R u71 Z326 71)⟩,⟨(R u94 Z1113 94),Z5066,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u71 Z2016 71),(R (R Z5610 u32 32) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6858 u68 68),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z514,(R Z4737 u76 76),Z514,Z514⟩,⟨(R u94 Z1319 94),(R (R Z5209 u32 32) u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R Z2213 u44 44),(R Z5692 u100 100),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3372,Z7022,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z4826 u32 32) u76 76) u96 96) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1592,(R (R Z5344 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2463,Z5857,Z2463,Z2463⟩,⟨Z3570,Z7197,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z158,Z3803,Z7495,Z158⟩,⟨Z971,Z4951,Z971,Z971⟩,⟨Z1898,(R (R Z5520 u32 32) u96 96),Z1898,Z1898⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6764 u68 68),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4072 u32 32) u96 96),Z7706,(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R (R Z5102 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2049,(R (R Z5628 u32 32) u96 96),Z2049,Z2049⟩,⟨(R u57 Z2947 57),Z6890,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z557,(R (R Z4756 u76 76) u100 100),Z557,Z557⟩,⟨Z1384,(R (R Z5240 u32 32) u96 96),Z1384,Z1384⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5732,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3424,Z7060,Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R (R Z4844 u76 76) u100 100),(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨(R u65 Z1694 65),Z5369,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2538 121),Z6151,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3613,Z7242,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,Z7308,(R u1 Z15 1)⟩,⟨Z882,(R Z4870 u76 76),Z882,Z882⟩,⟨Z1746,Z5402,Z1746,Z1746⟩,⟨(R u116 Z2602 116),Z6427,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z269,Z3854,Z7549,Z269⟩,⟨Z1046,(R Z4992 u100 100),Z1046,Z1046⟩,⟨(R Z1945 u46 46),Z5566,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2848,(R Z6800 u68 68),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z430 65),(R Z4376 u100 100),Z7786,(R u65 Z430 65)⟩,⟨Z1221,(R Z5133 u100 100),Z1221,Z1221⟩,⟨(R u57 Z2100 57),(R Z5655 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6925,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z649 u79 79),(R Z4783 u76 76),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u94 Z1474 94),Z5276,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2403,Z5787,Z2403,Z2403⟩,⟨Z3491,Z7112,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,Z7405,(R u65 Z32 65)⟩,⟨Z912,(R Z4893 u76 76),Z912,Z912⟩,⟨Z1777,(R (R Z5440 u32 32) u96 96),Z1777,Z1777⟩,⟨Z2651,(R Z6720 u68 68),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z308 7),Z3885,Z7607,(R u7 Z308 7)⟩,⟨Z1082,Z5033,Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R (R (R Z5595 u32 32) u96 96) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2869,(R Z6833 u68 68),Z2869,Z2869⟩⟩,⟨⟨Z486,(R (R Z4460 u32 32) u96 96),Z486,Z486⟩,⟨(R u121 Z1271 121),Z5178,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5676 u100 100),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3321,Z6975,Z3321,Z3321⟩⟩,⟨⟨Z689,(R Z4807 u76 76),Z689,Z689⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5309,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2433,Z5831,Z2433,Z2433⟩,⟨Z3527,Z7157,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3775,Z7468,(R u65 Z69 65)⟩,⟨Z948,Z4931,Z948,Z948⟩,⟨Z1825,Z5495,Z1825,Z1825⟩,⟨Z2735,(R Z6749 u68 68),Z2735,Z2735⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4008 u76 76),Z7662,(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1125 u118 118),Z5072,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2022 71),(R (R Z5614 u32 32) u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2914,(R Z6866 u68 68),Z2914,Z2914⟩⟩,⟨⟨Z519,(R Z4741 u76 76),Z519,Z519⟩,⟨(R (R Z1338 u92 92) u122 122),Z5218,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u108 Z2219 108),(R Z5697 u100 100),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3378,Z7037,Z3378,Z3378⟩⟩,⟨⟨Z771,(R (R (R Z4830 u32 32) u76 76) u96 96),Z771,Z771⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5348 u32 32) u96 96),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5870,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3585,Z7204,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z163,Z3821,Z7506,Z163⟩,⟨Z976,(R Z4967 u100 100),Z976,Z976⟩,⟨Z1903,(R Z5526 u100 100),Z1903,Z1903⟩,⟨(R u62 Z2780 62),(R Z6779 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4138 u32 32) u96 96),Z7712,(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5115 u32 32) u96 96) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,(R (R Z5633 u32 32) u96 96),Z2058,Z2058⟩,⟨(R u121 Z2963 121),Z6895,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z599,(R Z4761 u76 76),Z599,Z599⟩,⟨(R (R Z1392 u92 92) u123 123),(R (R Z5244 u32 32) u96 96),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2310,Z5740,Z2310,Z2310⟩,⟨Z3430,Z7067,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z823 1),(R Z4849 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),Z5379,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),Z6269,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,Z7259,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,Z7336,(R u65 Z19 65)⟩,⟨Z888,(R Z4875 u76 76),Z888,Z888⟩,⟨Z1758,(R (R Z5418 u32 32) u96 96),Z1758,Z1758⟩,⟨Z2632,Z6577,Z2632,Z2632⟩⟩,⟨⟨Z289,Z3873,Z7572,Z289⟩,⟨Z1056,(R Z4998 u100 100),Z1056,Z1056⟩,⟨Z1951,Z5574,Z1951,Z1951⟩,⟨Z2852,(R Z6810 u68 68),Z2852,Z2852⟩⟩,⟨⟨Z452,(R (R Z4429 u32 32) u96 96),Z7809,Z452⟩,⟨(R Z1230 u96 96),Z5142,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2119 121),(R Z5659 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3232 u64 64),Z6934,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z653,(R (R Z4787 u76 76) u100 100),Z653,Z653⟩,⟨(R u94 Z1479 94),Z5288,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2408,Z5796,Z2408,Z2408⟩,⟨Z3501,Z7122,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3738,Z7428,(R u1 Z36 1)⟩,⟨Z916,(R Z4902 u76 76),Z916,Z916⟩,⟨Z1788,(R Z5449 u100 100),Z1788,Z1788⟩,⟨(R Z2665 u123 123),(R Z6731 u68 68),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3978 u76 76),Z7618,(R u7 Z315 7)⟩,⟨(R Z1098 u30 30),Z5043,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1993 7),(R (R Z5600 u32 32) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2875,(R Z6848 u68 68),Z2875,Z2875⟩⟩,⟨⟨(R Z490 u76 76),Z4544,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 Z1279 121),Z5198,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2177 108),(R Z5682 u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3328,Z6986,Z3328,Z3328⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z4813 u32 32) u76 76) u96 96),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1566,(R (R Z5327 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2441,Z5839,Z2441,Z2441⟩,⟨Z3546,Z7173,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3782,Z7474,(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,Z4937,Z958,Z958⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5511 u32 32) u96 96),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2744,(R Z6753 u68 68),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z337 7),(R Z4022 u76 76),Z7673,(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),Z5080,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2033,(R (R Z5619 u32 32) u96 96),Z2033,Z2033⟩,⟨(R u57 Z2938 57),(R Z6875 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4746 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 Z1347 28),Z5229,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2226,(R Z5702 u100 100),Z2226,Z2226⟩,⟨Z3386,Z7045,Z3386,Z3386⟩⟩,⟨⟨Z780,(R (R (R Z4834 u32 32) u76 76) u96 96),Z780,Z780⟩,⟨Z1659,(R Z5353 u100 100),Z1659,Z1659⟩,⟨(R u108 Z2498 108),Z6031,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3594,Z7216,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z194,Z3825,Z7515,Z194⟩,⟨(R u28 Z984 28),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1919,Z5534,Z1919,Z1919⟩,⟨(R u62 Z2787 62),(R Z6785 u68 68),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4154,Z7722,(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R (R Z5119 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2072,(R (R Z5638 u32 32) u96 96),Z2072,Z2072⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6901,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z615,(R Z4769 u76 76),Z615,Z615⟩,⟨(R u28 Z1408 28),(R Z5252 u100 100),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R Z2320 u46 46),Z5747,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3446,Z7073,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z847 65),(R Z4855 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,Z5384,Z1712,Z1712⟩,⟨Z2556,Z6315,Z2556,Z2556⟩,⟨Z3649,Z7267,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,Z7371,(R u65 Z23 65)⟩,⟨Z899,(R Z4880 u76 76),Z899,Z899⟩,⟨(R Z1762 u100 100),(R (R Z5432 u32 32) u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2637 u52 52),Z6611,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z295,Z3877,Z7583,Z295⟩,⟨Z1072,Z5012,Z1072,Z1072⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R (R Z5587 u32 32) u96 96) u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2856,(R Z6815 u68 68),Z2856,Z2856⟩⟩,⟨⟨Z461,(R (R Z4441 u32 32) u96 96),Z7826,Z461⟩,⟨(R Z1234 u96 96),Z5157,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2126 121),(R Z5665 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),Z6940,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4794 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1487,Z5293,Z1487,Z1487⟩,⟨Z2415,Z5806,Z2415,Z2415⟩,⟨Z3510,Z7142,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3753,Z7455,(R u1 Z40 1)⟩,⟨Z928,(R Z4909 u100 100),Z928,Z928⟩,⟨Z1805,Z5458,Z1805,Z1805⟩,⟨(R u124 (R u116 Z2701 116) 124),(R Z6736 u68 68),(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩⟩,⟨⟨(R u71 Z319 71),(R Z3988 u76 76),Z7626,(R u71 Z319 71)⟩,⟨(R u94 Z1104 94),Z5053,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u71 Z2007 71),(R (R Z5605 u32 32) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2888,(R Z6853 u68 68),Z2888,Z2888⟩⟩,⟨⟨Z499,Z4712,Z499,Z499⟩,⟨(R u28 Z1290 28),Z5202,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2206,(R Z5687 u100 100),Z2206,Z2206⟩,⟨Z3353,Z7010,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),(R Z4818 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1577 u32 32),(R (R (R Z5340 u32 32) u96 96) u100 100),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2451 u79 79),Z5846,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3564,Z7193,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3787,Z7482,(R u71 (R u65 Z126 65) 71)⟩,⟨Z967,Z4945,Z967,Z967⟩,⟨Z1893,(R (R Z5515 u32 32) u96 96),Z1893,Z1893⟩,⟨Z2764,(R Z6758 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z341 7),(R Z4036 u76 76),Z7698,(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),(R (R Z5089 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,(R (R Z5624 u32 32) u96 96),Z2041,Z2041⟩,⟨(R u57 Z2943 57),Z6886,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4752 u76 76),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1359,(R (R Z5236 u32 32) u96 96),Z1359,Z1359⟩,⟨(R Z2241 u123 123),Z5711,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3412,Z7054,Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R (R Z4839 u76 76) u100 100),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨(R u1 Z1675 1),(R Z5358 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2512 57),Z6079,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3608,Z7227,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3829,Z7531,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 Z1000 116),(R (R Z4983 u32 32) u96 96),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1923,Z5543,Z1923,Z1923⟩,⟨Z2825,(R Z6790 u68 68),Z2825,Z2825⟩⟩,⟨⟨Z410,(R Z4208 u100 100),Z7771,Z410⟩,⟨Z1195,(R (R Z5123 u32 32) u96 96),Z1195,Z1195⟩,⟨(R Z2079 u100 100),(R (R Z5643 u32 32) u96 96),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3032 57),Z6909,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z624,(R Z4773 u76 76),Z624,Z624⟩,⟨(R (R (R u28 Z1420 28) u32 32) u60 60),Z5258,(R (R (R u28 Z1420 28) u32 32) u60 60),(R (R (R u28 Z1420 28) u32 32) u60 60)⟩,⟨Z2339,Z5775,Z2339,Z2339⟩,⟨Z3458,Z7077,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z854 65),(R Z4861 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,Z5389,Z1723,Z1723⟩,⟨(R Z2581 u52 52),Z6327,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3656,Z7293,Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41397 ok41397)
