import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s38305 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539307) (lf 7969903260431649685546) (lf 90117)) (node (lf 12819095707) (lf 7379535393577343860780) (lf 12819095707) (lf 12819095707)) (node (lf 7896134315035445444742) (lf 1130525561388253192) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805726941383) (lf 6494019600652427411464) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 900799099506311300) (lf 1117009264881107028) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 96218878664867) (lf 1117004865827602486) (lf 96218878664867) (lf 96218878664867)) (node (lf 5302214727) (lf 1130511268676403222) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 7010555458514021908492) (lf 811059) (lf 811059))) (node (node (lf 11879456905) (lf 900805695837372444) (lf 11879456905) (lf 11879456905)) (node (lf 16174686353) (lf 981894677043822664) (lf 16174686353) (lf 16174686353)) (node (lf 48934106488855) (lf 1130511269750145062) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 909808495569223700) (lf 3227907) (lf 3227907))) (node (node (lf 5973155849) (lf 112162668904506) (lf 5973155849) (lf 5973155849)) (node (lf 12819308705) (lf 119853881753690) (lf 12819308705) (lf 12819308705)) (node (lf 9224362949183415074970) (lf 1103492972668338246) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3506485) (lf 6789149501329412243482) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335429) (lf 3383707) (lf 882806689014251576) (lf 1335429)) (node (lf 6644097059) (lf 981879283881033772) (lf 6644097059) (lf 6644097059)) (node (lf 13490512069) (lf 1103486371706159116) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227529) (lf 882780300735184904) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 80999653353768227677749252) (lf 7114326027) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 126450951569462) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214409) (lf 1130500273828397082) (lf 13893214409) (lf 13893214409)) (node (lf 1859763) (lf 6051207677487115059220) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 85770363469852) (lf 14161240211) (lf 14161240211)) (node (lf 11363446580124630417428) (lf 954875279644983372) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 135804116066455) (lf 1130512369530224682) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178765) (lf 6272631657866327261206) (lf 3178765) (lf 3178765))) (node (node (lf 120407060603027) (lf 116561923440716) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235326147) (lf 125352782102624) (lf 15235326147) (lf 15235326147)) (node (lf 69825364451407) (lf 1103512765085892696) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178821) (lf 7453376406470775062560) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 12080021515) (lf 8191327254005001420868) (lf 2483101701)) (node (lf 125905692565667) (lf 900818887963639860) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 1103472078591655956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 6272559594774731063308) (lf 15906676941) (lf 15906676941))) (node (node (lf 385041) (lf 109961632350236) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 8855392020763685584954) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 1103486373048336416) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 6789122476433113088020) (lf 16577781975) (lf 16577781975))) (node (node (lf 810733704834072708) (lf 117659287601196) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730989123407855638) (lf 1117004866230616140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901719) (lf 1103503966308384816) (lf 8120901719) (lf 8120901719)) (node (lf 3162395) (lf 7969759134248457289750) (lf 3162395) (lf 3162395))) (node (node (lf 1279038238836817932) (lf 136353804124246) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111478853827) (lf 1080990362862747750) (lf 117111478853827) (lf 117111478853827)) (node (lf 1585320401457315872) (lf 5903624711100845686792) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490125) (lf 8781541981979301953572) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1105927) (lf 837764098019508268) (lf 999917871512141912) (lf 1105927)) (node (lf 10847144912193109417990) (lf 1116991671688233012) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 182524098150412) (lf 1103503964429336596) (lf 182524098150412) (lf 182524098150412)) (node (lf 132507192058031) (lf 7305586270103599759372) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433759) (lf 6862999529118679597084) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 1035930177333149754) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237843) (lf 1130504672546062372) (lf 121510599237843) (lf 121510599237843)) (node (lf 1941725) (lf 7969759133148945661972) (lf 1941725) (lf 1941725))) (node (node (lf 3825393685) (lf 131953475846196) (lf 3825393685) (lf 3825393685)) (node (lf 1126004372998078634) (lf 1117009264277127252) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136354006221012) (lf 1103500668712976446) (lf 136354006221012) (lf 136354006221012)) (node (lf 3162411) (lf 8191246163922941165590) (lf 3162411) (lf 3162411))) (node (node (lf 1302559) (lf 136354743648356) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 1103473177297993736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497435301) (lf 6789122469836043321352) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277151) (lf 8781478932684030279718) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286727) (lf 3309935) (lf 7969885249331675054128) (lf 286727)) (node (lf 14966841503) (lf 7822320301741961707564) (lf 14966841503) (lf 14966841503)) (node (lf 8486466157489704943750) (lf 1103463281961631756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720846534) (lf 7453313342881852227592) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1138699) (lf 117656804900950) (lf 1138699) (lf 1138699)) (node (lf 6862972516324592599178) (lf 117654187327542) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731143) (lf 1130522263792844822) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 7010591487311040937996) (lf 2056437) (lf 2056437))) (node (node (lf 1450129) (lf 954848891365916700) (lf 1450129) (lf 1450129)) (node (lf 3959857203) (lf 1117002666804510792) (lf 3959857203) (lf 3959857203)) (node (lf 103367511405016791359471638) (lf 1130522264866586662) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293443) (lf 999880488116797460) (lf 3293443) (lf 3293443))) (node (node (lf 50029725442067) (lf 12483117114) (lf 50029725442067) (lf 50029725442067)) (node (lf 12752191648) (lf 1026940570264436826) (lf 12752191648) (lf 12752191648)) (node (lf 14832853149) (lf 134703462809670) (lf 14832853149) (lf 14832853149)) (node (lf 3522871) (lf 7231952423892539605018) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335431) (lf 9060728843) (lf 8781541992974418231352) (lf 1335431)) (node (lf 15235063971) (lf 1080958476085887020) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125705) (lf 1130514566540247052) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282160193960349040712) (lf 8781541966586139164680) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 95118293082253) (lf 136347495694347) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 8456585270) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758963857) (lf 1130512368456482842) (lf 13758963857) (lf 13758963857)) (node (lf 2007269) (lf 7010438369321756573716) (lf 2007269) (lf 2007269))) (node (node (lf 3557007381) (lf 1035913683316555804) (lf 3557007381) (lf 3557007381)) (node (lf 101716973740181) (lf 981896877409255500) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076770979996205891734) (lf 134701583761450) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162383) (lf 7453223278585886048278) (lf 3162383) (lf 3162383))) (node (node (lf 120409073868947) (lf 126457528238156) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161633475) (lf 131948912394336) (lf 14161633475) (lf 14161633475)) (node (lf 105785658223678075989245982) (lf 1130534363252768862) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211591) (lf 7969903254934091546656) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 12483387450) (lf 7969903275824812474438) (lf 4630618117)) (node (lf 125905692565637) (lf 918833288486420532) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416455883) (lf 1103478675661520916) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 119857237147676) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 963872583295090746) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 1130512368859136032) (lf 14295916691) (lf 14295916691)) (node (lf 66527500640313) (lf 8191075026037589147668) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7822230220957683957892) (lf 126455380754476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524279136309) (lf 981901273442500692) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426865737) (lf 1130534360165761072) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293467) (lf 7010591492808599076886) (lf 3293467) (lf 3293467))) (node (node (lf 121506840682651) (lf 14630600794) (lf 121506840682651) (lf 121506840682651)) (node (lf 125908377182403) (lf 136347898544234) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 8191020976244990836744) (lf 7181492323) (lf 7181492323)) (node (lf 3473749) (lf 972867686445547556) (lf 3473749) (lf 3473749)))) (node (node (node (lf 581639) (lf 98965107228724) (lf 581639) (lf 581639)) (node (lf 1035923583015338118) (lf 9150666023434607001652) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980237) (lf 1130488178931875862) (lf 13758980237) (lf 13758980237)) (node (lf 131957436039342) (lf 7010456379322219577356) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1187857) (lf 810733703289798684) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 918844281589432392) (lf 1450033) (lf 1450033)) (node (lf 121510599237781) (lf 1103492970386636836) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523604031) (lf 8191183112428646236180) (lf 8523604031) (lf 8523604031))) (node (node (lf 5972959255) (lf 13422362678) (lf 5972959255) (lf 5972959255)) (node (lf 9224227823600260169882) (lf 981902374967394390) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1794139) (lf 134702925938750) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 8191264178321450680342) (lf 3309867) (lf 3309867))) (node (node (lf 6375612447) (lf 136354877866086) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 1130500272620437512) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 8191075019440519381000) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3514795) (lf 8191246172719034187814) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3424627) (lf 8781623053369664536624) (lf 548875)) (node (lf 53328528777233) (lf 918828890439909420) (lf 53328528777233) (lf 53328528777233)) (node (lf 40136939708425) (lf 1130488178260787212) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720617126) (lf 7231979435594699227144) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 614411) (lf 119856096428122) (lf 614411) (lf 614411)) (node (lf 837765199679471754) (lf 119853881704502) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1827023) (lf 137998776467478) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 7453376395475658784780) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 981870487116922908) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 1035937872572366920) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 1130534359494672422) (lf 135804653084887) (lf 135804653084887)) (node (lf 3416479) (lf 6272613643467817746454) (lf 3416479) (lf 3416479))) (node (node (lf 85231410240267290920763402) (lf 119860189937736) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 1080983764853407834) (lf 1597507) (lf 1597507)) (node (lf 995415378645057692) (lf 1103500669518282826) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3522875) (lf 8781541976481743814682) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 85770967105564) (lf 882809987549134910) (lf 1597579)) (node (lf 12013887651) (lf 94566456573996) (lf 12013887651) (lf 12013887651)) (node (lf 14564270217) (lf 134699570495500) (lf 14564270217) (lf 14564270217)) (node (lf 61030076604459) (lf 999873891047030792) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552835717) (lf 126452293746699) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 900822186498523194) (lf 130303739076749) (lf 130303739076749)) (node (lf 113263389507728) (lf 137999044902938) (lf 113263389507728) (lf 113263389507728)) (node (lf 8523800679) (lf 6125012668180596998164) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801187861) (lf 1080949680932519964) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296319124) (lf 1080976068271931468) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287348821) (lf 1130507971886301232) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293455) (lf 6789149499130388987926) (lf 3293455) (lf 3293455))) (node (node (lf 8043618171440365453450) (lf 14227865684) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 46734412128323) (lf 131949851967584) (lf 46734412128323) (lf 46734412128323)) (node (lf 1004422578034032798) (lf 5682227753418909384712) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3342663) (lf 765702103586127908) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074084997) (lf 1106016) (lf 972886378143219782) (lf 11074084997)) (node (lf 1026915284114751620) (lf 8043744285419708792884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982156300426) (lf 1103486372243030036) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826572574823) (lf 8191020978444014092300) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433745) (lf 10469851164) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 981886981804605498) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 1130525562998865952) (lf 14698569923) (lf 14698569923)) (node (lf 1121531563521802424) (lf 6789140490831622602772) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5838921751) (lf 12080037940) (lf 5838921751) (lf 5838921751)) (node (lf 16644513972) (lf 1080980466318442580) (lf 16644513972) (lf 16644513972)) (node (lf 6510288969) (lf 1130525564609478712) (lf 6510288969) (lf 6510288969)) (node (lf 3178789) (lf 7305766419586253045782) (lf 3178789) (lf 3178789))) (node (node (lf 121506840682645) (lf 15435874400) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111478853765) (lf 1103463281693196296) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007363) (lf 7010438362724686807048) (lf 15504007363) (lf 15504007363)) (node (lf 3408215) (lf 7969786164642314584102) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1630343) (lf 126452897726518) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 102261024309302) (lf 1400875) (lf 1400875)) (node (lf 15906480325) (lf 1130493676490096662) (lf 15906480325) (lf 15906480325)) (node (lf 62129856913457) (lf 7010483400919983849484) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214731785) (lf 85769020948508) (lf 2214731785) (lf 2214731785)) (node (lf 11216124826914795126800) (lf 9150539933640156676168) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002018649834406036) (lf 1130534359360454692) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1040497) (lf 7969876226739257507860) (lf 1040497) (lf 1040497))) (node (node (lf 2214764553) (lf 14630469686) (lf 2214764553) (lf 2214764553)) (node (lf 11732412989545260630046) (lf 1080981565830070358) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1558295504352788506) (lf 1130512371275055172) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211569) (lf 972859989864153110) (lf 3211569) (lf 3211569))) (node (node (lf 4228112407) (lf 136355548954736) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821732469624815622) (lf 1103489669972656136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029942616135) (lf 6789140484234552836104) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506533) (lf 8781650069469870669862) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 855785091249979448) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 963864884700430380) (lf 1335331) (lf 1335331)) (node (lf 57730333745221) (lf 1130494775330652172) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273498697) (lf 855758702970912776) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1663115) (lf 125353386082400) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 131948912312374) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 1130493676758532122) (lf 16040714443) (lf 16040714443)) (node (lf 2056419) (lf 972854492306014220) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 1026906483659112476) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 1117002667207360584) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 1130507971483648042) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211529) (lf 7305631311597431685142) (lf 3211529) (lf 3211529))) (node (node (lf 87421711769747) (lf 13422641224) (lf 87421711769747) (lf 87421711769747)) (node (lf 6644392003) (lf 1035953265466703968) (lf 6644392003) (lf 6644392003)) (node (lf 53332690001999) (lf 1130534361910591562) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277119) (lf 7969822190140798730272) (lf 3277119) (lf 3277119)))) (node (node (node (lf 7158066364012550996100) (lf 11543085067) (lf 7969885260326791331908) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 98964502659124) (lf 55528894341157) (lf 55528894341157)) (node (lf 50032947060803) (lf 1103464382010146836) (lf 50032947060803) (lf 50032947060803)) (node (lf 13355938164155175485482) (lf 5682263784414951669772) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7527046280383705464964) (lf 94568469331996) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062944631225090188) (lf 918836585679126586) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131955087179920) (lf 1130496975696117792) (lf 131955087179920) (lf 131955087179920)) (node (lf 7986798647) (lf 693635713455046676) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339626117) (lf 102266124582956) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638441930775) (lf 1026932873683042380) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769431) (lf 1130512369932877872) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277079) (lf 6494019608349008805910) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236557) (lf 14228111444) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 1080989263351119972) (lf 55531042086981) (lf 55531042086981)) (node (lf 1004422578034032798) (lf 6493884492663606050824) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3342667) (lf 882795693897973796) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221601413) (lf 1106046) (lf 1071965570348154950) (lf 13221601413)) (node (lf 1368103) (lf 981883683269722164) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1130512368053829652) (lf 42336231399437) (lf 42336231399437)) (node (lf 110620845065368920025317422) (lf 6051207673089068548108) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695883) (lf 8043555121041219354652) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 102263037886522) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522516036) (lf 1130494776941264932) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056429) (lf 6789149498030877360148) (lf 2056429) (lf 2056429))) (node (node (lf 117657878806662) (lf 119858847760436) (lf 117657878806662) (lf 117657878806662)) (node (lf 1414164371814629402) (lf 1026937271729553492) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136903762043081) (lf 1130511271360757822) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227943) (lf 7453367393773962166294) (lf 3227943) (lf 3227943))) (node (node (lf 990879889489084564) (lf 1032288) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907840311429) (lf 1103469878763061256) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139018789) (lf 675614717875765256) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359067) (lf 7453313359374526644262) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4899086345) (lf 102261024309259) (lf 4899086345) (lf 4899086345)) (node (lf 90067113590792198824411146) (lf 1117002666804314166) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793800333) (lf 1130500273559961622) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177905) (lf 738667311682322444) (lf 16175177905) (lf 16175177905))) (node (node (lf 10805715085) (lf 8043618171436002656284) (lf 10805715085) (lf 10805715085)) (node (lf 16174686383) (lf 9150548940839411433544) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 1103483074916057126) (lf 1761367) (lf 1761367)) (node (lf 925793) (lf 7969885233938512265236) (lf 925793) (lf 925793))) (node (node (lf 5972860937) (lf 868406) (lf 5972860937) (lf 5972860937)) (node (lf 12819325103) (lf 1035945570495938646) (lf 12819325103) (lf 12819325103)) (node (lf 122610245001371) (lf 1130525565414785092) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375413) (lf 6125039693076896153626) (lf 3375413) (lf 3375413))) (node (node (lf 10805829783) (lf 810742499382820908) (lf 10805829783) (lf 10805829783)) (node (lf 118211393151171) (lf 1130514566271811592) (lf 118211393151171) (lf 118211393151171)) (node (lf 61029808136231) (lf 7305658325498614562824) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359083) (lf 7969876238833885413418) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 155653) (lf 3162479) (lf 7969822198936891752496) (lf 155653)) (node (lf 14966579355) (lf 8043618180232095678508) (lf 14966579355) (lf 14966579355)) (node (lf 8486430125394151096454) (lf 134699302060040) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941351) (lf 7969759126551875895304) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 109960357789828) (lf 116557293273172) (lf 109960357789828) (lf 109960357789828)) (node (lf 102816082665643) (lf 112158642372662) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 1130512368188047382) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 7969786150348663422988) (lf 679987) (lf 679987))) (node (node (lf 1187977) (lf 918820092333621276) (lf 1187977) (lf 1187977)) (node (lf 1080961229026328720) (lf 981894678385999944) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232641372183) (lf 1130512369261789222) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 8191327227616722354196) (lf 3252619) (lf 3252619))) (node (node (lf 10330573028833030750228) (lf 119859250413626) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 12819243169) (lf 1080983764853325914) (lf 12819243169) (lf 12819243169)) (node (lf 9224371956382669815962) (lf 1130514570432561222) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522869) (lf 7969759136447480545306) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597573) (lf 3506559) (lf 7453376419664914595896) (lf 1597573)) (node (lf 11208532131) (lf 981879285223211052) (lf 11208532131) (lf 11208532131)) (node (lf 119310502125765) (lf 1130507969470382092) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500738633) (lf 7969885227341442498568) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000833945388945089052676) (lf 131950455947360) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 1080990361923141686) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174932173) (lf 1130504671874973722) (lf 16174932173) (lf 16174932173)) (node (lf 1728691) (lf 6272568606372032331796) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 1026906484061798428) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 963882476886474828) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798002144061571270) (lf 1130514568553513002) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195149) (lf 6493992586751244533782) (lf 3195149) (lf 3195149))) (node (node (lf 120409073885339) (lf 117661435084876) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624729795) (lf 1080990361923141728) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451359) (lf 1130534362850115672) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195205) (lf 8191246169420499304480) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 1105974) (lf 972885278631592004) (lf 4630585349)) (node (lf 125906229436579) (lf 9150485879449511854132) (lf 125906229436579) (lf 125906229436579)) (node (lf 99740291179273090748661770) (lf 1103473178103300116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676909) (lf 6493920523659648335884) (lf 15906676909) (lf 15906676909))) (node (node (lf 647185) (lf 112160655638556) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 9150539925943575281722) (lf 4228259887) (lf 4228259887)) (node (lf 14430150867) (lf 1130507970812559392) (lf 14430150867) (lf 14430150867)) (node (lf 136356019618006) (lf 7010483405318030360596) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 954848892909928580) (lf 119858310889516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104703966975552176150) (lf 963886874932985940) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287332425) (lf 1130525564072607792) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195163) (lf 7305703369191469744150) (lf 3195163) (lf 3195163))) (node (node (lf 1279039888305586188) (lf 14362329174) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907571876035) (lf 1117019159881777254) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859683) (lf 6789068426640514777096) (lf 1859683) (lf 1859683)) (node (lf 3539277) (lf 7969903257133114802212) (lf 3539277) (lf 3539277)))) (node (node (node (lf 73735) (lf 981879282806915079) (lf 1071975465952804952) (lf 73735)) (node (lf 88859811120685952352403462) (lf 98964503003188) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980293) (lf 1130525562193559572) (lf 13758980293) (lf 13758980293)) (node (lf 131957436235982) (lf 7453160222693544607756) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695903) (lf 7527082315773431414812) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 102263037968442) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530437) (lf 1130507971080994852) (lf 119311307530437) (lf 119311307530437)) (node (lf 137455329968348) (lf 7969786154746709934100) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 5972877333) (lf 136351522422836) (lf 5972877333) (lf 5972877333)) (node (lf 1126004372998078618) (lf 981902372954128470) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117012018962530504) (lf 1130522266477199422) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3195179) (lf 891795196571336726) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 15301853284) (lf 2214846491) (lf 2214846491)) (node (lf 8412670170696942895236) (lf 1130494775062216712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099008066820260036) (lf 7231844327605877866504) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3318163) (lf 7969849215037097885734) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3342703) (lf 8781541988576371720240) (lf 548871)) (node (lf 8191210140627843104918) (lf 8486403088396713525292) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 1130484879725854732) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846502) (lf 7969822176946659196936) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 106507) (lf 1035947770123173978) (lf 106507) (lf 106507)) (node (lf 783720904639398026) (lf 117656200593462) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449862223) (lf 1103503964563554326) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 7969822179145682452492) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 8043744272225569259548) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 109959619280968) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 1130525563401519142) (lf 119311441748167) (lf 119311441748167)) (node (lf 3318163) (lf 8781650059574266019860) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 12483280954) (lf 50031738724379) (lf 50031738724379)) (node (lf 12752126112) (lf 1035947768177016922) (lf 12752126112) (lf 12752126112)) (node (lf 14832804045) (lf 138001997692998) (lf 14832804045) (lf 14832804045)) (node (lf 3359035) (lf 7305739400187512029210) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 10469212167) (lf 8781623057767711047736) (lf 1597575)) (node (lf 11476983971) (lf 1116987273641721900) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 1103500665357533196) (lf 14564270277) (lf 14564270277)) (node (lf 13282196222757368004680) (lf 909801898499457032) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 112710479126669) (lf 9060728928) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 131949851967542) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174915729) (lf 1130514567479771162) (lf 16174915729) (lf 16174915729)) (node (lf 2007253) (lf 7969669061156398088212) (lf 2007253) (lf 2007253))) (node (node (lf 5704491029) (lf 1035913684658733084) (lf 5704491029) (lf 5704491029)) (node (lf 99517816152213) (lf 1026932871938179148) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 138000118644778) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211535) (lf 7969732112650693017622) (lf 3211535) (lf 3211535))) (node (node (lf 6862900449933387776138) (lf 13691240524) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235375299) (lf 136347495776352) (lf 15235375299) (lf 15235375299)) (node (lf 122610245099727) (lf 134706147213416) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227975) (lf 8781623044573571514400) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630814725) (lf 13422878792) (lf 8191264204709729747014) (lf 4630814725)) (node (lf 125906229436549) (lf 954862083492184116) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410282221763) (lf 1130500273425743892) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856929895) (lf 7305577262904345001996) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187979) (lf 10469769244) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 981886979791339578) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 1130514567882424352) (lf 14698602707) (lf 14698602707)) (node (lf 136905775325369) (lf 720657311219318804) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 954862087519248516) (lf 11543593004) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8120639543) (lf 981901275455766612) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 1130507972423172152) (lf 5973385289) (lf 5973385289)) (node (lf 3440925) (lf 7231952421693516349462) (lf 3440925) (lf 3440925))) (node (node (lf 86322065875085) (lf 131956025983066) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747322053) (lf 1117024657439916144) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504023779) (lf 666607518621007880) (lf 15504023779) (lf 15504023779)) (node (lf 3490133) (lf 8781623046772594769956) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122439) (lf 102258474139655) (lf 1122439) (lf 1122439)) (node (lf 126455045701766) (lf 1080962875072053300) (lf 126455045701766) (lf 126455045701766)) (node (lf 112713566560397) (lf 1103469879702585366) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080995317645164718) (lf 7305604284502109274124) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1140957193) (lf 837755296490635292) (lf 1140957193) (lf 1140957193)) (node (lf 1369121227842879504) (lf 918844283602698312) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 119311307415701) (lf 1130514568150859812) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438225983) (lf 7231979442191768993812) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3825393673) (lf 13690830902) (lf 3825393673) (lf 3825393673)) (node (lf 1564735) (lf 1026938369496318038) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 138001460822078) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457325) (lf 909809595080851478) (lf 3457325) (lf 3457325))) (node (node (lf 2080595991) (lf 15436071014) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 1130504670667014152) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820014244) (lf 720650714149552136) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3375461) (lf 909818391173873702) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286739) (lf 3473779) (lf 7305766438277950718008) (lf 286739)) (node (lf 10805829789) (lf 954857685445673004) (lf 10805829789) (lf 10805829789)) (node (lf 57730333745223) (lf 1130491476795719692) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870067985174806694) (lf 7305766411889671651336) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155211) (lf 119855223881735) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 119855223881782) (lf 1417261) (lf 1417261)) (node (lf 1958095) (lf 1103512760656707606) (lf 1958095) (lf 1958095)) (node (lf 2023651) (lf 7969885229540465754124) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 8486484144393913319452) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 1035937873914544200) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 1103478677137915946) (lf 122610110881943) (lf 122610110881943)) (node (lf 3547567) (lf 6493974572352735019030) (lf 3547567) (lf 3547567))) (node (node (lf 85232590831888008332066826) (lf 13422559304) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 119855224012890) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 1130522267282505802) (lf 1826911) (lf 1826911)) (node (lf 3162431) (lf 738678306798600224) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335443) (lf 954848891969896476) (lf 7453376422963449479230) (lf 1335443)) (node (lf 15235113123) (lf 1080958477025542188) (lf 15235113123) (lf 15235113123)) (node (lf 972888033719779464) (lf 137998105378828) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1630363545429098570) (lf 8781650052977196253192) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112711552966797) (lf 131950456062064) (lf 112711552966797) (lf 112711552966797)) (node (lf 792728653582860428) (lf 900822187169611834) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080977173958426768) (lf 1130534358689366042) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 8523800663) (lf 7010456383720266088468) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516339626131) (lf 1116978477951549468) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098977826827436180) (lf 1117004865827766348) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106603593) (lf 1103489672657010736) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326223) (lf 7010510428015306260502) (lf 3326223) (lf 3326223))) (node (node (lf 8043618172539877081226) (lf 125358553464916) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 46734412161093) (lf 136347898544224) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610177982622) (lf 5903588682303826657288) (lf 122610177982622) (lf 122610177982622)) (node (lf 3162443) (lf 7969786163542802956324) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221568645) (lf 786443) (lf 8781623065464292442182) (lf 13221568645)) (node (lf 1026919682161262724) (lf 963869282746941492) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 981896882577490058) (lf 1130507970007253012) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826438324327) (lf 666609717644263436) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695889) (lf 10470015004) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 1035930175722487866) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 134700912672800) (lf 14698569875) (lf 14698569875)) (node (lf 136905573990584) (lf 7969732111551181389844) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 84023517546408279781031942) (lf 112162266251316) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 1117009263874277460) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 134702523285560) (lf 8120967257) (lf 8120967257)) (node (lf 3195173) (lf 7969849206241004863510) (lf 3195173) (lf 3195173))) (node (node (lf 121506840682637) (lf 868448) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907571875973) (lf 1130484879457419272) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007331) (lf 7305586267904576503816) (lf 15504007331) (lf 15504007331)) (node (lf 3424599) (lf 7010591501604692099110) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122313) (lf 9060728886) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 1035930175722176566) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758931085) (lf 1130494776001740822) (lf 13758931085) (lf 13758931085)) (node (lf 7584210993) (lf 7305631306099873546252) (lf 7584210993) (lf 7584210993))) (node (node (lf 3288473609) (lf 85770363125788) (lf 3288473609) (lf 3288473609)) (node (lf 1369155862660497424) (lf 954873080621727816) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9002984002601856041108) (lf 1130496976098770982) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1040481) (lf 8191237155624174780436) (lf 1040481) (lf 1040481))) (node (node (lf 3825475605) (lf 786486) (lf 3825475605) (lf 3825475605)) (node (lf 11732696719070832476190) (lf 1117010363385905238) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122610379350219) (lf 1130514570298343492) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244337) (lf 8781623039076013375510) (lf 3244337) (lf 3244337))) (node (node (lf 6375596055) (lf 16107159664) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 1130511267736879112) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029942616103) (lf 738665112659066888) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539301) (lf 7969786166841337839658) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 8781505964177399201848) (lf 1106053)) (node (lf 2617548835) (lf 963864886713696300) (lf 2617548835) (lf 2617548835)) (node (lf 48933166948361) (lf 1130496974353940492) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642343) (lf 7305793433487435923464) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1155085) (lf 125351037239307) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 136347495694390) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 1130494776270176282) (lf 14966972615) (lf 14966972615)) (node (lf 2056403) (lf 8781623033578455236620) (lf 2056403) (lf 2056403))) (node (node (lf 12013723795) (lf 85769021292572) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 8043735291414593568844) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976631495) (lf 1103489672254357546) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227913) (lf 7969714098252183502870) (lf 3227913) (lf 3227913))) (node (node (lf 102815008792731) (lf 131954818023496) (lf 102815008792731) (lf 102815008792731)) (node (lf 13356277955) (lf 125351439925344) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701911) (lf 1103503968992739416) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309887) (lf 8191183119025716002848) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1089541) (lf 11543863340) (lf 891820485338775620) (lf 1089541)) (node (lf 10773132750418740527108) (lf 7822257255745224917044) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979623499) (lf 1130485979774369812) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177957) (lf 5903624713299868942348) (lf 16175177957) (lf 16175177957))) (node (node (lf 7527046286980976582794) (lf 98966515908636) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693858444) (lf 918836587021303866) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 1103478676466827296) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 8781343814799604269076) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670533) (lf 109962706092076) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772698647) (lf 9150621000632472748108) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288983) (lf 1130514568956166192) (lf 6510288983) (lf 6510288983)) (node (lf 3293463) (lf 6789167513528898502678) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 119861129461846) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 1117018060370149476) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338137) (lf 7969624018563054534664) (lf 6510338137) (lf 6510338137)) (node (lf 3375437) (lf 7453376408669798318116) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074183301) (lf 1032203) (lf 8191327257303536304202) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 1026919677798645812) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 182524098199620) (lf 1130514567077117972) (lf 182524098199620) (lf 182524098199620)) (node (lf 110621361578709332567638062) (lf 6272568601973985820684) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1302663) (lf 774704904257503260) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 8486529196882861523002) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522515988) (lf 1130496975964553252) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056413) (lf 7969741118750436147220) (lf 2056413) (lf 2056413))) (node (node (lf 117658348609670) (lf 12080382004) (lf 117658348609670) (lf 117658348609670)) (node (lf 1414162721943142426) (lf 116556689129556) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136903762026697) (lf 1103490773108179006) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260711) (lf 7969876227838769135638) (lf 3260711) (lf 3260711))) (node (node (lf 990879889489084556) (lf 126459138850916) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377182341) (lf 1130491476527284232) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603338648727339076) (lf 5903651732698609958920) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3440987) (lf 7969822193439333613606) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740205138888510980100) (lf 1035930177937129530) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 109959619084342) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 1103483073842315286) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507124990128) (lf 6789149493632830849036) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11879456909) (lf 837755299711893532) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 963880279876485192) (lf 11879686289) (lf 11879686289)) (node (lf 48934106587207) (lf 1130504672680280102) (lf 48934106587207) (lf 48934106587207)) (node (lf 3187075) (lf 8191246162823429537812) (lf 3187075) (lf 3187075))) (node (node (lf 3825475593) (lf 16643981366) (lf 3825475593) (lf 3825475593)) (node (lf 12819325087) (lf 117656200757334) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675210) (lf 134703328591940) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391797) (lf 7010483408616565243930) (lf 3391797) (lf 3391797))) (node (node (lf 12819112095) (lf 981879282806997036) (lf 12819112095) (lf 12819112095)) (node (lf 127007486173379) (lf 1103500665089097736) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143526599) (lf 8191102041038283653128) (lf 131407143526599) (lf 131407143526599)) (node (lf 3441003) (lf 7453376411968333201450) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 286725) (lf 3244399) (lf 7969849220534656024624) (lf 286725)) (node (lf 12819095703) (lf 837764095804915756) (lf 12819095703) (lf 12819095703)) (node (lf 8486466154191170060422) (lf 137997836943368) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 7969786148149640167432) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 109960827576454) (lf 117656804655190) (lf 109960827576454) (lf 109960827576454)) (node (lf 102815948431523) (lf 116554675683382) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 1130514567211335702) (lf 7449731147) (lf 7449731147)) (node (lf 1666396739890462770) (lf 8191147079233580695564) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879587985) (lf 918820094346887196) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 1026930672914923592) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1130514568285077542) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260675) (lf 972858890352525332) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 12483035194) (lf 1269787) (lf 1269787)) (node (lf 12416589985) (lf 1117012562409160794) (lf 12416589985) (lf 12416589985)) (node (lf 14832853205) (lf 1103500669249847366) (lf 14832853205) (lf 14832853205)) (node (lf 3359031) (lf 7969786158045244817434) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1138823) (lf 3539327) (lf 8191246182614638837816) (lf 1138823)) (node (lf 11476967587) (lf 1026915279752134700) (lf 11476967587) (lf 11476967587)) (node (lf 14564270279) (lf 1103490769752735756) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642313) (lf 8191246156226359771144) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000834017446539126980612) (lf 131950724382816) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 126452293746742) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174932169) (lf 1130507970409906202) (lf 16174932169) (lf 16174932169)) (node (lf 9224480056518695862450) (lf 6493929535256949604372) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1220629) (lf 8855464061865049227292) (lf 1220629) (lf 1220629)) (node (lf 1387139475112755220) (lf 963882478899740748) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 8191327264458147414166) (lf 1130522265135022122) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244301) (lf 6789140491931134230550) (lf 3244301) (lf 3244301))) (node (node (lf 102815008776339) (lf 13690994764) (lf 102815008776339) (lf 102815008776339)) (node (lf 14161600707) (lf 1117019159478976608) (lf 14161600707) (lf 14161600707)) (node (lf 69825364418639) (lf 134705073422430) (lf 69825364418639) (lf 69825364418639)) (node (lf 3342661) (lf 891800694129475616) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 442379) (lf 8781623064364780814404) (lf 1409392645)) (node (lf 99517413499013) (lf 900818889976905780) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291233317385855918090) (lf 1130494775867523092) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906480301) (lf 6789068428839538032652) (lf 15906480301) (lf 15906480301))) (node (node (lf 647199) (lf 116558702215196) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 954865384040333370) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 1103489671583268896) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 7305631310497920057364) (lf 2039929) (lf 2039929))) (node (node (lf 954862087519248530) (lf 11543511084) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1515577) (lf 9150548947436481200212) (lf 1515577) (lf 1515577)) (node (lf 66526963769429) (lf 134701986414640) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244315) (lf 7453277321781414592534) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397525) (lf 14630518874) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111747289283) (lf 1117024657037197418) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 7010429355525432049672) (lf 6913040483) (lf 6913040483)) (node (lf 3375445) (lf 8191264186018032074788) (lf 3375445) (lf 3375445)))) (node (node (node (lf 188423) (lf 954862086109429812) (lf 1071978764487688286) (lf 188423)) (node (lf 127005338427555) (lf 1026919679543509044) (lf 127005338427555) (lf 127005338427555)) (node (lf 14832738507) (lf 1103512760522489876) (lf 14832738507) (lf 14832738507)) (node (lf 131957436235950) (lf 7969669056758351577100) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1695919) (lf 810733701276532764) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 1080966173606936634) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530389) (lf 1103489671851704356) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523735135) (lf 7010591491709087449108) (lf 8523735135) (lf 8523735135))) (node (node (lf 2214780937) (lf 12080627764) (lf 2214780937) (lf 2214780937)) (node (lf 1126004372998013082) (lf 8412697199984778100822) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136354006221000) (lf 1103503967247908926) (lf 136354006221000) (lf 136354006221000)) (node (lf 3244331) (lf 8781541974282720559126) (lf 3244331) (lf 3244331))) (node (node (lf 2214846487) (lf 15435907174) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172895966150788) (lf 1130496974085505032) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820260004) (lf 7305631303900850290696) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375457) (lf 8191210143922015158310) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 7969903263730184568880) (lf 155659)) (node (lf 1318945) (lf 9150485875051465343020) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 1103464381473275916) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071983720075411622) (lf 8191183105831576469512) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 221195) (lf 1035947770391609434) (lf 221195) (lf 221195)) (node (lf 837765199746654346) (lf 119853210615862) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1695947) (lf 1130525562327777302) (lf 1695947) (lf 1695947)) (node (lf 2007251) (lf 7969849200743446724620) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 963856088607408156) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 9150611991234194735176) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 134701315325990) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326211) (lf 7969687076654419230742) (lf 3326211) (lf 3326211))) (node (node (lf 50031738740763) (lf 112163608428616) (lf 50031738740763) (lf 50031738740763)) (node (lf 104465954111648) (lf 8855473103149164445786) (lf 104465954111648) (lf 104465954111648)) (node (lf 14832803997) (lf 1103512763877933126) (lf 14832803997) (lf 14832803997)) (node (lf 3391803) (lf 882790196339834906) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 10469212171) (lf 1071957873766760504) (lf 1204363)) (node (lf 12013854883) (lf 94566456492076) (lf 12013854883) (lf 12013854883)) (node (lf 13490495625) (lf 1103503963892465676) (lf 13490495625) (lf 13490495625)) (node (lf 13282196226605860044872) (lf 8191327221019652587528) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 112711552868493) (lf 9329164384) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577765) (lf 136347898544182) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174882961) (lf 1130522264061280282) (lf 16174882961) (lf 16174882961)) (node (lf 2007221) (lf 8191029990041315360788) (lf 2007221) (lf 2007221))) (node (node (lf 3556941829) (lf 1116978477548781596) (lf 3556941829) (lf 3556941829)) (node (lf 101716973625493) (lf 1035940071327137868) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 1130534359763107882) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244303) (lf 8191093041535610290198) (lf 3244303) (lf 3244303))) (node (node (lf 8043492070650799079562) (lf 117661971955796) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8338874188302428700867) (lf 8456585312) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245099679) (lf 138004682096744) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260743) (lf 6789149506826970382372) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9463472261) (lf 14228185172) (lf 909835983359918150) (lf 9463472261)) (node (lf 810742502000967812) (lf 9150539922645040398388) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8043708269824413548682) (lf 1103483073708097556) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574827) (lf 7453151215494289850380) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187975) (lf 125354795368476) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 8486484160886587736122) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 1103500666699710496) (lf 14430134467) (lf 14430134467)) (node (lf 136905708437720) (lf 6272631656766815633428) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1237015) (lf 136350985551916) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 1026937269984690260) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 1103489673193881656) (lf 8120901717) (lf 8120901717)) (node (lf 3473693) (lf 7969822184643240591382) (lf 3473693) (lf 3473693))) (node (node (lf 121506572230805) (lf 14630764634) (lf 121506572230805) (lf 121506572230805)) (node (lf 125907840344261) (lf 1103458883646619656) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789635) (lf 5903633718300100444168) (lf 15369789635) (lf 15369789635)) (node (lf 3539285) (lf 6789167522324991524902) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1237127) (lf 102263909990454) (lf 1237127) (lf 1237127)) (node (lf 126455515504774) (lf 1116991672091082804) (lf 126455515504774) (lf 126455515504774)) (node (lf 121509793849485) (lf 1130491477466808342) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407076245678) (lf 7969687071156861091852) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 2214731789) (lf 981870486713974812) (lf 2214731789) (lf 2214731789)) (node (lf 1369155862660497452) (lf 7896161336625625464904) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 121510330671253) (lf 1103500666968145956) (lf 121510330671253) (lf 121510330671253)) (node (lf 14093884494345342271550) (lf 7969849205141493235732) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 5972877321) (lf 14227767350) (lf 5972877321) (lf 5972877321)) (node (lf 69823216705591) (lf 1035945568885276758) (lf 69823216705591) (lf 69823216705591)) (node (lf 1558297154224275530) (lf 1130534361105285182) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522861) (lf 8781559988681230073878) (lf 3522861) (lf 3522861))) (node (node (lf 4228112411) (lf 16107044970) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 1103486371437723656) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 6272631650169745866760) (lf 1892455) (lf 1892455)) (node (lf 3424613) (lf 8781559997477323096102) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548883) (lf 3506547) (lf 7969849224932702535736) (lf 548883)) (node (lf 10805813393) (lf 9150539918246993887276) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964745) (lf 1130493675819008012) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454243941) (lf 7969849198544423469064) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1269899) (lf 119855828156506) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 125351037239350) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 1130534358420930582) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 8781541968785162420236) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 981870487788011548) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 109959619362888) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 1130500274902138922) (lf 135804250415303) (lf 135804250415303)) (node (lf 3383707) (lf 6789122477532624715798) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957989897477251082) (lf 125357748158536) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 1080983765792981082) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034775) (lf 1130525565817438282) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211583) (lf 6789149504627947126816) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597587) (lf 11543085063) (lf 891817186803892286) (lf 1597587)) (node (lf 8338730055520019054755) (lf 1116987274044571692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 1103512759985618956) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098538) (lf 1071931485487693832) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 6346382602072256233604) (lf 136348502573176) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693907620) (lf 900822188511789114) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131955221430416) (lf 1130493677161185312) (lf 131955221430416) (lf 131955221430416)) (node (lf 8523800631) (lf 7305604288900155785236) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108525670547) (lf 98967589650476) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098979476296204436) (lf 112158642536524) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526426882133) (lf 1130511270421233712) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211543) (lf 7969741119849947774998) (lf 3211543) (lf 3211543))) (node (node (lf 1286173) (lf 126458065109076) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 1035953265735155812) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610177917086) (lf 6051162634893771505672) (lf 122610177917086) (lf 122610177917086)) (node (lf 3195211) (lf 792723701350400036) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000375941) (lf 1138784) (lf 999907975907491910) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 963869284760207412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 981897982089117834) (lf 1103489670777962516) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030076833871) (lf 8781316788803793485836) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1302667) (lf 7379472334386467536924) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 1080966172667281466) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 137999447556128) (lf 1744981) (lf 1744981)) (node (lf 2056411) (lf 8191093040436098662420) (lf 2056411) (lf 2056411))) (node (node (lf 86871553228934) (lf 116560312827956) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638576050203) (lf 116556689047636) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901705) (lf 1130534360702631992) (lf 8120901705) (lf 8120901705)) (node (lf 3162407) (lf 8191210135125922136086) (lf 3162407) (lf 3162407))) (node (node (lf 121506572181645) (lf 16107044960) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377247941) (lf 1130485978969063432) (lf 125908377247941) (lf 125908377247941)) (node (lf 1035953273856082082) (lf 7969669054559328321544) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490135) (lf 7231952430489609371686) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1140924421) (lf 981886982408585274) (lf 1140924421) (lf 1140924421)) (node (lf 32438747488291) (lf 102261695397942) (lf 32438747488291) (lf 32438747488291)) (node (lf 14832738445) (lf 1103475377260806166) (lf 14832738445) (lf 14832738445)) (node (lf 16175194349) (lf 7969714092754625363980) (lf 16175194349) (lf 16175194349))) (node (node (lf 3288604689) (lf 7379535384781250838556) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 8043744296414825070664) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 1103478676869480486) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 991345) (lf 8781532965983954173972) (lf 991345) (lf 991345))) (node (node (lf 5972959253) (lf 15301640246) (lf 5972959253) (lf 5972959253)) (node (lf 11732696719070564040734) (lf 117656200675414) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 121510733439179) (lf 1103500669115629636) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260721) (lf 999881587628425238) (lf 3260721) (lf 3260721))) (node (node (lf 6375858207) (lf 16644030584) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 1103490769484300296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 6789149491433807593480) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309929) (lf 792726999885283370) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 7453367412465659838520) (lf 1138821)) (node (lf 2885984291) (lf 981879283209945132) (lf 2885984291) (lf 2885984291)) (node (lf 57729259970569) (lf 1103478675124649996) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 7969876220142187741192) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 24740152582149) (lf 126452897726560) (lf 24740152582149) (lf 24740152582149)) (node (lf 1351104630041640972) (lf 8456503350) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714439) (lf 1130496975293464602) (lf 16040714439) (lf 16040714439)) (node (lf 2056371) (lf 5682272796012252938260) (lf 2056371) (lf 2056371))) (node (node (lf 14161207443) (lf 1080949679992864796) (lf 14161207443) (lf 14161207443)) (node (lf 1387139475112869924) (lf 954875277631717452) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 118211661586583) (lf 1130511270018580522) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 8191075027137100775446) (lf 3293449) (lf 3293449))) (node (node (lf 120407194837147) (lf 136352864600136) (lf 120407194837147) (lf 120407194837147)) (node (lf 13624713411) (lf 1080989262411497568) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701903) (lf 1130525566756962392) (lf 69825498701903) (lf 69825498701903)) (node (lf 3350935) (lf 7305793446681575456800) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 12080021511) (lf 8781541999571487998020) (lf 872488965)) (node (lf 10773348923200854310916) (lf 837768493180338228) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 1130488178797658132) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177933) (lf 6051198665889813790732) (lf 16175177933) (lf 16175177933))) (node (node (lf 7527046286980775231620) (lf 10469425180) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 8043735281518988918842) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1130500274231050272) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 6051252713483388846100) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136348821) (lf 112161729380396) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 112158642618444) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 1103500667773452336) (lf 66526426882121) (lf 66526426882121)) (node (lf 3408153) (lf 7305676347593705472022) (lf 3408153) (lf 3408153))) (node (node (lf 18143888187405) (lf 14362083414) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681079912863791333380) (lf 1117019159479009382) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018337) (lf 5534689829625983565832) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440973) (lf 7969885242734605287460) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221666949) (lf 1138814) (lf 8781623067663315697738) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 98963160825908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 182524098199564) (lf 1103500665894404116) (lf 182524098199564) (lf 182524098199564)) (node (lf 110621361578709332299202606) (lf 6493929530858903093260) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1433735) (lf 9150359765465805717532) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 1026922978078392378) (lf 12819226795) (lf 12819226795)) (node (lf 1531270608053633044) (lf 1130500274499485732) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007277) (lf 8191102047635353419796) (lf 2007277) (lf 2007277))) (node (node (lf 2214780949) (lf 125356405981236) (lf 2214780949) (lf 2214780949)) (node (lf 105015911276715) (lf 9150666041026793046100) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117012018962530504) (lf 1130512370872401982) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3309863) (lf 7453376400973216923670) (lf 3309863) (lf 3309863))) (node (node (lf 990878240020267148) (lf 15301689444) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172896167502018) (lf 1103472077786349576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1603338648727339044) (lf 6789095448238279049224) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3473755) (lf 8191183122324250886182) (lf 3473755) (lf 3473755)))) (node (node (node (lf 79174032212100) (lf 102263641948218) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884532267570048622602) (lf 112156629106742) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854107422429315212) (lf 1130504671606538262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 7969759128750899150860) (lf 974947) (lf 974947))) (node (node (lf 1187981) (lf 900805694495195164) (lf 1187981) (lf 1187981)) (node (lf 16174686381) (lf 981894676372734024) (lf 16174686381) (lf 16174686381)) (node (lf 52232775721031) (lf 1130507971215212582) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 891794097059708948) (lf 3195139) (lf 3195139))) (node (node (lf 5972959241) (lf 1032246) (lf 5972959241) (lf 5972959241)) (node (lf 105015844126878) (lf 1080981566769725526) (lf 105015844126878) (lf 105015844126878)) (node (lf 9224371956933029675162) (lf 138001863475268) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3424565) (lf 7305631313796454940698) (lf 3424565) (lf 3424565))) (node (node (lf 14966595743) (lf 94564442882092) (lf 14966595743) (lf 14966595743)) (node (lf 127008023044291) (lf 1130522262853320712) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526567) (lf 747672311913824264) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457387) (lf 7969885246033140170794) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 7453376415266868084784) (lf 548869)) (node (lf 14966579351) (lf 837764097147093036) (lf 14966579351) (lf 14966579351)) (node (lf 8486466157489772093574) (lf 1130534357481406472) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805189808295) (lf 7010591485112017682440) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 109960827576452) (lf 1035945568885194763) (lf 109960827576452) (lf 109960827576452)) (node (lf 102816082649251) (lf 116556688949302) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989319) (lf 1103500666028621846) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 792710507210866700) (lf 2023669) (lf 2023669))) (node (node (lf 1319057) (lf 954848889352650780) (lf 1319057) (lf 1319057)) (node (lf 3691421747) (lf 1080973869248675912) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 1103500667102363686) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3285391) (lf 8781623037976501747732) (lf 3285391) (lf 3285391))) (node (node (lf 50029859676187) (lf 126456320278586) (lf 50029859676187) (lf 50029859676187)) (node (lf 12752191664) (lf 119855223930970) (lf 12752191664) (lf 12752191664)) (node (lf 14832853197) (lf 1130525565549002822) (lf 14832853197) (lf 14832853197)) (node (lf 3408183) (lf 7010591495007622332442) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204359) (lf 9060483083) (lf 891813888269008952) (lf 1204359)) (node (lf 12013838499) (lf 94565114314796) (lf 12013838499) (lf 12013838499)) (node (lf 13490512009) (lf 1130512367516958732) (lf 13490512009) (lf 13490512009)) (node (lf 108807751488355205487820872) (lf 891787499989942280) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 81000834017453136398098442) (lf 136348502524000) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739125925) (lf 131948912394294) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174915785) (lf 1130511268944838682) (lf 16174915785) (lf 16174915785)) (node (lf 2040053) (lf 6789077440436839301140) (lf 2040053) (lf 2040053))) (node (node (lf 3556941843) (lf 1026906485403975708) (lf 3556941843) (lf 3556941843)) (node (lf 101716973740197) (lf 981896875395989580) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 1130525563669954602) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293453) (lf 7305649325995941199894) (lf 3293453) (lf 3293453))) (node (node (lf 120409073901723) (lf 125358016593996) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235342531) (lf 126452293746784) (lf 15235342531) (lf 15235342531)) (node (lf 105785658228184424664121374) (lf 138003608305758) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162439) (lf 8781541979780278698016) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 12483354682) (lf 999906876395864132) (lf 2483134469)) (node (lf 125906229502117) (lf 918833286473154612) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385788735498) (lf 1130496974890811412) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080994217999302828) (lf 7010429357724455305228) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 647215) (lf 117658213859356) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 8043744288718243676218) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 1130511269347491872) (lf 14295916739) (lf 14295916739)) (node (lf 8121032793) (lf 7969714097152671875092) (lf 8121032793) (lf 8121032793))) (node (node (lf 954862087049461892) (lf 125355869110316) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825655861) (lf 963886876946251860) (lf 3825655861) (lf 3825655861)) (node (lf 6510288981) (lf 138000521297968) (lf 6510288981) (lf 6510288981)) (node (lf 3277083) (lf 7969786155846221561878) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397517) (lf 126458467762266) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311491) (lf 131949851967594) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181475939) (lf 7969660047360073564168) (lf 7181475939) (lf 7181475939)) (node (lf 3424597) (lf 8191327236412815376420) (lf 3424597) (lf 3424597)))) (node (node (node (lf 319495) (lf 1116991672695062580) (lf 319495) (lf 319495)) (node (lf 95668720124038) (lf 98964503085108) (lf 95668720124038) (lf 95668720124038)) (node (lf 15906480331) (lf 1130534358286712852) (lf 15906480331) (lf 15906480331)) (node (lf 1080995317645164718) (lf 6125012663782550487052) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7600842271574581133446) (lf 8486313007608072929308) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8781505959783715651750) (lf 1116994970625966138) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510599237829) (lf 1130512369127571492) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523735103) (lf 7969822183543728963604) (lf 8523735103) (lf 8523735103))) (node (node (lf 3825475607) (lf 12482723894) (lf 3825475607) (lf 3825475607)) (node (lf 1126002723126591642) (lf 981902373625217110) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136354006204616) (lf 1130525565012131902) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260715) (lf 7969903249436533407766) (lf 3260715) (lf 3260715))) (node (node (lf 4228128799) (lf 131956831289446) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172896167501956) (lf 1103478674856214536) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1099004218327990436) (lf 7969714090555602108424) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440993) (lf 7453376409769309945894) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286731) (lf 3359091) (lf 972874283515314224) (lf 286731)) (node (lf 6509830173) (lf 918828888426643500) (lf 6509830173) (lf 6509830173)) (node (lf 57729259987013) (lf 1130485979237498892) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108012517094375590) (lf 828737105206640648) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 352267) (lf 119853881704455) (lf 352267) (lf 352267)) (node (lf 837764100167843978) (lf 1035947767908483126) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1695943) (lf 134700241584150) (lf 1695943) (lf 1695943)) (node (lf 2007219) (lf 8191237151226128269324) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 963856090620674076) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 1026930674659786824) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 137999850209318) (lf 122610110881991) (lf 122610110881991)) (node (lf 3350935) (lf 6125039690877872898070) (lf 3350935) (lf 3350935))) (node (node (lf 50031738707987) (lf 116561655005256) (lf 50031738707987) (lf 50031738707987)) (node (lf 12349472928) (lf 1035947769519194202) (lf 12349472928) (lf 12349472928)) (node (lf 14832738461) (lf 1130534361642156102) (lf 14832738461) (lf 14832738461)) (node (lf 3473723) (lf 7453376403172240179226) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335435) (lf 810733703893778460) (lf 7305793463174249873470) (lf 1335435)) (node (lf 15235080355) (lf 1026915281496997932) (lf 15235080355) (lf 15235080355)) (node (lf 119310502109321) (lf 1130525561656688652) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282196226605860028488) (lf 972852293282758664) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 95118293049477) (lf 126452897923174) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 8043681238323460374586) (lf 130304007577741) (lf 130304007577741)) (node (lf 131955221430472) (lf 1130525562596212762) (lf 131955221430472) (lf 131955221430472)) (node (lf 8121147447) (lf 675621314945531924) (lf 8121147447) (lf 8121147447))) (node (node (lf 5704687637) (lf 85770363551772) (lf 5704687637) (lf 5704687637)) (node (lf 1098979476296319140) (lf 112157300359244) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777753) (lf 1103486374122078256) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 738672809240461334) (lf 3260687) (lf 3260687))) (node (node (lf 8043618172539944263818) (lf 119860995244116) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1613893) (lf 1117024657037197408) (lf 1613893) (lf 1613893)) (node (lf 122610177982670) (lf 5460866824533992112136) (lf 122610177982670) (lf 122610177982670)) (node (lf 3293511) (lf 7969759141945038684196) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000343173) (lf 14362402902) (lf 8781560015069509140550) (lf 10000343173)) (node (lf 1026919682631049378) (lf 954862085505450036) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 927853687049044106) (lf 1130504671472320532) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856929871) (lf 7969660049559096819724) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302673) (lf 126454307012636) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 981886980462428218) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 1130522264463933472) (lf 14430134419) (lf 14430134419)) (node (lf 136905708437688) (lf 6493992585651732906004) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5838725143) (lf 11543756844) (lf 5838725143) (lf 5838725143)) (node (lf 16711622837) (lf 116555346870356) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769417) (lf 1103500668310323256) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522845) (lf 8191183113528157863958) (lf 3522845) (lf 3522845))) (node (node (lf 88521223348365) (lf 15301640288) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377215173) (lf 1130480481410842632) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789603) (lf 6789077433839769534472) (lf 15369789603) (lf 15369789603)) (node (lf 3359063) (lf 6789194543922755797030) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1368199) (lf 9060483126) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 981886979388424246) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832738501) (lf 1103472078725873686) (lf 14832738501) (lf 14832738501)) (node (lf 1974385) (lf 6125039685380314759180) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 1035913683047727132) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 954873078608461896) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002018649834406084) (lf 1130525563267301412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1040505) (lf 8191210134026410508308) (lf 1040505) (lf 1040505))) (node (node (lf 5973155863) (lf 14362001462) (lf 5973155863) (lf 5973155863)) (node (lf 69823216705567) (lf 117654858498134) (lf 69823216705567) (lf 69823216705567)) (node (lf 1558297154224275482) (lf 1103490773510832196) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178801) (lf 8191327228716233981974) (lf 3178801) (lf 3178801))) (node (node (lf 6375596059) (lf 1032298) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 1130507969201946632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273482279) (lf 6493992579054663139336) (lf 57731273482279) (lf 57731273482279)) (node (lf 3457381) (lf 999890383721447462) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 8191210153817619808312) (lf 548899)) (node (lf 88521290514576) (lf 954857687458938924) (lf 88521290514576) (lf 88521290514576)) (node (lf 57729259986953) (lf 1103473177566429196) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755045) (lf 8191210127429340741640) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1400971) (lf 119856096591962) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 7114326070) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 1130491477735243802) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 7969903243938975268876) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 981870489130188828) (lf 14161191059) (lf 14161191059)) (node (lf 837768498751226002) (lf 1080973870188331080) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441649815) (lf 1130504672948715562) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178761) (lf 7231844335302459260950) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 126457259802696) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 1117012562812010586) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701915) (lf 138002266128458) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244351) (lf 7231952427191074488352) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597603) (lf 11543830572) (lf 7453376426261984362564) (lf 1597603)) (node (lf 1351717) (lf 98962489393204) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 1130534357749841932) (lf 50033081294923) (lf 50033081294923)) (node (lf 1630361895557480490) (lf 5534689831825006821388) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7526974222789667537028) (lf 136348771008632) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062946280693907596) (lf 8486421110491804434490) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131955221397648) (lf 1130494776672829472) (lf 131955221397648) (lf 131955221397648)) (node (lf 7986798679) (lf 7969687075554907602964) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283283) (lf 11543167020) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638441930791) (lf 9150611993433217990732) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973401685) (lf 1103490772168654896) (lf 5973401685) (lf 5973401685)) (node (lf 3227927) (lf 8191102048734865047574) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236565) (lf 136353669906516) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042054213) (lf 125352782151780) (lf 55531042054213) (lf 55531042054213)) (node (lf 122609909481630) (lf 6272523563778688778248) (lf 122609909481630) (lf 122609909481630)) (node (lf 3260747) (lf 7453367401470543560740) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074117765) (lf 15435874315) (lf 8781650087062056714310) (lf 11074117765)) (node (lf 1026919682631049348) (lf 981883681256456244) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1679437) (lf 1103490770289606676) (lf 1679437) (lf 1679437)) (node (lf 69826438324303) (lf 5903633720499123699724) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433739) (lf 7527046286976412385308) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 1116994970223116346) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 1130534359092019232) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 6272640663966070390804) (lf 2056379) (lf 2056379))) (node (node (lf 963857191810515078) (lf 117659824472116) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1414164371814629418) (lf 9150611997831264501844) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136903762043093) (lf 1103489673596534846) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211559) (lf 855766399552307222) (lf 3211559) (lf 3211559))) (node (node (lf 720662262378037388) (lf 16643981408) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111747289221) (lf 1130488177992351752) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 8191029983444245594120) (lf 1876069) (lf 1876069)) (node (lf 3539287) (lf 7305739406784581795878) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4899020805) (lf 981886982677020730) (lf 4899020805) (lf 4899020805)) (node (lf 58827831894059) (lf 102263037575222) (lf 58827831894059) (lf 58827831894059)) (node (lf 15906480269) (lf 1130496975025029142) (lf 15906480269) (lf 15906480269)) (node (lf 16175194289) (lf 7969732107153134878732) (lf 16175194289) (lf 16175194289))) (node (node (lf 9731940489) (lf 7822257242551085383708) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849709) (lf 963880277863219272) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002018649834291348) (lf 1130500274633703462) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 991329) (lf 7453376399873705295892) (lf 991329) (lf 991329))) (node (node (lf 3825377289) (lf 15435874358) (lf 3825377289) (lf 3825377289)) (node (lf 96114251522628260181950494) (lf 1026938371241181270) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 121510733373595) (lf 1103503967650562116) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309873) (lf 8781650060673777647638) (lf 3309873) (lf 3309873))) (node (node (lf 10805829787) (lf 810742497369554988) (lf 10805829787) (lf 10805829787)) (node (lf 127008023060679) (lf 1130512367248523272) (lf 127008023060679) (lf 127008023060679)) (node (lf 56631493189671) (lf 7010510420318724866056) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342697) (lf 7969822195638356869162) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 8191237175415384080440) (lf 1204357)) (node (lf 2886000675) (lf 8486484153190006341676) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 1130500272888872972) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642341) (lf 8191237149027105013768) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42334217805837) (lf 126450683084811) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510409228) (lf 125352782102582) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040845519) (lf 1103478676064174106) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 5903633724897170210836) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 1116978477548699676) (lf 12013756563) (lf 12013756563)) (node (lf 1387139475112869908) (lf 9150539935839179931724) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122609976533143) (lf 1103490771766001706) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326217) (lf 720658410730946582) (lf 3326217) (lf 3326217))) (node (node (lf 102814874558611) (lf 13422805064) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161584323) (lf 1117018059967332448) (lf 14161584323) (lf 14161584323)) (node (lf 69825364451415) (lf 134704670769240) (lf 69825364451415) (lf 69825364451415)) (node (lf 3547567) (lf 882793494874718240) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 12080701492) (lf 909834883848290372) (lf 1409359877)) (node (lf 99517413499043) (lf 7822320306140008218676) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979607107) (lf 1130491477332590612) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177901) (lf 6124985642184786214924) (lf 16175177901) (lf 16175177901))) (node (node (lf 253969) (lf 102265050841116) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 954865382027067450) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 1130504672277626912) (lf 6107603027) (lf 6107603027)) (node (lf 16712130775) (lf 6125039689778361270292) (lf 16712130775) (lf 16712130775))) (node (node (lf 117110136283269) (lf 116559775957036) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855654) (lf 1080976069211586636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401673) (lf 1130522265537675312) (lf 5973401673) (lf 5973401673)) (node (lf 3522841) (lf 7453250300183650320406) (lf 3522841) (lf 3522841))) (node (node (lf 1279039888305635348) (lf 125358687682646) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 97926681115941660810297348) (lf 9150666050922397696102) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338081) (lf 5682263782215928414216) (lf 6510338081) (lf 6510338081)) (node (lf 3457357) (lf 891802893152731172) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221798021) (lf 837764092583575559) (lf 1071967769371410506) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 1080962874132398132) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1495237412451287052) (lf 1130522263658627092) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192058063) (lf 6789077436038792790028) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695879) (lf 774704906270769180) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 1035930175990972474) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522401300) (lf 1103483074781839396) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007261) (lf 6494019607249497178132) (lf 2007261) (lf 2007261))) (node (node (lf 1543675913) (lf 126455917625396) (lf 1543675913) (lf 1543675913)) (node (lf 105015911211163) (lf 1080980467258097748) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311374647496) (lf 1130514569895690302) (lf 119311374647496) (lf 119311374647496)) (node (lf 3326247) (lf 7969885235038023893014) (lf 3326247) (lf 3326247))) (node (node (lf 990879889489035404) (lf 131956697071716) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7822338331541218279556) (lf 1130493675550572552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1603336999258325028) (lf 693629116385280008) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490139) (lf 828753597881057318) (lf 3490139) (lf 3490139)))) (node (node (node (lf 900799099506311300) (lf 1035937874518523976) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 1035940071326974006) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 1130507970141470742) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 765688909446594572) (lf 974899) (lf 974899))) (node (node (lf 10805715081) (lf 9150485866255372320796) (lf 10805715081) (lf 10805715081)) (node (lf 132503030833297) (lf 8486484168583169130568) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775720983) (lf 1103489671985922086) (lf 52232775720983) (lf 52232775720983)) (node (lf 3219847) (lf 7969903248337021779988) (lf 3219847) (lf 3219847))) (node (node (lf 5973155873) (lf 109963645616186) (lf 5973155873) (lf 5973155873)) (node (lf 12819308721) (lf 1026940568519573594) (lf 12819308721) (lf 12819308721)) (node (lf 9224371956933029609626) (lf 1130534361507938372) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3473717) (lf 7969714100451206758426) (lf 3473717) (lf 3473717))) (node (node (lf 10671579287) (lf 94566456148012) (lf 10671579287) (lf 10671579287)) (node (lf 127008023109831) (lf 1103503963624030216) (lf 127008023109831) (lf 127008023109831)) (node (lf 127008828350631) (lf 8781397851398063046664) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506539) (lf 8781541985277836836906) (lf 3506539) (lf 3506539)))))))
set_option maxRecDepth 524288 in
private def p38305 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13484b5183a2ba34448bb809304ae0a4c36c86d705d20ad416e829100664584659808d2306460407a8cd7230b07ec1be51838dae0b748bb8093052200a48af847f225e039c1048da8a3030b048bfc067227545768bb825705260a941558d2d1a92023c15f915d03c2082410281fb1b52325466b912f00ca03d489d517d81c2036c88e5155a2aa1d5289ac6d5227644bc89a5167838e45b28aed17704ae0aac6a49167180e03cc031915d19ae0a9469682bf05261b5c895837d07020b846aa8d11043e0bac3b786fb0eaa096c19d8c9502aa04440bb8c66a2cf45dc02b806b22f945768b380dd22ba45fc603515da2ce03748ae517fa2ee015c8bed15f00f945ee40d8754a2cf45dc02b915f22ce425c603517784ae1b648bb809722f545de12b86d922ee45ee15c825722ea0e0c66b837f1aaa05cc0bd8c67180e016c8625179903a1d0a8bbc25722ea0b5c36b82a105220084019916119e2095c8ba83830d3a1a241bf8d55065e30dc66b86db1966076c0dc88bb0636050463351758db21b5c15b82bb012e0b7488a515f84ae1b6436b80cb01a20bec07e82b722b70aec88ac2250521095e8a18d2d04ae44541c18d49052e30dc07c91431a5a44541c18d4904ae0a5c61b8093052a33c402b915f2256355405a81cf18ce015c0bb915aa2e7206c3d3517181921d0c8b7c81d0e551c1e24b85b48017064c3a187470dfe1c1c39587b70192002c2205115a2be335c8958d5502e605ec6338c07009e445403e516d8dae1b548b5c095035d44ce89981b9012630da8b2c37d05ae0e3a8afd15f00d60374603838122ce335a8afc38122be0dfc6a4515fa28634b412b829519e20a5c61b915f19ae45946039167a2d208148b351698dae0df28b3c1651929459602b916381ee01f28b0c2012215457e12b91431a5a034407082d71a920a5414b8cf1186e015c1c08cd722b645760b8816518ce453c64a515b80fa301a8acc73922af201c3ad515590361c5a8a9c05100f945460ad807f084e148a8a5c45708814526410880ea2871b5c89bc097229120ee2348450906f1c2c3ae42578daa1a6c348894f128620dc12b8209040236a4659859f0ad625046cc90c10a5909de026807c84af20dc64a82571aaa450c0b38cd684af252c36b89391076452c6968277106a20e412b838106fe335c6a480f5227611fc89b48378dae24e441d88370daa250c36d8205227a32cc0c59143117207648a7c11102a945363ae80c90e161cc289ec6d70daa44f28a5c6d722930b7414651478b2e25128a2c6d50b69450e36a8943129e25142cb9135a11236a212bc6d703c244d41be424f849e008412b514183c21b5c36a81e303ca32cc64a8095227944fe10f825aa26b078436a80d701ca44d436b86d503e607bc64a8cb3227b04640d9513b85d6032489cc76f10361ca289bc6d501ea0bac3b786fb0e52032489791358b6a36a2899c1b5036e06e46338c372263015405a512f8daa121c241912d9b1e43046cc512b8dae036c06e837ca2532534377894ea24f447467851258dae448e067912181a20df288fc06f05c244761118266a23708140aa511980d6020a88bc4eb028d4456080838ea22701c41cd9104a223008c01b824ca21f014c841510d81fe01f2885c6d70daa442604a81b2a20f126c2da51058d361a4420184050936149a3c4c6990d22182a1e5c6ab0796162c27747138e261e2287bd0f70f15440e35585570da14406116822f0d49435e2c790d6a1ff1a9c2ad86cc903f062c0df477b903e1dea282c6b707d6141287ec0e50b6d43ee1148038a1f31a9c2618557027a13c23c2c8210f0943de4108778a1eb12fc26d50f38b0e1b8a878c1510681204640886848e971d2c3e3c8190f8d43be35386ce8e2b1c543ec856ca1db016c12850eb8f8a43a641087d8a1cf1a9c36650e58d0a1f6c40c8810a1c71f143e7c8210f9d438636b836306ca0c4c14550df944a1bcc51750dd8e961df640c877ca1b70c0417c80e6a1b308cc16f828aa1af085405581daa1ab1aec29d90d382a2141a868c6990d1641d2867c2dd051112e616d828a895f12bc06984b8a19b1aa42f186e109dd432e00f803507bd4326113822506cd431e1b18367012e089416e828a8a37147c28d8122a18b01ac080807ca187085c0fd83868a570e8c29550c1813212541d18454a17f0bbc85ec75510361dba1b3c6d706cd42ee06780d30b6942e628f85b08f27206c3c950b781a6038c10b50b580e2100c36084008f5b1eb4859c8070e7142c6186832ea15f036406f80388453089c11486a4a15b01c424a8400a1571afc2d750a9865a0502853c06b020e10c403f50a5893e039a851c6930d3e149a850c491213f07f42d8509d81fe426e0fc8216a13303fc84bc06b00f9425608881428da71a9c3695093892212da848c06b02020202847c2d90cd514ae04c84950899149629586950a4942365fc856b1801422e0fe8216a10302641ce90808b67123c03884210736100a2d7c5b301c616ba844c1fd210f12442da508580d6123c2138402a10701ac081842d00fd4206231848d089941fe2478427080141f626684cf0d461a34197907b8496090c01c50798c8a41de34d868d20eb163c371507385be0a32838c43b0ae141be34f86950c1e1824836c2e304cd41ae26384c9007141a611582db04dd419e2ca84c10ad9) (ReplayFast.packedGroup 6 0xb1400586d50d321a4490683812402488c66590c10c26332424485f910ae27944f592250c9a32e43c682f0a447019c1628091090a0324394872d0df61c0c3b78759244632e4912c09705ba1b5c14682932301488e03382c50c62470c910c9ef243f1944179521d8daa11449018457007a028a90dc21f0bf2098a90cc8170eb1485e07980ef179d484e34c86910c160cfa907c29b052e336a906c38100d646fc905c10300f946fe36d801f009a0144027916122ea304c0ed8cb5187e325c0dd829b117110be36b8205070244941be80d701ca0b74036842f1972055400f811100fa311c0b88be491a3205c38d442fa27a10bc64b913d00da055400f811100fa30f40b88bd6885f44f403686db0dae1b540aa815b003e00d4088807d08aa07648df842f11a2316a8dfc6d70daa332c468c631131227240c588d0885f1b540db817102ea2fe45fe86310a26423448a40898daa2fe48608bf68107095c00586d7010601b4102838106fa035c07282dd19e6055489e8c9b196e1b6c36a80350222115462281d91a0a06dc31889150ad6483a041c00b0112482c639808303ca10ba044c6d7011202340478c9b19e608048df520b81d203cc5f1806b2419020e0058c7300ca095c90982c501921cb438187ab010610be1c08cb681070194909816502ba05a45f18c451a1201ac0278083085210bc84b8d031a02033c0698d0f0726482c2f883f4a42b18c468252138daa121424492119a0a4304681520f8b6a342a8d1c0650192468c0a9520d81e603bc5f182771831482e36a84f90a0616e468552098be617e46c5520781e603bc41d8bcea40b038c1be52038daa0264860845108d2309a900c0f501e62f6a8ffc1e503d6325a8fec7630e220bba8fdc4ff16cd305614a8c14954f2aa45538651154147e668285f91b0547de40e8722a3eb20ec60c51f38daa326c65585f9218232a28a4c68522921faa8f8c6e5172547be07e91ed80ae02d28f4c09123d2019c10290b91a4e07bc8f6913aa3d301b407480f301de2f948f48c1aa3db081485c8d270ad607bc0488067227a0a4c37f80c901d203cc0778be51836476421391d68dff0a4c04880670dae1cac39686ff0e061d0c3da875904ba004c00b912506fa064c22080d7036a115c04f80bb183547ae40e8762a3d301348f3c42700fd46868d08758a3cb019c8e150b9893642e28f1c64d171d47866828bf9238603cc85f51df83c606e406480a323bb1ca440d8720a3b703bc14d82eea3b3024c02680b4a3af01b403f91d58db6013402781dc9077123441d51d3890a12246c1470f8f62032438787328e171d543ae86fb0e161c5c3d79198a3a31c0c8e7c72d0191473606487290e5a1bec38187170f5646668cc807aa397205c3d551c98eba1f8c3d751c780ce01a468151c584320a428e1c21f04b920ee04986d5107547061cb850307e942e636a90b8a37f442c16e8033052146f616e8290a377459c65e51b98daa121424491b79a76430469c513d812a44f28dac08f052e03bc00451b3a182361a8d8cca9218232aa8c2c6d72309454e07f915285e30bc406451af81420bac8d6c7230e2320743b8400b84ae002c38882e10dae46141c751ab8daa42228d4c04f00f9288604c89cb891a039a388d17522860b8403786db0dae1b541c0837d04ce035407181e10412080401b82190446076c22a89cb0e2232f46508c1f19ba34546a18d3b037215ac14c88d88e2301948d3871114420a5414b8c148e23019438851a78db6076c36a8c1b19b6327465c8d231a4e0a6c0dc856b11b1272e10280d52286272c63b400b85c201bc88e800aa34b07ec1c751a38e6e468640b872c85e31cc4178919f8e161dda8ced19b195e07cc634519b83d607bc6465199800e0fba004c2c50daa0bac89d876f0012019403486fb18ee320c3b090c104f6465e3188c84a32b02340478c9ca32732740f58c76a323024c0e79130a31f01348c6c06f00f9002e005918b85c245de03782668e8f201c3a34a218596023c36a84850c62288413d87630dfe1cac06480f5192e15ac668515d85c245a24e5c03322c200dc36a80e30412081422a8c7918e231a46428c8d052a18c42b58a208017002c12b486381f20e3a3c6c6d704e6262c3298986867f252c4a786531291002e0199161006e008436c82e10126272c15a82590dae1b541b5912506fa02e405a80e303c2082410281fb08ae06d422a838f068a002c63c8c7718da32346388c69190a0b1404780f5091615ac14a88632275002e36c82b500ca002c3888631067e25e2388c2cb011e34ec6758ccb1b2a0a5407a848b22750cfe36b86d50c62252c4c489c913de0c2c35a833f0f0e1c443c683590ad633bc14a8d42801732e468a8c9d1a4e348c07a82c5011a043c245856b0015272e36b918a84af1b6436b825722ee024c8ae914105c2272c15a918b84560a424e5d14105c201bc8bb809304ae1b5c36a837d05fa038c104820104ce36a4659803708aa36642b589cb0de227328c4c21d011e11cc2348d7f1b32012c1ca8018a30f17b41fa515f809a02028a0d15d04ae1b6436b915f03c2450466b8383056a460e16e837ca2bf344436b91831a920b5c8af837d04ae45dc1518d2d058e023c0338209040a36a464a912f01921cb43818759227e0cec1bf8d54a2bf45dc8c18d490706335c8af80f1180e)) (q (ReplayFast.packedGroup 6 0x430466452af8dd60dd2956c0c906ea1cbc954c8070f314a8695081f704020e2c89e8203191a4a8c1008c7f059a07dc63680f1248e078407180e101aa018c36a86d7254e0324394881b0e424aa4607803d249e30ec08981b1036a028c0508457052611448d28c8518ee18c4955d24b19294aa689e81f718da451c0b88c3aa54f023c0458c77254b4a3460752a38daa120c2438c852182320a950c1f704020cf494fc16519854a76698833d18f14a6e36b82d70dd91da639882790fc61da288ac6d719ba345404b9114a52f4a5c6595261844a498294cc06d040e144c0ab529786aa34b294ac4551a754a4e11282b6a5230b4c679528f8e660fcc3d8c79d0f614a3604986d705460a32945c7e30e9147768ee80c8a5131cac06452879a2a0d546985285812e4962941c3c320f5498636b809705420a3a927c15f24c1333e9278ccea503044488d527f86aa064293ec0f101d632f465a925d182549ee4688724a4f31bdc5855277898216542b752758b2a2e82939c06f223949c60478278a4df442c08981dea4db05e40b68c3aa4d7025436d86d50dae007c02d8057036206cc0fb81dea4d31b6436b82bb0572499e1698290a4b31b5c92c52658e621c9c0648483090e487466552638dd6252e9258cd6835f025436a86d7035e1b6c885811303be026c89e894b187649860b88c6ca4bf01ac027910ca4bb024c07d82ab23d9496e1c18ca0a4b308ac16d8290a4af1da400c87e30e11495664686eb1929494e16a8266a4a3077c0d8524fa49e31b40be8bd4a49f05b40b48bda999f3224667816517f9493606780db2351492e33b8668a23b0b5488e52498de62972923d23f13dd491639880c8a487329489e8c7ea4830e0c8ba523f8de6274a91ec309063d48e61488d18a46f019c36b913f04b6471464e477184fe1d943b18817103a1d643b89231a38648be2f6921385e619bc33152118dea2f1a905c309063946fe6af84851ad9469604a86d7051e0a3401980e12215464620e804300f546060fb9166a27b07fc89e5147812a1b5436b8113039606c2846c0f92321252e0b2815f187e459c605408385d2020c12b800b242520e664e8631195520d68468bd68b4706342d18cae81071b5c172837d01060ba48d248258926039a411c2bf058233ca3ecc49f0b691e2e0b28be48cff013c9054359890e120c90842598dae08141be408385d2096404182e50dae0d6433f86ed84020df233fc6d512861b5c49c83810db6076445c818b067e19fc07b91d886b3096417480830dda1b544a186d712720b941c086db0cfa0d6402780550cfe076c0c588b88ddb0b9436b920486b31b544a186d712720964174808305ca19f4905867f031622e41ac86688cff0e0436b8bd7192e05941be820518d119f6089916086b30ba412c80830702482c9008125106a20e44a586d512861b5c49c894f0c920d141b586910cde0d6449a8133027a446c49f91ff097e1e2c26d87cb0f8a1fa44108823228e1bb433f867c8f1714bc2a690e7129919f63c587d906ae15b415f843d05e10d66184831f0f061de43cf8821100220943c5835706b20afc0c682f10b4210f4376867d0c6544c6111923a987b033c06a9130867f0cfc61e8c0b036e304261ec1bd037230f219fcc3f192e06ec609425984b248bc19f838122860ba436d86890d36482c00f804d009e014c8df916103b613d407a91952286460445c893f0256311a12cd22f067e0e048a1920104b2007c8b09195223648c212cc259246e446e036911aa46f450c12c9161232a0cfc1c09201245e48c68c08be5234f1c0c65c518185ca0b04033918108fe19b433485ed0cde42fc8e14259867e0b941c09201245e0b0412c806722861b5434e869b006600b401a9237019e038c10282090cda19a422a85ed0cde48c410080b5232a048c91d9239234d48ee196824ca4731b544a1894b05e210f48f05231805a00d436a80e308aa0b0412c8067033246544a1894b05e210f49185237867e48d61729168a4634784691522f867e0b9436b81e106f90cfe21781e1067e01ac918910b003e4434217833f246207848858113003e025436a86d7035e01ac36d922ea467332c0f28c84a46301ac0f09231003e0e040aa91fea46301ac892807ca45f458c0ef433f929610bc12b914307020cfc907522b81ca0df28ffd1ff18d2078c636520f83c232e40f181e5193a44f463b433f8582096403386d50d321a44318833f129e17b4309864d21824782217c2e9085d45be13d80c922de1d8a3b0c81b0ec110be12b800b0d321a44217922b0c2648bc026805122ea450c19f8c15a41e305460d522f885e482e035920aa45701ac9058427004601ac00586990d220214069860b0805488e2468454a44308242da520d80d6040c2138084885f483412b8083085e4884911848509120222911c257010610bc906922101ea488c5f2808f0df5488e36b809705ba0a341488293006645848c0808d17ad488607a86d72442025c16e828d052245d40148033006e45849119225011a059463452238daa11fc242848b08aa365407e820901cd48869119221090a1224915922d82ca3212915c6d5218248a60b28c82a44f1b5469190c11a41488e0478702a44303d437d870382ca31da37dc067058a032439687030eb21ca437d876f238646042f6878d24414836041806704ae) (q (ReplayFast.packedGroup 6 0x18c36a872704ba17b488a866d18f232542fc8c832182321424280c90e521cac40d881d0e421d8c2d28c7706aa18c413f511585d20e2a538c0e101aa1b5c10c821f052231da393c20903fa0e2c103807503fa31b4078894b18d20234639820918fe0b340f080630eba1f8c39880c90eb2205c3cb87650e4e038c07085a518ee087c1aa837304fe195c95545a59296081c634808d03fa31b407880e101aa1b5c146928d0526498c607407582ca4b248ab833d246e01d42d280eb259a0dac0a6894b041629c40b5913494e3043c19e82cd01c2035403186d714e20d54670825b0432086c148911519b6306c969c21324b933860f086d50eba1d643f188170e761e5c0a983750b36167c54645a5867a48dc087808d059a0dac0a6894b03c2018c0b592cd041644d4670821b04b61d743ac87e3102e1cc439d87970192054c2d28374a5731b542428489256144d61b5894b041635441c28d4280eb05949649157067a48dc166806301e64ae403a92cd226a36a2966c33d259a48da89ac08d059a1b5c89a8d27255b0d544b3513583c2038c07080d50daa1b5c148828d006e0a4c22a913b090a365203ac063059a0cf407992b9246e02344a581e101c2035403a8a71226a1bac24592aca26b1b5c89a929705260a3295cc0e301c219b433485ed0cde4b5c1305237859a252c0f080e301c2035496592370eaa1d6440d88170ede1e5c1ba86eb196619a433791b5194203cc17951b581c603849254ce181c229c41aa9115070a345c9308ce094e31b5436b8a7114dd455e4a592b9194a059466192c9029a038496a92d322ae0cec8da8d4aa3db18c468c51b592963294046923903c2033c07080d500c61b5c1098385253a03cc16092db1ada122c89d8293051a34648da8295184647b467152db8582038c070866d0cd217b4337825d25af42f417952b981c2059496a92d32592038c8c292b905820b1c1678cbd1972335c8a182fd0cd14ae64a58c97011a078407180e101aa018c36b8075067632fc1bf8cbd01e64b5c66b866d0cd217b433782f30ee6205c3ac825d23864ae296cc29119714b5e65e848b244a1bec65c52d583fa082466152bb8806102c03d527d8be635aa8abd239021e078403186d522ae096c3ae87e30e76054c2818d5d2182357c2b58a930b362a328abc0e301c20b041678d31249635b203ac063021e455c665856b090602340a681e101c6036c03992bb0eba1f8c39887090e761d2406481530326480403a8ccf09f2140c0da8cc924fa109410d8401072200628abc1e101c6038406a86d50dae430422a8cc9006e140c148815319721ce41639157227d4b4e6b3918519a14b3619e82cd25994b461498278a59b07f408781e100c61b542d784f902a61ce4403875b25754b2e65781fd192d29c636b8a770b2e29c2964c165196e07f4685835901c2461467e894b193602340f080e301aa018c36b92c91a2219a433792cb19e60a3414982fd19ee03cc16182f0a59703840b28cb7230a33f416480e325923444334866f03fa342c1ac8213259633dc1c2816b19f54b2e4a58c9b011a078406780d500c603cc1788293052e0a5460c91ed19b14b260b28cb703fa342c070814d230a33f4348894b19361b5436b869b0dd64b24679835514ee2b442b58d0502a243042968ac8a593059465b81fd1a1603848c28cfd0dd60b441ac894b193602340f080e301aa018c36a86d705220a3401b829308aa34142b58a93067233ec1c28cf701e644ea854c05b21514b061aa8370a57b23443b9523981c2035436b8219043e48e2931c03d03720282927cd2d24c233c28ccc66d1a91252e0fb926323324b040fb820101c6038494292c9249e252c245912f0cd219dc1c5524f811e022c0488c1b187f20ec691494b929646640fb92852579252e8cc81f7040244f40f080d500c61b5436b894b02d6493c0b28cbf19864b3461f82c9007a044c06481b10e5206d440d872101420a4c14c92cb1969252e0fb807301e24804075894b19794b3e16482bf1a614b366099147187d252e92381f701c603840788c131076252c66552cb844649ac91d52c9840646640fb92b6a58f038c0708481090a361c6d492c58c0a19b2961c6311b294b060b28cb686b31b541ac52bf85a234b24a5c6311295461e68c83391a2d09be07180e101b6035436a8d5f218211546ae80370722140c8c3826ea57b059465c512781c2036c89352b382ca335a8ccd263248e07dc1018201227a07840318c7318da31fc646928501e24a8c63b808f05920324394872d1036205c38b87ab25663214318919919294ace07180e101b6035403186d521821154641803707220e741378c810bda4abe20883eea54f17b4134519981c60384031866d0c0a17b46418c91082e4662950c1e1255d498e0fb8203040244f40f080e100c64a849318c6d18fe323407882cd25464acc95380c90e5a205c3ac80e101aa1b5c89f825b238a31da959c20124cb07dc1c5526383ee01cc931926501e2480465e5265a54207dc101913d03c2038c06a80630daa1b5c95982cd249e059461f8cd1228e044c60981b1011606d495d875d0fc6499295dc0e101aa1b5c89f825b2573471465c526383ee080c93192b782ca334295ac48b225d498e95992a102ca498c4be51a1a3420982931c1f701c6038493152b3840207dc94f52b19996) (ReplayFast.packedGroup 6 0x235636c807501c603843368605047a19bc4a59285232a078403188d5056e20ec89c8d271a42348c10484810b4a0bc289cc6d900ea4a1446a82b7107608f433782bf229a082489c514d80ea038c070866d0c0a252c942919503c2018c6c38d9509020bc289cc20d071523561068083071508f61068075250a252c07180e101aa1b6c36a86d9047a122c2418487236244bc913866d0c0a360c6c584511076420490184a703b60adc6b881b9052e107446a423d8cde252c03a9285232a0784031823d06b2169696782c31a310eee3b782f2847b01d44a59285232a0784031823d057e0d6689c80c8847b01d410292850e0501d64a581e101c6038403185a5077607e411e86690cde453403a8c9b196e342c1ac808d01e20324394881b0ede4b241798cf6a593038c070924b047901d6070823d077607e42d280d500c61b5c03a8cd101e246d46a192db0432087c1488d2680eb453407180e1047a19b42f683bb03f2252c0f080d500c61b5436b8075192e03c48d892b1052200dc10c8455222a024465552b1a32a327410f9114a3631b542418487236101d68a680e301c208f433685ed0cd20eec0fc81e100c61b54046807525924b6488a8483090e4ac296cc0f30cee32f2964c0e101aa1b5c10c821f25b101d60468075229a038c070823d0cda17b433481e101aa018c36a86990d221b5c078860f07d2430496482190026087c1489227090615ac064872b0e5a1cbc40e8817100e1d0c3ac87e1032e064c130836d25af083c2d352c98cde445412e84830eaa206c33b876f05e634ea89cd13905e501d68a680e301c208f433685ed077607e410285a500ea07840319243198648e46b3808d01e2445495dc6d50906121c6af92afa18235728a6c0e301c208f433483bb040a453416682c10cee34c28a6c0e301c208f433483bb040a33f4161867719ed08f61dd8205047a29c653882cf05a233f2538cd11059a35b211eca71077607e410285a51296078407080d500c61b5c8a68d111966335c6b68da9225e0234064872910361c5c3a892af1a5a0a441468219044a0a4c6788041222a01ec11e86191b594abe4a58cb3011a0784031912f01921cac40e87630e86038c06780d50daa0d5410f8279052644cc0c88195000615ac6cc845108ae477c955c83b186d453653883bb040a16944a586d5229a342c6b38caf2556349c1aa92af090a12248d9d1b31b294abe9558d27043e252c657808d03c2038c06a80630daa0324395872d103a205c3b187ab04fe18c46ca90c108aa361c1c8839d0bf24abc6bc52ab929632bc04681e101c6038406d80d500c61b5436b8291006e0864112845519de36540208485222a03242f685f90e52361c40d91f0a29b0eec0fc8205229a0e2a931c56b1a7545362458a711296078407180d500c61b548a692471936498c8ca8c9d1072032431890c108aa1cb48f98ca907220e7440b8ca70f564aba931c94b03c2038c07080db01aa018c36b8291251a00dc10c8c11011600f406491150e5217b42fc881b195247c638b92baa29b122c53883bb03f208140f080e101b6035403186d7011a0324396872f102e201c3d587e1229a47c49318cc3199632e4375856b052216a401984f902b1498e2458a7103c2018c04680c90e5a205c3d5914d23e21cbc40387e10e52206c39083bb040a038406a86d725564b5c37592c90ad6348c146928d0526498c61452d7811a038406a86d71a320a34946829324c6308a964c3bb03f2078407180db0d321a442d485a709f216f49648d211a4a1094966c60b080d4b264a580e10db61b5494681db041e245a955c48b14e20784031808d01921cb440b87ab229a47c439788070fc20eec10286990d220fa430992ab19fa3414375856b0b7e169a955c48b03c2018c04680c90e5a205c3ac80e101aa1b5c2fc92a30522086412e52a38daa346469186eb0ad62e3a8f8c0e301c2035403186d50dae10d422a803707220e741488d1d19e6455c913514d891629c40f08063011a032439788070f321cb440b87590f561ca440d8721077607e410280e301aa1b548a690c108a2115422b8391073a20ec8f892a52546309c0dc921ca54b02346808c19008606e405152a380c648de2fc91c2a3e3018c65b8cc9198e455e2fc92aea29b078436a914d0e4e357a8a6c6eb06aa0dca3d3c6d50dae1e9c66151358c622b3a538c3bb03f208142d2894b01c21b5436b80f101e603ac64b8cc319a2335c65e8c13251a20ec65c87a799960d54318856b159d0eee2d2807512960784070806318d231cc646808d14e24a8c1dd8c770f4e32541679135222a03cc07592a518f144d62f98c908f4f01d44a58c690b4a323407180e118e64a8c538808d03c2018c33686690bda320488a82c10f4d44568a6825c877701d42d28c8d254631cc538894b18d202340f080e301c2018c16383bb192a19b433485ed04ba1d743f187310192320607987a78cee31e21ddc07518e60b1c2d28c8d2546252c63486d507763214393c56b09ab18c48f843bb94e2252c634808d03c2038c06a80630daa430422884551906115c01a802307220e742fc8c81008610441f787a70f521eac40d881d102e1e8437e872d0776006406484d5021a03c40758c3b18da303c0e781428b4b01d41038c7314e2252c634808d041231fc16681fd18da03c40f080e301c2)))) (q (q (ReplayFast.packedGroup 6 0x824103844304fa23d486092c5225e059421b512f992a121464248f5840e48a2221c44305920b2c6ae92c51ad9110e9428d191a424b148e9427d84fa4adc103820925ba252c03a9285232a078407180e100c61b54064872b103a1d0c3b1844321824b1438188f50322004c087827f232e325247ad2b70e0608242c9835511ea330a381c075250a1c0c65c4443990634846ae810f24fd09f695b820708864bc413e8437a25e335a13ec075250a4b7467380091296465407180cf00c606e413e8485240648b213ec1b9018e06240c586d7225a44cc61b843d086e0a4c1558ab904fa33c48c48765234f205c3804ce7a44e12146964443a56e081c1048075250a4bc42218c71a3a64b8a221d2b7040e4bc40c581b525ba00244a58075250a46540f080cf01aa018c36a80c90e5620743a187630f6a469c61e90c118e2335c96a8ccb140218c4221827d08ae027c14980bb182531c60c581b5040e00244a58075250a46540db81b902ca30ec607925d18e130f60da8cc9036e06e462c8c2724ba30f49688ce6a34f01d494291a6a56f4bbc97992b719194bce97786d50ad648a4860922d199548a696e9228a5e301d496e80e301c24b14914d22919914bbe03a800925ba4b1c94292e9129646540f080630daa0814975835505920324978872b103a1d0c3b191b50322004c13f92ef1b0e36a486092c2a5df252c03a9285232a078403180c90e5e201c3cc92dd25dd4b1e07180e10daa492c95a8d87258e44c2978c1b500ea4a1496e92e9040a4bac1648355129646540f080630daa0324395872f103a201c3b18799236a4bc46c38da919a243040db81b91b2a318c6178631187a0a4c13e52f1a5d60b241aa92ef8ad644b4976c6eb06e544b636a912ca5d71b546ae8d67218215ac6af52e9a44e15ac69352e78c62357a972c16518fd4b8e68c82cb1ad932fe12b82cb234d1c3e65f81650e1d49568ca86d50dae4b8c5688197021e4952971d29706aa31dc69386eb0a0616a2970c4eb0acd4b7e22b845098e331dc6078c71187a4b4610e92d0a5bb46d403a83e901c2036c34c86910c1209b2964c69b0b261a441f4852d0daa1b5c5688ac90ad6140c64252bf80ea4a144a592b9a48e20e465952a7985230dc2b592958c62111a381c075250a1c0a947c6d50dd615ac48b51d385924afa8e6c72d102e1eac1c8803700c6104495383eea36b46d40044703840e1c0a8ccc4551a45449e1c28d4a99ab081465fccbf02d631b263ed2d51ace07ec66848f582ca1e2a387c17b18f90026004870f1a6207ec1028cbd02ca31e2387c075250a002468a894b1942038c07080d50db61b5436b83550e1e46e46a48669258a351c69c8417090e12046a18d3b03fa114441d8cbd094e076c60f81b911e91c3e03a9285001234544a58ca106aa038c07086d50dae1c3c69c90c11a764b146a48c918c621b9c5714a0185920d5400a8017032e10fc13f470f929601d494291950012345416481e100c6032439688170f56038c06a86d51a8e105c38783ef07220e5c94a470f81c603842f685f12331099e01b8266847b140c3758ac88013252c03a9285232a078407180e101aa018c36a823d001219b433485ed0c0a19bc38782c319aa07e40fe8a0101921cb440b87ab224e45f46d38c912382140c6cb83f5072211528bec4170e4d449e4a58075250a465416181e100c60324395881d0e86038c6548d871a42320c1aa810f032e0bc42b582972406360a500c6d900ea4a144a580e301aa1b5436b91271952361c6908d8b09060d546c18451240620ec84084a7052e0adc6b8841d1401449e36c8075250a252c07180d50daa1b5c24384812596349c6d38d9506aa105c228883b094e30bc15b912699ab1c3c16180e301c2002433486d900ea19b430285ed047a252c942919503c2035436a86d7192e32e466a8cc906aa105c39384811996114441d84a7056e304c893c29714011c9e03191cc8e1f002403a80e301c219b430285ed047a252c942919503c2018c96a870f1972330c66a8cc919a20afc1028417090e31b40648503251d1c3e11e92d5001201d407180e10cda18142f6894b250a46540f0806303f207ec63f85a51ad635746b384170a06121c137c70f07e5002611e894b00ea4a148ca80630daa002c2d2800925aa330c6528d6d1a32359c0fc8c7f0e4e09ba004c075250a002c2d2823d224e44bc004838aa25f12148e9400983fa08f403a800b250a1694893894b232a078403180c90e52206c3b780090dd6349c8be92b919dd00264a58075250a465400585a503c2018c064872f100e1e640fc8373001231dc1aa8c688013252c03a9285232a002c2d281e100c6032439788070f320dcc394881b0ede07e411e91270db200248be82b505d630540af908d188d00264a58075250a46540f0924704e60022893c94b00ea4a148ca81e100c6335c69681fd1b5244bc064872910361dbc89392b9852a0baa8e9c6d52572122c24481fd236544c68608d9484df078495d80c90e5a205c3d5826e847b083403a80e301c208f4334800b071508f636c823d0cf523568e98d8f090236623c5cd67040e31fa11ec23d11aa0a4c3c58295052e44c28a6c729019144c603a9131040e45f467751399076357a898c16502e205ec6078c71187631f402b91308f1701d411e928500e6349c103878b18ed) (ReplayFast.packedGroup 6 0x1c0c6c1848f129719a407386770f4f03f415d47038dae025c16f8291006e1b5424c845488870d542b5818b031a023400480630daa0fa42438443020e124c1338d2311ea026422880eb007a039c22b80a3057a4772221c48707d215ac04680630daa124c1338d23197223d404c845101e200f422b91df057a0b0c221866884cf124c34c8691012e496411ec2df0183183c33640758e5a234403d400981c2038c4a5800901e603ac03a8ca1182220ec92592be80eb002407580f300ea038c07086d50dae099c0fd81fd0182480c11e83750e061e9c6b38d951b520d5489a47a78e0608f400480eb01c60304901826703f61b5436b87a7159e2b4455786eb25cd2abe11e86d70daa1e9c5688aaf158e166c5654aaf80ea08f413381f901c2038c00480f301820dd46c781fd0daa1a4436b869b0a4e109403c8aae8f4f1c0c07080e300ea002407980c106ea08f4075920304ce07f40fd81f90daa1a4434d835518fe35b46af86310f4e149c8fd8d628f4f099c0fd80e101c601d400480f301820dd438183551ada03ac9018d5f0c62308c6ae823d019e1b542128b01096211cc6ac841d1ad51c0e07080e300ea002407980c106ea08f413381fd03f607e494280db0daa34646908c771a4e34b4375870316d213fc6928425160610041cd8d1d083a34aa381c0e101c601d400480f301820dd49428d2d04ce07ec68c81fd1a4e1bac0fc8d21047a1b54348869b0a4e109403c8b0286eb19a496286771a7108f600480eb01c60304901826703fa07ec0fc80f300ea4a1407086910dae1a6c97592e9187e0d5411e843706ea365437587030a4e364c27f8ac88e07030413381fd01c2038c03a800901e603ac11e843703f64bac90183751b2a1bac6148d83250a4ba41aa80cf0dae109455a84b108e635cc20e8d9686eb030413381fd01c2038c03a800901e603ac11e8437250a4ba40fd92eb06aa07e461f856b0c62361c1ba816d1b390dd600481fd01d630bc07180cf0dae109455984b108e635e420e8da6847b1c0c33440c184ce07f40fd81f9001203ac03a92850daa1a4436b869b07d214b43d380c1197e2d9c1aa8acf158e2b4466386310dd60dd411e8c8c998f36a42818c9496cf1a6c34883e90a5a1b546b38c7f1ada308c281883b25ce2d9a65fc69b0d220fa429686d51a3231dc6938d2d0a061bac5b440c18f4e1a6c13381fd0d2207e41f4852d03f6002407580f300ea4a1447a8c3f19020d5411e83750ad603046a1423da55608f465ac83b185d08f636b823c86eb36646ca86eb2591030603a9285001203ac13381fd11ea07ec640835503f230fc08787a70182252c8ca83970ad636a4617863106ea4b4c6774c819ace308c2b59138987f462441d8c0e91eb349c60d856b187d1e9e34d826703fa1a440fc83e90a5a07ec00480f300ea4a1407180e10daa1b5c3348c810f4e19dc9438d430a062b1a3d3c00901e6038c070866904ce07f407587038cee307c6a1883b24c5110e33b8d1484cf002407980f1197a099c1bf8cd484cf002407880eb182620ec6658075250a32e41338cd70c621b5436b8cc308860d541ca8acf198e10e42398ab88887002407880eb182620ec6658075250a32e41338cd70c6203cc65e80c11296465406d8cc30f4e0d54668820718da043c1ba911d19690dd60318041043a495c13f4267801203c407180e125b219a2004c0751296038c07086d525ba002465490c1258a4afa004d2dd0012252c03a9285232a078407180e100c6099c38181f903f607f422192c701921cac397881d100e1d0c3b187b50f3223d496286d511ea43041ba870f245a043c0cb83551ace30f626a8d5e8e1f32543878d6c86eb346463b8d271a5a1bac1ba8385230d23d66418d211aba1c3e0878355032d1c0e13392dd129601d4942919503c2038c07080630daa1b5c3878209040e110c65f8c3d11ea43043818cc90e862074395912f019133260c98195021e0d5463f4c3d997e1c3c103820904ce4b7407186d50dae46d461e8cc9218244be89791bf06aa2b4456786572565332666488d50372480a61ed1b5197e0384071807525ba1c3c1048443040e099c004894b250a46540f080cf00c61b54064872b103a1d0c3b187b5226630f4860922d021e065c1aa929ea45b31fc642922994024a5261ecd5d06aa30f28dac7030e1d32fe07080e300ea1c3c96288f48e1f4b7403a928501c603848da870f0886081465f470fa36a01d400492dd258e099c4a59285232a078403180c924520dfc102870ea4531cbc40387e10e5620743da87630e8646540f080e3019e1b549148195032600542de83551aba35b486092951abd16f639788070fc21cac40e87b51a3234849138cb91a4e34b422086eb08ae169c2de8d25084a12c2914c1e1019e035436a81b50e6644cc9148d5d198643040db81b91abe314c611863100aa111422b80b6a4531b5436b8355187a2b4456790c1232f1bac961513399ae35b489983550526065c00982788e67346465c8d271a5a1bac96b427d8e660322133d2dd0012252c03a9285232a078407180e101b6035403186d504fa07ec0fe92eb08864ba496380c90e5e201c3cc91b504ce430421b835519224bb46ca4c9186aa1b5c6485189991a15ac64244379b5215ac89642678daa361c2b58d8304ce115213ed2dd00ea038c07086d5256e)) (q (ReplayFast.packedGroup 6 0x2c021dec00922d1029e1bb8099004a4ad40f7808d00c61b5436c876501ca0af4228845508ae00dc0118391073a029c94282d525d2347468a8043082203cc47a80c901361ca415b881b0e421e8405283bd182a175e2eb8250814f0ddc04c86d50eca039422a8037057a037436b8acb05a60a3c0538731907633ba053c293004a1a4436a83772182026422a839d006a4ad40f7808d0012018c36b869b01921ca440d8717223a1bac41d80a715b2165456481550a59029e046806301921ca440d872101321b5422884570316029c90e8c19183e17e4398511d80c6363c6bf90bd8086104403d4acb804a34b456580eb11e91d961bb8099004a4ad40f7808d00c61b546c9876500de4a1497491d3019242042468d1d239a11526c9c09900121b5c07480eb11ea0a4401489ca8ecb00941b58a710daa0ddc04c92b503de023403186d701921ca440d87210eca2b2c6c5c291006e488a6b8c03d01492b2e3758025256a02340f7836b14e2018c064872910361c8434886d506ee430434c861301321b5c9748cf30bf22b840c588f5091a00f496f80a28ecb026404686d50dae34b41468291052600dc112845319e2115c2348041014a30da1bbc56b004a4ad40f7808d1b321d945658d2306ee357c17082d70ee235c21bbc56b1596348c3b282bd004a366495a81ef011a018c1aa86eb06ee0b5469d80f31b1603221bbc0250ad636643758acb1a460d543b282bd01ba07bc0048d050eee087c1bb833d2312056c0aa85170222364c0bc8c5a86ef018c1bb8797102e1d6412d4d9d8dd60d540f78d8b8e5e0dce403879906e535f627c815a9597009495a808d03de1d9415e80630ad60b4c69d80f301ae49646828d9905ba357c37587310be6365a398c0c90e621f8c40486730cb91dc607880f31596332a3b2c0250ad636643b28d2305964ad40f7808d00c61b5c3b880c901e203cc6658d3b0706357c1aa8cc98dd6262a3b8c0250ad61d9469180090dae1dc41be8d5e8ee31cbc40387990ee11dde6cc86990d221b5c6644765804a15ac6cc92b503de02346be87650eed35f607980eb1a764a346144d719a0a1bec69d4cc98c2647e4570477780c61b5c04b9259052234140148037043208941678ceb019201043949115103617b48f891f88ee336641aa81ef05964bb23b2c0df01b200942b58d99256a07bc046800900c61b5c92c82911a0a00cc10c82cf01921cb440b875904b605541be9189067a357a012c08d0012018c36a80250eee1dc404c90c109321c0c22a8d871a4e0e746bc8043082220ec61780eb10920af416c82e31a86342c14b821f04f201ec46887649093026424c86d508aa00ac3d3c7a70cd11dc63bb8025011a018c6ca849310920af416c82e305ca0b7c6a18d0b1ace349c079821f03da33246c38d71087a1dc26b8c0630192445439485ed103616cc38b8d792322369a664c481222a17d46d3484989261ddc6ca8025011a002436b86690cee350c2218da71a4e33248cd81e300da3344083884901cd332615f80f30cda17b40318b671b0e4b14685821f238644543ac843d102e1d9413f4b6781e612048be4ab185e642f489f4777811a07bc3bb82bd05b20b8c1728ab125d634c467e8c3f1ad52ac63bb82df05c60b6415e80e501ae15ac0f78025011a1b5466490c108a220ec231845507222c046778b67094e2ac46be8d71083a362a6bec417082235f25b3c0630cc617b46b18b671a05358e031848723a23352677c0f301d6307a66ac0630f561d641f7841123863402580c56b03de023403188f5244e3474075803d090e2c02664c2df05c60b6415e80e500c6348c69d8d0501e62d9c33786611b2e30fc6c185b31ae6010c20e807b0e371c6c40b8cbf8ee60bca61fc0f3090e17d48be4b67843e198c2f6825d222a1d642d088170f2e0dca580c41100eb01d40644ab588221c9a3bbc56b03de02340048063092619a4336866f0cee17b422188611a4634ec07982bf05e61dcc3bb88170fc61d6439891c30192341424392c51b05218636a886095631b5c55a859715612b2e1c18d3a90c3026422a802b0f4d211e00484930cd219dc22186d71596218442380e690c334ec36c86d710c1110e36b8097052200a42214861812630a415b829710c12b2e1b58aaf820e0e2a3d3c6d501322abc22844438db21b5c04b828d0522039c11287a684eb0fb40c7c4f902ad00960c78443004a037417282751acd009664680251ace0594668838102d635424a5c66f05e5009636b835504ea349c01480250521110e0c5818d011a018c221894b057a0b6417282df1902346495d8d3101d600f414b91dd0141252e24980090daa19a44a5809908a211542558ab38056039a4a5c4430ad6063c8c48d5f02ca46146654701852a020a221c56b0daa1b5c1aa84430052009401580dd01be0a448cc418f80121b5c036818f04ea2b1c6b3427580121b6436b83551a4e025c16f828d05220894249894a831f01b400486d70886063c56392ea831f01b4221856b031e062c0c6808d0012018c36a83e9090e2acc24992351902357c075803d0132114422a84570722028c3928723102e2074380872b003209d40644ac785ca0df2559c06d00121b5424982671a46346404c845105ca19a4557c4ab01cd218e07d8862888715ac00486d90dae0d5422192e9012e0b7c1468291044a) (q (ReplayFast.packedGroup 6 0x1bac5c78ad1172622543258355172a348494fc2d324fd4a3603180c90e52206c38b807b000a445293fc6d7012e0a3417fc2ff01cd498e082821689ab135468c52598dd616a292bc0250daa361c6c7924f8dd6273290eccf3087230628fdcd110bea36b28facc23087234628f8c6d523e1474e1f491d281831a6434882bd018147c68448cc2a3a71a6434880c0a3a31b5c0f1837d1985473616b8ab2a36b1b548cdc09908a9466689580e693db279c4f6865313e5461e4f289e70c9a27aa55cc2c5059e33da55bc6d715722aec3298ab6a2d30cf48abc63114e9451603782d501cd32f636a90891979304e36a9089197210e460951399a5a10e461b4d938d321a446c9513385c64b12897c6d5001211fc2da511780c617b488a418983da02340c450bd8936127c6c74d9385b203026c5c6d500121c1a6bcc16d1a4935c600491449a13002436a8d032172126c63985b90a1e05b46844d63851e0a4c1754d019a7e05b463c4751812e1cac40e86fd0e52206c3a88717011a018c36b828d05220a4c01080330432089466c8041003208ec03d810d063210542088c451a12445c6804cc9872e018c064872d102e1eac00486d51991354636a910690fb018c43e4cb585a202340f6806301921cb440b87ab00121b546918cf31aa2348485c849b196a31da6a8c00900c61b541cb8cc98bf20fd427c84910b7100965808024996b16e4087833d190313e48d14b0180122b2e36a908695931cb440b87591a5a025c92c8d1106d629c400480630dae493c169821b0522096c0148033067a055464a435980120d624c4c98704ce34824c3c3e90902099c691487b85860b3467b45a385be110a1acc6d50fb1062608780a7867a468a012c6d50d321a4436b8025014e36a40c490c11b0e0d6443d83bd1ace168c0f1818d19a20e0c0058d0b0c2617e44c345a39b52168c1658489011a018c10f887d8bf244521dec87b011a07b41aa83bc90f703ac65a43bd9b520b2c36a90c11b0e122404c806301921ca440d8721077a350c41d848d0f3230ba1dec6d5218221f46d48d8709120b2c03180c90e5a205c3d58759077a36a41658d870912002403186990d221b5c6858613043e17e4131887b07e60cf427c815b19190d6601280a71b521b540c490c11b0e122404c808d1a4e496468582cf0bf22b241ac8d6703da2622564c0a71a4e06240798d9305a6350a4c4c87d0daa43043938d8690fb1b548608d87082242046bc4189804a029c6d480090d321a4436b8d95031203a407880f301d633446a18c2f0706024c6b384391a4e18c41aa887d13120b54073848f1b0e18246d38ab58be22b7a4c4cda91a1626242f98da693131a6434886d70c162b7a398cd0b1b521a6434886d71b0e184c339c5f915bd10e6169928c831300940538da91b2a12140c48d6706b2349c31884390b47342c005837f070635440bd8cd0887300940538da906b2349c04681850dae0ddc6a189ef0df6168c4c4437780121b5c1b9c2d706f90d6600486d72305062601280a71b5206249428c911a4d062601280a71b52121404681ed00c60b44064872b103a1d8c68581891a4e18c41aa821f04fd062605380251b52121404681ed00c60b4406481891a8619cc16883588313025c395881d0dfa1ca440d8721014e023403186d705a64a341468291185e0a4c10c803d1ae2028421c81890031029e012800906ee029c56483730e6203ac64082e11566002a398c0a7004a0ddc56483730eca0b2c04c92b503de023403186d501921ca440d87210e62002c6988b0119011e6614b8aca8e630ddc56483bd80120b54559437383de02341aa83bd05aa1cc41de82d505924ad403180c919921cbc3758372877b1e6407592ab0dd60ef23ccc2c9256a018c064872f100e1e6455a92ed19934ad4164806301921ca440d87211a92026436a92ab16030a5c2468acba5be35c2564c0a706ee00945648acb160203ac64082d70e612c060128377014e2b24565876501321b540728455073a0e4415e90c1256a07bc046806301921ca4396881b102e1c5c3d58cc905ae2c046b185f9217a3402664c0250eca018c9758cfd22ae3562565c0990daa039422a839d07220af434890c10d32184c95a81ef011a018c36b835515960324075920325561bac57085f923e92b2e36b8cc9159535b66818cd58be2343a565c72d102e1eac95a80631b1e35fc1de84110b3e0fb2564c37700122b2455987309593029c0128ac90eca0b2c36a83772182026495a81ef011a002403180c90e521cb440d88170e422b2c580883b21021234228845508ae00ac1c880e719aa041c2fc92a5196d2c063b28d030df634e2565cab506ed2ace04c86d515652b2601286910daa0ddc86086990c26029c0f7808d00121b5c1aa8ac90dd62b84571864b15ca2186246886095932b2407592aa9593344410f82c90daa430404c92b500c60324394872b1036207438b876304f22ad46a4911d052e0e7461b846b08a52ad636a809900122ace246810911eb2acc22a43bd8dae262a053c0090dae029c1de92851a321e86170837c877b0094053876506ee026495a81ef011a1b541de87a101ca0af416e82d308aa4bac67e8d31073a17e40798ab51ab11e861de837701321b5436b8d8a8ecb095c6b643bd814e34641de80251a5a33cc167837701321b540728455073a) (ReplayFast.packedGroup 6 0xd5443b8197032a004c0da827905260a5c14a8c1900c644d6064872910361dbc88b92129723124c26a80091722168c68c4b9184ce0304249818f09aa023403182c301921ca440d876f23a2489c6798b910816252c046806301921cac40e87b509260094334866301a2445c25980172295099e0f681e323e2465a060c0c109aa4b3c0c78025011a018c36a86d701921cac40e87430ec6099c67e835510ee065c0ca8013036a09e41498297052a306660c91ef19b1099e39688170eb21ca440d876f0926018c91840c187d2063c2498267018234640f68b91082e34aa580c293245d063e26a802500121b540c78b011a9233dc69c91b71a8f123c68092d31a29340616e844299ef002c67b8d490daa1a6434883e90bf2184c4e34b01831e0dd60049234831f1354012808d00c634c40f6818f1a920b44064872b103a1d0c3b187b506ea34e48db8b01250a48a468a4b01891e34c46a480250db234046a188918dd619ec36a8b930d321a445ca864b0c162e3a1bac4d51a6207b40468063031e352416880c90e5620743da802500121b541ba92851a2a224484383bc86eb2c0489a418f89aa34c40f68493250e4a1417183751a2a063c20b8d46a50f13542498d3103da0094046800900c61b5436b887b01921cac40e874325b234e42d18d01250e4afc6a152d989aa34c40f68025011a0fa41338d15250e063c0cb8195082a1044085810d036a34fc69a8c4b00ba13ac0a152d786aa0cf453751b78daa46da969c63113914b4627c851703123252948c08d00c60324395881d0f6a1d0c012803b000e000c01e8441032648bc61b8457036a0a4c05e522f811a478e031913a9a03002436a85b90a3e143c68051d18012168a8d5d1e3171544d61f486910d32184c36a8d3119ee35246a191318dd617e45c7418f811a018c26a92cf01921cb440b87ab0e5620743a18271004a002436a86d7250e21d40cb810b002a043c1f6818f18f12e46046806301921ca440d876f19e648bc9464b8d9a86140c63c4ab98daa2e545c886531719224669892af1a911b3e5388ab92281135601280090daa0ba426a806f250a0b54367847f22620dd489a87650212039c44b8657112144d695a8025225e361a898c47f05aa0fa4559924b11a91b3e26a82d500121b3c0f691d1070646ac8cb46cf89aa0b5400486d706fa1b3c26a82d5250a01bc174802500124b341ba9291226a44c496852918eca0424559929101cd44c636a86d722614b4636a8d2d1a321bac084889701cd4b362488493238a4a7c96492af1b0d4b262478d5ca55f1b5436b83550dd62b4294fc493091e363a8e2c48f1a411b3e26a82d500121b5c1be86ce95930324959872a8d9f135416a9285004a023400480631592492c63880c90e5620743da929f238a023403184d5250a0b54564924b18e20324037802500121b5436b86cf22630d5443b913095931354942808d00c62b242498c7101924abc2488d66a55f1cac40e87b509261354942849107792b2626a82d5250a0094046800900c6124c63880c90e5620743da8ac9253f34643b28ab32342357a564c08d00c6032401286d50dae4b0c367c72f100e1f8426a9285004a1a2436a869115921bac2d385bf0dee32e45cb83850d9d4a4650f8d5ea26b4a1401280090daa16d46c34d799a42147c2878d7918ed361e36a86d71b0e349c6d490c106aa44d46ca51ed8b6a359a8e2c72b103a1ed426a928500121b542da83bd804a02346d48d27077a36548d0c3972529465e0f681ef1acd135600486d706e61352898c10901cd28068d080c88a730b1c89f44d5804a002436a85390212135423f924b237e223495744d58a720424012800909aa359c8f88491249622346ae90b925c9135629c8109004a002436a81ef1402492c3b2888d1aba01c48608d5f143e039c16984d4943f1b5404b91ed112122363b28cfd0daa1a6434886d707d217e4309888b111a2e2c5668b8f01ce19341698b8d1a320bdc1398a1e940314e467e808d00c6123424784931abe35745388765072e17e4064872d102e1eac1f784171ad514e601280090daa14e423f85b508fe1b5450092b51b52122424291312549280623f924a8a732c0429c489585fa0a3229cc02500121b5436b91c5249614e46858d110dd604245688895112e039c1aa92908a7307b40468063238a492c53880c90e5e201c3f080250daa1b5c94f83e92182280429c8355159e465c568453980e2002429c92c79a4e4b1608492aa8a7301c40f6924b004a002436a86990d221bac92c88970b4e13e408480e705a614e420592cc8a73009436a86911606109469290e70a722e5a947c1b9251d28060f6808d00c60324395881d0f6a1d8c3a180250daa1b5c564912d02120d5410f8a01088221dc0ca827908ae027c0da8293017630da94fc02500121b5434c86910dae184c95292c50bf2222c5c58acd171e0d54375864d1a4e4a7c5c6524b85b2492a8e2c49314e247142479256a38b009436a86990d220fa430991c51a16344466ac6eb19aa2e3a8e2c1ed011a018c064872d102e1d6407280d9004a1b5436b92c70bf22b345c7835506da1bac69391c504c54b1e0f6808d00c60324962c0250daa1b5c6d48ac925870d5495fc6e915a14ade3d492b3903a1ed2955c09705a6039a228c09908a14a9636a86990d221b5c6c38d8f0c26))))) (q (q (q (ReplayFast.packedGroup 6 0x110e17284932331063e1bb80c1831e009400580eb018203c436a844323e2308c3b28d67107630f2222ccfd0eca1b5434c86910c2635742fc8b8a88871b5c36a80250f32063e012800b01e6030407886d5031e32f46988d49249e350a0c7c025001603ac06080f10daa44e460991f5031e4a149278d26831f002c075921d01e2304c06091390012009436a818f077a4a94038924f258d0ef636a86990d220fa42fc861311162e3c37592c6831f009406086d50d321a44247861324ae17e45c7818f0dd6105c6d3418f8daa2e2c5c78aff0c9a129455c40c18926492c00580f300121b5c36a8025031e1e64698400b804a002426a80c108fe031c1de884704ae002c22284891a02110c673484786ea0ef2390c06315610ef6060847f001201cc36a8721077a4aec6b38d5d0b72422428f850f199d1e661aa8982877b0ef41aa86d7004a1b544c147218e420ef4060847f00121b5424391ed0182121c24084d5004a0d5489782710daa1b6436b8d9510760adc6178751852e280a390c4d501821b5439091b709061b3c6a147218182135424084871a76362c6a143bd818213541de92b50dfe1224242912f0e1f1b548d946ff8daa36a4367d089071511168dc8d48877b030426a800904ce0ef4913848306b2349a1dec487130e362c693426788fe168a0c7c5a31a29030626a8025031e0304133825700161b3c1de844380c601cc36a86990d221b5c4c189cd1392194c13986310c9a271c8f090c10c250ef626a80c104ce002c3678257031e009404681850012018c36a86990d220ef46808cf3139a2724329864d138e184c1f4922723d2464c06486ff05e10ef600480c10dae48aa133c3750181065624986688183063c26a8025011a002403186d504ce030494285a501921cac40e87430ec61ed4221870f077a06543b28d5d2182357c50f8631252a111400a801708ae064c13d81b505260a5c61180fd0175065696685a504ce023436a86d706aa2b3c43b8197032a004c086810f036a09e41498297052a480c423922d255e18c46c390b91b050ef6387844304ce0234031818f09aa030494285a501921cac40e87b50e52206c39080250daa0ef43b291a11abe026441d848d0f32308a1dec70f0886099c0468063031e135406092850b4a032439688170f561cac40e87b50ec61d0c01280090daa1b5c1aa8acf15a221dc0cb8195002a004c08681b504f20a4c14b82950ea2211c9578653077a0fd4424c4f90b71211e6338c3719e2016c5c847518dae1b54012835510ee2b4404680d3092212341de92a70dd602d4633805b19e11c3e2218267011a018c0c784d501824a142d280c90e5e201c3f0802500121b5436c8d2d1a321c3c96687510b72361c375867b1a5619c45ca47519a5a009427c8d7924b2361a387c0c1250a34642218d2d04ce0234031818f09aa1694064872f100e1f84395881d0f6a1d0c0378025030a002436a838b211249541de8d7d24b1110e133808d00c6063c26a80c1250a1694064872b103a1d8c3a182e308861c3c249866d226617b46ae917d1ad51c3e171806f004a023400486d50dae0d5443b8197002609e414b8493109219b407388470bda03f4619913316ce309a221c2e3250a124c33691330bda34848be8d2a8183099c0c78025011a018c36a80c114e20324394872b0e5a206c40e88170ede1d0c3b187b50eb21d44221870f1aba33f43b290c11abe470c94a85ed072a16cc6ac470f804a09c49668a7104ce023436a86d706aa2b3c0cb801304f20a5c901870f242a3442387c267011a00941aa819702161b5c36a887515a2002403191c3243e055438744438ea2099c0468063018229c4064872b103a1ed4394881b0e2e135401280090daa22446ae92c91a3243042218d5f01a21e242d98d5900860e5403d84410816115c25848918ea2030426a80250db2225c6888d091122342a44bc75104ce023403180c114e20324394881b0ede063c01286d5112e025c5808c1901ba03942f68aaf243e2732557c18f011a018c064872910361c5c8968d8f252216cc03d8d7f0816106c20392d11b45225e3a880c109aa009400486d505ce34b49138d21259a10d40388cb51b0e1bac44b8aaf01cd306604b80c90e52206c3b786d7222a08646b14b01812e063c36b8b008ea3099c0468063018229c4064872d102e1d64395881d0ec61d0c394881b0e2e063c1f4875118320d5467e92370ec9306634886990c26009404686d50dae2b3c5688877032e06545668013021a06d4329827918ce4474149829700ba30dc5c8c0fd01691d4634880c10d320fa43098a7104ce063c012808d00c61b5436b875119fa34643b280970bf22e2c88a8b8f043219344a5c28f05260bc23a8c02501821a4434c83e90c26099c046806314e2032436a894b1a2233cc3a88d7119aa342a3a8c0e5091a1d441cb8d0492970304133808d00c629c4064872910361dbc0c78b9112961a4434c83e90c26009436a8c190bf246ac55c4c19811a063c6b88da9187e36b25c8c0c10d221a641f4861304ce02340318a7101921cac40e87b5031e1b5c06c80e5092212345c88b0196020a325c8cd2d077a17e495140c184ce1354046806301822e4496780c90e52206c38b8c191aba33f410f91170b6635648c88d6a9833023403180c90e5620743b187430926063c01286d50dae) (ReplayFast.packedGroup 6 0x1bfc394c1b3006a488a37fc87b0b4610d400580631966328464d91f3091203cc24691b5073a329c208928d0e16003c12e45a38daa4304005800900c6126438191b5006a0e748858ca7194232a464d8c9d00861044079807b0e2e206c3aa88972385110e2d186ff250a2acc36a86d7012a00240d98113227a1e642d186ff250a2acc36a86d7012a00240d98113227a491c94284428dff211c2d187710016002436a86d714e21ca404a913d0366044c37f81f1004a320c24d85b90a1e49b464446ff8ee2168c4238a710e521b5436b8095001206cc089913d0f32168c5388771108e1ca4445894b0906121437f494ba34a1b5436b8095001206cc0898c13227a252c04889c8929731e40af8c4a91171b5436b8095001206cc089913d184e2bfa394c00b001232cc5598ca1195632a464d8091090a1ca40f88025217231a2394c0f3012e002c92380630dae0324394872d1036205c3b78759111631a419e8a0104b6192c10c894a911703cc04b86d7111600cc6b1488b801201c40aa48478b46211c9428c331565110e44384430c622b42443cb01192921f669d8d150c623522423c00b108e00942488c3a908f1dc42d18a71108e1b5436b8095001206cc0898033227a21f42da85a314e21dc44238095227a1b5436b80090366044c55885a30ee229c4423913d110e1b5436b8095001206cc0858c1307d223544458987234a272614991e2910f1a6c34883e90a5a1a6430980911b3232146ca91f90a06221a4c3cd3b253a31e45c680912345222e423913d18260fa446a80631116272460c808f043e47e488a487d8dae03945c8484787d21a4434c861311aa002c36a8cb31956326c43e85f90122002c65080f3199232bc41cc6eb13d5168e00580090daa1b5c24988390b4601bc1719133195202548b681b301ce044c61e45a3892630ec24986d5001216d43b884931072168c04a913d00121b5436b81b302262ac43b884931072168c04a913d001245b460986d50dae06cc013811318b20b7c01a887b130e211c62d8aaf0f31316e348869b080610242128526955f087c047911709062aba62cc009188b039c61ec6db1889168e43d800b00121b546558ca91936168c2dc851f0a1e31a40b68cac8b47002c00485a3193a087c0488ca101e6018c0128caf236244d241cc49300121b6c36a86d7107202548b681b3004e044c61e82e301ce311608380fd03bd30f62498839227a30ec3b88c130daa1b5c04a80090366044c8e982df11161e6261dc00b00121b542da80249827002407880f3237633ba445c3970902024443d86d50dae025400481b3022644f403180c90e561cb440e88170dfa1d6426a888b156331cc0af8c4491171b5436b8095001206cc089810b227a018c10f8019007e30ec19e913e9073124c3b8800b0daa328465582c3012220e4171866d0bda32c45b3887d83ce00948448c9690731dc40058ca100121b542da800b193602441618025195e30fc65845a5a59e169468a47718016002436a86d70ee23294921809511151dc6060800910fa2ac494282d50ee220e2558c87d0016002436a86d71562304c04c90c108aa32a401a81b298272ac40608a7110fa0024609877105a630ce36a86d7012a00240d98113227a30643cc8c278daa1b5c04a80090366044c89e92470c62261a60cc6d50dae025400481b3022644f457f4c138016491c0048063195232cc64d8cab156601c4048848524c210e4169927f1aa232646088025195e086c07586eb222a192c4f94ab190fa1b5400485b50d22030434c83e90c2629c443e800b0012018c36a8025156210d404c8455006a0e441ce910b194e32cc65791f30822122437583ef11621eac40b872d019203ac41d8c1095631a44060869907d2184c538887d248e002434d88d5183244f43b8852d05a627240478ab10c6247e46ca8c850dd6304a558c6d50dae025400481b3021644f40058025192a331c688833d234603c40758ab098331a4434c83e90c26002c0048cb3193632bc55981090dd617e404b82d3115e039a3b8c6db0daa1b5c3b84ab380164ae243ed2470012039443e928518324a7c8e286311566123c6c14c1981ca037c060928510721b5436b80d9001206cc01982690d321a441f486089717023c8d148398016491c0048cb3156620e243ec00b0922039406c80c100121b5436b887d183244f40d9803302260a445598b8a9833123c654487d81ca0024559887c9827140c5bc487d801600940608a7101ca036400486d50dae21f489e81b30066044c5c8c29117152726348869907d2184c6938a1f139121f623f80e501b2002c92386d71966326c6558839012210e41488c11043203ac43e4847908e320a5c5d247130e2bfc3188798960318c463b4aff992a2b460af8c668f331e646424ab199ae459c61b4aaf991a057c6314a1f9a5a17e467949c99a5a33cc63b86eb067a2a924c3c44318ed260e1668cf2912f17d46584891a486329436a86d7012a0024445c1b30226057c6294771812a45b40d9802702261dc40734875995244f40d98c830226211e0af8c588f33057c62d477181f604140ef44d5a27a31dc36a86d7012a00240d981130887057c623418fa2e61c5a060c493249500960f881f5191a44f4657400b80121b54012800b01d203cc060818f19de024c41d87710886095c67b8d471a71)) (q (ReplayFast.packedGroup 6 0x6ba2d4c6910d32184c00486d517c6301c5fb8835226230022d1d1a70e4906be014818d804201f204ed1dd0149005634c86910dae005404e92b903da07ac8cb8d5f19fa34643b28c7f217218c43098d5d088a17e40c68ade813b06bc65281f1004a027463441af83da07ac8cb8c7f013b42e42d14015835e465400486d5002a030495c86ff0cae02745f78d5f19fa1d9463f81010c621c1419d8d4b070a16a42da870f80122fbc1f480710daa4bac2138081009e01348ea833f122916a624d85a88e0b043c10f806707d21b5454892eb093616e427c81530e72201c3ad927d04c502760d786d50dae0d5404e8d05190a3664033821f021e0cf453b8a750dd6194c6ca8263093616e43ae84f90c9f1f8c39d8152813b06bc1f483550e0e040404e870f067a324464a443f8312361c95783850c9d06262b59189067a342a04ec3550daa1b5c435886d14de29d421e856b110e18c421f810f1a2236a485e821f0b7213e40c481530e721cdc40388170e0a1d9c3a2801904f2064401d809d052606d405a8c368caf1bfc06092b90d22002434c86d70c261ca45f78d5f19fa35743b2806b020217e4318865708891ca634880c10d32184c37f92b9002a1b5c1aa87291a0a32146cc91f9067a29ca394c6ff01824ae456584d48ce71b5c19e8c83192a221c339470f99223442383c0090dae2f8c5ea9169180d1bfe06092b9002a34646798c771a5a0cf422183e91aa2195636a8d2725d216f63758a92888734b434c86911a42184c50f86e715490dde00486d50dae2f8c5ea8bef106a4b5a00ac01501824ae422a8443002a030495c85bd0caa42e41f48455020206bc36a86ff1abe330c97587650c62109c8eb8377122a06e461146ffa1720fa495c91950dfe32446828ccb0e1e019c95a8d9d084e03241bb80ed18511bfe1aa90b907d2040436a86d719ae10dc21391d706ee23e437dc1b9186d110e03684428cab1a4434c861308aa040403686d70caa357c67e8d5d0eca22342fc86310caf2b7c0c5892923aa01f232ac6d506aa19546cc87770dd616d46ca46558daa16d426ac3550dae13543188ae30dd61cc226ac6910d32184c6c78da90ad61352327cd11066e35522dec0c1002a12442d4c48f0b52357c6ca8d9906aa1bac3bb45a98b52359c6d483550c621cc22d4c6910d32184c2b592cd09aa1114318876489ab1b5436b8355255e47ec566445580121b5434c86910dae2f8c5f78bf9180e0d543188acf106a42e4309867317ed110e0aa801f22190ef62b580090daa1b5c9618bee802b00540048be500da44348ea909c86eb348c696848519e6019c36a872d0e5e205c40387ab0fc20ef41ba8d26877b00245f28d231a5a121464e8d190dd615ac1ac85a70b5214ec84e8d250852475a1accd2d0d321a446908613143e4a8a00acd23018234b42428cf300ce00245f28101193a01b40d7919519720d6400a80c901da09dc60d4377809a04040368080802b34b42428cf300ce1b5439688170f5600541bad0b90b72348427c8397143e0fd200ac72f100e1f84395881d0e8634b4242800917ca04046798d191a4e15ac3998193077a00542de43599a5a1a6434891c50922123c50f8d270c264a8a043c053010d09d60269162835f06bc16482c719f906be4c18d18801709e4009821f032e34142b58d0a80131b5c00482750f4209d400486d50dae06bc04c800b036600d422a80e5092e4614327400b84ea002c00486d706b2460c64e435986ee002c36a81af218210d413a92470d321a441ac82570c2647cc3c68949107645d21acc37504e906be13a80090daa1b5c2218095036600cc8de8443001244f41bb8275248e0d6412b887d035e459c8ba808309aa18c414b8c28835f06bc923920f0c6248ca1acc27505ca46141ac864fa27a06bc327816503e63342327cc6d03d23232221c27500121b5c8c1827500121b5c22145a3893e364a0d7c0090c9e09d42d1915d035d168e13a80090caa473460941af8c9e026400486d50dae168c0d9803508aa03940d745a38c9e0ddc36a90c104ea002c03186990d22326c6548ca10582168c12b8613091217e495888572449193e13a864f00124572327c2750c9e195494d8c128cab03cc07882750016496c64b464f84ea002436b864f057a0df2327c27500121b5436b86ff012a06cc01991bd0df60ddc13a924700c601cc36b870704ae21f424484850caa193c32b9227131609cc8f047078df611fc36a86d70dfe025400481b3004e45b413a867d05ca311237dc6ff04ea06bc16e86fb011e024469146fba48e0ddc13a86ff035e0b74172887d04ae135431886fb1a0906be0048275230a06ba37fc377001632846558c9b0dfe11fc2418d71195d1bfe0058cab012209d400486d7244a110e5638ab286ef0ddc13ac00b11221dc400580090daa110c37f806f250a16943aa82750e0e009213ac6d52182026400580090dae09d43948ca884eb1b5404c80090dae09d4394800b0012018c36a8ca118d2465465980f30912032439688170f5612348da8391073a329c20883ed09f2140c2dc8cae84eb002c0048063227a32848ca8cb301e61224064872d102e1eac24691b5006a0e441ce8ca7082209d23aac06f09320b8c3d346ff8886002c37f8025092e30ea37fc6d50886430404c800b00121b5c43a877108861b5404c80090dae) (q (ReplayFast.packedGroup 6 0x3bc07f848f06ea032227fc0090daa1b6436b8c071a5a4a5c6d4843f0ad60ad46788295140501fe03f8d14888b45fc68844438c6236a21bbc0970db21b5c8ad828c83130ddc00a8189012e0b7c36b82910416086401b8029004221ec34c86910d36038c0fc81fd0cda17b4221860f214e149c83f444383fa07e40048be318022f54033825d021e0cf467043778db200540c4809705be1b5c1468291044a0aec10580f90052209213cc06725b506260f6801503120384071866d0bda09e46828d2306ee07e40fe8c85088a36521bbcd23043e019c69d8ccb01ea4b6a13cc18901c6038433680cf01b6005434c8691041607e40fe83bd088609e41bb444383fa07e42f6887b19e6349c63b8067021e0cf46708260877b00541de843d00fd0ef636c82b700121b545f28d1519e6349c63b856b067a110c4fd4279809a479c3074189802a21ec0f6808d001206245fc8d051a46019c10f83550716195c6918d3b0daa1b6436b82b718520a5c0778a0304f2281c3b1881d0e5603242d090891b29062600a86d50416422437d807f087a195c1de400b809a0d5408386d5211221ec0f6856b001620743ca90a700d6041c36a908910f607b4348869b258245440c4400b811a1d0c3b1865500150ef636a908900120ef4600443d86aa005443d81ed011a1b5436c86d7056e1bfc27f829701de280c42f8a050ad610f468580c9043e1da237fc0090daa1b5c41a8751179d01fe1aa81070daa422400486d90dae1a6c5f48d4300d615ac43b843f056a33745018299183e013405c908d00fe420c85383cb189634d469f84d715791bee0048be5020e085c8ea90988dcf420c23e46738e5e032232bc04d2131195614991d9211a06d4631810d0321168e026806b22c513fe36c82b70daa1b5c60f8c2f0ad6280c221cc15087f014484c420b8716005600486910dae1a6c00a80d501c207841058ca519562f5c64d809100ce0b3406092b91966498421c828d0522121464c8c1105260084023843f013a03b49658c970b261bac0fc90a718d232b4293833d09fe2a2a21fc00917ae11648418ca68417005407080d500121a6434886d7088610fc5f780c10416168c68c420b887e03048df876514e2005467e92391abe00245f7844307d2078406780db0c62195410592d5084e457c033800917de023461180ed01921cac40e8763010209ec028829919c5082e63f86d504164bac548833b224d195606781f9040e1c3a327c0512189168e14880370c9d10fe21f8443001248345fc443f818229c4221801501c2035436d86990d221b5c2d1843f03fa195493084390522076c01b864f011a002436a8be317aa301c5ed8bdf179e019c19e8485008e06e407688f123be10ec4764655802a10fc0fe85a30182110c06780db0dfe109c8af86ff0db61b5c0ed865506aa195c31888fb067f493419f46578dae344466b8c37192a0cf40dc88ea8cab34b46798c1b18ee32e419e81b90dce23ca21fc6910b46030422183e9002a038406a86990dae082c21f8291006e16f4327c60b210916f600486d517c62f54603883518020cf42de443f8caa0d5421f864e8cab34b46798c77067a19522d1c0c108860fa400a80cf01c2035436b81f9040e135421391d70b4600840268291086d168e06780db010110de36a86d70b460d5421b8d87255e23e437d8cd6886f1b5c2b5843719a230bc31881b911f5193e36a86d714ea29bc31884368b4734b460d8cb9251e349a26ac0090db6301c41a8c0117b64abc5f2843903b64a3c5e74445867a043c16680670daa1b5c1aa821f14de29dc131859f0c9e1d72221c08d002a078407191c71b26235453884431abe33f43b28d5d24720e5c2fc84d518fe043c22286311a3247d49308ce3008e006437e881d0e561ea406491c101da31f2222c69119fa038c6c987651aba17e40048bef0d32184c36d86d7088a2b7c2b5818b1ace24a40fe924d03b1135667e80e31b261d946ae85f90d221a6430986db0daa05340fc878b198615ac22286311a3247d421c81b903b6244a221c691002a038c6c986990c26038406a86d7088634146cc91f90e0e038c6c98d9923f21a4434c86130db61b540fc82071b2a1bac3bb8b8f06aa062c691892b0872076a221c01501c6364c53886910d32184c46a91c7011a078407080d50db61b5c32b84d503fa1cc4221827124c210e4146829103b60a4c10c86730e6e340c6398cb7243a33641cb810f0372011c07680190b46028239bc33d190631b460785f901da4452339c6731ada4824339c6d50dae29cc547818b11dd110e34886990c261b5c22186731a0633cc68783550c622ad2398c6910d32184c36d86d50dae344464a8d8f067a36b42fa8a73151e4a5c0c5843903b623ba26ac01501c6364c06780e101b6035436b84d50b520d640c682908e0f321419e8a7315422a941aa864d1a4622545514673867a19cc1aa8c7688871b5c221835522ad1bfe0048be506aa1c1a32bc01501c6364c07080d50dae081c2d484d50cae0d661ac8d26802b0054004873117dd005636b8015012e0b4c14880290e661bfa396c72d154e194c3258aaa8e67042424780e68e63005404b86d705a6195e32b82908e5b1b545478aa1087629fa37fc6d7002a025c169829100521bfc394c1090e0b124407346ff81821b5c00a809705a60a442d486578202) (ReplayFast.packedGroup 6 0x1cb40508c9b18d20cec65140a1831609da022d24700160114050804d2256458a050c00b05ae1b5c1be820500fe08240f080e30706028464d8c97195e327495c8c11058e46c433680ed0889028636d800b0706076c10582d70dae0df402280e30daa028431891410cd20bf419f88f904e62362050c0a11971082e00582d70dae0df4104856b0182082a13bc43b118506ce3ce87b881932ae432683bc81431b5460d81b9119101f640d8740808b002413b40158db61b64373400b802a002c04a80090daa1b5c03e81f70366009c00f910d17f22fbc04881f722da07140da9167227a002436a8be917aa485c5e78bd3058601940f8804506b20284391881d0e560324241908918010d660048293052e46945f2407d8716005600a806f0016491c92980210066442c067807d002a4a140048bf904ef2f940608631180d082e2218d26831b00d41f241898dae499a00ac00b002a1b5436b809503ee06cc00f802722da0714082913d070a01f40048bd517a605845f5401580160054004818917dd005600580150313040403580950db61b5436b807d04ee007c027925080ff01940338c72802b491c89e809500121b5436b8be317f22f6c5ea8067059a02440f3833d0182301c242863117ca4694930843905a60a441498bdf179e00cc0768047013a442c21d820315261bac600400b80164a1403f8cab257200546548069090206241c58ca1194a00245eb80ff250a3274164919500de10fc03e8c99003e00ec0268053052a13546088ca718d203bc22c81f10139062603f800b250a030495c407f80fe002c0c4818d1a6200245f780ff250a34646af806f0db61b6421f807d19c60ad4027804d23aa014c14a8c5318460d646ac418d801206345f7407f831201fc07f800b041601bc344869d070e10fc042807d0042013c199843700de1a2434c869106a209ac36684290c111356037843d83f2055221bc07f001601bc0c480ff00fa0084836407f886e0d54105818900164a1403f800b08aa008421e407f80121b54603908900fd10f6942843d01f2024c0048be900de1b5436c86d705c611541118bdf056a0a5405a8a030426429441a445585c645da21ec00917d21b5436c82b721121bfa21bc20b001601bc942818900122f9407f8d231a2a1b6c36c843f00fa0ad4027804d23aa014c6238c1b182a34741acc47d0376116446b420b8312002c060820b086e06360378359031910de0048bf91922301a105c189020a002c942806f00122f9413b800b250a306c0048be51a46062436d86890d3a1b641c28d170416336c197818d009e47540298c471a3a11f40dd831b08b2238a1acc02124a509d60fc80e6841701bc8a9418d820a46320c4c38b00164a1403780090d121a6434886d905aa0624060818d17de357c68c87650c62082c6ae86091ad609a42f880210446420c67185e51ab217645da418d8182062400582d5250a01bc00486890d321a4436c86d7031a2fe46918d9906aa082c6c186091b2e09a42f880210446420c67585e51ae6176456d418d8182062400582d500de1b5434c86910d360634080820b0c1209a4010802f01021ca421883588417124408086db0db2109c040804d00a611f4258418da50a00246038c9117c906260059285232a01bc00486d5232e06245f78d5f1a32330c6b38101090615ac060876518e218c4447870f1aba46843da881d0e5603240768277184506260c68d9501823664375800b250a348c665800917f21b6c36c81890c9e30a40ed82b919d606e414c88de831b002c06084d502020b54942806f0db61a64348818903b610dc1f48609031a09a20c4c101231d005624e91328017002c105801504ea4ae4004818917ad09d636a8454802b082c0058cab012200546528c9b10f632940128ca100ce32bc8d8800917ae01ac21f8c99087a09d460844ff812e41ca222c5ed2561002e00a86d50016357c1059089088911560fe87d8888b359c2b5800917de10fc0c48d3119c61b5436c8d19056a0a544a1437585be19b2173c06b05cd0d662d782070a510b9e028808080171b5410590890015062607f806b012e1b5c21f82e700f901fe0048be5106a4abc600400b8416062400a887b03da0234004800b17f2341469d8d9500d610fc03392b519d610f413a8c2880170054105818900121b54005835906ea2f8c685806b0ad61bac449827500fd0dd61ac806700fe195c00485a9106a300437585bd03f21b54038809700121b6c344869d0dae1a6c0aa815b0066044428b828f17a613c41528b4b066604bc52c407f890a01fc04b887b03da023436c86d706ee037406880e106ea10fc15d818d051d10f614d80ef22750ef63258b8e86eb002441a8c01242e032439788070fc2496427c815b0b790d6603f887b03da02340048c071b5201ac21f92b506b209d461b435999e203bc14d844480ff025c00486d717d203fc21f807f05cf00840269269051d01fe004909717d1002e00a820b0312002403f84ff06b20b9c5f18cf31a1610f400592ae86b3005410581890db2033c0fc8213077a16f421f82b523b10b9e00a8189041601fc27f848506ea0b9c32b85bc85cf082c242837501f2024c0c4801505ce1b5436b806d01ce0d6422a83550c62002c5674359891e0d621bac067002a082c03f818910f607b40468009077a10f460d8be506b2)))) (q (q (ReplayFast.packedGroup 6 0x1d325fec0670f5e472c41b91cf001e09725fcc091090a1f525fbc09301f2039a5f9c01f04992fbe2c3858097d70e6c211840097d3016405b4be5865a016c1294be3872e105c5efc3ef031e01ea5edc2c505a23a023fcc1fd020e1c123d6c0650a061fe43d6815297af010c079841d00f52f5692280c906e12f4e2d584cb0af52f3e322847c976b034c06886689723047c18681aa971b07fc0aa4b67822607dc0e281aa9603093c128830f0661244e1cd851f122521de14a821d10ed2bfe218808495c7145c0ac4adf8cee12da568c5690b5d2b3e2fd86010d492b361c28105211a073c02a82af055602dc4c48acb8b161aac3714ac78b1a1b8a55ec33d0f112ae61d383a50d492ade8aa825c956b11d40e980b695670e841ef4ab1891e100a410c821028d2abe2128406922b1f6c2b6425f922a097a553c49b04ad2a96016815495470e6c550c51711e52a46036820501cd2a3e019814094ff49ec0514a75840e0552539c01f212d09d6036827494e319e43714a1f8b8a177a503c0e5096128162b4819694070d540f6819094030dec07349fb85ae082439449c98c7a41d2494c209125126260a1814b022a0cba4c3c39307d9260e27c8156887b0814036843c9297055c01a840092871eac22d4659858217cc338865892530b948524915a3920fca489c49b080123ee82e848b20b523e62c584f091e7123c20048f1891e12c2477c0fd03aa11d405b45e18bc21b8a476c39b07bd23ae01b83e091b31f5413e87170f622362471c22904a1236603d800707d9235e35386e28f1b0b042f98671217e0972315c25d0eae1d7c3c687b10f460efc1f885350c5523562818152918700cc12a4897a192093244ac0b50172075422148938a26056a448c35306f9223e2c586e2911b01ec8aa853891171c343bc4887891e095a43ec2e510f712740734877857e47f413d4875884e0b9a3e0c7c10d0921b623a86e290d703f423980b890bf041c10b485783a61b8a1d0c3a1073e1a92423c2b10dc520d60279096904316340ed481d81de011c14d808a9037041c2584819822242a240bc261102b47241f7408b811646ba04ec08b0139204e03391149023019c50040ed81da477a407c09116cd20361608c3e8e430b04390470b80d21c2a405c2c305e520260489294900f02448d04803891649623fec06924351fe624191c08fef01c488247f58b1e430a3f7c6d7218d1cce03887328fdb002441a47e980b648ea03dc06300f50646046819084b7019c12d40a58116029213dc08f04f5064e0468192832f02340cb43f180d20fc21f7c06907dd0fb603483ec87eb01a41fa43f380d20fca12fc06704bd098e033826284bb019c12e426180ce09820a9c06502a5110604884408147022c051427f811e09fa223c091088d0d6635383588fc701b48d447e1903220423e9c8190fa51f7e40c87ec8fab206c8a647b39036200a3cfc81b0f651e463cf87908f071e7c3c1476d8f3e1db23a7c79f0e9d1cfe3cf873e8f971fa43ef47c18fd21f523dfc7e90f951ee63f487c08f6b20343fe47ab901a1efa3d3c80d0fdd1c36410870c8f4b20843fc479d8f3a202a3d1c79d0fed1e863ce87a48f371f8c40447998fc61fd23cac8070fc11bf640e86fc8f1b20743d14753903a1d4a342c8150d091e2e40986848e1b203c34240198e1a0062384c70900311bf637e80188f130d540f682c906e114e603385388eef262446a477180de494a3b5c6bd21fd1da62c690f88ecb1afc8814763812e436225cc09709711d7604b90ce8eb301c483f4755820e424a226c099089902f604980bc8173024c05c45e58d521792199c6ad0665113e04c844e88a70264229426b80de09aa134c06f04d109b6037826c8523025c1484289812e0a22145c09705150a3604b828c851f025c14743638dae0d8a278c6ab09e115f636a857c8aff1b542bf45818daa16022bdc6d50af5100e038840282ab01b40aa415b80da056a042c06b010902de04980b6816b024c05a40bb812602ea0acc06d02b1055e03681568bc71aa42f145eb8d5217aa2f3c6a90bcd17a635485e889ef1aac27b44f38d5613ca277c6ab09dd13d635584f4810301ac04043318d5a0cc219ac6ad06690cbe356832e8da31a9c36843698dae0da21b2c6d706c90d8636b8360835b02540d641ab812a06aa0d8c0950361160e36a8582880b01c4202440780e2101a200c0710801005621a80148313025c0c4402583da0092044c00901111d4635e90e68e871ab48584741874642b239cc05121211cde03790688e630024603472f80123002396c00917f91cae0048bf88e4700245fb471180122fca387c00917d51c1e0048be88dff00245f246fb80122f8a373c00917bd1b360048bda8caf00245ea465580122f4a2dec009179d16a60048bd68b4300245f7444580123012221c4770dc510f61728824887307e421bc06d229d10a6406876a8813190437143bd80da10f21acc5590d7e1b3219fc2c301ea0baa13bc7110ec5095e0388408841716d42db84cb0b0103263f1879a808b0b3403381ed2582011489f40a1a5161d72022c759102e1e5a00ac00b2536491c00582d70dae0df4071804522860bf4334878904ae1b54064800b05ae1b5c1be80e3008a450c17e866904ae03540c480210db60e0c21c81db041208141bf8009106a10ec00a8789156e) (q (ReplayFast.packedGroup 6 0x36c46e08daf037236fa6d8cdb11b6606ec6ed4db1837a06dc6d84bdf8c7a113a002c017000a2f7a70bc63b0bc537ee17e838e9b93161c67e488582e23c7a437c6430dc5212e445831c90874af4177483f907e212c06f80db0d7e16da41fc83f00e201b4292886f10863dba437c86f0a762142437c06d107e01c42928884909720fc873416f9b9a05bc6f0483f907e21bc42548af82ce36f244ec15d1b9d223e447817b02ca05c4753488f911e3b040b58e9e911f057c0bb8f1490e7098c8ac815290df037c06d85b50d4e1b5406f80cd096221bc879484b909601ac397883f0d4e037c06684b110de223a438c1651f3521be06f80cd096e213631e84b0909720fc2af86bf21de20fc2af86bf00e201b4296869f00de183c426802700360d3c0a3886f1096057c0b28ec890df01b40358dd710e637a2426cdfb00e201ac013801b07020d3c0a388711c4a38c4437884c90e301c4425815f1dde3c2477d833d109b17d4438484b80e201b47ba8f61082e212a41fc83f109921ce0ae8dc890df01b40358dd7067a385a426c84d0ab6036c06f85590b6e37ec35380711aaa43bc34b889d10e619dc33a838f00d61cbc06d80cd00da085c37181d106624234427ce0d1e9e057c774484d81b6037c2ac85b7115e20fc6aa889c907f15642ad834f109e2144426886f20e620fa6fdc06f00da01ac013801b1bf63cdc0b5815f1fba3b741a78146915f037c06e807100de17b4335888990e63fbc7f485f11fe121ce43990550be6415a439c5f50bf24192437c86f0de621ca442c8890de6221244ec8af0de62272852c77b063d424e2c486e2a12304bc91e87810f7e3442421c84f02a2210a633c643048e319c197508d90860d1c41f50838b96183a83fc6b70f821412839c4bd20da438c86a506d825e31fa834d097004245da82ec2c110251c2e385825ca0b716240ef4fe584363dee167825c9eab16342774d99809a3662761c023005600c401b906b09e53ace85784029d3b12742014e8181a603443364e75821a06ec0c94e71a20245da734c56b032d36b60f5810f02a536a61c083609b4f13341d586a49b470b1c1314d9d83e2054a5e9c58708922f4a6ccc0f70101219624c83ab089d20ce3d28778905f2194417812f10652196095812910c9359e04f8d669b2f1b5c3714887910e10ca6cac04f22310f2e2ad83ca8d030edc26f87c90f9a1e9c3c185df0d020c826c9c3b71b1f171c2ed4d8b899615ec458852c9b0f07ec6504d838dc2076c0ec8055017135fe2e585e29afb116c6bcc7b90fe135ce1888137066535c632585c90c6535b632280b3056d35ae1e183d30071359e0e1874b09b9063600f818c9ac7016405e4c6998d21fca6afc093012e190c12382b8956f2adc03d4d5d825634426acc37d070d33c62ac8cf09aab1af48774d51a02e3d5419d8fe49a9705447a78f1d02f6375a6a4c303071d351e35f90ee9a871a1469fc7bf09b134ee31d86e29a731e9c3bf4cef8126025c17e8cee9a6b0c1c18f4d318cba1e6c9224d2d86fa0e2a695c0d901aa026404a8cf30b6e15fa693c0d701aa0264692c37d0015217642a86f310b9348e21d856c9a43151c87a4d1d8aae346635f90e69a07026404a85851a05345e74e8e3703723a7a68ac6bb21e1344625e853709b5343e25f8547025e342e26d8d09863e34163c187cc9043024c016801d012a20840eb4d03898a1602680c6e103b52a9606a8aa499df18fc15b478f8f6a1e3a5f1c48117c533ae6778ceb1d8606ec7384cef99de3dea67ec6ad0dc533de2cb856e99e7026404a84cb0b0133c635f86d099df3acc0de8e6899d706dc0dc8e4699cf06ec73a4ce3883a17644ca4cd785aa335a670c0590171263e4d989a1076a263a66ec23104661a9266dc6a504660d9a66cc08f057e491266bc22304d133562db80cf0969111e240839707ea4adc2234cd1890a0e5c2fc83f4999717e41f94cc9889e466c63ec58718f9331e16681f5239d08ee10d823a998714741d28256997b03ec15180b8997308041af81aa996f07ec0734cb5820a32c60fe80e6995f12742034cad85a60a2a144c2d3054208941444c37899630da653c5c70bbd3296727816d1c6d11062b584409947016c0a34ca1812e0b7407346fd8dfa1c6264cc2fb0c8a02b415b4277857e0bac13b9270992f12242f883ee992b145c648c1ff0232055a458c49511611d761af875c855f0abc646c0fb017132162c780b303bd25864b089630c3e2572603c36b180d320e7ed83391e6917762e285dc98ff12f429884da98fb132c2be414b822606aa0a2c14b003e051263cc4c5079531de26284ee91630e8c201489f91621bcc44f4c738d22439a1f3c5cf048217921eec3dd00460f9a638c0fd017131b602c846b073a0f7a634c7830639319e35085e898c71eac22f4c5b8b0a13142784c59861a0d9a629c4c509e9312e1238332988f0f5427a439f8d3e17942f1805f073e0f7a622c4c309e130fe1ea85e8987b162461b4c3b8f4a1eea61bc1a30af930ce1e790cc985f173c01c4c298fb61f1c26d4c278b9e173401c4c23898a15ea17fc2f705fd307e09e8332838304c40e04c1b85fa0e2a60cc30906b53056877837f0cf5304e16f8c11844a0a2a607c091011e3012603c20d07111f2e3e58570980b171c31b4571897e15c2600c2dd06be1bb23a6c45d0f56) (ReplayFast.packedGroup 6 0x318636a858711ae0bfc0244c5798a20b7462a82010426076a628c02901ba0a420cec1a1033a315414082d318a2308262ac29101ce08945864c5180b60aea17fc2ff1863161c61842ff8132112461a80b3033a0bfc56ec29112470b4c491483195ba04bc4184c43983243dc90542ff8052089417f82ba986b161c0d18c31a0f215f231cc2a30b92194c31c4c2d844a17a200dc01b17b5308614880dd0071305e1f58ef897b7161c5d4c57d0d1a1b543714b9d8f060c7a534c3491a6925861ec82490bd122063be831e90d321a437886ef178921a69088bc89063318462886eb18c90a8e3f087fa813b07dc073404990d21bc437a8a6c8037006c15185870daa0124298818504e210d404e88311102258451e85c70c6e20043c88c1915b21bbc56b4a3d97421bc45ce4961975a1bbc5d548318daa161c46b435b975a1bc45d4409d947a296c52e85c70c6e20043c8835b061628da024c01b0b0e1b5437186a722c61aa4353828506be06a400d82a30892112c1388099086a115c1498a69229a00e40748109020e040c25484ab00760aec89a823700b60274418804912c12c3617d82ba94d31a9c453492d8a861514586482f9c36137a00dc01b054620ba492c6bf0abd2206433888092470b7c33d488185fa0182417c099089220bc65c85870daa220247ec22b05b60a42460c4250c192206433882f0dc61a9c354806105a60a4401492ab03ee0d441c4486994d61bbc53448678042007c14880e1035520be06880cf052200cc0d545318d521b8a052c5430a8a14c457c406185760894129401b8546161c224844b0daa09c404c843508ae0a4c0d4835f050a1b8c35386a90036453401c80e9007604240838463020612a425582bb226a08dc02d809d12c220c40248061014a1c94468882f037a2312417ccc519762f5c5ec406198422f346168c35183a2f6c0fa8063105d0126098804900c2171c31b87fb0fbe177c1db88c0906331846288bd118ca31240fa806305a220be245867105e102766698d691b4a30c46a28c031b5607a4161806309160272030c6a90d4e43c449240498d521a9c49188fd0c4624b200dc6a708ae006c0a4846310ce2204038806f00d60184418882f18c2314462a8c4318ae2f440fa8049059a121c075809c906301bc0368c211812303460b8131067a20c2433c8690dde219a440c6f711010a8e22482a3015a0264893516396a61bbc5aa51279972449a8afc6ef124145763778a62a29b0a0c0d380e699730b7465c8201004e039a6b8c7b51ae144d616f8668a24f449c1c5512f8a861514521512783ee085a045c0ef0115431624c8cc89eeb03fc0424cc780ce331a66ac49119a91eb60f987ac8e4303cc3904047808e3dd277dc2d520d13b0677d8ec09cd307bc734423b808208ea665c4891995349e0fe85b69a4b03d44054809890a2022403c481100d200e0fa88028ffb0b2c3fe4cb38b124532655c585224d32a6116826a993b080c86246158c2a177261bc589186d2e3608c8b8c956b03e455a4c9b811a1b540488cab218232a40478c9d250a326c3818cb30d321a448974c0f8daa1b5c0d8803522d6038c8cd82010015036e36b80dd01b600ac36a80df23363492477c30d06c1228602a88ee91371b5c6934879913621e445091350f1e303a8adc63f0c7a455c8ad80d3017602e489f802308a5456e31f863d22ae1144227913f004602f28abd13322a602e28aac48d08a1454e010802322a30a2c072844ea29f17e4385514d834615fa8a5c02322831234227513f8dc244e60d1857d0d460d9a89ac08d011e3062899c0d101a60a2c01b844ea263127c16f80e6a25f17e4309889e97d7126c2878beaa2570a74895845ea25b0d7c1c5512b8eda1f0a893c1a321b144761119176a22f04bc688511589de443634a90e6a20b0b5413651038066007c12950f9844609aa87ac6a10c1d3dfe18683629cdb0e4c1f84da381fa02ea19fc295067d199e24c82df0ccd1c2e002870a99cf127c9104adb843e368a30dc61f0c362b6a58ac3b9194d2c4e7368ce71efd1896310862496232c44589864b16292c46328864d162143ce1b382a10fdd372e6f58dd902ba372a878c9950c4b18944f0498d87720edc4c650e384360b3412d50d9898a15f2867c6a5074243262e98038a18f0e6c47944b9845612e2862c4970af216d2861c119223542fe45c88cd047222ea332c6090d82055a331c66301ca19923a9c7530ead42f66e3816b1d5542e629b853b0a822d4a7bdc5f91ef542c62c781dea15b1aac853c6a70acd42362c584f4a0cb1a34343852ca0ab071c05b5051897e1362821c5690b6140ee12685e89cdb06f40db8e6ca073118c2584c458b1a31127f8c5e30d3e13d27f7c58b098613d27f4c07100de1b043074f9b85820b1c7004f9789d2159a7bec6c10a593dd614d80a49e9718ec6bf4e1b8f9a1e0c19244198826106470d4ec19d8240e420f903a9d83106c7604efb8822105c20a90429ddf087c4094e23858e4792710ce27081a388270ece1d1c453ba6024829701391c0638086fe9dbb00543954ec98d5238be32090749c3b38742078e2e9d83107482848a7914e1bbc4554e738b961792735c69f0d2614a2076c08d01d9184695987568c1b1844349860c9bb73d2c0b28f969b7f36fc7be81bb1ce536fe0de81b71cd536ce0af8f629b63))) (q (ReplayFast.packedGroup 6 0x12ec0c2857c941f28443798a0e93ff1bdc37785db1356027c5d0828584720ee414245db8dde04c45178a110b8e0ee44ff8a690efe1e043d387bf0bb52d960308b6518c7450456cc03700462b6260ac5c90ca618ca5b2c14900c210d44008b650aee0d941b3869710f229945ed85c7077227dc04f845f0f761e94319864918292d964008add8dae29b646b8962920f192430448018dee457214ecadd22a6455c5b241a18d1a1b8a0a4c149053a06843b6c9090de6241a14ec14900c22b745368c63053a2d6c3798b4e853b09c421a8eeb180a20043b68ef304720a7404f8ef596421bcc58e4ef3942e1bcc5094eeb96b21bcc5a64c63829227e652786f3149505260308add14da09c421a8149034227e448dc92f0de6246a4fcc1a111ca30143fd87df1206246685f8b1492072414379890291cb249c37989188f7323a437988e483871bdc8af414980c22b74536915322ae44cc1388435036a05244fc81310f72070c44c83b9167a1bcc5138239013e44aa59eca310ffe027c631877e91332cbc3798b3c8fff28c444c8aa88f7304c41388435038630143fd87ff0efa1ee46d583b908b536ae6d386f314fa22645074da794222a0c44cc2390e9b0c1c19146e996661bcc5a041c3813210d464c81c30de62264512809f1ca21ba43728e471caa0de41bd849901cd070e5d08a2f013e39442df874d038535e65dd86f3173d326659586f3167127e64fc8c19a492299a4fcc43514ca30143ff87b917b60ee422f809f13ef27e437989f697b729243798a4694cb29943798a5a975308e458a4b6583462b960a381dc9247248c1454add806600d48a84a6da2a629b401b8ad987560e7481d4a6d889e3194857423d80ae02da030c061034208f45364ad58fe21fcc3c187bf10cf219c1914a6d85fa211e15a82b700ae211a433c68309b9211e07e80b6850b2c546bc845e847b0184142823d104f458c37986f716c10a160308847047b0a1414182fd047a209a423c86700c20a1442382fd104d219e43389338d8e22a65e486f317551b1e37b86ef1759176e2ed86c709bd219e03081a1091a113c01a80230292219c43c88a90262247e49986f3123d22a6227839d04e210d44548b9f16662ecc2e38c0507721fec77986e90dca3bac77a835d06ea0d7c1d486d70afa1b7c54d83070d6a1f8425e8b730d82369a454c6f317762d0460283b90ff63bcc3e385bb09bd21e653686f314c1219e13884350dee1bbc5318921174204c460287fb0efa29a454e4847908e00d48a048478b9617942f18249073a42bc227482989a606a42be423d88da1af4573849910ca45dc11e48278cf612341ba45318d821822236c3a3092a113a0d0c589033b068c5d440b1803602c4030c01b0b0e365c354806081631b5c17e82b5056e128c236884723361a3c01a836706c208040d640618b0e112436b80990dc60bf464c868d0d1e0ad415b857d06c202c40d3837901ce00a4129401b834206740d085870daa14c400d882700c206842c386d522fa235c8c28878904f01840d085870036365c3539189230a1bbc4544061904e2b7441381a10b0e1b5437182fd0d1a15f4433846900c1209e0d08449003602641418bdb034e12ac07388290de6209a30ec61d13b5247604c906b09de13c41ce813500711f2e246919a8f23166c5b2428180460e7427a81130281006e00d81a18342163c059828118c2459c884916903b90a062c786d705061b8c35382812321068683c9193034241e4138843522fa0d6c6d587cb147a30144008791123a1bc456c8b8715ca248248ecad5123a2e0c572c18b18311f2e37986f912622e545728bb903161f2c6025079834241e28c9d1930de21bcc5a8519396be1be45aa41a18dae06848c19191a30a463e8c486f1231b1bbc5d75189a30a2ec437a8bb2a30b1bcc37c86f71795460e23288d6a2ff038c0aa435b86b62f1e37986f9178d45f65358a5f94be1bc45314a6b8de61be4535516d8dca15b28b4cca3028e0aec01082d30521459e0198035052203948cd4c6181c2038c630514d806a008c0a351358046094a893cca32212077287bc4bd0fc143ae25480e681bf00ac06f42818502128c015919a81bf037c8cd42818b1e026425184ab0502066c07346b18d7e148a31cc5c90d6218e283cd0790cf60b4c2468c60a0f3126416f8c609b57319414880e5233632e61d5839d0bc51f2e3e587fe95bb2b74632c233044a1792630c291006e466a62bc1ff023206b262ad06721d631fa628c107096d310e24c8668986b172c5694ac58b3e2b12618cb9316b62aa45bd8c218b2a41ca573d1770c19156635f85590a452b4e35e8608958b0fac82b4ac18c9a194c5d148fd80720c54434c4cf0d4920c625f857121d613623f2c5c121d21f9230dc59f1a950bfe34386e283430a0c04c82fd0946466c015803503421194140c6d70dc61a3c2558a0106c506861af92650359006e00d819d986a314447e82ff0166161c224844b0daa09c404c843518ae44d46328215042631849558c5505760a0411b8c31030a06840ce8c21049221a441888d70dc643441c38687068a310c3058ac1158a2b0c30d864d1b5520c605982bb046e235c37190d1070e1a1c1a28c430c1620c42e386370ff61f7c56986f30dee2b9a569cad50c2a2b4a434c6d511ae21a2632cc510166161c642819d03b5) (q (ReplayFast.packedGroup 6 0x18ec56c401b838218f400d86d72305117622e828a9053039c400c28b06f60d8200dc01b104d1fc66c78d3f0fe1018634b90ee8037006c030863d22a91db61838a7c8b7704bc26d445d8b9e30b200dc01b0d4e16ec0e0857508ca11722bac6d720e9006e2dd80610aea1aa400d8ad908a6365c2c781c28aeb16ec030801b0dae070c2ed91550b1e1b8c2469081094e466c01b802304aa1db42ba8d79047233941db87ff96321bcc584476d8dde1bdc5d08b0b145a08e41db8ce48bb7200443c401b85fa0184246801b08a102c602f83e2803702c400d8d6c8b77018443385bb15b2466c25184528b77219c2ed8061247e10d45c98bb714ce12fc09887ff0ef21e0487487bf0ada136c2dd8bac8bb7070445481c110ce176c3b686d710661bcc23284a711ae28bc58488291af11e2e3798a1d13fa289425f83070d6a171c3c587e10f6a1f6c8b686329067070443385db0eda11944198a2e8bb71db403088670bb62264454c6a908ca365a44cc6f70dde176c5d08a2d0472236c1db8a808bb71bbc21a845315b2176c8ab89aa90cf06d403080b122a920ce36b8465094e235c8a88b19105308e41db88da8fe703e405a476d8dae20040e0846514d907068aa806180c218fc31e88a903821db43f98061038210d441488330472219c46f86f3013e454c542877f060e226246fc09f150e0c1c8a9877f113304a419148678c7a3bd2419c63f1de520a631d8eea8fe707044fc47b982023bea313c1550a590a161388c048383018431e863f086a22a40e0891b0c7a1b8460c86270f720a1444c46818a961a023dcc63b176e1bcc5cd46278c7e241a26fcd351a0a137a0e0c7b9105220cc0e0823907722c543f887f30f7e1e0c09788668383018431f863d115218ec0e088e48763342426f41c190661ee441480610c7e18f4454846d22b61b8433784350262027c0e083b10766237c37786f311ce240c2f681451c963944729848707de189c3cc87ae920718ec54a8b99160a0c1c35a85c9182a0d643fd90f716d5239e31d8d7891bf018437087b9105220cc21a809f03820ecc098863b161e237c5dd835917422ddc63f91530f91237e030863b0dee2e82419c0610c7e18f445489030f7220a4030863f0c7a22a431d84350262239c64c85c7047220cc48c86bd142e093c3bf81450f6a237c76a49198dde1ba2419c63d0c7e1bcc5968dab10663052473c63d1355236e0988ad5194d20a6030863f0c7a22a446d882911ce0ee403087b9086a04c448c86ef13ee247c507c7bd08b527de31f85749233246403048e791ce0182414c82900c1247e3be87c709be137429786830da60d1418f49198c7e253a473c63d0c7e283a414c63b0c7e437a3dcc0610c7e18f445487b9086a018431f915b0c7618f423688a9123e20a44ae89f70772171c04f845f0f7a1eec3ef87a5162a301431982950c9218344b286e51d1e3a141ce83e500421dc2414c63b0c7e20a44fb8a6911d2239c60a87fb0fbe2462534c3b9013e117c3dd87a512ca30544af49f78c7a2f6a48fc0610c7e27da454c6e1053a44fa414c63b14c91f0e18386b90e1905262f585e507b230ba030c0610292161c36b88d7104d1b1e183831c88d734e419240ab8b0e20a422481a30e9a15f434f86a30fde0d8c2f482dd08d60f6414581db015600a46c345778d421fba030c1490b0e01840cec6a91b2d01860a4858700c2067422ec7c30387070c48f40ab81562b92030c1490b0e018436387c31151018603081490aee161c22e8a69145e08e42c387c302622cdc3798a9b060e0c8c3bf87a7194e0edc2538b08966f2ab418383230efe1e9c65383b7094e2c6250bca1706492b76684911694d3161c3e18d7888bb1bbc37b8ba1026229a43bf87a708ba2a062538b0a94d329a44be49ff82a21f3439f81828aef20042c38adc88bb188c6c942858772027c0e0414982921d34142876d00c2318c142814900c21b5c21a89f913fe1bcc5a68ef304722c7404f882711ae15dc5428367060e1a5c51a87bd08b928d63be831d142f0d1487749ff850a01840a489ff13f21d3436b8b6111ae15dc5aa836706ca1a5c50b8b59047243bc0a283810252083c1278ebc93ff1b14413428582921d34142891b00c2318c03081490e9a0a143dc843511b6240c4728239077235f458a48df8dca18ca46dc8df0de6236a3a6c58922710a160308c6300c20a1460c8131086a2264483809f13fe1bcc5cd82390772117c3de8a970efa1d324ffc131176e0ee459e490794621bcc513428580c2318c1424575946a1bcc5154559846e39ca142cb65026205242368061086a27fc83c8da70de6241c2ba857706ce0c142ac809f050a273a2acc6f31666326453e8dab0b8e08e435a877f0ef21c343d384bd194e2c8c1db855915d1241e0308b651b4e41e421a89ff02621b5c483809f050a235c6bc490788da1b5c21a8b370b8e08e46cb88d70d0e1a2c540830706461dfc3da8c150c66241c59d4b378dae235c59b4da7a0f210d40308b6513fe04c4236912b0aea369c8abc09f050a278a8a9c7ab08b9369e5a08b39166a369c11c877f0f021e9c3df8ca718fe0edc592855915d544ae83c843500c22d944ff912b013e0a148a8c7c3177544ae3e18b40a0f301844a786f3128928be36b88d712991f0e3538d96838304c422f87bd0f861f1c3a784dd0382) (ReplayFast.packedGroup 6 0x20cc2f24c2d892e1142419c19f25051f7621d83b3185e20c43ee8549014a1ed4616883298cb1fbc1974c2d8b961aa43608fe90d4a13346164c638876152c4184c2d87be41ec2f34c198272092c1994c15869e249687789250da52f0622780231747051c63248298c761af47a588291ce52cde18384bd0d7617241d98d4295bb319402c81dc955b13042ca90d4928704bc62a48b7a4ee2c946178b46915b04bc56e48ab948618ec2bb8cab0bc91eae5c18b31174610ec60a46b98c962e9a357c2230c1d170e59a8c2f170d0a8e15191910b122cda2acc497089d117e1b3836305ba30b2055c1a30b1202ac2bf43498996237a151c5db0546239c37786f7170d0a8e14e82a30692117a29ec63b180a15dc18983151ad5117e024882712661ba425f843b13ae1bcc8c288b5116e18ec556830708be0ebc1e983c30a7a2b9c1b3818518c614d64a187dc88bf18ec7a58bc10d722f0a1a4c6f70dde012414e82a3104e24cc8c488ab115a28b459a84bf0c7610ec54e83070d5e0d245e083af07a60f0c3d5845f15ce14f429a85c30b920d845ba85e5174e447c3608558978315dc2f181850b8643948384a9b8b96179a540c63b1ce51eee31d85ea8ab30fdc30742a38bb60a7460c82a30dee239c2ac84d9897e1bcc37b89331632150c1d98a81178213622acc6f70dd10a8e60c829d0092156454d8a3f170a2eac18382a288bf1c343f087790f761fec18e845f053218da151cb3308762c241d98bb30d6a1bc45d7863b19ca02941518f4b1ce61b04414c05f073e20a412642a3974a0a8c4194ce58c7610ec26c88310f9206143da88331e9639cc655c05f112d15663778559170d1eae82888310f921f340c287ab0f06290c22f831f063a026c092823703ba1b842f24559897e1bbc4998a9d16162eec8c483070d5e0d242a490510c761f143e6870d0f06172418e8559174d326625f843b0a860ecc26c845b17831eac3e44571978215c4524843b14cd31960ec81dd01f202e2631cbc10ae22d0421d8bc8985f12fc8384c2d88ba0a2c010803707bd30660248826980b290c3f785e4978312fc67b4bbb966a0ecc5854b0f8b9e17345874b658a8e152c584454f96aa153c5794a4d8aa62d52521c6a10b9e236a51fcb85097e2d4a358c6b1148629842a18a4c8d631ac4897854f147d1ac652085491495035606a86b0968b125c2db4b3d8196036425b453d98ca2d92299cae706c100a60148235050e039a052c533014a154c85c8b448a6714f459e85329733166c8394b6596ca2c3a29ecb4316a614f45774b3d8a6a152457b4a51880218322f0c095005e236a299cb090a662dca06fcf4d1c16057c773404980922cec36b858d009228bc06f917c809301242c686a90dae2cf4186813d0bc20cca024c04914a22cee186813d069e0cc2528c0df0b1a012436b8a2f22f903360668a590b2a2952066c59b0b2e2942024c0df1676033409e804896cb037414540cd853a163427a8ae50d46131c2648b3d06660cc483d82430496033406e80b9051636a40ef4b3d81be012459dc58d166f1aa431d8d96965b0d8c1b2809715cd2c3e5738039033e236a2a0c5410aaa2bda582c0d30b612b9e189831500712b9604a809303b92b6607280d306052b56860845122fe14b2562c43b1ed124763e5847c914b0d1c54b48a38c6e09c41b242a38b920a8a288c6a91a75037e18c858d01be13146818cab0346160424b86b10b6e228c48e84ef09ea144409d882911b61a8445291890632037c262858d034616046558497114613d409d8d030d6216dc27785111052236c35088a5123a1bc4379918c914b18ec81d48a387aa0f6e1ce844e81bf163435486d701be0f6c4518d3b2311228e06f83db0b1a1aa436b86f10de61bbc371863b175d0f6e2d7858d123a0f6c1e485af0986164c2c690ab107e155c2788135105200e485780d50b6920a635486d70626173c35240df81be163435486d7053a1b8c31d835b1052228c8c4858d095e156c88a48298d521b5c2c686e30c760a7437886f30dde2e0c5d78b31087620a4451c3cf095d20a654c88a51146163448e8b710b3e05447b4815b02b2038406780e300660c544144a81968229b621d845a94d314ec5bd4a2f8c76235a512c18506c5285e34a84e321cd15de2f185770bd52476261855709dd237e307860b0e9b127420040df8132037c24b8c9d0b6a1ac6070820921c1037e06f90c1086a0c642c6801b142e0a74228845301ca126401b802307520e7448e84f50a5e04943a691850de61be43588ae70ab62e545558b7d1782237c58b474d8e9a2ec454e8307068e2b9c18f8ba71ae21dfa3a6c6f10dde2e0c5d786b115ce156c5b88ac117462b14583429d8d5219042ba40ab8b121d3414e86410155285e00d835a93f3435418e87d18ef61f424fbc7db0fa6435248fc24f1e591ac626186b092371f4c3ed41bf841e06fa48cc63f1b2d0a062468cb9089d006e00d828110ce455246fc59509821724183907e8f23165c3c84281803613142c2857d11be32ac1409140920f08e44a246b18aae1ac2481c6610c1a0b5433d48e7970a1bcc5cb48e5806a008c0a048df90ce006a46dc36706c622a616e828a90cf1aac31e858b1b2d1f7e2cf8b6a8bbf1df43ef832310ce177a44cc6c10d4921e62358ca690cf0ebc09284f490672ecc60a8ba48383)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xde43fd88a28efb1b5c3be88290ef60354379891b13ee03344e98a8315162a1c21d894293ef30c453349d38de6246c2e380cd060e28e43798b47164224ce21d8714923729645b48a93169624561838347115920a637c86f322fa2f1c5be8b5f15560c1c2e386bb097a1c343e2906c8efb1a9c36b830d069e2cdc3e0832f066206140d18237024a07340e2838f0b5e193c53886f90de61df45ca454b825e152c68547e1897e0ee421d8ca70fd643a42b6859300361f82340cb150d011f861dc843b049e3eda2b7c59f0fc11286250856e8fa3093c7e247b5876a14d483347158d7613043da45078e2a1faa18fc31f0fa2141a18ac6a700921b5c0d185891b2e191c06a86bf186e132c2d585ad041616fc18a81551051067e2e38a471496298c51b8a41077212fc35a854b1a860c140cf47f194ae2ea45934681994e0ed4577462186b2295c5468afd169208e41a3812f0d010ede31083b70a961fc23f0c7e1122922ae1d788ab0ab613ba47acb7517622d5468887c90f4e18546aa8ba691cf130435d82391095230e5aa8b75222e298a455cb27076a2bf2453c09911e91ae656086b9176121ee1838347025e0c7a06ac1a301aa1a8c46d84c50b121b5c3bd8b829063286c5458239060e28d434a85de8fc30c1c35d87e090531afc236844f0a52008c2ab8ba2904f1afc3eec34f21dd1f06648815900660c5446d47b5a1ca419a3d5c7c121a9033652a8a49098210ec41980cc8f03016c461477d8efa165493b87db0f8e31fc6a58a868efb2d1c5be8d210f921e9c30a8d5516f11dee2c786c68edb0c1c8a446c78c7a235a2eec5c70c6916fe36b8cdb11b503562c481a3187a160406a8b448aef068c5f78c3d089203542db453d81fe077a26cc77b0e79128648d850688bf128487542a380e221ea14ec6190bb90a161a382390d8d03762a183b7025e0d1c06e419f88760ee482888310f9206143da828506cd037611c882e815713042ca89f724ed012636b8049053a136405582a312660c345e085e1183203740c2819f231e229c29e845f104e15dc3778b330fba2c222bbcb350fba2c2a22fcb870dde239a06ecc05232102ae26c80491362117c055819b033e068c0c280dd09b20a7402486a902aa15dc31d8d9722aa0e7c0e685bf13a6294c09785c3097e1df435f8a430a5e136c3e287cd21d21e0c617876d063d1df62e185af19ee157c3be8eab1646054453e45c390522c9a2dfca4117b6295c52e83b318c515de8be835b167e170c25f812f0fb61f1c3d5445f8156136402485768157012414e84d901ba2cdc455919301562cfc25f917d025e294c2df86e108be0c1418f87810f7e1eae26d84dd0a962eec3788b068b7f136459b88ab22fa012414e80dd232602ac59f84bf14a604bc5c188db0d460c1434b83150f560c7c2df878104261efc0aa84db0a5e290a529c34712e5290e29391070a511eae34b830519ee157c26d86d10f9a0d145ce40dd89b20a7402486a906b203740c281a3192216bc2bb87ab0c76365c8aa81cd14862d3c58e8a8516922d0c5aa88978876225a521d15506b216bc4e28a53171e2f6c5918a7d14862cd25c7c43b0efa0d1436990ef0a5e1a4c41883af1c2d294e5d68a5d152e2dbc521c12f02a2167c756477d897e10ec83887db0efa28be5318a3714a6225e0a8859f1ed11eae8be835b2326170c3ed87c70efa445c1a38a888b872cfc2e18c2f0de22cc23bec12f0efa1f1c18f9117060e2a222bbc1a3030a0a7436b830d069e0cc436990ef024a073429786bd145e0d6c8c98b3f097e136c3e487c50f6a43a42e186f10f5503765218b3701ba1b842bb85e507a6225a06ecb371706236c06e8060970700840198ba281bb290c46d83150b7e0e041b28097051603746b585e7112e015c3f481dc967f2e1c3788b82966f0c341a78c6490532a3452b8afd068e152c41448b7825e220e18384bf1a1520a65468a5715fa0c1c09783b3076116fe0ec81db0ae301540a344d980921bcc4dc84d9053a02ac15186f3009216fc45b88ab105215c435f90ef068a27345228b3711062aa259bcd0f060e2a0c535cc9914f529163798bdb14ce32645224571830a1bcc53586f30ae129ae5818a5915262e4c5948b69171e150c59b48b78df21bcc59f8b95178e326458b45bf8de60a74354835914d618ec6cb88ab030a07340e48c910b7e15c660a87db0ae222dc6184c15897e1bcc3e387d3019a28e488b8a8a94730c1c1a38d0e819b295451c80cd21a916fe3798a5915262da4097907302a216fc74f4a6b8df21bcc5358b7d172a308455548b585c639c2441c3071a1d1ba62f1805f04991366379804909b2464c41388830a7a305226ccd3b0df21bdc379829d1a7e1ba45e588e7116a14f426c4d3f9a760c3437c86f3053a012436b834f182a0cbc19883590fde04940e68a2f167e2df45ca8bc718ab10ec62a4d3b853a2f02576c5510a762bb267bc54b0a6e2bda5e0c30d03461fbc3a183671efe1aa467b40ab809202ac15181a31486162435486d71a761afc26585ab0d4a160418a8bc09a77162436b88d7034603542db80d901ca034c24b90e11b0616041c08d098d2a43ba67bc58903461b5c1bd83811b2e360c0699133041632ca672c55115e132ae07184b0980b18ec6024b0f823a0562419c91b20cd14f618685e118322c3c31d853d1c2e) (ReplayFast.packedGroup 6 0x11323f0c05718e11f460678b048f8f2d142c047c185ca19b23dfc49b08051ef60cc81d903f2048a3dac5590b011eae37989928c431884776478ba0f61c5409983308f070e6c38a45418aa615023bec5e50d420cba3b6c13300711c56187831100711b9602c886a8a872834515854314291ae628c850d0d49171e2e386468d0b1244258468385c609a2340c4b1092619ea323cb6519ca2d4a31bcd7306660c3c01c4633827a0cd22a7c58d20d600e409a84f08a9318cc2a4854e8c672c645b08543176515262a48545161518867a9815f1c29045e2a38aec822b045408b86a48c3f163c5e7461ba212075a2f0c5890af5177e3bd88d70b1211321bcc3791401171e2a685551411128601684a08b87119c37145bf8d82182a2d6c52914ea148a2bbc1a30b0115be1cd84048a97171c31945078c46187c4cd44dd8b3e130486944a1803a051c572445b868a0cba1dbc34f07110d962c684f0863b30b456a4315a1b60e3a142c6bb0b2a13043d5420b8d821a9406ac5d1219100a601486ef01aa27620e6c3c509e9067e02f83e101bb00dc12840d58dee00a601489d700521bcc4fa40cd8c2e2742024c63d0ae900a60668d1d009200a44e78049019a209c0148a650dae1bcc37c8a9f16b22ee451c877b062a2e22066c02900921b5c0668b3b0efa1f042d780d517362a545b58ba1147a2dfc3bd801b02a2167c5628b2a81ab1b5c37986f916ee2a7c5db8b89177205442ca877b00363da421d8b38819b00a402486d7019a2e6c54a8b6b174228f45a6819f097a1dec59580dd14b603545bf843b0b3e15b43ed87c7222d037625e802900922a5459b81850346054429b8b7f0b3e1282066c02900921b5c37986f916ee2a7c5ac8bb90ef62ce40668a6501aa28e45c440cd976e0c341a78b370662068c0928c55171100a60148d1d00522cec06680490efa1f042d780dd144e2dbc52e8a9717022eb411c81510b3e247a06ec0290efa16bc3e08b3b0b1a033402486d70b8e03743bd801b039a15dc10584bb0d06130450c8b75164608e421d85df0ff618cc37287d08417082c53e89fd153a2a2421d82390b3e1f42105c5c7120e082a0e6c5c7143a2a3452b8239060e0d1c105831d09761dfc3d388ab194d03768be8b3f039a08e406e84c104162a743788a9884170c1c1a3819f1095037606e8b74839b28b43788a28833f1ad435d8b74805303340148827039a0c540cf8a27169e2cbc52e8a97114a2e0411c84bf07720c1c097831d1a0a13720cfc0490052209c0e68315019a082c1ac83dd050a067c1b284bf08b60edc53e445b88761f8411c878b14590ede1838ae9068e152a1b2cb1d14262a1411c8347060e31a434042858b862d22105c20b232645f425f812f050a1bc45988a2915320ee411c834710f1073636b858f0d8e0d6c36b858f0d8e00a441380cd0b8e0734105919322fa12fc09782850de228a454c82390d6a0c1c4458322850b2ec41db83591615082e3108a1c839b1b5c2c786c7104e1afc35381a3186e132c6798bd321ae16fc8c9917d0b2616b41058305025e20fc21a80e706f20d9413882d30c6e0e1c3fd8345110100a606681cd00522d3c5b78a5d152e0c1c45288ac8053033401481cd062a0a142b7845b14fa27f451b8a89150a10ec1dc82390b3e13042838ca688b7033401481cd062a15bc14285af08b6006c35a85c70f8215dc18385e1097e1c343f587c5222e28645d48b228bc32c7444b8b428aef291c21d8a2e8adf171c50e8b6316922a3452b87f10d7612f43b6428596ea2eb45c38a6316aa1304142445b94be0d6c8c98b3f0b8e12fc14286f116622dc454c843b0add0a162e38b75145a2a7459a86bb04720c1c8a48b14839b00a435380490dae0c341a78b37066207140e6838f1b2e29c43234029819a1b5c2c786c706b6464c2e38029167e12fc2bb917d08b61f343df87830bc21bc45148285153117865ba8a9d0d760c1c3424577819a1b5c2c786c700522cfc2d7830d069e2cdc3e0832f0662071411b8125071e23d432786f116e2186c54c40298dae163c363835b019a068c2bb8b3721ae1a5434f86a30bc20d8c3f7836711b60dec13884b900521124659849b093e184c35c85dd0ff61f1c22dd17d2326230c88b80dd8de22dc2066c0dd1a3a037459d858d0de6012436b87c10efa20a43bd80cd1146246c22d8a3115522dec11c8307068e165426089f888b71bcc22d8a83151629ec21d87b488b7171c37983071266116c1a388e688b70c1c2e386f308760ed438a845b10621ef2473c3071422239c59249338de62bac4998afa923743fc2ad86950da613bc278824f068a0ebc09288b310f22aa45348b7b02a23caa459c239129d228e5948b6915262e4c51186bb060e0d1c2e38239063a1dfc3bc87a70e1a329c25d83af076a13bc2ad8b02819b299c0668a5890531be4379917d178e2df45558b950b8e1aec2ca84c1060e1eaa3becb3b062a13142bb40dd8de61b5c3be86bf104e20a4451877b06b222cc06e891b14722a0c5358aa892371bcc5438ef316b62c845798307047210ec1da8a35141d03765498a231696037458148b38de6293c5228a5891471be4379917d16be2aac51c8b949053209c35f86f90de61a9c36b81a30b120c5461b84cb19e62f4c86b86c70b5a082c2df917d178e22cc5198435060a171c0738239146a)) (q (ReplayFast.packedGroup 6 0x2a45864a0781c2038c3344a018126026423e49fd812a02642c049f99d8238724fbc7bf0a4d197e1ff865f0a61274e171867a93271a5434b812281ef03dc05c49438b9a0f242f1487990f217aa499c3830015247e30186a49237123425848f5898a132488448e788a6002a461c661052122ae0fb9108914f01740a348a583f6075a44ec0e31103114400543ad899a0eb23c5c24b0f1521a62a98b1c90c7223c6f0889d1b85020e38380830b79218636088689097025404b836690633fdc80182971d15096604c8258905308241b147398e723fcc74182991f651ce639c8295053639f239cce77052e3eba381c70700161c043734647892216da1a4c6950691171e169828c8b7f16fc528445b8dc649bc0ed424180a644620f4c0cf19550706740867a81bf3a0434040498c761792012c0490c7619bc35480df0b1a365c37186d503820a4c17e81cb22ea0adc124824100164a14148870322ce446421a90c118c212348e382bd0e62442438385a1011216d42448c9b242e009417841c18d5218ec2c686e30daa1a6c0f48215042602142de845b0e0e020c0059155091a0f548cd84f5027a0702041d14301060a5c37f445b85f20e0c430800a83d31aa437186991b2e036c22d85e881bf012431d86a903d2037c6cb86e30daa171c12382fd22ea0adc0058c6122ce449a2e3c45b0426159c323843f0e5a1c1c2de85c7052e1bfc374c225051d191e36a86910d361ce418082f90706002c39690c1114e029424b852288b7076c0ef87f10cfa1fa41c440df83d2012431d858f08b6085441480df05fa090415b8a070521037e22d82150b1e18ec340845b0ace07a421f81d104260e142a4864706620c4406f46478a92186c2b380df82aa191c06f42278d42089c374482988b608542c7863b105200a23fdc30d06611f2e1c08f7f06a1191e85e817702c2375222dc1e9009218ec22d864705fa090442582b68c8f1524024845b0c8e07a412591190f960e241c782f90b1e0c04655837c8fef1bcc4eb47cb8ace0cb40eb8b8d03a91eee0688a068eef0804884464783d2186c65181e90c36116c2c4804903ae442406781ff05ce159c0ea461b80662fca22dc1e90052091c1a88dfa8637017c2f141e9809218ec35481cb03d2365c37186990bd2036c10a8567010a1cb42de86e70b8e0a6c14c87070dfe0be414640db81b6076c0ef80950fe2044c33e805d001609661ce803883d318ec18d81d103d20ccc35085e483d3163c2c4804903d218ec0e5863b1ce6096218dc0490c76072c014845b0c35096612c831b0c731bdc4ec42598de61bbc5d58ad71456298451f8b33174a2e14139830904b10c6e5b0831b1765116e31d8e731d02163c2c485e50bd61a042e690cb05f20f7c22d866c8c37163c2c4863b0bca17ac33d85cd2196042425883df08b7038c02e861a83d318ec02481cb0051075631c8ec71b8e059475541cb85fa0aea024c1cb009218ec354858d027a1b8c34d869d09ea306419983d50c8d012602481cb1b3218ec35481d500ae091c0f482150426073c0e9856701721b8c39690770d221a7436a80a50662290c1c083bd001600d43e541e9848e015c31d86a903d21b8c36685670e5a116c0bf870e88b71aa431d86e3065a05d432a41e98b1e02e406880cf01f634b20eac049039607a40e981d483d318ec35486e310621a7422d41d58c7639cc0e58d990cde16242c781d506661a8c34b86a1062232a42f4856700b231b41ef86e507360a4c17e85ad014a16bc0ac86391dfe3be424081e88093072c31d86a9061a365c0248c1903aa0ccc323c24718e118e62ed8dd502e23c6a2edc15d02be379a0e5c63b0d52072c6cb81d306a237ec014431b97922c645a08c99172d096621d863883d33b6c7638ee31dfe3c0c03382c103d203d404882f083971aa431d86470b1a1b8c36a8699039630fc8aa800b1b321b9c12c8381039e1c3c32a831b0bb50966354863b0b1a1b8c34c85e900b230fc3fd86a90c7616343718d990e56024400586990bd20f2461f86e71ce619bc1bf870724021c0414980a9056a21ac50382710e6e1fc412c86fb110247fc03f87f705821ddc17841cb8d5218ec323858d0dc61a6c6cc81cb068a1eec43188a50706073c27a83d50d01229602b8dfb071e0934111883b1db91eee354863b0b1a1b8c36a869b0712002c0e78c4722a9072e354863b0c8e16343718d990e1e1eec1bf83810e0e072c0ec88812502333a0e5c0570d36163431d81cb0fe213d412683d501521a02440c6cd0daa1a4434d858d0b5207640f184eb250215942178f4b0f82339c24e852c8f771aa431d858d0dc620ec00546478c761eec1a288810c8e163c0e98dfb071e228e07d8ce10bd5225e35486e30d321792440c7bb068a015c323858f03a61fee6fd8c8d071d191e354863b0dc61eec6cc85670e5a191c36484448f7718ec3fd88310b1e1eec02c887987be17342f2486b85fa0ad4425c38b107f0b7414845498a921bbc32348318c7639cc6cc86a90dc61a6438786e70bd231b4005837f07021c1c41881d9250220fa380d1370e0120fe348869b25c21cb405291130a5120c6636800b22c21fc486580b3051e1c0213dc63104f51fee6cc863b0ff6163c3f080a910530bf434047fb8c761aa437183510e1d1fc601b80330daa44248b080e3089b46d400543a98752) (q (ReplayFast.packedGroup 6 0x392c43e8e5484c717b416d8e4105aa390c1718e5500ca0af466c879b04c619741fbc6711ca5098e07280e10dd6333a007c1f100ca0cf400691cf234648640098262801b0034007887284df13e42f6840b07ee392c034826e99e70af416a82d71c7e391c10f833d19cb098c8ac8dac99b705946d74ccf8b6e394265fcdaf020a32ce0b28e3a99573914653c37f1c8d326e0b281551c6d32661f98c7f882e394a63bc1070206109471d8daf02fa393a637c2090b6d31b61bf8e4498d317cc7294c6580d6040407341e783ce0b0c3ea42c9811e0b248e742c785820b1c72192c51c811d661d1875898c717d472941af820606ba630ce411c7a390c1598295128d31661c28e44988f023c77742e78206311c20582e6988f311c07a843f1c75311e7298671059e32fc61fc5f90912472c90c83ef002e3dea1edc46307b530de2318e48915318f433d478d8ce217cc454808f011a003c7208e390f1a0d7c16e8293051922a6160806710260bc410c821f052622a47204bb78be600045db4c31892a01c42f98ca11c82087c711878d22f60a5438b8e3d08da118c7248bd710ea36ba55bc1f503da39442bc8e38800300040078ab6985301c442e87f90cc230a43aa4c2f994a36ba614c1fd09360fdc2db4c198f5e1c7464b800700f53056102815b0a26393c2098e5290cb122472a892910ca12ac5da4c0d971a38e40f181ed1c7630161c08e4697b717e41c9848907e92b5e02d814295872b0c2a38ad68a2b145428586a482df05bc6f38f9902d63c6a0b7c16f02da060478a4bd382da05e40be8e9e978f31bc14c8c0c942b285414c82951cb9285672c82971e45284e5098a149783376c0bd816b1e2d2eee1c98c969773017c1f24bb7859e4a325d4c09317520ae25d8c20102450ce61a283391aa123a6097812b11d1223e113824e8adb12fc614856c90c716d469580e682e7223c43181731b8205846e640878202021a44cc1010109130e2618898975710842f14ae5827a16345724b138c822eaa56acb1315a92eae2c583d514012ea600e802f04a52e9e14c82971d9d2e8e3229074973f1a5c3508608973b00f40454b9b8bea38a20ddc1bb1cdd2b166df8ac4970f2e1c5cd8db5052a36e25cdc297053237ba5cbc69721e92e5671e85d91c912e3e04b809518b12e1e6db8ded053638025c2c4cb0b0505263208148970700dc01a8316970319042f14b6f8c7e235a5b5d12d056d03ee07d80b696af193c1c74275893a09d2530c579213d241e48389ce936f26dc2a685530d5626c24dbca610d561a9c4db44b388d203f424684b2947b1a9c8c8492d81fa11cc5f446b196de2dac343868d147a039a2a1c6ad0d4e1aac35886a90a8608e45ab892d173d298635386ad0a8e04bc5304b6f8d0e1a340fe81f90a4d09a60aa803304d12dae343868d00da01c429449c1935a15344e04b698cc2207a5b2c6610cf5295652a91050cf52b1e3558ac696c70b8488f9177045a0cba5afc50f0e812d6e66e828a91d7008447540bd80aa00e409a80bc96b30b847384b558c8617925a7c58b07aa13ba414c20310510ea626583a8969b1b6415a8702969714347384b4984462f925a3c6ab0daa16143714b3f8dc20ada522c58d148903de02680f6967713046914b398c8217aa59bc46900aa31c2598c58d09e92cbe04b82df103d06de0de81b71ccd2cae80985f51fa52c9e1668260902f17d41668816963b08641454b198912453a586c0eb00f52c1616f829095ff123c2034af38b1613da2dcc2070b712bb65768feb209a17e482f4aed95da3f9c2f88fec95db17d42f9904e958b2b147254815902a38fa575c02301012ba601a88f295ab393c75b81b91d8d2b1676281b91d69205675881b91d7d10367248e3f1c96122410d8393081a20524b1c489102925364f0896304722532560c2e50cd105fe560817f02d2059c705417f9582373c0bf8dd4958305f40bd81651e992aae01883e0821f043c0c94a9f82ca3aba54ec56903592a660708302952f0b341648ed6952b303c2d44a93869e1b4a546c5f50e152a2e21090c687b712341ed4a85803e2a12457c20702b505ce0b988ae9513467c6924a879352027c4a448af841a223c457886284ef087414a8276950b00d41f04a7b806e00d418b83a094eb05740b38e4494d7040c57f4a6984560b6c8bb4a6781c20552532c04f028d298e0ad8159019e007c0404a5f892a0e8c12b47a38be63f943af87a30c5129765fe83ef0023004452dc0171025296631f82b494af04440ac4a5585c609b2529c20502b5294609790a4949703cc421807a948f1b542c488d694571a8c34b8526942b28542a38a2a9427154c2a68a12948b41ac2774a438daa3722520c05f04b128fe2fc85f3204d28f63fc848f0a4528de1418028939707dc04a8107139501d60318074946b108448948d583e62352519c58521b128c619e9014945f03cc03d48719e9e21c47064a2d825e3aaa19cc339066e3cda514c15f02ba37aa37ec6fd00f5289e31f82fd0cf5288e1e78d7e8c3f02cc30f45778b1215da4b0c64512c128763208c3e808f03bc02343e78c860f9a50dc58518ed1fc636b87f094330b4495048158bf220547bd42fb85f60bd40734a1180ba432c0a14a0f80ba0f7a40fc10710491d2e40f90dd2479136e25f812b09b61d2c40f4a0d85760ae417a82909413) (ReplayFast.packedGroup 6 0x19ac0f785a68cd7123408c8e39011a0b1c23f85311c7e019c3398747021600cc726829106a639a42d3c4911ca1084608c8e390236042c019836b042219ac3a385a7093e12643ca8e508b4f19ac3a382110a56046471c836b0a6238fc08e811b0066302c60487b70bda2b3c72585a7112307b4163810b006a0d546238825832e1204401c569233639323dbc66d04211e567268e6906aa169a3c4d19b089e161c2be4767a18a2baa394c51f15d519ae01a811b023a084408c8e3903da023416385311c7e019c2958673005a009c009847f01ce1d9c72887750eb60dac01987291c860bcc337866b0bda388c2d34767981630242438e4b159e31dc74e452b804e00b400980e91049084608c8e3903da0dac08d810b004e00b401980131caa14ac07480e7091e12442468e4b1ca23934375856b04221edc40385a78f123902108c4911ca21234726856b01861d1c3ca81930b4e06d410890b71c7514ae72a81191c7207b42988e3f00ce02341638767102e19cc8e787952396224427c852b1c962f6c6658e490816090463f8dae8a5713e408c8e39006a009c01680130a3e394440185690ad63934558845f0a552246009815a902f046c08c848b091212147288e4b1c9a146c52f47678bda395408c8e3903da0dac2988e3f00ce046c16380330f12390410f83550ece09fc3188e4d188e046c08c8035004e00b4009847f091612242278e511c96117c28d88f28ecf0234163810b0ece47ac3a39289032e122424285691c964304726478986c60a42303d24501921e222ffc5ff0c0e1a923dcc35305211c9e6048c0b0a02395424485ed011a004c0ad8e53082e1c9c0f78c0d1ca2391428981811c9d1e7608381030bfb336c71d42c7858e0af4298c03322ed14062fe891e858f38fc01382cf1caa004c24982c689fb224473444cb98ca32fc073442d86760cf465542cb859e140c2fc8ce484f7127400982d910ba319212fc2d9104908be165827a845b040c0424219906e2b6a103c22505420a2a009c0131b5e104c71d822f1c9e081c0b48e36840f081c72180131b5e0864729822d1c7e033c102864f1c8e38f484b82cd0436008c12f825c845f081c72180131b5e10c444c42198ebe1ec410c8e53002636bc1168e3f081610c4213842d1c9e392c72485f51cda13f4280822f1ca1081e72980131b5e104c71d822d1c7e078416080f50432102c2188427085a393c7258e490bea0e4c52e879d090e1d7c72887b1040e0fc42808e3684bf17b42fa90851c95086600982191b5d08be1038e368433033c04240139ca608b471f8219002603c471d81f91c6e07f472881fb1c8e097c72580f31c86038c067822f0a6239542128ade84bf0cf42fa84170a06205c00b825e802708641168e3f03c2004c72585f5082e297416689391c8d004e1168e3f0f72394410c81e1099639340488a19045e14c472a89391c8e331c90c80131c6e145c3a6825b806a2b8a009c2cd067a204412d85ed0026320465744cb8996286621285308f370b3c5db44cb874608b471f87b901c603846058c0911621d0485a85ed0f363924021841d00f61c5c8bd8e231c82430466484cb034e281666e829084331ee472884831c9a0864205841d1409086606187b91ca2121c72582190e2e120c726807b0a62010c2128a058f3639223cec0c7045a38fc2fa848704c2394410382091c6e0cf47234219a2f601f4063822d1c7e1e742f68e2304ba098472082190026281471b833d1c8e07ec6594a0583c2038c07081ff040e38e472884831c9a0e8c148897ba3360d4c502479d8f3a39443dcc20703fa1ee249cc1fb040a1ee649c8e3a8f3b038c2c984831c9a22c41d18a5f084a32940ff8cc88f37118c0f4460381ea03cc71d84131b5d0b16162879a845b08b43ce8dae845b08b40708c0b181208bc2988e5504da1ee43018b4a845b03848bb80cf0042425c71b8daf045a36bc49cc1651c6d08b6111822b1c8208b471d81f703f605ac71c83691c8e39141aa83851c8238f472182b3052a24e23cec0cf01c241a232ec3851c7514c67278ca502fa07e471d422f9ca614c471d81f9045e3292298c17d1c9e08be402864901c21e7471f865d1c6e45dc13687b9045e145c29848058912122c2428e4b1ca239342128b5e8f3b17cc16781e10f3a38dc0fc8e3b01e22edc2058417083a392c5518e488f3b0b3c0b28e3b03fa07ec7288e47067a09843ad92a9143119760b28e3b03f6391c0fe8e510dd6122c0b58e45029a3294032879d00f2394c618865d100a472c4bd899f084a392a4bdc50307e51e760fd8e4705a207f4728848b03ee38e404681e104fa1e74729865d83f6391c16881fd1ca21bac2458c310cba19c44bd4c3181c217b4136479b8ce20bca32cc07110ba039c65082bd05c20b5c7208e3f1c86087c3cd825d01e61d7c3ce86590c6230c47264aeb893a095a3dcd17700660562209d0990042394c887843f172a104c53487b904d62a6c630497b870a390a13ac2e304e91e8e2138aeb21091b2619e85390ebe1ec42808e6c8c5738f45ca87a2882738fc07f86c91c86104c72584270109104e7298a6b1c9e443c7248393082617d416080ff212e10fc01d8e3d172a086c31546c994d638fc7278e53070a1b4c1c18e451c8e0cdc364897a90fb102c20e840307363922439c50f1a4d1e6e42e85f50be6)))) (q (q (ReplayFast.packedGroup 6 0x42165c603014238dc0f984151c96140c163819798c600420c2c499052206a48cd401197fa00441fa40c9882a392c0508e3700ca0b1c04681eb0a6238fc1658e430a36180c2f680c91ca2140c243827d0f62296c1fa40c9885a391c01682cb004e146c29880a1030a264c20a8e4b0192120472688650c1d03262168e47005a0b2c72180c9004e004c30185d701ce028471b81eb011a061403282c7021600d400f928922f20df41a98ae7032e048c2b484ce885b0b2c72185311c7e028471b833d08590b2e1658e55014238dc013802d00260b6426585d78596124c72a451b8596395424980130596395472180c9005a009c74080e6885b03243018033085a17fc30387b91c8110b60508e37004e00b400985d68193180c1658e550a6238fc0508e3703d61054725810b00260b9416f8e471c820cf41aa80c90bfe065c24385690fb23942165c5311c7e028471b81eb082a392c16385f9091210b41658e430c0619ac19e851b1c8d0b2e21680e5082a392c2988e3f0bf2028471b81eb0216004c16982d71c82391c10f8cf306aa0cf416584f90ffa39443ab91792086065a216c4151c9614c471f85f9014238dc39386030c5610b47214727882a392c24485311c7e17e40508e3703d6023403282c7248a09f441b87b10cd63dec00b815107e919ce19e8ca68cd710547258489014238dc0f582c7011a14c471f85f9102118ae20a8e4b014238dc0858027005a004c07480e70922123472887ad1c9914c62988629806609aa267c4cf0fa1181e0508e37011a07ac163806517a917fe0508e37011a07ac16380650c0d175e23f85b98f3a039a298c0a1082a06142dc82e30a6116e64c98b9f0c121a7c091411f823e04842ff451b85ae0b747218e410c06311a27ec0a11c6e009c016801313f604247239145067a38fa20ac48f003e105427e91191b5d13f620a80a11c6e004c6058c0902ca38ec08384b70962272410b441581421052000c001102110562128427185d0da68ac8ada84230b5429840c98e92032455e40a1858e042c01a81191c72023410884fd06d2395416c82e505be0b8c7218e471c8238fc301835500ce028420a8e4b0e5239443b38e4d1cd2120c8b8441584220da472a82e31c7e105416f8e41043e0b1c631825c882b08441b48e5505c638fc03381191c720b9472382df1c820d5416c8e430c0613f4072808d058e042c01a8757243245e441291ce814308441b48e5505c638fc16f8e41043e0b64721860305ca391c07281191c72047408d82c7181630242f68acf1c962244050825c86d3084420a8e4305a60b547208e3f0b721d5c1b485ed1c450da62dc87570422105472182d51c7e0b4c720821f06d23dec72543698422105472182d51c7e046471c82d71c8e0b4c720835502360da4072803504ae146c7288e530dd617cc57045b9823238e410884151c860b5c72382d31c820d5416a8e3f043e13f407282c7021600d48f5917904fe065c3188802882b047408d80331816302420a8e3f0b72392c2ff826a8b73105471f86030b7236bc08c8e390236047416380330e4e09aa2dcc21101a229ca20ac60309fa084408c8e39011a0b1c20a8e510916175c6d78c69082638ec0338603248a467c6238e4105ba16e472345d789fa019c08c8e39011a0b1c8e791cb248a20dc00985d71c9617e47bd801707ea13e40ad45d789fa084407280130b4e102c4a58e530a2e107c72745a78f36394a20ac603058e00d400f8033082a122424288171c9639342f6851f11e628d43ac840b1c9236bc729867117ae18ac38e919f0f320bbc31482930bad1056033860309fa046471c808d058e49148cf85a71c8e10546d784131c7616e61fb8d24882b13f403381191c72023416391cf0422039401a80130b72392c61f84151126393a2dcc51f04ae10042f6840b2519169e301878d1ca513f610880e501a2046471c811d058e009c01680bf018a07bc0f181ed1ca238ec723892908260b8472a8daf1c7e117c7258b19081610542088e4f1c921a14289846317de16e222fc0130cb2394a108c027005a004c2d380e70f2a19ac725891f1caa00b401380130b4e039c01a82110916394428f88f308be12b466a4211823238e40f185311c7e019c08c8e39011a0b1c01680270026169c07380e90ce61d1c27e8e4d0422391c085803512f60df23dbc569233519ae27e8e4d123e395401680270026169c07380e90422391c2988e3f023238e408e82c7006a17e424481071c76078c335878889fb247c72a8485005a009c00985a701ce03a41088e470a6238fc03381191c72023408d82c702161edc72584fd0a360df4728835303de45c473444fd923e3954242802d004e004c2d380e701d2084472385311c7e046471c82c7021613f466747b7923e39542988e3f0bf21eda48fc02d004e004c2d380e70422391c08e811b006a302c60487c10cd217b45678e4b0f6e3934255844e8f6f00b401380130b4e039c07482111c8e14c471f81191c720b1c085848109fa394433581e30f2b041c71d466b982a297227ec067011a07bc339874709f9169e33585a71c8211fc06982111c8e14c471f81191c720b1c016848f087a12447258e551ca217e40f78c468cd714c408c811d0a56124424685831c72123472684911ca215ac2478e550c1a38fc2478e4b0bf2271a2d3c1191c72) (ReplayFast.packedGroup 6 0x100a000c0511b5e004c42e8001008238fc03780e9091e392c2f880111ca90106000885d002617cc2fa8e551c960b641514001800201446d7806d1c6e0034009816b19361974722400180d6395442e80511b5e004c05380411c7e183416781af2556039c72080c905ae023c7118e472432061405f8e37194a07c419e8805000106160288daf083a107c7248e4f17d620146638e50808321740288daf001a004c8a2822d1c9649cc71e8185008108b616a885d00261cca053c85d00a236bc009822f1c7e03a416a8cd71c7a029c020822c814f01446d7801304d2029a020c0511b5e01045f1848d1c9908be0358e5500a236bc00982cf035e4aac72080c91c4645ec38b822f1c96122410c422f80a236bc43e80511b5e01ec02180bf1c9232941cd8423080506be167885d00a236bc00980e508fe06bc10c822d8e66392a10cc4170e1506be02880c8830b0554053406b90ba0862028c103035e17b40c28e4b00a23954729885d00d600340098493221e039c72482e305be0b9420783931c7e39047238a6b1c46393c3af86c90f6238dc4c183f0835f040c0c28e4b1ca606bc71f85f500a2395442e806b001a004c249910f01ce392416f82e5081e39047238a6b1c46393c3af86c90f6238dc4c18e6c8433004c008421180a6425a0d7c0511caa06bc34141858206014472a827b1c86127442e84131c7601ac00980e7057a0b8c16f82e51c7e3904723821f030a17b412e92190ee60cfc43a8e3c80a3394c02885ed0be2061472541b3852a0bba0c2c1030f450146906910f14d6393c0288185081a38f20c2d20d1c961224729910f1c92103c1c983ef0f5e20dc11680511c7e040c035801305ce390c0c28e231c81061695582d305421294181405180a21cdc720910521f2390c1598e3d052a2522028d20d1c961224729910f1c92103c1c983ef239601a4324885d082638ec035800d002618340c28051044600e42e886651c6e49cc534911f03ca390c7208e470c060b220c2c649241a18348878a9b14d2394c8878b951c7a08b49068e4b09123924207839307de1ea48f5810310ba004c7208c61043a451416a848d094a39341818293045d054e028911881d3004c8a2800d0026041464d8e3a819336bc05380bf801a004c0aa40a781e238ec3018e431c6e05ac62c40a1882e325a013c01300de1c748cf885d01ce45141718e431caa180c16240118212097a006c4151c96032471c800d090e12047288c9d1c9900360508e37004e00b4009800d1ca2029c0088e55093e16e2008c4151c9606cc71f85f9001a394405380e9030a028471b82c7004e00b400881e50ff238ea053c185036638fc20a8e4b014238dc16380a7017e084472a85f9001e391c16e8e411c461d7c3d88cd117b639348408e48817f03940c281b31c7e003472884151c96028471b810b017e180c72184fd05b20b4c0a98e551c821cec2fc8218842306140d98e3f014238dc163810b05ca0b7c7238e4103e20cf45c540a7830a06cc71f800d1ca2032471c80a11c6e0b1c08585791c9a024410882611caa0b9472381f1014d098610880c91c72003472885791c9a15a40c281b31c7e105472580a11c6e0b1c2fc800f088e391c31882dd1c8108460728185001a39440508e37021602fc3018e4309fa0b6416981531caa390439a92b3085906160d98e3f001a394420a8e4b002613e40c2860301d2390c07284fd05b20b4c2d88e551c8217e456d8611085906160508e3709f200347288027005a06140f28e3b0ff203946934185836638fc20a8e4b030a391c10882d705ba0b947218e411caa023c10f85f920b9084627c8261036638fc0c28e47082a392c63181b31c7e032471c80a11c6e01941638033188e204c720821b06be1d7471e8289052644ec7214185882a392c0508e3709f206cc71f833d0422098c72a818518c60b1c0d988111c7d098e10881b31c7e105472582c70bf22044130c00d1ca2032471c8027005a004c0488e4d092e15e43e880e68423003472880c91c72004c072821101220b2c7264211836638fc0508e3700ca0b1c8e792190422395416f85391c81084620a8e4b058e17e413041b3801a39440508e3700ca0b1c009821101ca0b6c17082d505c639047238e431caa023c0f8860304fa06cc216884904c638ec2098daf0c5217b40508e3700ca084416a8e430c060b1c16d8e41011e0b8472381f1239e472c20a8c991c95098e108862905b6390404782c705aa390c30180a11c6e0b8472381f1003e05941318daf04de4462216c0c91c72105472585690af2201c72643f5893e349a1b4c49714c10b2e2bc85b08423003472880a11c6e009c01680130ff2124471d80e70206336a074c027005a004c0748704801b00cc0068e3f2316391c0068e3f0422390c30180a11c6e07cc20a8593019238e4090803304d645dc7be8262801b028471b800d067a10b4723400d8596390c20a8e4b07ea39542fc8369014238dc0f98503058e042c315800d234510b61658e43014238dc19d8c6c86d3105472580a11c6e042c16982d71c82391c19e836911a90fd61658e43014238dc0f984151c96140c163810b05b214ac0c291a307ea0cf471d83831c8d06160648e39006a00cc04780911c82061472643f58596390c16c852b014238dc0f984151c96140c163810b234619cc53a43538bf2)) (q (ReplayFast.packedGroup 6 0x180e3228a428937126c43941cd8b160732041d175010517fe17e8a588bfb00f458641cb8c7e072a2efc585184508be0e7822e8bb710c46ca45d78d221a64331860f093a1b548608ac10015170631f886a89a32f7c2ef434989a20d2226ec6b309b916e60798be28b4f058c2ed45778dae1c0a2bac6d70e0115ce311861c8a730e6c1d284f48a6b123c40d453195ea2c0c2cd8afc8a5703e45f4451f81f2415228dc05b21f505060a0814500ba286a282c40f177513f60fa86eb1a6107c634986a10d3207c226cc13b026a0352170c2e104d9133e31f8ac6899700a43228574892f18fc17e846b867e072a22fc6bd186a420c73982e3223903260fe80c8888f124c00944418c7e1b8a216c73f0fad105620a8bbf0ca62f1220ac64d0ca22ef2209cbc31796192c5e4440d89262b7a1fbc3cd1c2d045e08b8cf715de14fc5a143f18b1613ba162c4eb05890fbe047916e857f0afc50a8e5a87772e0c55c422d82a208b21d9c46b0c290dbe1a78061065d0da67ca8f3102ca37d21abc34f065e1a5c3684353a1b60e2a19fc24f04a618fc94942d385ca0b4c10481db0fb2068c1be42ef8de227d2173c6c523210b6e24f87c085a7162467342cb8a2622ba038c0710f050b1e0d581b1040615ea13dc27b0512269a162c05d229a0f8a15fc09b142a3c8414d8f3885672ae420042a3804200cc0a14289931e09ec1d9899484ff0cb4651427b931a263a05dc0f9017504c6098882e84ef0d5413b426f89061102134c6350f1e0d5a131c5e30b9a2472130c63f168d097e08981ac845f03e402a80b680d718e44fa806b0aae270a0d9c061066101ae31c806b09d2162c2c2852f03662ca45a08b35041e2a0c0558151031608b455d8a49069e1fea116c129068e060c26c8d34843342dc40d41f1957210120d9c1b300d6161429789d9041e273421d85950fca419a0d9c63900d616142978bad17262f242ab8b7b041e165426085c10fce1f4c86a8aa880d724bc0e1858b120a161448b843b1242139c297855b0aae240448784c10b2a419c03586f90fb60ed449887d3124e3d2c282892a835f00cc00f8250832f162c363418587ae42320bfd0b9138105be246846908a103a604c84971961003e0078e871cf20a5473f40d790e2035c78e816b1bd1035e0bd81671bad032685b85b6817f1aa443740a79eee38cc0af8f0a80db0bf41c3406b887614d459d405182fe05ba015c3110266312a013cc3d0aee20a45a2401781fa02d2009c2e5196d003e0078ff505323ed2007c29b052e3ec2006c2011149001e234914b18e1000e1868332800302fc71b879d000e000c72580710002005c71f82c100a236bc30180630026123c0068e5310ba039c16f8e41011e003c8e78c4711a217b45eb85b31c91003e00680031c9601c4247801310ba039c172800e801b394c0068e4d1caa000c725848f000e000400b8e3f058201446d7860300c6004c32c800f17f21dbc162400f9c8e123c00981f103ea38dc728851f0b6d003672a80070006392c00080171c7e0b040288daf0c060034723800f14be22c420584251ca632945db851f03ea3942007c0170006392c0008e55001a391c0038e3f00a236bc30185ed001e102c2d38ab72181003e00b80031c96000472a800d1c8e001c71f82c100a236bc301874109f2003c71b85170a3e393c72881f51ca6107c5db400d8006392c247800700a2117c6d7400780a236bc05f8ca508fe000c72580710026201472a80071ca2120c7268425144222c433084b6800f201472a80bf1c6e000c72580510a1e10942fe8c29195d000e0068013000e0314001400780a236bc0008603002e38fc1608c630432394a001c0031306000c03680270902121c72680071ca1009e00080171c7e0b043018196800f12440288daf00262884003840b082230dc25840078002005c71f82c100a236bc3018b191caa394c16f85f51c82388c3af917b0f621c5c1f88007145d000e00080171c7e0b040288daf0c0638dc0b58e45004e17b472984170432203c2438e4d1ca217f40158c05067a2c9c3ad917b21661c5c6ce8003145d00ae27c90a106d215cc0ee908a804f38dc00080171c7e0b0430180271caa17e42448353113e054440840279c6e000400b8e3f058201446d780131ca6124c2fa8417113e203c4068e4d1ca217f40138e411c4645ec38b8bd7194a39242159038804f2cbc333802b10fe129c2ac40178192000401382e31caa0fdc15e82e31caa0b6c72082e11c8e01ac0728603014e0eec047860300a236bc03180130ec21e7c3d987d50cb607d40f6836f1ca238e42da827f193a15a400b88091c99029e15e82e31caa01446d786030912392c2108e531c9201be38d8bd680d701446d78603081618c472683db1c92010c03d871d233e0fdc179402781920b6c72082e31caa000430180511b5e394c33880271c7a21dc03586310ee6393446883db17ae3922013c00101920b8c72a8e5300a236bc0378603001a088c0138a411c922f5c053871c804f088c00080511b5e032416d8e4105c6395407280d700de00347268631004e2f5c724805f00720e6c72584171331032607480c91c9503a60378013091e217407340c980a236bc63f806f1ca6000430180511b5e004c42e80e70926395460c80a7a33e0b12035c2bf0365000672180011ca5010603880e70062) (q (ReplayFast.packedGroup 6 0x1e2c4ef4a1580ba26224fdca5702b20c4419849ef827a31123a9d0351c321044818423b9ea63cac7a38f351baa0b0c10d875304750f9602e83e48ea71d4c12e41cd8d4607340c2c30f1156061438a4815887e2d5a3d0c20906e51c061558c8c874b00dc1d284be877f056c5298700803300643d083be8fd71f0400547918dae1faa3b9c6a30d2e39c434547358f221cd20cdcf7f11de066c51b80e6834f069c299857f0d4620a2299c1a70b01069601a801f0a66210c14181a501cd06ee3478772836f20540db81bb1ef120961c38389042620223d9c6a1061e0c4430bc8251c2d15163a1830d0f65033630b854501991f4601b8035004609443e840cd819a273a4f4c7030712082429649e18d460c442d649df865e0cd409c87148edb1db438a83309397082410285249393034406780d3042a0df41a944fd891613f24e3c32f066206bc56b4871861e21c2357c6af097d270645a89b5870e111c1c7423d847a0ad207cc0f9056d266e4cd8680933b1914565499b81fa0ada4caca0706f91eae3d5899e93272a2c306498f92ca1bcc4ad498d822634021e3c3c71701260e02b805b03bd25ee2e590830736237a4a5c3d5170124e62dd84ee9263173426390cc925f15342a98b50925704bc70d91168fcb190c3f24929819e0c0a493c1090605248606880e5096919ce5da867291d323a400544cd9922133211ec23d056d089e3508226923f054c12085ea844f089c2f249119bf6243642e8a27088e01b232dc5cd0cb5242625584a301cd241e237851087830f042a745458a8a26ca30bc617019a15144da4905806e008c1284095892619dc256809507151cd639a8b7e900713c421584f48ae715cc40185731329240616381130b0123f642e880916ca039a377c6f70eb118e6377863891d33b7404148d5894a12b407348ab827e22aa2dbc5b70406160245ac6e10cf50ace24782b29167082407348ab826e00e2452c69f0c1513360888ad48417133410548938226050a3ffc8930ffd227e0fd9121042d224e3779278912314c42cb859f15ed21fe059858f03b521f666e828e8eaf2a143ab47eb899e00a23d9c7b30fdd08b6107853b04591e963f587a50bb91eb627a87ad0992131c122823f007121de58282b690eb07e40ad42af80b20aba439ce5f1e4a0a6479d431f8d760d1c18f47f78fee077237ac99b0dea2672438c2a306651ece0d6825f035e000a3abc7b30ead1d1e3d98746812b1ecc04a41238f66048a28dc7b30a3519663d9865889b31ecc26c44478f66111a074c7b301d103563d980d484171ecc10543538f660d4a437c7b3144100463d9801080271ecc009486b8f66309a431c7b310c521a63d988fc817b1ecc05e48658f66291242cc7b316d121463d98b2e8a671ecc29942fb8f660bea40fc7b3103d21263d989ca84b31ecc12c478b8f661e2a1bcc7b306f1153e3d9854e8e2b1ecc38a46378f6618da18ac7b30629210e3d98b2c82931ecc0a4482f8f66433a412c7b31ad5205e3d992aa90271ecc65a48118f663282407c7b317ed20363d9892890131ecc86d48078f6641ea402c7b320f9039e3d980e680731ecc01c45bb8f6641aa25fc7b320dd0c8e25f812f064616ea401c617132d1ff6296855e8d8b411c81f856b1f19105620a86c48ff32e346c547f79156077a3b6c7b302721db20bdcdd902f63c7a0b3c16b02ce37aa3f3c2470c861df23f2c24705751f7e31e8aca86430c1c19047ad8f5a0cca3edc13d183e1a8c59847d9827a307c35184f08fa718f467e47d182860cca3dcc2e9053f027c14f431f82a20c1c18f47b390a21bcc42c47af8b0a314a0c9c56903251eb635184f48f4702e40eb479f9ea217d47ab479d81661e6e32282ba8f2b04f4598878f8d460cc23c6c63f19f91e0e4ce89e10c3227a20c5c59f0b2e062c48647738d421a5c34e86a30c1e22d45cf461185ba18423b3c64107aa162c7f84761879a2e023afc58d09ed1d7634986950ab630ca3adc5cf044617923acc90712b50276488890d0b3e248204ac0950139189635580a51b3d141e312850721e2277a312c9f10c4a26721d4c49507521d023abd06b09e9192e32589ee890312047ae84831ec1120624384811ed1048e34f812288f311e45f441618eae381c0b08dc48eaf057c0b58ee482ef3aa47a481771ba11d2624c844e8e8f025c898473f81e6210c5eb473b819e038c25b47358fbe2e82394c5970b2a2bea32dc65b21451c9e45989648e37000477082971dc51c2e5d380008e0b2d842a38bb28e070814380c1f907111bae0eb81df0b121dda364c109096d105627c85410a762c22209c41508251966321865907ce35aa362c54115f215445b946b3806a46d2345c6970d42182a26dcb4f0d3e28720d8c20f0a8e136a090c1b122d6315c090803501c6100c2964683840645aa023c047235a476a339c493096d19ae00e8aaa8ccb37140b68ea882d305a46de46598cb2178a32ec8e9121204a4527465b8f7e39aa32ccc27049217aa13bc0f304ed18d60f681eb1ea518ae094812b1475048e09180d48c533b2c5148f1e8c471534434461d975e151c5ae46158fee27d2191cd050645184634b868f0d3a1a8c50242c7858e1602223c107088d01ae2c6806a89871aac26146078dae2d321a4c69f0691036e36b80da8a6b109429a41f18d1607c2206c1090819) (ReplayFast.packedGroup 6 0x16ec1f88565088e070c36c838703f61b8423e43f194360fc422890b7071d154638a89f086fb0bd43a08c4324e61832186c91106fa0c322a0c645095d101e524856486fb08fc0b984af151619cc1be430d861a05cc20386d90dc20e1c1c781fb08fb091411f86ad042e032c2e887ad0b760cac27786a50d7a1592203c30d048a08fc203444782e615940e186bd070e2a6485b81fb101e0adc92089ff107d101e0b98a59095e070c2c58a010aca24e2186c23f02e60bf4156830d095e1034545837d878a2cf45cf89f0861b05cc92e830d095d0d7e2a0855086331e3c279430d8b1611f20c0c1811fb605b47984181830205ac79a42e78ff60df2148c2910be617d481442919fae17c47f0423b95be37e42f88dfe840f2f04208841d02ce409a0e1c34f071d05ce1738173038636640e5887115463654042834f0666000c067830101fe158c0528b91051e2b5439c863911b9070e0b9887105ce0dbc2b180a50e5a081c0e1830d0e86000c6d485c115320a2a0e1c20702e60dbc2b180a50e5a0b9c0e1863b052217aa0e1c17306de1ffc2b180a50e5a0b9c0e183dd0c7a11bc67e41c3840e111c1c082e702e621c41b7835f0d861a2c1478563014a1cb418c840713f219d46578cfd10be17b40e181f90e7208ec3beca37126d111e34582e702e621c41b7820706be1b0c42e80a50ac628541c38447080d1a2e173817310e2081c1af86c3070a1a2c31d877c8d872a648bb435f8bfe2c14513420782e60dbc2b180a50e5a21c41738207061a1d0c00185c111b61f2c089838b02860d7c02a8ac08b83072c450878c840f0b9c0b9836f0ac6029443882b30b821fd4345838b14a61cb436183dd040e1f4a361c2e702e60dbc2b180a50fa221c415985c10fea1a2c1c58a530ffe27e4361832903a91a2e0b9836f0d160b9a3fac17306de158c052872d05ce18ec2f580490a221a842e6833308de283a345c0a50ac61ffc39686ad0cee29c456b840793f2123c203868b0d851f464fd80508f970be41bf828b06c10ace3b8918b0715081e2378a1103a9017602e83e28387070c42f41ab8bfe01b41ae832e82e7054c0b981ab0abe2a4c05282e70e5a081c15983270d861dce4fc87fe8d8723cc24784071e961f42159c05f01ba0a46288885f08de07a2103c1ab0abe2a4c052872d05ce1ab4103863b0c7a19d433c89c707ba0e1c351869716b21ffc34582ee840f05cc4fd81ab0abe2a4c052872d05ce33f442f80e103f607a41c3846f0cee081c7a5927315fe28c44fc8968840f029439686ad138e1dcc10341ab82e60b9c17e823f048a24341a78563014a1cb43c68ab5020e217c85b8a99167e12c40fb82910f961fd20b9cae102e60d3c2b180a503560e2c52981d4840f0bbc3ff41c388ea07a20d5c173069e02942b18ae105ce0dfc92e82f9040e23bc159801f0046017c3ff89f90802038c0d58ad503850ace0b982e705fa49cc1a78563014a1cb419386ad14e20acc57f8563014a1cb41a286c313f218e447f46c38d862aca159c6770d5a1834159899311e61a4c70b87d082e72b844fd817295c30cb44fd855f00a12ace2378ab2856719dc159860c9237119448d4adf8be62e6a56dc9d10de627aa56bc46f07b92b0639c912884a3016c11486a50a3617341284abd88ca4502518cabd158228c47a64ac186760cdc7a94abd99063f8a0bdc3391aa23d3c19e8fdc82cf059c0bd429f88520a7a06ec0dd07c50bbe57f89f885cf0b9c1774a9981a2038410b4669895e2cf440343fb8d162e5c1fd8668932b123c3644891820a2a6410b472985ca2652298c8910a621ca45854abb81060e1a55cc05d00be0cd255bc38f1557227c1c34aa99d823882357c69f0d2a1aba51dc4eb078a28ea2a8c5510a7e2dca31bc85d0c6d2a8e6ca815306692a6e1ea84ae8c8319045654a8d9b2a054c12083330d4613ca53cc0e514f129ce5398b0694f3034c85b8d48949f1be45ba49ff8d5a2e3c18687fb0ba2293a2e9cb710de62df22e8c6a10ba2174c4f8c8ab06610bbe1778a8c91ff045c57c88ff15e22c2453c820f1aba04ac4ff42ef869e27c41a782ee951b46442af86d294eb1b24628838e94e71bcc58b4a6181ca481252ec209245631ba2a2c32f0662016c84a42a78ff61d0c186825f054e151252dd0291fc217d481642a7854e0d9a52cd0b718a1293e27286a4942b285419a4929871e0e241b982d7125129261a78d5494831b5452047b5898a1ed41ce85808573025c04982b8948b18fc04b8ba89483190c354909287a71b5484943c3848e357c633832f07860f4c38a4807878e201c0a44a3b830a0cc23dac4c50f6a28ca0e6c1cd066128de0a889408b5b159c2d649e18d2e159c4f04a358f2a2b941e4878a8a7b02146cc8d950a7928be0ac8172945304ec09a886a943318cc09e879500be2c023dec4111c1d1e8e0ad8c9114ae033c0fc87a28057357c01586588f0705640ad811b0f7906163518184834b00b40d2465b8b96196a2b9c5730f051f6634f8a1882930f1c0a446118b1a1f6206dc6db01b50f1e2e683c686bb0d74308404f809e4752510c1d109d20512027c01f181e1b6c36b86d5009a013c3fb48d980d22362434c6d710d11bf603186fc943b105c54642638c82098a144c4570511079e07a81e694330eac3c440bd812602f2358c1070d6113468da84d08f17))))) (q (q (q (ReplayFast.packedGroup 6 0xccc09f4137a322217417c807100a20ccc08b86c107fe2024381813706620c6435183890ace204c2934137a3220ccc17e885d00e2045c3608051032e0cac09b4197822e0ff41ff86c10d5a0cbc35186a105aa10342df4185891e29d209fc32f0d461a5c0cb4137827e271a038c05103ca0ccc08b91910c7a290c09b838f21120fc4038413780a20ccc08b813700e1059e17c830f101104de19980512322217409b832b022e0c042b383a521160e244e5880904be0dca09fc32b0d5a201412886a50222159c32d4137822e2784197407193c20cc2028c1e50666045c2c587d300a221740c28137066201c47f74137822e059c458858b0fa604fc09b8807039a100c759823f14f107362c583c5120a0fe45e780ad096d061642e8117065e06141fc8a7482cf0ff42e88185098501460f2833310ba07340f2885d026e201c19981e50b161f4c37a8507026e296439d815502ce28ec028416794b2081c0b38e0e83cb0ccc08b8d4703c910664488928882b1be44b941978ace262401187bf0806065c29341e583ca4642203c3fd037507960f283331a8e045a1fdca61216e0eda1f8c4390ace14921d2c5670a8a149218cc2090ace28aa12fc0e30b56097c8794071957201c2187c70313d2204c29641e583ca0c040f4821703ca0c04356831903d2045c199838906e61fec0f484371f2e23c4342852483cb0ccc18741e383c607942d4913d0cad0e762838444871b27bc2a4872c86bf3144858435d8e22103c222431d863a00d4229435795b21b2219ec46708ca1b8a199c34f065318e430a41b7836e0cf467542d585aa39c2177c2ef1b950c6653884ae861b15ac71542ef8c5205c454f42a78cf612ac25182e5087a2ec4073420b93f23b0420c8aa8835718ec0e08680833f21841058038832f038c21b417388e22b2a08bc11702e6054c6ca9119010a3664001801f042a0404375838a822f05cc08b834f032e157c0d58794832f2a4c08bd19102e6065c2b2834f022e28d44924117822e05cc0cb85650abe0a9c1a78ae5027a18cc51d8331033e1a745b741979526065a153c58d0b1e0f720cbc11702e6065c01282a7027a18441ce84f0854f05cc0128117014a0f7439687d2832f045c0b9858d0b1e00941ee4117822e05cc2b2834f0f2a157a08bc2ef022e05cc54982a70f2a02943968cfd10ba18f4488819685df05cc1538a930f2a02943b942a782e6045c5498025054e0cb43af80a50e5a1e341af42a782e62a4c3ed80a5022e1cb43c68cfd0ffe217405289f90c7a065a08bc1730b1a157c0b981171526009208bc2ef12222a4c15381730b1a045c1af42ef95260a9c0b9858d022e163c2c486db0d5a217419382ef0ffe27e44798415074a2b3a153c35702e6163408b858f0b12217420382a713f2000c20a849d139212c2177c57305de0fc2153c6db0b8221741ab81730b1a045c2c78589080e27e40cbc029139223c20b9c173032e0d3c153856515190a9e0cb834f0aca0c3418c805f032e0cb41ae8173054e13c434d84c70fbe14441f042a782e6065c18c834f065a162c15381e902b60ca218cc173032e35cc0ac830d06ba21741a786ad0aca0a9c39687df07f60c6419984f10a2233f43c688ab1ac60e6c223872d0cea29c430685730719111e36182b2866705cc0cb835d061a0d3c15385650e5a1f7c6b9815909da0a9c2b281e90653217c0ea430d832e0c34196835d069e05cc2b28ec309e61a7c70b88f30d5e111a186c197069e0a9c0cb834f0aca065c0b9832906ba2174186834f09de286c20384c706650ca60b9819710ba0d74186834f0d5a1b6c2c585850aca111c20389f911e610542638ec306522b3a20ac8b505f207a439944078b5e159429883f120823f1c6718e2c873b1a6c263805f0fbe0f82186c39d06190fee3ef8021006e23ac31b84ed0a210e7631d85cf0bd10c3631d85e90d421734186438d9d32403c7e48f7105361df21aec197069e4642199c8f313f10c6635184c7061b22ac19941979546065a0d5d0ef0da61a5c2758330832f05cc3568197065e0cd434e830d0fbe06ac2768a71061f08641c741ab832e0cbc34e8173061a1f7c42e835d06ae0a9c3ff89f903d2123c42f8314832f0c340b981970aca0a9c39687df03560c6402f819f04860f241874319861a05cc0cb8565054e06ac18c8f4b06bf24144798772832f1b4c18681730d5a43bc3488697032e0cc427486e30cf208640e143198632111c09f824312620c3e42e8550861b06ac53c8a74854f0d7c20a41ab82e60a9c0d5830d065e0c3c19a813f10ba15441ae87e7088e0f14257430d82e60a9c19a813f065e0c3437086430c8a101c35184ef0cd601c40dd437d934a1bcc4d5435d86de1592186c32f061e1a5c34e86a30e861ab4506830d056a0d745028a9907190c36197830f066a04fc049855103560bd43b883fa854f0c34122823f048e05cc23e82a7013215441ce84470a820df223ecdfb00da07ec42f42a7861a091411f824702e6158c23e81730aca0df40e1838703f6032444f85df054d111e5498573088d0df62b2837d0d2243ba2b1c173048e0c34122823f055a335c76e837d08fb2a4c2b98447095e0f1459e8550888f286c1f8835f05dd0fc620a85310b5e41821bec56521de235c34b84e906610c3618683f105fa0df21f8c173047e091404c8551073a) (ReplayFast.packedGroup 6 0x481c398808900d216d4168872e83db00dc0f682cf23161dc41c342cf804644640f6870f0df60b3c39886d7006e0cdc005872b107e1bfc318835a866f1cc437d86d50d321a4421a90c10112184c2fc9186859f1b5c01a80370e522c1450385a10dfe442c19b92ad0b5107b60f685d703da06240119119006a00dc1678edd002a096612c835d01110b3e011911903da1bec39882cf00ce1b5c01b8707080e002c395883f0702121400186ff0c0e1b34900821f0c6244440f1829307dd101e39886fb0daa1a6434890c10c2616ec22241ed8046446436a8035006e4a143b8918b22ee1bfc38385a50b42002c07080e505c6481c21a82592216114439880890e2216a422b8069091212cc0f68ee90b7906260119119006e062453986990d22111420385d70e62182c58844078ee245dc38382e30ce21cc20c4c6d712fe008c88c8037080e185437d86d50d321a4430b81891dba005437f90c10112183c2fa82fd248e09cc50546178046446436a86d90dae00d401880370cf62c1437f89691332267c4c8827306da24ec2d082b7224a1ddc406883b0fd9185636c877113a645da203c023223211120cfc031080e067a308c5cb0d7a237c88e80e505c6100461a45dd9afe2fac22f426986da09a2128c36d04a22b0a23cc4790e0917463798a7c850318ec14041d5890e07522e0c00306a116fe37989c281f303e460d450185c609b40dd85008b7719c42f989e68993077c0ed811314c9045e2c68c5b06ca1d7c26481168b5b136459845a79c1238342b58ddc81ff03fc39a8b768aeb00a437445638ac6103c20e8de488c30ee458a8237144e17fc0e5864904e2026c2ee8c3b08c115ce11c8a1e83ab03cc1608a1c81ff1cd407f416983aa2f4c0b485a702ea37320b4cbd302d2370229bc5370a7626c22b2cee11c06057c7a045639f3a105c6f145598c4219940bc81631ba1154e4b98151137906b688684f282cf059c0d688da8aa30f5459c454d9fae121c7ee454787d6027c74945458986234a1a6c54706990ff62a283888493165c1fe414987ce00e41248148869b0d344eb40f981f208f22a3c6f30dee27d205ac0b5003e015c0a4434d869a256a0f8c1f10ade178a20cc4190dcd0bde17b89e28a8b498c1c345419be622647da45398de626e2277c4ef07fd04d609a81de8a630004385829b1dbd14962cb89c28a0f1bcc4b244fd91ca14e2277c6f90de22762276c6f1149d130e37988ca80a3324402840dd81ba2f0a1ffc3ff13e5127600e803107c6280223ec0e101c619b21e0c3c110c908a6114803888f315345264447a2ca0e2220cc5750e0d1026503801085ff1a4417f4403806e44d2128c55304a1076694090c303b10ffe37989d487fb166c48543fb89321f621fcc75d21fd0fc636a9089001624cc04191810fd90b4616884fc878b1a9c31243a58ede1e4c1b8439d83b6077c0898776871b15846a74309860e0c244b3437384722522199c58503521ed2195c69f14522cc218ec6431ce50c663608868861f18e44fa42f78de6273a173c58708110b56882838a84bf015c38042518a9a2afa122cb330a8e2c7a11fc63f01a20bdc16e823d08ea0ada091c6a10245082e17e863f0006091c25687e508f217aa103ca5302b607e460d41b1848606c20f2cf931e5e05946f941cd821212c20d8c86b0c2d06be5a983b91665045e3fb811715b9052e480844f0ab2038c0a5857c832f2b1420b8db0830b1c2c76641778062280425383e2822f016408b416781c220020a9c2bf02be2e1a09ec753027a384420b902e827b10742078e12827300d43c44117822e1fda099c16102ed045e05c80cf221104062be8abd0b0503fe93a8b8881bb1bcc5d240518f8e15f2012d1230715000e01281531b2a000c020c085019e040407f80d11a5900960288333022e009434e8331027a351c2b3838c804b0144199802500821e3417e8dfb00da07440e98b3f04260b74173407193be08fc122876c8083009402886ad174612ba012c0510666045c02080711a8e0092038c85d00a20ccc020878b006a19a2020c85d00a20ccc0208071070e0e3c10a802914c2004c426867a80e301441998071066204f402081171a8e0e3c6288755091e0fc2038c3110d2e1a8c199811700e2351c0c285ac80e3014408b8769232101060288333022e01040388357060204cc198813901ba351c2b387ff0d5a082c478858f14e104ce199805110ba0d5c020832b120a1c5402b813301c61a8434b86a3035e01c408b81550cbe351c2b389f70b5904ce404800d104901c602883331431010642e80510666045c3198335065e277c09986a30d2e01c417c830102ce0fe41fe8041104a2a441048a2b21de159a0b3d0ef0b5901c61998051065e1a5c19a81330c66045c87786970d4626542d640518666014434e8331065e016c36b8117156e49cc76e80710eca0fec359814280e30ccc028869d065e1b5c55b925d022e01c444d86d50d221a6c09f831d2182128c0b38aba80e30ccc028869d065e01c4123839c80e3014419986d700e104fe005872b010649cc00a40518666045c6a38050826f26e44c589d9139a06c4469407188322aac494405183ca4644028885d066627043e94051a32201c40f2833305fa04dc028813f0669014609b919105fa07940388051027f2ac41e3890480a304dc038811700a2)) (q (ReplayFast.packedGroup 6 0x2b200dc6d50b0e18f400d868f0dc5006e00d84ab094605de1bc8360815b007468181768037161c31e81a7015a1b542bc86e30d5a006a056c0ad034e161c31e844b0342248c1438021012e12ac1a9884283431b540d08100834f18f42c38d970d1a161c2bd8533094612ac40b8747115102b6139863d0b0e1b5437185110c0629140d380ad05062422056c2fd0d1e291431e82b706c202b4251837884e709cc31e85870daa15e422486e30d1e20a41b1836709562042139c2730b0e1b5431e81a10af509ce301801a84df295c5878782804f09a4013834b13ad009e013834704d1009e4ad834504d227646aa90ef0da6000c1b788270d6a274434a86910d2e1a4c297855b046e26f419889b1024a12f468887c90f8a10a43e784dd138a09bc4e785c50de21c344ea830b1222261401389c684df000c42a87e70ec225144d284ef0a2216244e087b9119509a64b982558de625f2122c4bd041e359a10ec94b07aa2c4c19541fb8e861fec3f78113009507de2bd910883df43bc36986930d7e0fdc4a5855e83cf00dc011825483c31bcc4b940e781ce27b20e4cd7f1ce6117c02f88ec8303020448341438b92194c0a141758846117a0b1c6ef1299050e139830b04d1040e2569096800b001451f8a5a81ef2cac80c40e78ca219344f240a19a4a079c3b740858b6e16ba028c239127d013623484950961012e0a2814300b61d0a00cc3c30605004624f80e6800b012c7ca80111bea00147ed818102f210e476c4005800a39ec0088df500963e540818019042e422c0fc8fdd1e620144205842508563f5c2a68fd50a060e4c02683ec80a3012c7ca81030032085c67c8cfb002237d40fc8f3102be3b640018a210e7607a431e86e28033001473d80111bea00f40758103036a006402884b7095e123c246849308ae3f5c7ec8fe101460e5c39291cb01423f7a028c01900963e540088df519f63f7c028841d082e3f547eb8a8b0a6a145c2c7863d1e62057c76c84eb11ae159a028c019036a012c7ca80051cf600446fa803d01d6021407b80510a6903de7ef860d0522265a042c0051cf600446fa803d01d6012c7ca8493103601462fe845714fd00660028e7b002237d401e804b1f2a040c20584250856217400c866f094a014433b80131f9e3f4c1618a4b05260a5c14d8fcd0aea3eb2028cfd51fae3f7c20580051cf600446fa8fe10a0a01363d8871f0bf900662158fd5084a3f5c1c98fdf081606d40028e7b002237d42fe80051cf600446fa803d01d6040c38b871922e647dc64b80a31fc2115c24984b4802329ac0258f950022497c76c40119fb6443c7ea804b1f2a040c092816309ae3cc40fc909d0ebe00442c7858903923e0400c8fd9013221bc24689211012270200ccfdb000a39ec22c8b1b0c4615ac1228fdd21561b42008c12500963e547ed81631e6242740028b8d03b90016002847700963e540f081d319f233ec371400580963e540f081cf1db2074c0818cf919f600646fa8179007e3f6c29a8fd7000a12c4257848d092629c47ec8fe11fbe3f3c2f885b8800b012c7ca81e103a6073c76c80191bea057c79881791fb601447ee853503f2024c7ef800500220e0c7f08291118220e47e9400580963e540f081cf1db200646fa81791fb614d47eb842b1faa0e4c7ef840b03a6057c79880510a9a071c7c0817503f200fc046810d01263f3c07986fd00ea001415e881f052100660258f9503c2071c7c0808d039e3b6408681031b32013488780f7081610c42138fd50ebe3f6c7ef8fd709ae01a41c980191f9e244425a8085092619c47f041e180963e5408182170b4637d4031892d1faa012c7ca8cfb03c207dc0fe81fb03f23e047ee8fd31e6202340af8ed9159a08bc7e7845708d203cc1618fd9072a120c564826e80a307e4028417580963e540fc81ef1fba014694c8513023a01442d74085925e1b4c30e407385be0a2a025c10300e637d40428f3102ba20d476c40198c9e32f47d68fcd0096176410e8018810b01cc6fa82fb1db205d47ed8431010903fe2ec80fe810b040c04242fb80e637d408187e280e701cc10683690e0601cc10682fa8207040c08380cf05f73e546fa836902e210dc76c42dd8eb6115212cc34f05fe43ba043c8c502522552040c69912c2190c5aa85e3079a11cc12c8081010e03441bb82b684b3118c09f41e383c61b3206cc0d90b1e190c12c889681b3026406580d919de0fba12cc3c702920964642811310fd09662c786a90c86084c21f82dd1ada0bf4371838505f6102434886990e6224cc87784950c12096216ec0b3078e163c354864305420d7407282dd089a38ba1f7c61f079a12da1aec6a906ee1b8a1adc8810dc5082e51384930f8100ae001802b04150d4e24888b2866f13ac45342d182a20b42169c40b15fd0b462058aff1ec621d452b8a631f4a3bf40b88e26830b161c3fc8c7c82a7054c2988184859f008454742598c72104a0f6c80d01260b4a0c4c35301230854073408f93060932018c023006a00c401b86d70daa002488c818903da19bc04786fb00ce0964005872b1dba4494530883f0eee024438380031f36181c8888293059e0b94406801315221cbc8ce920109060bc2167c6d90cf509660118035006e10d412c408f8cde1b54942826b23161dc48bb86ff0bda16840058707091a0384171808f086a) (q (ReplayFast.packedGroup 6 0x3aac4578f030b2a232a02dc02f0da60e541a7805b117a22ec46588c51732234a02dc3950da614dc1a7802f010e05141a2805b01de25b44b99117212222b410787cd12ce0c14763874f070228940df40ef845a24544d8405b89f225444ad8151041e3aac43a8ec6808b0e5427c815910ea03ec266402f872a011429b858d00b600bc278405b8cfe0e54022853f0f561dac29d89d10da60e5409d8125008a14fc3d5853b069e0d14077805b0702071442e895b07820c1c01b8843130a48f43bc87851a2a0db44ec405b81de016c369839509f216341378657158e04ec022853f0f561dac1fc853b069e0d1441083c1006e256c08b84bb098213ec4e2810314be2a9c2f04117939e171409287c309de1de431f87590641040e78c817d1ba503be1ca80450a7625ca02dc395008a14ec27c8552808b011402d858d07f20d7428884ee80b71b4c1a7898f00b607c205ccf7114ae3c1202dc6d3072a1d440458345097a22b488b8309060e1f14170897701721f3c02d85091e6a17d47b8405b872a1b4c02d8045068a22b41838309025e00a427c8a410aa625c462a897881171adc35d897680b70e9c1be4045874e1b4c1ca84f9069e0d14022895300b62c3c5298c9114ae07ac1b18365130242444d0405b89de1b4c1a783a70116011408b8c8901de016c2678102822f269c4a9824f127a08e4795410392a6051c51689a080b70e9c36980450ea226a4077808b19120d3c4a98269072a13e4011805b134204bc75582d314ca0f9444387aa808b022c1d3839509f213bc0468c890206011402dc4cf0276045a022c10309de03bc1ca84f9074e0234045804500b60a241ee8f5a80b7008c369839509f202343a8834f21ce1a4c256820b00b6299402a8368841705a42d182111cca416c7ad845908a63d9a081c4ef01de1b4c1ca84f9074e0234022834f0206082c45383dd02d212b4108420b81161b4c1ca84f9074e023464480450ea20b54134834f1042133c12781171e56049487386970d26074c3d583c100520f0c11a41d389f20b4c122819386e6276a081c4ef01de022c1ca84f9074e02340228f5b020644347aa41038da60d3c0a3827b020605a2077c6d3072a13e41d3808d0ea2022c1a78045104200cc00f80350a9e06347ad827b0206221a046c159040e023205cc4f9068a2c3c5298c9114ae07ac1b1836512ce42444b6408d803e1e8a045c3c907290116369834f074e0e5427c86a707020e1443a8213042a023405c8151029e011404585a303a61cb45b784ee8117072c2774045908a019414981b50d4e10fc3968193008a022c6dd8e8d02be03cc16180012276074423f8b6f0969011621f820b1dc640140e28b4917ca3e147e88225008a3fca045c08b057a0b04161911d1fc5022e077808b227600ec23f833f096902e614981b519123d4c7a382c301723cac21f8dd503262e7473241938562215a05cc2c3191206d440e8e650b46073c0e388570552375478682770ac9023627c8875036a093c1e48f2b1ea63d1c3ac82c3103a39942d181d3039e071c67080b91baa0e5c78684f71eb600ec079808d021a18d413d840b00ea01ec23f85990e2e3dbc03e81930b610f2627c815104ab09542a943c3a26e171c1c543a798e61dec2774397849e3aac769815103410e5668c89c30de626f2141c3dd07c601643cd40fb82b20a0c00f80fa85c31cdc65482e106c10e0e202856f1d850b5617082d486d3453444383e5114e26342f243679772221a1aec6db0a7a1cb2169c15107d614fc1698f5f14ae3be21a9c7590de602b21a5c471095d0c763798b78863313b42e942a785c244141c3429189fa1002129c031089909362ca891684173d1c0af8e048097044c5b381c5009500be50b875e803b00bc00e824c833f000c18e819f054d052622887ec8257000c0a4820a810f021c095812f117509164ae895f0c320fac168895083e314e44d841a583e213ba0bac63b1e9605d40d242438ac60a420f8c1f107f2129c129836f069e21740d882470486092c87787b3006a1db434983311c2e04941d786f31356253c4dc824511a5094e37989650de625f40f886f304a618ec353831907a608b4469431998422732129c3f9137107be12981ee83e31bcc27c863b034a07c43d5897d13d60fac001896509f2247c2af822d0e462b1c46942538aa21d9c0a4861b215108061fc87aa82ef212c0bb41eb82360562087c1eb021d02fe3448c0f0db21b6c3f8808f0556116c10086d524d6094c05f889c82431a0c09041b1849606c20cdcb8f0335032e06589c8837f04a40df419f8dae172c354864307ce069c0cf831886371b5401888e6854f18441e391110c86250c0e441a58c760d2c7a5831b0792072206fc0df1169060600f849305fa306c0d28ab510ed0526513849312220bf467786430d52036404084ab078e19040a4818106a2051446b8e1708ea1a7c3508693056e0a9c16f81a51409082e51384931036082c60d434b95020f1c308432b93da039c325431b8c2239ca185c2fd13350bee33b82d9124d0a467d28f9f082237aa143c8331559045e0148116850721d4529838a84e709cc241848b209d09ce825848520ad069e18d85e4833b06748888ab0817f020405f419d956216cc1d385e88037161c31e819d003506864a88937047225d2056c72713c5006e00d863d0b0e) (ReplayFast.packedGroup 6 0x121c245804d1eda3d941d1846d157a119c64986e2809b120c2c9804d1ece120414982fb1e8a026416f809a81330a4c17d8f450132304404dcf3f052e074a04cc42505263ca414d82951cc63cfc372876303d501362438293009a026417d8f4281330a4c0df404d88fe0a4c02688b1084a026c7a38099037a3d0204dc677211d0266149809a809b002406180c70526164c2f686010c0a013401f80991ee23cd408a820b00f61c5c8bd8e2303460b7c7a0420b881610741d484631eb5068e711825d163a3d0208acc870012149c3a0840b00f61c5c8bd8e23040e3d0204cc47f0b2610943a0850b0132041c628891b0cc24304424857c8133164c004804d0c0a18042f68885007e0024149817118d63c3c04c82071e21026606182931c4645ec38b807b083a3c5c3728e5703460a5c789404d8bf618041d18099052601347a68c7b1d4e109408a8b370e82142c28d820710e50136149804d1d562cdc73281a31e8e0a5c14d8f4118263caa0d1c29305f5013621281a3081a3a94105800101fa0132105c293052e0a6c7518c131d41068e21287410a1617ec30083a301320a4c59b81a30d56045428d840d057e081e16f8b5a83470a4c59b84250e820e8c103846d08ca119c5c0820d04160b7c27f90c52182068c145420d84fe0cb43c0420b8dc62f1c63a420788c6283a0d1c1a30545080628b8ae915c507ee81e8fc120b217ac671409b852e0a54732809b1e55074e0e98e6283d73ca47ac85e719c63daa0e9c6e51eb210947b5841d0f5506fe0df8f3d1826001c793829b1cc106fe1498297052a398404d8f268283109428b874c8137015c0a0407d81361ce414b8ff914362f5c38b807d037e1c6c088827e837f15a473a8b8d1f0506f61d1874909fe430400d84ee835b0a4c8249009035a3a4c14d82971f7a304c7fe41ad8526001a0c9c66f0bda18e43164187874610945504169806608cc1188168819f033c068828b051a00cc189823302d31ae40ab414f922213ba0a5cdfd1c4e17e471a41479f563c1c0de8e9a822711ec68081df02260cda0a0c46918e104b6104886282532cc43d784c708a5049e42d86f310a5049605c8188822f1aac2b385491a9d040e13483470a0e009a03bc0770f5503ee94982ba81f318fc17e80f881df17341d640bb805207ea05cc213071502ae6268c4f0dc500460fe8010813f0564103861a811713e404e859b049901e63ac820f217d016e58781eb0d4901160a28ca30c36440c0408ba2805f0e54369834f068a00bc02d80450a7614fc3d583f90ed6022c03c8c7912b6027c4b940798da60e54022853b069e256c369839500b6011429f87ab0ed6022c1fc853b005e0d141348079013f0c1c46589c513a2273c0948d3509821714445407980b603ec62d404581de1b4c1a78045013e016c03c80fb024a0e541a28269015608b469a89c50ef21f3c26e89d8815705444ac895b041e2ab4216818280f3267434d872d07963652022c0ef00b600bc1ca84f900f22c3c47c804480f3016c62d809f052603bc3698395069e02e40a881271d5632241c08385025226747a98f47107a21044ac82c301761eac7ba8dd500f202ac0c3913b08fe206a055c0ab12b502ee1ca86d3069e016c07780b902a2027c644899d024e00bc1fc81ad07a214ac24b84ee817303bc02d86d3072a13e41a7895102523aac0a780bb0ed602e4763820f0aa502e63698977072a016c077834f12a204a405c897518b625c404f8293068a08341c083850e963bb4771896705860b841b88edb0f2e4aa490c877521c60ecc17640bb8da60e5402d80ef069e254409480b912ea027c62f899d12d63aac0a78c5b12e20a4c1a287ab076a3bc412081691b8e08341c0838500f21d2c2ac8ee305860e9417540b989f202ea04fc0ef00b600bc369839509f20d3c05c8117013e2544094839701771d441fc89770f560e0c60b409f8da60e5427c802f00b603bc05c8117069e05440818eab0252049c1c28f47013e399405d87f300b22bca04fcc89013e0a6c4a98f2b0c82093a093ceab02523c6c107895a822f2c3c0ac8875099a13cc47c8d62820724d405ec22d128902e6077805b005e1b4c1ca84f9069e049452b82cf11ca1fa405e810302a23cac05c87ab0ea2074a05cc2cf0fd213e452b81511e56239405e876b0172064c4af40b989f2295c0a882cf0ed609ac79a88e5024a02e42fa85f31ebe2bac7b941038da60e5402d80ef09f2295c1a7802f059e23943f480bd024a0d144a8893712ea0684192877f0f4e040c3b589770ae60ebc2778887095a20d2081c6d3069e2544092802f068a0e5402d80ef09f2295c16788e50fd202f40d083250efe1e9c4ba87ab053a1d444bb40bd824a13e43a883f909b61eac20280bd020625ac49b854712ed040e27c815105a62a1c73240ef80b600bc369839509f20d3c45e815101de049452b82cf02061fa479590bf0ea20fe446782d30f55040e01786d311960e5445e815109f203bc52b8c89069e049445d805b133a03ec46484c10b2a0c7a07dc6d3069e00bc472805b0b0a05042628a1b0666052a077c6d3005e0d3c45d88bd060e0e5402d8c5b119203bc09681271196054435d882d105613e41a28aad050a0a1c3eb83990e2634541a182cd04421c2441b825d0bda17142fb85ef119a0b4410040ef98b6232445e815109f2)))) (q (q (ReplayFast.packedGroup 6 0x173c0aa8bf30bd5000631d8a550022000c05b8ab115b6037c33b888906022494354891f02160024371891b15da120c03b806305f20e1401786cb06fe157c1138457030a1dec251847508de0514043845d027a090c0008a9702ee03b40908137248e194c75d4115873e432c313410b8476052a080ce251ec205947d140ef8c7610ac2f5409d866e28ba045c08b013a092448740df805e004431d80ef044e19ec24980df08563d2c1ba84ad0bd61f0423e835902ee08dc2ad852f0716085c523802b018e030c1848915064626ea06fc63b0cf6124c08080df08de139c3dd81c90cd9037e08080ef002218ec33d85eb1e96178c30d819d0d3e1a4c23e80df02aa162c3fe41018c76042c08081c90355040607781010c76042c2af867b05ba1b2c008822714d61aa408a8d7f0b96183c372846311d2145208ac63b095603bc080810b0abe217433d82dd0d96004405b8a6b0926061408a80b504c6118c4748510823304dc92382ef032e22e445f88cf028622f208ac77b09a21faa085c0ef0aae03140d58109843a07ba080d0ef1aaa2494349894b035503e636d8ab281df18ec001842b0bc61a4c3ee40c582ea1d4205bc0232222250c1e38878812b040465c8582810b0f6c042408187f2129c2c8402b818a256a008ccef002200ac1f38a27010204ac0cf88c2810300442e089108057004432182fd056e1aa4185808110d9004667786430cb212b41f38911144e129c249802b0bfe091c00887c10b962eac22f83508023124c00886430d5206041ad402b944e124c6778659003e0f9c256801105fa190c16f802b024a0de441f402b85be129c35480b706ee1b8c2c88a230cd9004617e8cef0c861aa436a8a4105ce1b8c008823f0056196425688d507ce289c269823d06f6230c04a402b9222190c35486d5005502560088c0105b6160c24687c080231b5435482e701de042436a86a905ce290407c8c1b19de12b41408a2705be02540088b8482131b5435482e7148203e460d8cef021219641408a2709a60b7c04a83f50b05042636a86a905ce03be5208219183500ae371802b06a21b5435482e704c2190c0e4812a819f0c745b640c792de06944b940c5834a255a061c9b1034a26b205ec25f1145028e20b840f1c3d02860a98935126e22e405e89408137049c0504099824e236203ac12700e9025e0938cc68127049c13e4073824e4a2202dc1270fa9015e09391ce80ab049c178404d824e44ea00bc0171a9d00f681087bd204d00ee40a836e80371a9c31d90ef12220f4c34a86930092385c0d391110c360f7c00d858707b60b1a01cc99d095d00b64ac89af137624548488a6e802f26dc62640078526013401c82fb007a121c2c9847f0906005c00386950a322e3409c8158800f121c2c9847f0906005c0c38293005a001c01d800900aa2e341fd805b0a1a140202ac59308fe00242438483002e061c149802d000e00ec02a860f00b61ae408d847d02a9015624385930906005c5c683fa8077309468f82971a6d00b60c3876305be13fc14584b9006e466c3a4801b0cce00ec307401780aa401c02b802d003e042c08d811d023204447c78ef7002e146443a81711f41005e6c0800905261a943b18ffb052e3a4407e86e5002e10f481b81b52066280c826874511a22f5a02bc055200e01cc0ac800900aa401c6c0850d0a32025c7fd8297052a3a447dd809300ae08a204bd11b00fa0e2a039c0370012015414981590a1a146404b80731ff5025e0118d8105260a5c14a8e911f761b9407788e280ab096c0a0403d8012120c149803d1b22403404b8e9700aa3bfc0b88fa900fa400414a8fc300ae1f8455a844280ab0a4c04b8e9701fa364400480551129025e149829b052e3f0c609900080fb07e4428403d890e120c0d680c5007a367c69e8d4f0526430400383db18560a6c03e8c1319d900f62438483035a025c302803c812f11b445884a70cc500f623684670526001c0048601012e1a8c103803c812f11b42fd860121820024352811d0a3a0d242538a0702ad00f64188739064e223a01cc48b090e01342c984830012026c04b8039074611b455e85c28073013401c82930b26122c24384830012026c00380971d2a3ffc14b82992016042401e8303067a248201ec48b090e3f0433c803d1972241201ec67900122af437140398b26122c24384830012026c1ed8097018611fc1498039007a414c051919b089e2f7c253801b018e05a4147403d852612e400490c108da026400d803b114a21f201cc59308fe030c24584870906002404d80390526026482980cf014600f425b40c781c230440fd40a3806e00d4533828a807b122c24380071d2a00f4061840b00f61c648fb8009019e11fc2278457014606d484d8fa703722e347c8409987b60a4c0038009074643042368cc314be22c455e857d08ae145c29084a9023207fc8158e9b10fa00a440b803d0131026e47d8273084a080201cc293007600e404bcda1030e363201dc6950d8232443c48037006a0a2c070815680730a4c25c803b114a1e2401c902b192a40a201cc293097200ec0048cdd007221f201dc3a30756184a01cc2930516034465683db000e12e404b919b089e1e240d48c3d08ae00e401d809920a6230425b409995c63a6c822901120c60a6c5eb8fcb0e3220648fb80a3077a051a026c0090906) (q (ReplayFast.packedGroup 6 0x11cc1cd8a8b08ae127402e80b1001200b404f8c2b18ba011c0b882bd0d623332016cced136e310200dc013000e1eac034801d1a7a107c6a24013a15a001e0498069147a19bc00e86a70d561b742568013084a10ac33d80071a8235dc6d280f317ae1c748cf801b20ca158200dc01d1a8202ac4058d64800f007436e867b0856109429784a7095a102c1a2866f0d4e1aac2b084f920ca053405580071a6634dc6978393090e07d41f687a9239645e400d80f1013a32ec84d807d045e06d40e38d131892327c1aa810d0321006e0fa8063003a0b2404b8a691a25001e03180f3000e121c00d8d7b1ad2261c0fa82c30059006e243801b1aae261c0c78bd68037121c07981f505860262003c0f300c635bc6c48d5b17ae07d416188d10e7e001c02b40138d1a1a1c00d85230146004c00d8a3d094e102c03480630cde007435486ab0d5a366c69e8d611b0a03cc16181f5090e016c38b84331b3e06340ea807b0132026c683803f0a06333445384d51871004e51e84a5095a01a400e86dd10ba19ec21e80130086006c34686870a46028a00dc069147a01bc00d801d0dba19ec25284ad10ba004c34686870a4e028c021cc8702ca333200dc6870d1a01bc29386a70d56006c0bf8d6080371a1c346806f0a4e108435386ab003605fc6ba401b80d201bc00d8d9f02da323a00dc06f0d0e1a34293801d0d4e1aac00d817f1a79006e0348043147a01bc04581f50d0e1a3429384a7081619bc36f86a90d561ab407982c317ae1cfc03a871d0526120c3cc81930036297c674857b01fd022e645816d1b3501be51e801d0dba19ec21084ad00d219bc055808b1a8235dc6d28d6501e60b0c03740ab954a10f2045ca3d0cde01a4256801d0dba19ec0558421094a022c6ab8d2f198235a40798bd703f2426c42e871d0312467c15e82f2811728f43378069012612b400e86dd0cf602ac0a6840b068a07d405a8043011634f407982c31496001c03a408b947a007436e867b095a024c034866f0dbe1a3c35386ab0d5a022c6698d45213601f423c84a11b5234a412882750e423432045c069008628f400e86dd0cf6129c256840b01261a3c35386ab10ba02dc65d807d04ea11e40458da91a2633d4128822f013a223205bc04303ea19bc07982c317ae01d438e879903261aa435386ab08f203342ce81af0c5d02d6210801d0d1e1a9c3558d331aea331442e807d04ea11e46d48d1b19fe094439040ab884202ac0be8d74815700740be8d3d1b3e21745eb843d0e3a2a246b04093947a024c00e838f020e0e1c10286df0d561b7435682170942020433d40958d4e045a049c02b0d0e1a34049852720ca10943d58069012a10746a940958d0e1a34049852720ca109403486df0d521aac36e802b18f635341cd805d02be02aa049c0a30d4e1aac015838c80d31a1c346806901262fec29380a281271a9c355856100d2419421290ac80d32ffc00e8be7147a1a9c35586dd016a2fec2b084f90a2e2fd403484870ace102c25684a5085619ec6018bf110ba261c21e87b117da0b0c0fa809301ea2f640fc881f11fa0b8c31c809517c102d600e8be70d4e1aac36e86ad136e2f44088857119462f3415d8bdd0536284a051c6a70d5605fa04bc01d03ea025c02b82c319e9027e3d585550a85027600e80f301d6307204ac5f501b9022e00e81791891020600e89b480ef107c20d8d7a809335d420e8d9e808b1a9c3568350803b00ac00e402d8f62024a00eca3d0d4e1ab41a886a90d5a0bf412786a7003900ae35386ad069900760b18cde8037079c1b3400981620a0a000c0090002129c0014001803a006c000864709220d64015401d8012000410481fd076d006e000863b018a1d44287845e8013004400484a706b2031431d80010b5e1aa41e98da301920fe40a2802f05962954252864718de080c06380870a8a06dc68b4009800218ec00880b7044e1aa401780090d96177400d802d008a038c104844d0056007437183d901f101168438000803b0044000802d217618ec05b802f0012006c2af85dd1562247c16586cb044e1aa42f585e3003a186c02285cf21a202d48458167024204643d5402d800200bc00d855f0c76177435486d50b560b9c015c63b096207340e0401b805e000431d8557168e16ba004c0010c7643bc34a86930d7e42ac24885e30036161404240018c7600041fc8009069e0dbc3ee885d049606c412c86950d2e00d4198878b112602540404009802200041ac83f9094e00bc06f82e901de08dc00480c7018600ac43d89150efe268c463829f1281002601680df0022000401780ef003a20241fc861b194618ec25380bd0d520f4c014800d04260e241a28008805b1294000400980020d641fc802f0a5e031c061802b116e00b2000c7ab01be00041bf8076800318ec00080df123e000c081802f021200245638557060200448778693096201242f190b70c36027203bc001000600bc08482810bbe004431d80df123e040c0048ac7017a155c0628aff044e0be435483850dc613a427385eb08ba027c1b081e905de45ac0cb808b01460402004c70f06fe0c6a000c0110c76000c11380b7005e037c35489250abe0dfc00085cb08be197c2268514800300bc49286cb0abe004431d8003044e02dc48f80df0d5229545588adb0cee042c0048001073e07a4352852d022a) (ReplayFast.packedGroup 6 0xca413480e101ca02fc41383bf1e9e05442df855280c3209c194401980760ca200bc01703c225f400bc329104e0dac1c48387020a029404d8017077e292415380c102f5005e19480610652005c059836b07120cc40e28d090025005e194836b0712000c017855b1532006400b832906de0ca41b58387015e0ab446b802d06d601b41c38389020a42dc25a40a58652000c017836b0712029454c80190ab6029c151836f029e43b2053c1b3065102961948827077e0dac1c383891492037417c82d9012202e40e880b3066a193c06080a5014d02e6194836b070e0e2408280dd01ca066c41380910426000c017855b0172012c19886a3062207da05cc32906d60e1c06e882701220be41df8a49054e02e41ff80c102f61052073c26901820ce206ec36b0712084c42e8387020a000c06e88d506050376194836b00160184194836b070e0e241978331055a074446b401986520dac1c38389020a000c000801881b3355419440a581ce02944f540d58772278a060c0c10a4a26f2060c5950b3e276205bcfbf018e3ee2034c5a7018e01a2015c32907f200aa041c6d30651015604180b100b2071410a8055016e026e04880e8812b020c06c409181c243f2042c3b9087629b461d854a810337c4792815f1da101a68128f8b0ad6408a02fc21905dd016668e832880a704bc040405184260242024cf011e1215ac75c40438006021a019ce31061a377a010c6bd210630d42e581bb05ba1b6450b8046803f0ca400f800101b9007e1948053012a1af4010801f01ca124c569860d0d320172010c0510651007e024801f00a6163404a885d00b2035426c8803006611cc021802106bd010e06a81990086048a02cc32900a6025435e910f0c12183c1719177006e018c1158223236a03043034053942e0ca2024c329012a0124215875080930ca4024849100a6138c27385570109014e194875101290126194804900a334745454049a21e012402a805107b61fb2028c329003e025435e817307c206ec02840498652007c04a86bd10ba303c01784e309ce06ec0348a8508e20122010c4711206242200fc329012a1af41e883d703d2007c68e84af21ce055c1ed8a8b00061eec02c805300be008c010917711d2183446f81cb0cee19d43b18ac7013503166d880c5158903660588066812b036418786f3012a036606c84ef0127037c0498ada81bf000417b40dd879e2a6a06cc42b005d02060408d390ae5033620583ec8193102c1f940c788221eaa062c4170f55030e20787aa817f15a42da40bd8ad24422009c57d002502e62bf8012816f160400940b58b06004a059c589002502c62c28012815f1b5400940ab8002093a054c48f155d02962f6832a81470ed43d5409f84861eaa04ec3170baa011a04dc24f0dca0b1405040998c7e11aa04bc0490daa2472006c00d0171025631c89d6812718643d54083898a004a01ac0350362241203fc7af002501ce2d6804680e3004426740678af6004a02aca330025013624b824e802b45e4039401180221b6400a82bb0b46004436c8015056a4a1415d80af0f3a0a4c38380550dce1bec03382c1043601c40f1838b240210bc026827904cd01c636a83810a3e002c2d48451185a481c8cb847f0099005636c801114120ae436b807f141a00540108037070a425c038809480ff004434e80b30b4601fc1c2870f065e040a03fc5a301261b3403f9147227a19540ae865680ff1b54009816f0fd9005636d86d90dae28343f881da8023004432786db0daa1b5c21f838b0b460e72008c0110e1e226c02a82f505fa0aac1509273020604fc37f86fb002a000c0388c43043e0224205839112c61cc202ac6d500261b5c1c783870106298405780b30a3e48840a440118daa004402a800b02de01fc00586db0daa1b6436b80fb056e459c5f287f680ff1b6c1c282ab03b6077c19680be80ab1b6c36a86d705260e041ce837f223e07640f180a901660a94383807f104610bc90081ed0e5e175c337915500aa120c39540118022036404b800b07020dfc88f81e30e0e175c21740978daa455204ac1030e1d024e36a86d7185a1e84005403380661d5a045d01f203a15ac7c4408184720c92003c007077501f6003844080f7001c43e4077800e047a03ac00714f501be003891880d3001c4174063800e440202ec0071ce1016e0038a7080a3001c1d04049800e1b8a023c0070d49011631588f7025e2382021c1f903ad00fe02889b2807b1eac01e848f052100b62c3801280570004257401d8f2212ba00dc0070995004e00989cc802f271c34b87dc80271bcc4e24007808a001a004c9b1025e256a003c02b000e02542188d4f000e1a1c35386ab0d5a1a340bf801714ca04442138528800f006c0048007147a007436f86dd0cf612442568012803728f400e86df0d4e1b74356868d0cf6006c4fe83510101006e00e86cf000d004e172812c801300b400490ad17f5002600386a90d56002400d80131aea0e6c489805d190e057c62e40138026001a00dc0090f5610740038d9f00271a9c355850f0ab9002600490ad1b09002635587ab082e429c6cf40078d0e1a9c355868d00d2001c3d580130012148c0528d85082e0f12004c013000e1eac0348009003500b635386ab0a91006e03b80488013006c009800700d228f4337801d0dbe1aa435586dd07ba))) (q (ReplayFast.packedGroup 6 0x2c2d1804f21321322005c3290db6001c1ac869121de09bc0578ad10db2096400184450cae0034366815d0caa4534007800b0cfa1fb2007c48d2369003619480af06b22b4439781f300ca0e041c285a100161c1c1618435240e0224243850300ae472c06680c9072217c422684990e61001e19486db0db2096405786d7008211140068011000e1c8c06187110dca0f6c1f880da801b000c0a2800300861952003c3290d321b6436d82590d2243bc00385e307d200c4008853d049e02242478435089a0dfc2bb400786520fa405786db005e09045f580890e5e10d42b587ed00162a543f8837f0702004404785768007001c1948003005e156c12084e7003e1cec0f484450d8d001e02c815b001a0ca4001802f0ab609042758007003e017a006c329005e000c2ad824109ce007c238844511ad000e194802f14d60ca4017855b0006040c0038059001a1a4c35e86cb029e003c37080b109d2178c1df8ad1049e020442780ad0b2e1d62007c10300b200f401084ee801b0ca4017855b000e00642c58219065200bc00c84e90b161b8402c855b000e000c01584af03d2056c00688f3091e23c401b80230806073407e809912460282006c329005e016400c858b0ab61384003800f001a07a40ad802b09d202c43708003013e00740e684b1002a006c1c580fd153a30045b5910301410076194802f0ab6162c257802b0dc2001c00180d309261a043068a2705d202ac0108079016e150200dc3290032162c01784e900b2156c0f4815b096203f4177806b065200bc274855b018a001c261401986520064003802f0ab6006c10c886714b1006e194802f0ab601640038003001e235c00c80270522007404f8025065200bc2ad8059000e000c148802b095e1eec0378675049e01e400d860d00420792013c329005e01642ad8007001e000c07290b7091e124c04f801b0c1a009401584af00de00841278079016e37ca012c86709dd00661948059005e156c003800f11ae006485b8a61071619e401c8356803b016452b8b0f09e9006e194826d00ba1a7c5694019865200bc2ad8059000e003c1948007005e156c00a86c7096e29643648024802b0ca4017855b0f7607a440d81cd1a59003e0578c0f00622b443f6848d0f6d001e194802f0ab6000c2c680150a7a001c071873b03d2000403886c7049e094c1bf8418801b018c1594007865200bc2ad858d0a7a003402c800f000e00c4222871111e6030c391400f80360072003c329158e001c2c6802f0ab6003c25787bb00b634b2007c0590c8e001c2c6846708ee02540ed81350179001e194801507022174017855b0d96003400780070376163400c84f500e6073c36c8031012e0c6a00cc3290d3e12fc3078ad304ca21640ca40078652016400a8381005e156c36580030e82002c47985350036001a007c32900b200bc2ad8aff0652016400c8ad1001a1634017855b001e13d434d8ac7004e12bc00d847711ea0772013c3290b1a003427a869b005e156c29e805904de1e44010877b025223d401986c50092031c6d9400f8652016400c8ad1042a00541c2802f0ab6163429e86cb001a000c09d84e5039e071427780010f2201c4026800f0043024c194400f86520004222877b00f61eec007886f128e24f405186c48033003402a807e802f053c01440158652163400a802f0ab6005c363805b0f221eec0f48d58802f0ca46aa8059005e02a42c6800d21de1a5427a85db05fe156c00184af0e76006c2338647088e02540e2810300d2022a00ac3290b1a00bc2ad8003020614f4387400d8652163400688d7005e156c29e801f08890036194802f09d6138c2c6855b0006016436c80170d96006400686430b963b244bd802115ba00a4023806300ee0c5a006c329005e156c1a58329002a1b642c6802f09d6156c5b786c70f22032c6708add150a003405e83db0d0a025200cc329005e156c1a584710002006200ac329002e00bc275858d0ab6000c1c2801480330ca4017855b11d62a1400b86cb0db2138c001879100ea027200bc329005e156c2c686d909d6053c1a5847100b61e4456e87bb0dda0e1a00ac1df02260aba009c3290d7605441838005020600bc297812f14a21cf43c38183180e0d02002c329000a005c4138a49054e27ec009801915b60054013879f0652209c19d8254804f3ccc0b58df6802b0ca4001802f0ab60e2400b80190266012c524882714be126c07390ef0d2a02d2009c4ef0652000c017855b000243bc4888697138e00a4194800321de1a5c017855b12220dbc1988a4910ba00d400280270d2a0a9c4138a6114ba095c3e0801501c20be418a89c10096004c06086f3111227aa00ac32900060dbc42e8911006a43bc34b802f0ab600044e38a6109a2209c52e803b0d2a27ec3768051016a030406b400581b22b6c001832919e200542f6826d000a020c0308329010600542ad866d065243bc34b8a61029e02ea030c5ed002e02a407b40058652001436985ed0151001600a85ed04da001200ac329002a0b945b182d700c2209c52481c301222a6456d83290166292441390ef000a1a5452f8066802b000c00b806d0122405c070815b1e9207cc0328061057a0394068838907fa00641c381b50336381c16c901b091605840e78b671d123e1c0758015021d01b6678832880c301b403080c080db) (q (ReplayFast.packedGroup 4 0x211c3248271000e1e9423040078652037c2774001865200440068003025e13bc000802f000e14bc0078a2700fa1924059843b010a15b44e7859713c5003e1948003001a003c097845709de00041a2802f0a5e00a4184801307621bcc06a40058652000c006800f025e115c2778001005e0d14297800500261bcc05689e311a60ee409840118652000c006800f025e13bc000802f068a14bc4bc801113b9000e00181f080130ca4001800f000a00240178345001a14bc4b98883001700b400540138652003c1a2800d005e14bc4e789a512e600461dc84de801f0ca400284ef00022444081800f0006021c0a2824f06a63b42007c017000a040c19490ef0d7e003c18c8003001e464c0069091001a261400986f314ed003e1948003124a0ca41ac800f011a004419489111aaa000400680050006040c00a80cf128226b44df83b900a50056194800502062444000800d000600540d0892b12d90056002824f02060034001801302a200fc7924011801a000c0088b251506004c59040118ba200443798b228023003400180131341003e19480070ef500364c7800586520d3c002400b8652235c003c32900061b5c36c86db015e0964003835915a2002c0a2800d0e5e2a5432a804503161972006c329005e10c4003400b86521b6c36c82590006) (ReplayFast.packedGroup 1 0x4277800d00060014379897d135628e431e800a800b000c00084ef134a18f4004400189de115c001801100020014513863f05fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38305 : (runProg 6 (evenMask 217) (s38305,get4 s38305 0) p38305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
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
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h84 h91 h94 h96 h104 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s38305 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3809,Z7674,(R u1 Z4 1)⟩,⟨(R u71 Z745 71),Z5223,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1813,Z6020,Z1813,Z1813⟩,⟨Z2656,Z6818,Z2656,Z2656⟩⟩,⟨⟨(R Z190 u84 84),Z4582,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1050,(R Z5462 u91 91),Z1050,Z1050⟩,⟨(R u7 Z1990 7),Z6204,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z6983,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5001 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1228 96),(R Z5683 u117 117),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2198,Z6420,Z2198,Z2198⟩,⟨Z3321,(R Z7161 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u12 Z566 12),(R (R Z5104 u20 20) u84 84),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u96 Z1638 96),(R (R Z5819 u112 112) u117 117),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2346,Z6630,Z2346,Z2346⟩,⟨Z3569,Z7322,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3881,(R Z7746 u116 116),(R u65 Z22 65)⟩,⟨(R u1 Z827 1),(R Z5288 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z1845 104),Z6066,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2678,(R Z6861 u116 116),Z2678,Z2678⟩⟩,⟨⟨Z268,(R (R Z4659 u112 112) u117 117),Z268,Z268⟩,⟨Z1103,(R (R Z5499 u91 91) u117 117),Z1103,Z1103⟩,⟨(R u104 Z2057 104),Z6252,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z2962 121),Z7039,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5041 u112 112) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1312 u58 58),(R Z5716 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2235,Z6468,Z2235,Z2235⟩,⟨Z3372,Z7203,Z3372,Z3372⟩⟩,⟨⟨Z632,(R (R Z5138 u20 20) u84 84),Z632,Z632⟩,⟨(R u65 Z1695 65),(R (R Z5842 u112 112) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2415,Z6698,Z2415,Z2415⟩,⟨Z3632,Z7468,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4127 u20 20) u84 84),Z7812,(R u1 Z38 1)⟩,⟨Z897,(R Z5356 u112 112),Z897,Z897⟩,⟨Z1893,Z6114,Z1893,Z1893⟩,⟨(R u126 Z2815 126),Z6889,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4909 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z5548,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z6314,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3058 121),Z7072,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5064 u20 20) u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1364,(R Z5752 u127 127),Z1364,Z1364⟩,⟨(R u12 Z2252 12),Z6522,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3441,Z7234,Z3441,Z3441⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5163 u20 20) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1740,(R Z5867 u127 127),Z1740,Z1740⟩,⟨(R (R Z2476 u40 40) u46 46),Z6733,(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3677,Z7551,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z88,Z4200,(R Z7849 u116 116),Z88⟩,⟨(R Z942 u20 20),(R Z5401 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6158,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2858,Z6910,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z330 71),Z4938,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R Z5580 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2163,Z6364,Z2163,Z2163⟩,⟨(R u126 Z3207 126),Z7114,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z549 12),(R (R Z5085 u20 20) u84 84),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R Z1495 u94 94),(R Z5788 u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6586,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3517,Z7275,Z3517,Z3517⟩⟩,⟨⟨Z705,(R (R Z5181 u20 20) u84 84),Z705,Z705⟩,⟨Z1761,Z5978,Z1761,Z1761⟩,⟨Z2605,Z6783,Z2605,Z2605⟩,⟨Z3754,Z7596,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3824,Z7714,(R u1 Z10 1)⟩,⟨(R u71 Z751 71),Z5248,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1817,Z6030,Z1817,Z1817⟩,⟨(R Z2660 u116 116),Z6842,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z194,(R Z4618 u127 127),Z194,Z194⟩,⟨Z1070,(R (R Z5474 u91 91) u112 112),Z1070,Z1070⟩,⟨(R u7 Z1996 7),Z6220,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),Z6992,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5020 u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u57 Z1242 57),(R Z5691 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2213,Z6436,Z2213,Z2213⟩,⟨Z3325,(R Z7170 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z606,(R (R (R Z5111 u20 20) u84 84) u117 117),Z606,Z606⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5827 u127 127),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u126 Z2384 126),(R Z6646 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3579,Z7354,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3971 u127 127),Z7753,(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R Z5295 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1853,Z6080,Z1853,Z1853⟩,⟨(R Z2689 u20 20),Z6868,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z287,(R Z4667 u112 112),Z287,Z287⟩,⟨Z1112,(R (R (R Z5505 u91 91) u117 117) u127 127),Z1112,Z1112⟩,⟨(R u104 Z2069 104),Z6268,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7044,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u12 Z452 12),(R Z5047 u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1317,(R Z5731 u127 127),Z1317,Z1317⟩,⟨Z2239,(R Z6486 u116 116),Z2239,Z2239⟩,⟨Z3382,Z7209,Z3382,Z3382⟩⟩,⟨⟨Z644,(R (R Z5143 u20 20) u84 84),Z644,Z644⟩,⟨(R u65 Z1703 65),(R (R Z5847 u112 112) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2427,Z6708,Z2427,Z2427⟩,⟨Z3644,Z7475,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4136 u20 20) u84 84),Z7819,(R u1 Z42 1)⟩,⟨Z909,(R Z5372 u127 127),Z909,Z909⟩,⟨Z1899,Z6126,Z1899,Z1899⟩,⟨Z2825,Z6893,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4913 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R Z5558 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z6324,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3091,Z7079,Z3091,Z3091⟩⟩,⟨⟨Z491,(R (R Z5068 u20 20) u84 84),Z491,Z491⟩,⟨Z1398,(R Z5761 u112 112),Z1398,Z1398⟩,⟨Z2256,Z6532,Z2256,Z2256⟩,⟨Z3447,Z7248,Z3447,Z3447⟩⟩,⟨⟨Z682,(R (R (R Z5168 u20 20) u84 84) u117 117),Z682,Z682⟩,⟨Z1746,(R (R Z5871 u117 117) u127 127),Z1746,Z1746⟩,⟨(R u57 Z2518 57),Z6745,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3712,(R Z7562 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4310 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u84 84),Z5415,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1954 104),Z6172,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6923,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z334,(R Z4951 u127 127),Z334,Z334⟩,⟨Z1182,(R Z5656 u112 112),Z1182,Z1182⟩,⟨Z2175,Z6378,Z2175,Z2175⟩,⟨(R u64 Z3221 64),Z7134,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u12 Z553 12),(R (R (R Z5090 u20 20) u84 84) u91 91),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1499,(R Z5795 u127 127),Z1499,Z1499⟩,⟨Z2295,(R Z6594 u116 116),Z2295,Z2295⟩,⟨Z3524,Z7280,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5185 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,Z5988,Z1765,Z1765⟩,⟨Z2611,Z6790,Z2611,Z2611⟩,⟨Z3763,Z7615,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,Z7729,(R u1 Z14 1)⟩,⟨Z773,(R Z5267 u127 127),Z773,Z773⟩,⟨Z1822,Z6040,Z1822,Z1822⟩,⟨(R Z2664 u116 116),Z6848,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4636 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1075 u117 117),(R (R Z5484 u91 91) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6228 u116 116),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2954 121),Z7016,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5029 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R Z5698 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,Z6448,Z2221,Z2221⟩,⟨Z3331,Z7190,Z3331,Z3331⟩⟩,⟨⟨Z620,(R (R Z5130 u20 20) u84 84),Z620,Z620⟩,⟨Z1659,(R Z5832 u117 117),Z1659,Z1659⟩,⟨(R Z2396 u112 112),Z6658,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3596,Z7382,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4062 u91 91),(R Z7774 u116 116),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R (R Z5309 u117 117) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1862 104),(R Z6094 u116 116),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2735,(R Z6881 u116 116),Z2735,Z2735⟩⟩,⟨⟨Z292,(R Z4707 u127 127),Z292,Z292⟩,⟨Z1121,(R Z5525 u112 112),Z1121,Z1121⟩,⟨(R (R u104 Z2078 104) u112 112),(R Z6288 u116 116),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R u57 Z3029 57),Z7055,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z459,(R Z5055 u127 127),Z459,Z459⟩,⟨(R Z1337 u94 94),(R Z5735 u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2243,Z6500,Z2243,Z2243⟩,⟨Z3388,Z7217,Z3388,Z3388⟩⟩,⟨⟨Z650,(R (R (R Z5150 u20 20) u84 84) u112 112),Z650,Z650⟩,⟨Z1717,(R (R Z5851 u112 112) u127 127),Z1717,Z1717⟩,⟨(R Z2449 u112 112),Z6715,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3651,(R Z7510 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4162 u20 20) u84 84) u112 112),(R Z7828 u116 116),(R u65 Z64 65)⟩,⟨(R Z913 u84 84),Z5382,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1921 u117 117),Z6134,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2830,Z6898,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R Z5565 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),Z6340,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3120 u128 128),Z7085,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u12 Z503 12),(R (R (R Z5073 u20 20) u84 84) u91 91),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R Z5771 u112 112),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨(R u12 Z2260 12),Z6560,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3488,Z7258,Z3488,Z3488⟩⟩,⟨⟨Z691,(R (R (R Z5173 u20 20) u84 84) u112 112),Z691,Z691⟩,⟨Z1753,Z5958,Z1753,Z1753⟩,⟨(R u121 Z2547 121),Z6755,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3718,Z7584,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4350 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R (R Z5424 u91 91) u112 112),Z1023,Z1023⟩,⟨(R u104 Z1962 104),Z6180,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2885,Z6937,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4962 u91 91) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1206 u32 32),Z5670,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2185,Z6400,Z2185,Z2185⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7148,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u12 Z557 12),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1574 u32 32),(R Z5799 u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6604,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3546,(R Z7288 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5190 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1789,Z5998,Z1789,Z1789⟩,⟨Z2619,Z6796,Z2619,Z2619⟩,⟨Z3782,Z7631,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R Z7739 u116 116),(R u1 Z18 1)⟩,⟨Z811,(R Z5278 u112 112),Z811,Z811⟩,⟨Z1832,Z6052,Z1832,Z1832⟩,⟨Z2669,(R Z6854 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4650 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R (R Z5491 u91 91) u112 112),Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z6240,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2958 121),(R Z7032 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5036 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,(R Z5707 u127 127),Z1288,Z1288⟩,⟨Z2225,Z6460,Z2225,Z2225⟩,⟨Z3352,Z7195,Z3352,Z3352⟩⟩,⟨⟨Z626,(R (R (R Z5134 u20 20) u84 84) u117 117),Z626,Z626⟩,⟨(R u1 Z1678 1),(R Z5838 u112 112),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2406,Z6672,Z2406,Z2406⟩,⟨Z3610,Z7449,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4123 u20 20) u84 84),Z7799,(R u65 Z34 65)⟩,⟨Z882,(R (R Z5326 u91 91) u127 127),Z882,Z882⟩,⟨Z1876,Z6102,Z1876,Z1876⟩,⟨(R Z2745 u61 61),Z6885,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z296,(R (R Z4904 u20 20) u84 84),Z296,Z296⟩,⟨(R Z1127 u94 94),(R Z5538 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R u104 Z2082 104) u112 112),Z6304,(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨(R u57 Z3033 57),(R Z7066 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z483,(R (R Z5059 u20 20) u84 84),Z483,Z483⟩,⟨Z1347,(R Z5742 u127 127),Z1347,Z1347⟩,⟨Z2248,Z6508,Z2248,Z2248⟩,⟨Z3427,Z7227,Z3427,Z3427⟩⟩,⟨⟨Z654,(R (R (R Z5156 u20 20) u84 84) u127 127),Z654,Z654⟩,⟨Z1729,(R Z5861 u127 127),Z1729,Z1729⟩,⟨(R Z2453 u127 127),Z6720,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3670,(R Z7544 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4186 u20 20) u84 84) u127 127),(R Z7832 u116 116),(R u65 Z68 65)⟩,⟨Z917,(R Z5396 u127 127),Z917,Z917⟩,⟨Z1931,Z6144,Z1931,Z1931⟩,⟨Z2848,Z6903,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z326 71),Z4929,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R (R Z5571 u112 112) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6352,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),Z7097,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R Z5080 u20 20) u84 84),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5778 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2276,Z6572,Z2276,Z2276⟩,⟨Z3501,Z7266,Z3501,Z3501⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R (R Z5177 u20 20) u84 84) u112 112) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1757,Z5970,Z1757,Z1757⟩,⟨Z2576,(R Z6762 u116 116),Z2576,Z2576⟩,⟨Z3733,Z7591,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4395 u112 112),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1044,(R Z5452 u91 91),Z1044,Z1044⟩,⟨Z1968,Z6192,Z1968,Z1968⟩,⟨(R u104 Z2920 104),(R Z6957 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z362 71),Z4971,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 Z1217 96),Z5678,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2189,Z6410,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7154,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u12 Z561 12),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u96 Z1581 96),(R Z5810 u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2336,Z6620,Z2336,Z2336⟩,⟨Z3563,Z7294,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z736 71),(R Z5207 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1802,Z6008,Z1802,Z1802⟩,⟨Z2632,Z6811,Z2632,Z2632⟩,⟨Z3801,Z7663,Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3818,Z7693,(R u1 Z5 1)⟩,⟨(R u71 Z746 71),Z5227,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1814,(R Z6022 u116 116),Z1814,Z1814⟩,⟨Z2657,Z6825,Z2657,Z2657⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4586 u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1051,(R (R Z5463 u91 91) u127 127),Z1051,Z1051⟩,⟨(R u7 Z1992 7),Z6208,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z6988,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5005 u112 112),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1231 u84 84),(R Z5686 u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2207,Z6424,Z2207,Z2207⟩,⟨Z3322,Z7167,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z5107 u20 20) u84 84),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u96 Z1640 96),(R Z5820 u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2347,Z6632,Z2347,Z2347⟩,⟨Z3570,Z7339,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3885,Z7748,(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R Z5291 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1846,Z6068,Z1846,Z1846⟩,⟨Z2680,Z6865,Z2680,Z2680⟩⟩,⟨⟨Z269,(R Z4662 u112 112),Z269,Z269⟩,⟨Z1105,(R Z5500 u91 91),Z1105,Z1105⟩,⟨(R u104 Z2059 104),Z6256,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u121 Z2963 121),Z7041,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z436,(R Z5043 u117 117),Z436,Z436⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5718 u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2236,Z6472,Z2236,Z2236⟩,⟨Z3373,Z7204,Z3373,Z3373⟩⟩,⟨⟨Z635,(R (R Z5139 u20 20) u84 84),Z635,Z635⟩,⟨(R u65 Z1698 65),(R Z5844 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2417,Z6700,Z2417,Z2417⟩,⟨Z3633,Z7471,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4130 u20 20) u84 84) u91 91),(R Z7813 u116 116),(R u1 Z39 1)⟩,⟨Z899,Z5361,Z899,Z899⟩,⟨Z1894,Z6118,Z1894,Z1894⟩,⟨(R u126 Z2816 126),Z6890,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4910 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),Z5549,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2112 121),Z6316,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3069 u91 91) u127 127),Z7073,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5065 u20 20) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1365,(R Z5754 u112 112),Z1365,Z1365⟩,⟨Z2253,Z6524,Z2253,Z2253⟩,⟨Z3443,Z7241,Z3443,Z3443⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5164 u20 20) u84 84) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1741,(R Z5868 u127 127),Z1741,Z1741⟩,⟨Z2507,Z6738,Z2507,Z2507⟩,⟨Z3679,Z7553,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4221,(R Z7851 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,(R (R Z5402 u112 112) u127 127),Z943,Z943⟩,⟨(R u104 Z1951 104),Z6160,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6911,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4941,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R (R Z5583 u117 117) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2164,Z6368,Z2164,Z2164⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7124,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5086 u20 20) u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1496 u94 94),(R Z5789 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2292 u76 76),Z6588,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3519,(R Z7276 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1762,Z5980,Z1762,Z1762⟩,⟨(R Z2607 u116 116),Z6785,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3756,Z7601,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3825,Z7717,(R u1 Z11 1)⟩,⟨Z754,Z5253,Z754,Z754⟩,⟨Z1818,Z6032,Z1818,Z1818⟩,⟨(R Z2661 u116 116),Z6844,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4630,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5480 u91 91) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1997 7),Z6222,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),Z6997,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z387,Z5021,Z387,Z387⟩,⟨(R u57 Z1248 57),(R (R Z5692 u112 112) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2217,Z6440,Z2217,Z2217⟩,⟨Z3326,Z7171,Z3326,Z3326⟩⟩,⟨⟨Z609,(R (R (R Z5114 u20 20) u84 84) u127 127),Z609,Z609⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5828 u117 117),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u126 Z2391 126),(R Z6648 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3589,Z7355,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4049 u20 20) u84 84),Z7765,(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z5296 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1855 104),Z6086,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2690 u20 20),(R Z6872 u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z288,(R (R Z4670 u112 112) u127 127),Z288,Z288⟩,⟨Z1114,(R (R Z5507 u91 91) u127 127),Z1114,Z1114⟩,⟨(R u104 Z2072 104),Z6272,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7049,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 Z453 12),(R Z5050 u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1322,(R Z5732 u112 112),Z1322,Z1322⟩,⟨Z2240,(R Z6488 u116 116),Z2240,Z2240⟩,⟨Z3384,Z7211,Z3384,Z3384⟩⟩,⟨⟨Z646,(R (R (R Z5147 u20 20) u84 84) u127 127),Z646,Z646⟩,⟨(R u65 Z1704 65),(R (R Z5848 u112 112) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2438,(R Z6710 u116 116),Z2438,Z2438⟩,⟨Z3645,Z7485,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4142 u20 20) u84 84),Z7820,(R u1 Z45 1)⟩,⟨Z910,(R Z5375 u112 112),Z910,Z910⟩,⟨Z1902,Z6128,Z1902,Z1902⟩,⟨Z2826,Z6894,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4914 u20 20) u84 84) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R Z5559 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2121 121),Z6328,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3107,(R Z7080 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z5069 u20 20) u84 84) u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u12 Z1404 12),(R Z5767 u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u12 Z2257 12),Z6536,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3454,Z7249,Z3454,Z3454⟩⟩,⟨⟨Z683,(R (R Z5169 u20 20) u84 84),Z683,Z683⟩,⟨Z1749,(R Z5872 u127 127),Z1749,Z1749⟩,⟨(R u121 Z2535 121),(R Z6746 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3713,Z7563,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4313 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5416 u127 127),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1957,Z6174,Z1957,Z1957⟩,⟨(R Z2876 u127 127),Z6925,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4952 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5662 u127 127),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2177,Z6380,Z2177,Z2177⟩,⟨Z3231,Z7137,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z554 12),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1553,(R Z5796 u112 112),Z1553,Z1553⟩,⟨Z2310,(R Z6596 u116 116),Z2310,Z2310⟩,⟨Z3531,(R Z7281 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,Z5992,Z1773,Z1773⟩,⟨(R Z2612 u116 116),(R Z6791 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3775,(R Z7621 u116 116),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3839,Z7734,(R u1 Z15 1)⟩,⟨(R u96 Z787 96),(R Z5270 u112 112),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1826,Z6044,Z1826,Z1826⟩,⟨Z2665,Z6849,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4645 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R (R Z5487 u91 91) u127 127),Z1076,Z1076⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6230,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2955 121),Z7018,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),Z5031,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R Z5701 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,Z6450,Z2222,Z2222⟩,⟨Z3339,Z7191,Z3339,Z3339⟩⟩,⟨⟨Z621,(R (R (R Z5131 u20 20) u84 84) u112 112),Z621,Z621⟩,⟨(R u1 Z1663 1),(R (R Z5834 u117 117) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,Z6660,Z2401,Z2401⟩,⟨Z3606,(R Z7409 u116 116),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4082,Z7776,(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z5311 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1868 u116 116),(R Z6096 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6882,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z293,(R Z4726 u127 127),Z293,Z293⟩,⟨(R Z1123 u94 94),(R Z5528 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2079 104),Z6292,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u57 Z3030 57),Z7059,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z472,(R Z5056 u127 127),Z472,Z472⟩,⟨(R Z1339 u94 94),(R Z5736 u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2244,Z6502,Z2244,Z2244⟩,⟨Z3390,Z7218,Z3390,Z3390⟩⟩,⟨⟨Z651,(R (R Z5151 u20 20) u84 84),Z651,Z651⟩,⟨Z1723,(R (R Z5852 u112 112) u127 127),Z1723,Z1723⟩,⟨(R (R Z2450 u112 112) u127 127),Z6716,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3661,Z7518,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4163 u20 20) u84 84) u112 112),Z7829,(R u65 Z65 65)⟩,⟨(R Z914 u84 84),(R Z5383 u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1922 u117 117),Z6136,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2836,(R Z6899 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R Z5567 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R Z6342 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7091,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z519,(R (R Z5077 u20 20) u84 84),Z519,Z519⟩,⟨Z1447,(R Z5772 u112 112),Z1447,Z1447⟩,⟨(R u12 Z2261 12),(R Z6562 u116 116),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3489,Z7261,Z3489,Z3489⟩⟩,⟨⟨Z693,(R (R (R (R Z5174 u20 20) u84 84) u112 112) u117 117),Z693,Z693⟩,⟨Z1754,Z5960,Z1754,Z1754⟩,⟨(R u121 Z2548 121),Z6757,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3719,Z7588,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4366 u91 91) u127 127),Z141,Z141⟩,⟨Z1032,(R Z5426 u91 91),Z1032,Z1032⟩,⟨(R u104 Z1963 104),Z6184,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u64 Z2887 64),Z6939,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4965 u91 91) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5671 u127 127),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2186,Z6404,Z2186,Z2186⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7149,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u12 Z558 12),(R (R (R (R Z5095 u20 20) u84 84) u91 91) u112 112),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R Z1577 u32 32),(R Z5800 u112 112),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2323,Z6608,Z2323,Z2323⟩,⟨Z3547,Z7289,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5191 u20 20) u84 84) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,Z6000,Z1790,Z1790⟩,⟨Z2620,(R Z6804 u116 116),Z2620,Z2620⟩,⟨Z3783,Z7639,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,Z7740,(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R Z5284 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1833,Z6056,Z1833,Z1833⟩,⟨Z2671,Z6856,Z2671,Z2671⟩⟩,⟨⟨Z247,(R Z4651 u112 112),Z247,Z247⟩,⟨Z1088,(R (R Z5492 u91 91) u112 112),Z1088,Z1088⟩,⟨(R u71 Z2021 71),Z6244,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2959 121),Z7033,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5038 u112 112) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1302,Z5709,Z1302,Z1302⟩,⟨Z2226,Z6462,Z2226,Z2226⟩,⟨Z3353,Z7198,Z3353,Z3353⟩⟩,⟨⟨Z628,(R (R Z5135 u20 20) u84 84),Z628,Z628⟩,⟨(R u65 Z1689 65),(R (R Z5839 u112 112) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2407,Z6690,Z2407,Z2407⟩,⟨Z3611,Z7450,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4124 u20 20) u84 84),(R Z7801 u116 116),Z35⟩,⟨(R Z885 u20 20),Z5330,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1879,Z6104,Z1879,Z1879⟩,⟨(R u126 Z2809 126),Z6886,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z297,(R (R Z4905 u20 20) u84 84),Z297,Z297⟩,⟨(R Z1128 u94 94),(R Z5541 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,Z6306,Z2083,Z2083⟩,⟨(R u57 Z3034 57),Z7067,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z484,(R (R Z5061 u20 20) u84 84),Z484,Z484⟩,⟨Z1349,Z5745,Z1349,Z1349⟩,⟨(R u12 Z2249 12),Z6512,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3428,Z7228,Z3428,Z3428⟩⟩,⟨⟨Z657,(R (R Z5157 u20 20) u84 84),Z657,Z657⟩,⟨Z1734,(R Z5862 u127 127),Z1734,Z1734⟩,⟨(R u64 Z2460 64),Z6727,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3671,Z7546,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4187 u20 20) u84 84) u127 127),Z7837,(R u65 Z69 65)⟩,⟨(R Z938 u20 20),(R Z5397 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6148,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2849,Z6905,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z327 71),(R Z4930 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),Z5572,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6356,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),Z7103,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R (R Z5081 u20 20) u84 84) u112 112),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5785 u117 117) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2282,Z6574,Z2282,Z2282⟩,⟨Z3503,Z7268,Z3503,Z3503⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5178 u20 20) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1758,Z5972,Z1758,Z1758⟩,⟨(R (R Z2581 u54 54) u58 58),Z6764,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3737,Z7593,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4402,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1046,(R (R Z5453 u91 91) u127 127),Z1046,Z1046⟩,⟨Z1969,Z6194,Z1969,Z1969⟩,⟨(R (R Z2926 u116 116) u128 128),Z6961,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4975 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1222 96),(R Z5679 u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2191,Z6412,Z2191,Z2191⟩,⟨Z3318,Z7155,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z563 12),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u96 Z1582 96),(R (R Z5813 u117 117) u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2342,(R Z6622 u116 116),Z2342,Z2342⟩,⟨Z3564,Z7298,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z739 71),(R Z5214 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1803,Z6014,Z1803,Z1803⟩,⟨Z2651,Z6815,Z2651,Z2651⟩,⟨Z3805,Z7667,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3821,Z7701,(R u1 Z6 1)⟩,⟨(R u71 Z748 71),(R Z5231 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1815,(R Z6024 u116 116),Z1815,Z1815⟩,⟨Z2658,Z6835,Z2658,Z2658⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4594 u112 112),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1054,(R (R Z5466 u91 91) u112 112),Z1054,Z1054⟩,⟨(R u7 Z1993 7),Z6212,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6989,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z5011 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R Z5687 u112 112),Z1235,Z1235⟩,⟨Z2210,Z6428,Z2210,Z2210⟩,⟨Z3323,(R Z7168 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z599,(R (R (R Z5108 u20 20) u84 84) u112 112),Z599,Z599⟩,⟨(R u96 Z1649 96),(R Z5821 u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u126 Z2380 126),Z6638,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3572,Z7349,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3886,Z7751,(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R Z5292 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1849 104),Z6074,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2683,Z6866,Z2683,Z2683⟩⟩,⟨⟨Z270,(R Z4664 u112 112),Z270,Z270⟩,⟨Z1108,(R (R Z5502 u91 91) u127 127),Z1108,Z1108⟩,⟨(R u104 Z2062 104),Z6260,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u121 Z2964 121),Z7042,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z440,Z5044,Z440,Z440⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5724 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2237,Z6480,Z2237,Z2237⟩,⟨Z3375,Z7205,Z3375,Z3375⟩⟩,⟨⟨Z637,(R (R (R Z5141 u20 20) u84 84) u112 112),Z637,Z637⟩,⟨(R u65 Z1700 65),(R Z5845 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2418,(R Z6702 u116 116),Z2418,Z2418⟩,⟨Z3641,(R Z7472 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4131 u20 20) u84 84) u91 91),Z7814,(R u1 Z40 1)⟩,⟨Z907,(R Z5362 u127 127),Z907,Z907⟩,⟨Z1895,Z6120,Z1895,Z1895⟩,⟨(R u126 Z2818 126),Z6891,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4911 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R Z5550 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),Z6318,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,Z7075,Z3071,Z3071⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z5066 u20 20) u84 84) u112 112),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1394,Z5759,Z1394,Z1394⟩,⟨Z2254,(R Z6526 u116 116),Z2254,Z2254⟩,⟨Z3445,Z7242,Z3445,Z3445⟩⟩,⟨⟨Z679,(R (R (R Z5165 u20 20) u84 84) u112 112),Z679,Z679⟩,⟨Z1743,(R Z5869 u117 117),Z1743,Z1743⟩,⟨(R u57 Z2509 57),Z6739,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3707,Z7554,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4274,(R Z7852 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z956,(R Z5407 u127 127),Z956,Z956⟩,⟨(R u104 Z1952 104),Z6166,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6913,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4945 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R Z5585 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2166,Z6370,Z2166,Z2166⟩,⟨(R u64 Z3219 64),Z7128,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u12 Z551 12),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1497 u94 94),Z5790,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6590,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3521,Z7277,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1763,Z5984,Z1763,Z1763⟩,⟨(R Z2608 u116 116),Z6786,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3758,Z7602,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,Z7719,(R u1 Z12 1)⟩,⟨Z758,Z5256,Z758,Z758⟩,⟨Z1820,Z6034,Z1820,Z1820⟩,⟨(R Z2662 u116 116),Z6845,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4632,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1073 u117 117),(R (R Z5481 u91 91) u112 112),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6224,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2952 121),Z7005,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5022 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z5696,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,(R Z6442 u116 116),Z2219,Z2219⟩,⟨Z3327,Z7184,Z3327,Z3327⟩⟩,⟨⟨Z615,(R (R Z5127 u20 20) u84 84),Z615,Z615⟩,⟨(R (R u96 Z1657 96) u128 128),Z5829,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u126 Z2393 126),Z6650,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3591,(R Z7375 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4051 u20 20) u84 84),(R Z7768 u116 116),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R (R Z5297 u112 112) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1857 104),Z6090,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2691 u20 20),Z6878,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z289,(R (R Z4672 u112 112) u127 127),Z289,Z289⟩,⟨Z1115,(R (R Z5508 u91 91) u127 127),Z1115,Z1115⟩,⟨(R u104 Z2075 104),Z6280,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7050,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z454 12),(R Z5052 u117 117),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1328,(R Z5733 u112 112),Z1328,Z1328⟩,⟨Z2241,Z6492,Z2241,Z2241⟩,⟨Z3385,Z7212,Z3385,Z3385⟩⟩,⟨⟨Z647,(R (R Z5148 u20 20) u84 84),Z647,Z647⟩,⟨Z1706,(R (R (R Z5849 u112 112) u117 117) u127 127),Z1706,Z1706⟩,⟨Z2440,(R Z6712 u116 116),Z2440,Z2440⟩,⟨Z3647,Z7491,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4150 u20 20) u84 84),(R Z7821 u116 116),(R u65 Z62 65)⟩,⟨(R Z911 u84 84),Z5380,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1919,Z6130,Z1919,Z1919⟩,⟨Z2827,Z6895,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4915 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),Z5561,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),Z6334,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7083,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z493,(R (R Z5071 u20 20) u84 84),Z493,Z493⟩,⟨(R u12 Z1410 12),(R Z5768 u112 112),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u12 Z2258 12),Z6538,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3455,Z7253,Z3455,Z3455⟩⟩,⟨⟨Z685,(R (R (R Z5171 u20 20) u84 84) u127 127),Z685,Z685⟩,⟨Z1750,Z5954,Z1750,Z1750⟩,⟨(R u121 Z2541 121),Z6749,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3715,Z7568,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4316 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5417 u127 127),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1959,Z6176,Z1959,Z1959⟩,⟨(R (R Z2877 u117 117) u127 127),Z6928,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4958 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5663,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2180,Z6386,Z2180,Z2180⟩,⟨(R Z3237 u61 61),Z7141,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u12 Z555 12),(R (R (R Z5092 u20 20) u84 84) u91 91),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1566,(R Z5797 u112 112),Z1566,Z1566⟩,⟨(R (R Z2316 u46 46) u61 61),Z6600,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3534,Z7282,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5187 u20 20) u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,Z5994,Z1787,Z1787⟩,⟨Z2613,Z6794,Z2613,Z2613⟩,⟨Z3778,Z7622,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,Z7737,(R u1 Z16 1)⟩,⟨(R u96 Z798 96),Z5275,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1827,Z6048,Z1827,Z1827⟩,⟨Z2667,Z6852,Z2667,Z2667⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4646 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R (R Z5488 u91 91) u112 112),Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z6232,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),Z7021,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5032 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R (R Z5704 u117 117) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,Z6452,Z2223,Z2223⟩,⟨Z3341,Z7192,Z3341,Z3341⟩⟩,⟨⟨Z623,(R (R Z5132 u20 20) u84 84),Z623,Z623⟩,⟨(R u1 Z1666 1),(R Z5836 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2402,Z6664,Z2402,Z2402⟩,⟨Z3608,Z7413,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4121 u20 20) u84 84),(R Z7780 u116 116),(R u65 Z32 65)⟩,⟨Z859,(R Z5312 u127 127),Z859,Z859⟩,⟨Z1871,Z6098,Z1871,Z1871⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6883 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z294,(R Z4730 u127 127),Z294,Z294⟩,⟨(R Z1124 u94 94),(R Z5531 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R u104 Z2080 104) u112 112),Z6296,(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R u57 Z3031 57),Z7061,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z473,(R (R Z5057 u20 20) u84 84),Z473,Z473⟩,⟨(R Z1340 u94 94),(R (R Z5737 u112 112) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2245,Z6504,Z2245,Z2245⟩,⟨Z3424,Z7223,Z3424,Z3424⟩⟩,⟨⟨Z652,(R (R Z5152 u20 20) u84 84),Z652,Z652⟩,⟨Z1724,(R Z5853 u117 117),Z1724,Z1724⟩,⟨(R (R Z2451 u112 112) u127 127),Z6717,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3663,(R Z7520 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4164 u20 20) u84 84) u112 112),(R Z7830 u116 116),(R u65 Z66 65)⟩,⟨Z915,(R Z5389 u127 127),Z915,Z915⟩,⟨(R Z1923 u117 117),Z6138,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2837,Z6900,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z324 71),Z4925,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R Z5569 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R Z6344 u116 116),Z2136,Z2136⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7092,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5078 u20 20) u84 84),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1461,(R (R Z5773 u112 112) u127 127),Z1461,Z1461⟩,⟨(R u12 Z2262 12),Z6568,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3498,Z7262,Z3498,Z3498⟩⟩,⟨⟨Z696,(R (R (R Z5175 u20 20) u84 84) u112 112),Z696,Z696⟩,⟨Z1755,Z5964,Z1755,Z1755⟩,⟨(R Z2556 u117 117),Z6760,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3722,Z7589,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4390,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1034,(R (R Z5427 u91 91) u117 117),Z1034,Z1034⟩,⟨(R u104 Z1965 104),Z6186,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u104 Z2907 104),Z6942,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 Z342 7),Z4967,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1210 96),Z5672,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2187,Z6406,Z2187,Z2187⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7151,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u12 Z559 12),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1578 u32 32),(R (R Z5801 u112 112) u127 127),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2326,Z6614,Z2326,Z2326⟩,⟨Z3548,(R Z7290 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,Z6002,Z1791,Z1791⟩,⟨Z2623,Z6808,Z2623,Z2623⟩,⟨Z3799,(R Z7641 u116 116),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,Z7742,(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R Z5285 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1834,Z6058,Z1834,Z1834⟩,⟨Z2674,Z6859,Z2674,Z2674⟩⟩,⟨⟨Z259,(R Z4654 u112 112),Z259,Z259⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5493 u91 91) u112 112) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),Z6248,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2960 121),Z7037,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5039 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5710 u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2230,Z6464,Z2230,Z2230⟩,⟨Z3357,Z7199,Z3357,Z3357⟩⟩,⟨⟨Z629,(R (R Z5136 u20 20) u84 84),Z629,Z629⟩,⟨(R u65 Z1692 65),(R Z5840 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2409,Z6692,Z2409,Z2409⟩,⟨Z3613,Z7461,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4125 u20 20) u84 84),Z7802,(R u1 Z36 1)⟩,⟨(R Z887 u20 20),(R Z5333 u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1885,Z6108,Z1885,Z1885⟩,⟨(R u126 Z2812 126),Z6887,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z298,(R (R (R Z4906 u20 20) u84 84) u91 91),Z298,Z298⟩,⟨Z1129,Z5543,Z1129,Z1129⟩,⟨(R u57 Z2086 57),Z6308,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),Z7068,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z485,(R (R Z5062 u20 20) u84 84),Z485,Z485⟩,⟨Z1358,(R (R Z5749 u117 117) u127 127),Z1358,Z1358⟩,⟨Z2250,Z6518,Z2250,Z2250⟩,⟨Z3433,Z7231,Z3433,Z3433⟩⟩,⟨⟨Z663,(R (R (R Z5158 u20 20) u84 84) u112 112),Z663,Z663⟩,⟨Z1735,(R Z5864 u117 117),Z1735,Z1735⟩,⟨Z2461,Z6731,Z2461,Z2461⟩,⟨Z3674,Z7548,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4188 u20 20) u84 84) u127 127),Z7839,(R u65 Z70 65)⟩,⟨(R Z940 u20 20),(R (R Z5399 u112 112) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6154,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2850,Z6906,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z328 71),Z4935,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R Z5576 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6360,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z7104,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5082 u20 20) u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1484,Z5786,Z1484,Z1484⟩,⟨(R Z2289 u112 112),Z6576,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3505,Z7272,Z3505,Z3505⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1759,Z5974,Z1759,Z1759⟩,⟨(R (R Z2582 u54 54) u58 58),Z6769,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3738,Z7594,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4406 u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1047,(R (R Z5457 u91 91) u112 112),Z1047,Z1047⟩,⟨Z1975,Z6196,Z1975,Z1975⟩,⟨(R u57 Z2939 57),Z6978,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4998 u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u96 Z1223 96),(R Z5680 u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2194,Z6416,Z2194,Z2194⟩,⟨Z3319,(R Z7156 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z564 12),(R (R (R (R Z5101 u20 20) u84 84) u91 91) u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5815 u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2344,(R Z6624 u116 116),Z2344,Z2344⟩,⟨Z3566,Z7300,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5215 u91 91) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1805,Z6016,Z1805,Z1805⟩,⟨Z2652,(R Z6816 u116 116),Z2652,Z2652⟩,⟨Z3806,Z7669,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,Z7712,(R u1 Z7 1)⟩,⟨(R u71 Z749 71),(R Z5234 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1816,Z6028,Z1816,Z1816⟩,⟨Z2659,Z6839,Z2659,Z2659⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4603,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1060,(R (R Z5472 u91 91) u127 127),Z1060,Z1060⟩,⟨(R u7 Z1995 7),Z6218,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),(R Z6990 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5014 u112 112),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u57 Z1239 57),(R Z5690 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,Z6434,Z2212,Z2212⟩,⟨Z3324,Z7169,Z3324,Z3324⟩⟩,⟨⟨Z603,(R (R Z5110 u20 20) u84 84),Z603,Z603⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5822 u112 112) u127 127),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u126 Z2382 126),Z6644,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3574,Z7353,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3947 u112 112),(R Z7752 u116 116),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R (R Z5294 u112 112) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1851 104),Z6076,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2687,(R Z6867 u116 116),Z2687,Z2687⟩⟩,⟨⟨Z271,(R Z4666 u112 112),Z271,Z271⟩,⟨Z1109,(R (R Z5503 u91 91) u117 117),Z1109,Z1109⟩,⟨(R u104 Z2068 104),Z6264,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7043,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u12 Z443 12),(R Z5046 u127 127),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1316,(R Z5725 u112 112),Z1316,Z1316⟩,⟨Z2238,Z6484,Z2238,Z2238⟩,⟨Z3378,Z7208,Z3378,Z3378⟩⟩,⟨⟨Z641,(R (R Z5142 u20 20) u84 84),Z641,Z641⟩,⟨(R u65 Z1701 65),(R (R Z5846 u112 112) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2425,(R Z6704 u116 116),Z2425,Z2425⟩,⟨Z3642,Z7473,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4134 u20 20) u84 84),(R Z7815 u116 116),(R u1 Z41 1)⟩,⟨Z908,(R Z5366 u112 112),Z908,Z908⟩,⟨Z1897,Z6124,Z1897,Z1897⟩,⟨(R Z2821 u117 117),Z6892,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4912 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),Z5551,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z6320,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3088 64),Z7078,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z5067 u20 20) u84 84),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u12 Z1397 12),(R Z5760 u127 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u12 Z2255 12),(R Z6528 u116 116),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3446,Z7244,Z3446,Z3446⟩⟩,⟨⟨Z680,(R (R Z5167 u20 20) u84 84),Z680,Z680⟩,⟨Z1744,(R (R Z5870 u117 117) u127 127),Z1744,Z1744⟩,⟨(R u57 Z2512 57),Z6744,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3710,Z7561,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4306,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5414 u117 117) u127 127),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u104 Z1953 104),Z6168,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2874 u117 117),Z6919,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z333 71),Z4947,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1177,(R Z5586 u127 127),Z1177,Z1177⟩,⟨Z2173,Z6376,Z2173,Z2173⟩,⟨(R u64 Z3220 64),Z7133,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u12 Z552 12),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R Z1498 u94 94),(R Z5792 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6592,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3522,Z7279,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5184 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1764,Z5986,Z1764,Z1764⟩,⟨(R Z2610 u116 116),Z6789,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3760,Z7612,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R Z7728 u116 116),(R u1 Z13 1)⟩,⟨(R u12 Z771 12),(R Z5261 u112 112),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1821,Z6036,Z1821,Z1821⟩,⟨(R Z2663 u116 116),(R Z6846 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4633 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5483 u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6226 u116 116),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2953 121),Z7013,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5028 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R Z5697 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,(R Z6444 u116 116),Z2220,Z2220⟩,⟨Z3328,Z7189,Z3328,Z3328⟩⟩,⟨⟨Z618,(R (R Z5128 u20 20) u84 84),Z618,Z618⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5831 u127 127),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u126 Z2394 126),Z6652,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3594,Z7377,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4058,Z7769,(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R Z5302 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1859,Z6092,Z1859,Z1859⟩,⟨(R Z2692 u20 20),(R Z6879 u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z290,(R Z4706 u127 127),Z290,Z290⟩,⟨Z1118,Z5524,Z1118,Z1118⟩,⟨(R (R u104 Z2077 104) u112 112),Z6284,(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,⟨(R u57 Z3022 57),(R Z7051 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z5053 u117 117) u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1336 u94 94),(R (R Z5734 u112 112) u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2242,Z6498,Z2242,Z2242⟩,⟨Z3386,(R Z7213 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z649,(R (R Z5149 u20 20) u84 84),Z649,Z649⟩,⟨Z1712,(R Z5850 u112 112),Z1712,Z1712⟩,⟨(R (R Z2448 u112 112) u127 127),Z6713,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3649,Z7508,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4154 u20 20) u84 84),Z7822,(R u65 Z63 65)⟩,⟨(R Z912 u84 84),(R Z5381 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1920 u117 117),Z6132,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2828,Z6897,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4916 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z5562 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),Z6336,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7084,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z500 12),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u96 Z1433 96),(R (R Z5770 u112 112) u117 117),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2259,Z6554,Z2259,Z2259⟩,⟨Z3458,Z7254,Z3458,Z3458⟩⟩,⟨⟨Z689,(R (R (R Z5172 u20 20) u84 84) u112 112),Z689,Z689⟩,⟨Z1752,Z5956,Z1752,Z1752⟩,⟨(R u121 Z2542 121),Z6754,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3716,Z7578,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4342 u91 91) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z969 u91 91),(R Z5423 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u104 Z1961 104),Z6178,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2878,Z6933,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z337 7),(R Z4961 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u20 20),(R Z5665 u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2183,Z6392,Z2183,Z2183⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7142,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u12 Z556 12),(R (R (R Z5093 u20 20) u84 84) u91 91),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1569,(R (R Z5798 u112 112) u117 117),Z1569,Z1569⟩,⟨(R (R Z2318 u46 46) u61 61),Z6602,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3545,Z7287,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,Z5996,Z1788,Z1788⟩,⟨Z2617,Z6795,Z2617,Z2617⟩,⟨Z3780,(R Z7630 u116 116),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,Z7738,(R u1 Z17 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R Z5276 u127 127),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1828,Z6050,Z1828,Z1828⟩,⟨Z2668,Z6853,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4648 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R (R (R Z5490 u91 91) u112 112) u117 117),Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z6236,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),Z7023,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5035 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u91 91),(R Z5706 u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2224,Z6456,Z2224,Z2224⟩,⟨Z3351,Z7194,Z3351,Z3351⟩⟩,⟨⟨Z625,(R (R Z5133 u20 20) u84 84),Z625,Z625⟩,⟨(R u1 Z1672 1),(R Z5837 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2404,(R Z6668 u116 116),Z2404,Z2404⟩,⟨Z3609,Z7445,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4122 u20 20) u84 84),Z7797,(R u65 Z33 65)⟩,⟨Z864,(R (R Z5320 u91 91) u112 112),Z864,Z864⟩,⟨Z1873,Z6100,Z1873,Z1873⟩,⟨(R (R Z2744 u54 54) u61 61),Z6884,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z295,(R Z4732 u127 127),Z295,Z295⟩,⟨(R Z1126 u94 94),Z5537,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R u104 Z2081 104) u112 112),Z6300,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u57 Z3032 57),Z7064,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z476,(R (R (R Z5058 u20 20) u84 84) u91 91),Z476,Z476⟩,⟨Z1346,Z5741,Z1346,Z1346⟩,⟨(R u12 Z2246 12),Z6506,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3425,Z7224,Z3425,Z3425⟩⟩,⟨⟨Z653,(R (R Z5155 u20 20) u84 84),Z653,Z653⟩,⟨Z1726,(R (R Z5859 u117 117) u127 127),Z1726,Z1726⟩,⟨(R (R Z2452 u112 112) u127 127),Z6719,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3666,Z7540,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4171 u20 20) u84 84),Z7831,(R u65 Z67 65)⟩,⟨(R Z916 u84 84),(R Z5390 u112 112),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1924,Z6142,Z1924,Z1924⟩,⟨Z2839,Z6902,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z325 71),Z4926,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R Z5570 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z6348,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7095,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z5079 u20 20) u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5777,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2271,Z6570,Z2271,Z2271⟩,⟨Z3500,(R Z7263 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5176 u20 20) u84 84) u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1756,Z5968,Z1756,Z1756⟩,⟨Z2560,Z6761,Z2560,Z2560⟩,⟨Z3724,Z7590,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4392,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1038,(R (R Z5430 u91 91) u127 127),Z1038,Z1038⟩,⟨(R u104 Z1966 104),Z6188,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u104 Z2914 104),Z6955,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z361 71),Z4969,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1212,(R Z5673 u112 112),Z1212,Z1212⟩,⟨Z2188,Z6408,Z2188,Z2188⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7152,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u12 Z560 12),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1579,(R Z5806 u127 127),Z1579,Z1579⟩,⟨Z2330,Z6618,Z2330,Z2330⟩,⟨Z3550,Z7291,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z733 71),(R Z5201 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1799,Z6004,Z1799,Z1799⟩,⟨Z2629,Z6809,Z2629,Z2629⟩,⟨Z3800,Z7648,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,Z7745,(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z5287,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,Z6060,Z1838,Z1838⟩,⟨Z2677,Z6860,Z2677,Z2677⟩⟩,⟨⟨Z267,(R Z4655 u112 112),Z267,Z267⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5498 u91 91) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),Z6250,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z7038,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5040 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5715,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2233,Z6466,Z2233,Z2233⟩,⟨Z3359,(R Z7200 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z631,(R (R (R Z5137 u20 20) u84 84) u127 127),Z631,Z631⟩,⟨(R u65 Z1694 65),(R Z5841 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2413,(R Z6694 u116 116),Z2413,Z2413⟩,⟨Z3620,(R Z7466 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4126 u20 20) u84 84),(R Z7806 u116 116),(R u1 Z37 1)⟩,⟨Z895,Z5353,Z895,Z895⟩,⟨Z1888,Z6112,Z1888,Z1888⟩,⟨(R u126 Z2813 126),Z6888,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4907 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R Z5544 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z6312,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3047 121),Z7069,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z486,(R (R Z5063 u20 20) u84 84),Z486,Z486⟩,⟨Z1363,(R Z5751 u127 127),Z1363,Z1363⟩,⟨(R u12 Z2251 12),Z6520,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3439,Z7232,Z3439,Z3439⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5159 u20 20) u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1736,Z5866,Z1736,Z1736⟩,⟨(R u64 Z2464 64),Z6732,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3675,(R Z7550 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4197,(R Z7842 u116 116),(R u65 Z71 65)⟩,⟨(R Z941 u20 20),(R Z5400 u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6156,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2857,Z6907,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z329 71),(R Z4936 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R Z5577 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6362,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z7107,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5083 u20 20) u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1487,(R Z5787 u127 127),Z1487,Z1487⟩,⟨(R (R Z2290 u76 76) u112 112),Z6580,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3506,Z7274,Z3506,Z3506⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5180 u20 20) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1760,Z5976,Z1760,Z1760⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6777 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3739,(R Z7595 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4494,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1049,(R Z5459 u91 91),Z1049,Z1049⟩,⟨Z1977,Z6200,Z1977,Z1977⟩,⟨(R u57 Z2941 57),(R Z6980 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z365 71),Z5000,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1224,Z5682,Z1224,Z1224⟩,⟨Z2196,Z6418,Z2196,Z2196⟩,⟨Z3320,Z7159,Z3320,Z3320⟩⟩,⟨⟨(R u12 Z565 12),(R (R Z5103 u20 20) u84 84),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u96 Z1637 96),(R Z5817 u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2345,Z6628,Z2345,Z2345⟩,⟨Z3568,Z7303,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5221 u91 91) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1808,Z6018,Z1808,Z1808⟩,⟨Z2655,Z6817,Z2655,Z2655⟩,⟨Z3808,Z7672,Z3808,Z3808⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38305 ok38305)
