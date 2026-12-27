import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s28430 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85771235688476) (lf 7674737337554715590692) (lf 57349)) (node (lf 125905692565637) (lf 9150548916650155622428) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 1053965465221333046) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16644882660) (lf 7969732104954111623176) (lf 16644882660) (lf 16644882660))) (node (node (lf 1138699) (lf 136347495333899) (lf 1138699) (lf 1138699)) (node (lf 96768634470564) (lf 136347495497768) (lf 96768634470564) (lf 96768634470564)) (node (lf 6107603027) (lf 8412697187890150195264) (lf 6107603027) (lf 6107603027)) (node (lf 16711884985) (lf 6272586616372495335436) (lf 16711884985) (lf 16711884985))) (node (node (lf 1204243) (lf 7516782603) (lf 1204243) (lf 1204243)) (node (lf 31339772813353) (lf 8265105209906579554348) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426882133) (lf 8265123241897275113548) (lf 66526426882133) (lf 66526426882133)) (node (lf 3457321) (lf 7231862348601457147924) (lf 3457321) (lf 3457321))) (node (node (lf 102814874558611) (lf 837755296490520604) (lf 102814874558611) (lf 102814874558611)) (node (lf 5570617411) (lf 1035945568885194804) (lf 5570617411) (lf 5570617411)) (node (lf 14967038159) (lf 1117015860944175200) (lf 14967038159) (lf 14967038159)) (node (lf 3539287) (lf 7674728322658879438870) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1597573) (lf 9328558120) (lf 7305793449980110340134) (lf 1597573)) (node (lf 1035923583015338118) (lf 981879282806915112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 963872580610621498) (lf 114912724082885) (lf 114912724082885)) (node (lf 129207784521898) (lf 7231952413996934955016) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 81000834017453136398098442) (lf 123154631229494) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819243183) (lf 1008923970718318632) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257522516036) (lf 981896874993221704) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3187075) (lf 7674584201973245181964) (lf 3187075) (lf 3187075))) (node (node (lf 3557007381) (lf 1008922874092453972) (lf 3557007381) (lf 3557007381)) (node (lf 8120705081) (lf 4832280628) (lf 8120705081) (lf 8120705081)) (node (lf 123709622509781) (lf 8634040113371674230868) (lf 123709622509781) (lf 123709622509781)) (node (lf 3506485) (lf 7674638249566820237332) (lf 3506485) (lf 3506485))) (node (node (lf 10537361549) (lf 9150359765465805717532) (lf 10537361549) (lf 10537361549)) (node (lf 55531042086981) (lf 126451354222644) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 7969624018563054534664) (lf 7181475939) (lf 7181475939)) (node (lf 3457381) (lf 972862187813208090) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630618117) (lf 125353386082344) (lf 7305793459875714990136) (lf 4630618117)) (node (lf 10920724715757726105608) (lf 102258474139688) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7449731147) (lf 8634085135074296856634) (lf 7449731147) (lf 7449731147)) (node (lf 62129856716849) (lf 8191246156226359771144) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187979) (lf 1008908580441292858) (lf 1187979) (lf 1187979)) (node (lf 91882494582086001678942224) (lf 136347495825448) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 47834326425623) (lf 1008923970718318664) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293453) (lf 6051207677487115059220) (lf 3293453) (lf 3293453))) (node (node (lf 5838921751) (lf 1117010363385823243) (lf 5838921751) (lf 5838921751)) (node (lf 104466155454634) (lf 954868679756480564) (lf 104466155454634) (lf 104466155454634)) (node (lf 1558295504352788506) (lf 1053958868554301524) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3547567) (lf 7969930269934786052116) (lf 3547567) (lf 3547567))) (node (node (lf 14966579351) (lf 85769423601692) (lf 14966579351) (lf 14966579351)) (node (lf 56630151028807) (lf 1116998268757737526) (lf 56630151028807) (lf 56630151028807)) (node (lf 195719848542244) (lf 5682272789415183171592) (lf 195719848542244) (lf 195719848542244)) (node (lf 3309935) (lf 891809487940616224) (lf 3309935) (lf 3309935)))) (node (node (node (lf 581639) (lf 105557411659787) (lf 8191291226307494019142) (lf 581639)) (node (lf 8633913990596238000266) (lf 102262098051112) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750395977) (lf 1116998268757803072) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 7305577262904345001996) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731789) (lf 116553870278667) (lf 2214731789) (lf 2214731789)) (node (lf 1387139475112869924) (lf 7822284272944942678060) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135804250415255) (lf 1117015860944044104) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293467) (lf 7674539170375017906196) (lf 3293467) (lf 3293467))) (node (node (lf 3825475605) (lf 1117018061242564708) (lf 3825475605) (lf 3825475605)) (node (lf 12819325087) (lf 1008918473160097844) (lf 12819325087) (lf 12819325087)) (node (lf 1008926177527169180) (lf 8486511200076538052698) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3457357) (lf 7674593214670058078230) (lf 3457357) (lf 3457357))) (node (node (lf 11476967587) (lf 1116978477548503068) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852103) (lf 963886874261880886) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504007367) (lf 738665108095631368) (lf 15504007367) (lf 15504007367)) (node (lf 3219847) (lf 999917870841004064) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548871) (lf 963856087935844363) (lf 6789167522324991524902) (lf 548871)) (node (lf 125355399856260) (lf 8486511165991677591580) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634058123378647646346) (lf 1117018059967332406) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 61030076604459) (lf 6789149491433807593480) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 614411) (lf 9060286518) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 1026932871938015272) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 8412724209487914467392) (lf 14430150867) (lf 14430150867)) (node (lf 16040845503) (lf 7453178237092054122508) (lf 16040845503) (lf 16040845503))) (node (node (lf 10134659219) (lf 954875276826345483) (lf 10134659219) (lf 10134659219)) (node (lf 4362543159) (lf 8265123224305089069100) (lf 4362543159) (lf 4362543159)) (node (lf 5973401673) (lf 8486511192379956658252) (lf 5973401673) (lf 5973401673)) (node (lf 3309867) (lf 6494001592850987663380) (lf 3309867) (lf 3309867))) (node (node (lf 8043618172539944263818) (lf 963856087935942684) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13624713411) (lf 1026940568519524404) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 1117021358502314090) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473755) (lf 7969885235038023893014) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1204363) (lf 102263909990440) (lf 7969885243834116915238) (lf 1204363)) (node (lf 26940786663461) (lf 3624304680) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980237) (lf 1053944574500208698) (lf 13758980237) (lf 13758980237)) (node (lf 62129856897071) (lf 7969822176946659196936) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 112711552835717) (lf 9060614198) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452267) (lf 1035947767908483112) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530389) (lf 1053954470104891464) (lf 119311307530389) (lf 119311307530389)) (node (lf 3350935) (lf 7453250294686092181516) (lf 3350935) (lf 3350935))) (node (node (lf 46732801187861) (lf 116555749425163) (lf 46732801187861) (lf 46732801187861)) (node (lf 16644571321) (lf 119852807667764) (lf 16644571321) (lf 16644571321)) (node (lf 123159866687700) (lf 8486484175180238897236) (lf 123159866687700) (lf 123159866687700)) (node (lf 3424567) (lf 7453313349478921994260) (lf 3424567) (lf 3424567))) (node (node (lf 2214846491) (lf 963856087936040988) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 136347495825460) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023779) (lf 6051198663690790535176) (lf 15504023779) (lf 15504023779)) (node (lf 3408231) (lf 7453232287984164061210) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074084997) (lf 9060614184) (lf 7674737348549831868472) (lf 11074084997)) (node (lf 58827831894059) (lf 116553870131240) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 9150620990736868098106) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 8781587002582412951560) (lf 974899) (lf 974899))) (node (node (lf 1695889) (lf 105562176553024) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 94565516607532) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151126) (lf 117655261069384) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244303) (lf 6789077440436839301140) (lf 3244303) (lf 3244303))) (node (node (lf 117657878806662) (lf 119854284357643) (lf 117657878806662) (lf 117657878806662)) (node (lf 855786745484361882) (lf 105560632983604) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245001371) (lf 8486484176279750525014) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162439) (lf 828744798566613014) (lf 3162439) (lf 3162439))) (node (node (lf 4362346525) (lf 9150422815860589019164) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768226848774) (lf 119852807815222) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789637) (lf 6493929528659879837704) (lf 15369789637) (lf 15369789637)) (node (lf 3359091) (lf 891813885987192864) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1630343) (lf 112155286732811) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 981890277923356712) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553310987325458780586000) (lf 918839884616663104) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798647) (lf 8191020978444014092300) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473609) (lf 119855827861576) (lf 3288473609) (lf 3288473609)) (node (lf 1387139475112755220) (lf 954857684640268332) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122609976533143) (lf 126451354222664) (lf 122609976533143) (lf 122609976533143)) (node (lf 3473693) (lf 792714901499150356) (lf 3473693) (lf 3473693))) (node (node (lf 3825475593) (lf 1117019159478976519) (lf 3825475593) (lf 3825475593)) (node (lf 4362592289) (lf 1117004865827602484) (lf 4362592289) (lf 4362592289)) (node (lf 12913153249393756454942) (lf 1035947768579670106) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244369) (lf 7231916392896497319958) (lf 3244369) (lf 3244369))) (node (node (lf 12013854883) (lf 9150503880653881835548) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 1117009263874179126) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 882780298318970888) (lf 16040911015) (lf 16040911015)) (node (lf 117656804573195) (lf 7969741127546529169444) (lf 117656804573195) (lf 117656804573195))))) (node (node (node (node (lf 286739) (lf 1008892087498440732) (lf 7010591501604692099110) (lf 286739)) (node (lf 30239321546787) (lf 9150611967044938924060) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388921869) (lf 1117021358502264886) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164155175485482) (lf 7969741112153366380552) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1663115) (lf 116557561364534) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 963886874261880872) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 1026926275673751616) (lf 14698602707) (lf 14698602707)) (node (lf 15973728446) (lf 747674506507845644) (lf 15973728446) (lf 15973728446))) (node (node (lf 10403111059) (lf 112159515082828) (lf 10403111059) (lf 10403111059)) (node (lf 8120639543) (lf 8634085127377715462188) (lf 8120639543) (lf 8120639543)) (node (lf 6510288981) (lf 1026932872743518284) (lf 6510288981) (lf 6510288981)) (node (lf 3522861) (lf 7453232284685629177876) (lf 3522861) (lf 3522861))) (node (node (lf 18143888236557) (lf 1053928081825529884) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 1117012562409111604) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 630578716770140168) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244383) (lf 8191327228716233981974) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1597587) (lf 9328721960) (lf 7969786166841337839658) (lf 1597587)) (node (lf 26940786663433) (lf 116553870114856) (lf 26940786663433) (lf 26940786663433)) (node (lf 936861435992506508) (lf 918836586081779770) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040943847) (lf 7969849198544423469064) (lf 16040943847) (lf 16040943847))) (node (node (lf 7527046280383705464964) (lf 136348770959414) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 1026943867054456872) (lf 1450033) (lf 1450033)) (node (lf 14564368533) (lf 981901273039798344) (lf 14564368533) (lf 14564368533)) (node (lf 3383707) (lf 7453313345080875483148) (lf 3383707) (lf 3383707))) (node (node (lf 116558232961156) (lf 1117009263874179083) (lf 116558232961156) (lf 116558232961156)) (node (lf 1531963) (lf 128649974431796) (lf 1531963) (lf 1531963)) (node (lf 136354476007636) (lf 8486511196778003169364) (lf 136354476007636) (lf 136354476007636)) (node (lf 3391803) (lf 8781478922788425629716) (lf 3391803) (lf 3391803))) (node (node (lf 4228112411) (lf 1035913683047710748) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 1116994970222805046) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772475619) (lf 7010429355525432049672) (lf 15772475619) (lf 15772475619)) (node (lf 3359083) (lf 7674674281662374150170) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221601413) (lf 136348770959400) (lf 7674755366246876266558) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 125351036895272) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 954868679756546112) (lf 13893198023) (lf 13893198023)) (node (lf 1666396739890462770) (lf 666609712812425228) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302663) (lf 981890277923356683) (lf 1302663) (lf 1302663)) (node (lf 105564995944592) (lf 963864884029079596) (lf 105564995944592) (lf 105564995944592)) (node (lf 122610110882003) (lf 1035947767908483144) (lf 122610110882003) (lf 122610110882003)) (node (lf 3227927) (lf 7969669061156398088212) (lf 3227927) (lf 3227927))) (node (node (lf 3825393685) (lf 1035951066443415563) (lf 3825393685) (lf 3825393685)) (node (lf 11732417495893935505438) (lf 117653516124212) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1794253) (lf 1008923971792142422) (lf 1794253) (lf 1794253)) (node (lf 3342663) (lf 6125057705276382412822) (lf 3342663) (lf 3342663))) (node (node (lf 6510092321) (lf 9150449837458353291292) (lf 6510092321) (lf 6510092321)) (node (lf 963883583311200390) (lf 7516782646) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892455) (lf 7674521149379438624776) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 891820483057057824) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4899282953) (lf 117657073008692) (lf 4899282953) (lf 4899282953)) (node (lf 1351106279510458380) (lf 112155286896680) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 123159329751244) (lf 8412670166292385923136) (lf 123159329751244) (lf 123159329751244)) (node (lf 16712130775) (lf 6272568601973985820684) (lf 16712130775) (lf 16712130775))) (node (node (lf 5436219409) (lf 123154362794056) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 1116987273641525292) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 8043735291414593568844) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227941) (lf 891794094777696276) (lf 3227941) (lf 3227941))) (node (node (lf 10330573028832359645192) (lf 1117021359777448042) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 106115624272048) (lf 1026937269984591924) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321435) (lf 8634103170363527299168) (lf 15101321435) (lf 15101321435)) (node (lf 3424597) (lf 7231952421693516349462) (lf 3424597) (lf 3424597))) (node (node (lf 8338730055520019054755) (lf 8486457122796149047324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101460469257547055112) (lf 1035945568885194806) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 131407143526599) (lf 6125057697579801018376) (lf 131407143526599) (lf 131407143526599)) (node (lf 85771235426332) (lf 6789194542823244169252) (lf 85771235426332) (lf 85771235426332))))) (node (node (node (node (lf 1106053) (lf 1116978478555529244) (lf 7674674288259443916838) (lf 1106053)) (node (lf 56628540153895) (lf 9150638988642703196188) (lf 56628540153895) (lf 56628540153895)) (node (lf 12248998395249496195084) (lf 864793390553235514) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 129207851638955) (lf 7231916385199915925512) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 42334217805837) (lf 119852807667723) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 1035944469373550632) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 9150639008433912496192) (lf 14698569875) (lf 14698569875)) (node (lf 991297) (lf 891789696731185164) (lf 991297) (lf 991297))) (node (node (lf 14161240211) (lf 963886874261880843) (lf 14161240211) (lf 14161240211)) (node (lf 3825639465) (lf 9150620983040286703660) (lf 3825639465) (lf 3825639465)) (node (lf 66526963769417) (lf 1117004865827897420) (lf 66526963769417) (lf 66526963769417)) (node (lf 3375413) (lf 6494019607249497178132) (lf 3375413) (lf 3375413))) (node (node (lf 1279039888305635340) (lf 7822194192156302082076) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1613893) (lf 123152819290164) (lf 1613893) (lf 1613893)) (node (lf 15101272273) (lf 6789032397843495747592) (lf 15101272273) (lf 15101272273)) (node (lf 3514795) (lf 882790193923620890) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 119856096297000) (lf 7674728336952530599984) (lf 2483101701)) (node (lf 31338833158153) (lf 125351036878888) (lf 31338833158153) (lf 31338833158153)) (node (lf 6376005711) (lf 8265105217603160948794) (lf 6376005711) (lf 6376005711)) (node (lf 16040911023) (lf 7969876220142187741192) (lf 16040911023) (lf 16040911023))) (node (node (lf 385035) (lf 954865384912748602) (lf 385035) (lf 385035)) (node (lf 62125695672361) (lf 1117015860944044072) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761367) (lf 1053958868151468104) (lf 1761367) (lf 1761367)) (node (lf 3326217) (lf 7969903243938975268876) (lf 3326217) (lf 3326217))) (node (node (lf 3691175955) (lf 1008923970718318603) (lf 3691175955) (lf 3691175955)) (node (lf 1414162721943142426) (lf 102262098051124) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 50033349713947) (lf 1026937270790029396) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522875) (lf 7969876226739257507860) (lf 3522875) (lf 3522875))) (node (node (lf 10671579287) (lf 85766739247132) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276495052932) (lf 981890277923356726) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772442787) (lf 7674512142180183867400) (lf 15772442787) (lf 15772442787)) (node (lf 3506539) (lf 792724797103849504) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1105927) (lf 1116987273641295879) (lf 7969930296323065118788) (lf 1105927)) (node (lf 129205167038635) (lf 136347495350312) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714439) (lf 1026926274868215872) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 6493920523659648335884) (lf 1859795) (lf 1859795))) (node (node (lf 1695903) (lf 1116998268757737479) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 837764093523214380) (lf 3959873587) (lf 3959873587)) (node (lf 135804653084887) (lf 1026943867054456904) (lf 135804653084887) (lf 135804653084887)) (node (lf 3522841) (lf 6125012668180596998164) (lf 3522841) (lf 3522841))) (node (node (lf 5972959255) (lf 123154631360608) (lf 5972959255) (lf 5972959255)) (node (lf 12953575611) (lf 128649974579252) (lf 12953575611) (lf 12953575611)) (node (lf 1843357) (lf 9150621006130030886998) (lf 1843357) (lf 1843357)) (node (lf 3162443) (lf 6494001593950499291158) (lf 3162443) (lf 3162443))) (node (node (lf 2886000675) (lf 1008892084880998428) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 1026932871938015286) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400242012121219110) (lf 6125012661583527231496) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3449251) (lf 936857579513495584) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79174032212100) (lf 128652189450292) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292621) (lf 123151745351720) (lf 97318390292621) (lf 97318390292621)) (node (lf 123159329751184) (lf 9150539929242110165056) (lf 123159329751184) (lf 123159329751184)) (node (lf 2039929) (lf 7674521151578461880332) (lf 2039929) (lf 2039929))) (node (node (lf 11879456905) (lf 128651921014856) (lf 11879456905) (lf 11879456905)) (node (lf 93696104730989123407855638) (lf 9150503889449974857772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 8265105227498765598796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260711) (lf 6125057704176870785044) (lf 3260711) (lf 3260711))) (node (node (lf 85231410240267290920763402) (lf 136348770959472) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 1117009263874179124) (lf 1597507) (lf 1597507)) (node (lf 15101321375) (lf 1035951067114553440) (lf 15101321375) (lf 15101321375)) (node (lf 3359063) (lf 8191183113528157863958) (lf 3359063) (lf 3359063))) (node (node (lf 55528894308389) (lf 8265105201110486532124) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979639883) (lf 1035947767908483126) (lf 58829979639883) (lf 58829979639883)) (node (lf 16711999717) (lf 7231862342004387381256) (lf 16711999717) (lf 16711999717)) (node (lf 85771235541020) (lf 7674674287159932289060) (lf 85771235541020) (lf 85771235541020)))))) (node (node (node (node (node (lf 90117) (lf 918820090991050763) (lf 7969885242734605287460) (lf 90117)) (node (lf 94569074278532) (lf 981870488190664732) (lf 94569074278532) (lf 94569074278532)) (node (lf 8043708269824413548682) (lf 123152819290166) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2031846) (lf 8191093033839028895752) (lf 2031846) (lf 2031846))) (node (node (lf 106507) (lf 136348770959412) (lf 106507) (lf 106507)) (node (lf 96768634470540) (lf 954875276826345512) (lf 96768634470540) (lf 96768634470540)) (node (lf 6107619411) (lf 8634058116775067467840) (lf 6107619411) (lf 6107619411)) (node (lf 136905708208312) (lf 6789095450437302304780) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1812127763) (lf 136347495497735) (lf 1812127763) (lf 1812127763)) (node (lf 3825655861) (lf 8412679162496524402732) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 981896876469731404) (lf 5973401685) (lf 5973401685)) (node (lf 3522857) (lf 7305649324896429572116) (lf 3522857) (lf 3522857))) (node (node (lf 120409073885339) (lf 864776894657396764) (lf 120409073885339) (lf 120409073885339)) (node (lf 6644359235) (lf 1053959967663112244) (lf 6644359235) (lf 6644359235)) (node (lf 14967038111) (lf 1117018059967430756) (lf 14967038111) (lf 14967038111)) (node (lf 3359067) (lf 7969876227838769135638) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1204359) (lf 9060139048) (lf 7674728331454972461094) (lf 1204359)) (node (lf 126455045701766) (lf 1008900880973791272) (lf 126455045701766) (lf 126455045701766)) (node (lf 14027432139) (lf 981886979388538938) (lf 14027432139) (lf 14027432139)) (node (lf 1071985919098699946) (lf 7305739390291907379208) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 95118293082253) (lf 125353386082358) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 117655261069352) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522515988) (lf 1008918473160097864) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195139) (lf 7969732107153134878732) (lf 3195139) (lf 3195139))) (node (node (lf 5704491029) (lf 1026937269984591883) (lf 5704491029) (lf 5704491029)) (node (lf 8120639529) (lf 112155286749236) (lf 8120639529) (lf 8120639529)) (node (lf 136903762043093) (lf 963886876006727764) (lf 136903762043093) (lf 136903762043093)) (node (lf 3522869) (lf 7969786154746709934100) (lf 3522869) (lf 3522869))) (node (node (lf 10537312397) (lf 85765531271196) (lf 10537312397) (lf 10537312397)) (node (lf 55531042021381) (lf 1117019159478976564) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181492323) (lf 5534689829625983565832) (lf 7181492323) (lf 7181492323)) (node (lf 3506533) (lf 7453223280784909303834) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630683653) (lf 125353654517800) (lf 7453367412465659838520) (lf 4630683653)) (node (lf 10920724719606218129416) (lf 105557411676200) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 6375989319) (lf 1008908578629353530) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792661942320) (lf 7674755336560062316552) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1187975) (lf 102263910432826) (lf 1187975) (lf 1187975)) (node (lf 91882494649641645491159056) (lf 94561624293420) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232641372183) (lf 1026938369496236104) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326221) (lf 6124994653782087483412) (lf 3326221) (lf 3326221))) (node (node (lf 84023517546408279781031942) (lf 1008926169741606923) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155454618) (lf 981890277923356724) (lf 104466155454618) (lf 104466155454618)) (node (lf 14967070923) (lf 9150639019429028773972) (lf 14967070923) (lf 14967070923)) (node (lf 3195205) (lf 8191291198819703324692) (lf 3195205) (lf 3195205))) (node (node (lf 14966841503) (lf 1116978477548355612) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 112155286896694) (lf 56630687899719) (lf 56630687899719)) (node (lf 1603336999258325028) (lf 675614713043927048) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408241) (lf 936845484885409824) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1122439) (lf 9060286516) (lf 8191327255104513048646) (lf 1122439)) (node (lf 8633913991695749628042) (lf 1116994970222805032) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843418185) (lf 7822338327135587500096) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147479) (lf 7453151215494289850380) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473613) (lf 117653516124167) (lf 3288473613) (lf 3288473613)) (node (lf 1387139475112869908) (lf 8265006130714777223212) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122609976631495) (lf 1053967664244621384) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326235) (lf 7969687075554907602964) (lf 3326235) (lf 3326235))) (node (node (lf 5972959253) (lf 126452897808486) (lf 5972959253) (lf 5972959253)) (node (lf 864796144299262110) (lf 1035940071326974004) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1826911) (lf 1008926170815397978) (lf 1826911) (lf 1826911)) (node (lf 3490125) (lf 7969741119849947774998) (lf 3490125) (lf 3490125))) (node (node (lf 12013838499) (lf 7822338307344378200092) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 981901273039798326) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007335) (lf 747672307484590088) (lf 15504007335) (lf 15504007335)) (node (lf 3416479) (lf 6494001601647080685604) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 963856091493089308) (lf 6789194543922755797030) (lf 155659)) (node (lf 1026915284114751620) (lf 8634085118581622439964) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058124478159274122) (lf 126451354222646) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1630363545429098570) (lf 7231871349203642138632) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1155211) (lf 4832280587) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 1035940071326973992) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 8634085138372831739968) (lf 14698586323) (lf 14698586323)) (node (lf 16510730462) (lf 7674539165976971395084) (lf 16510730462) (lf 16510730462))) (node (node (lf 10403094675) (lf 963882476215304203) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023607) (lf 981879284283686956) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901719) (lf 8634085144969901506636) (lf 8120901719) (lf 8120901719)) (node (lf 3440941) (lf 6789149498030877360148) (lf 3440941) (lf 3440941))) (node (node (lf 8043618172539877081226) (lf 981870486713860124) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161584323) (lf 1035947767908483124) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 5460866824533992112136) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490139) (lf 8191246163922941165590) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335435) (lf 105557411561483) (lf 7674755353052736733222) (lf 1335435)) (node (lf 31338833174565) (lf 105557411659816) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027432133) (lf 102262098165818) (lf 14027432133) (lf 14027432133)) (node (lf 61030076833839) (lf 8191183105831576469512) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 112711552966797) (lf 9329049654) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 1053962166686400552) (lf 12819226791) (lf 12819226791)) (node (lf 14295916741) (lf 112157702848584) (lf 14295916741) (lf 14295916741)) (node (lf 3482023) (lf 7969759128750899150860) (lf 3482023) (lf 3482023))) (node (node (lf 85771907383428) (lf 116557561593940) (lf 85771907383428) (lf 85771907383428)) (node (lf 2031801) (lf 123151745204276) (lf 2031801) (lf 2031801)) (node (lf 1117015867454570708) (lf 981901274516242516) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3506487) (lf 7674674278363839266836) (lf 3506487) (lf 3506487))) (node (node (lf 2214846487) (lf 981870486713958428) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 102259413696566) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772459235) (lf 6124985639985762959368) (lf 15772459235) (lf 15772459235)) (node (lf 3424615) (lf 7674593216869081333786) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221568645) (lf 9329049640) (lf 8781541992974418231352) (lf 13221568645)) (node (lf 58827831861283) (lf 117653515976744) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027448519) (lf 9150639005135377612858) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 8191327221019652587528) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 918839882200645643) (lf 1302667) (lf 1302667)) (node (lf 105564995961004) (lf 1116987273641361452) (lf 105564995961004) (lf 105564995961004)) (node (lf 103367511405016791359471638) (lf 1117010363385823304) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260687) (lf 7231799298206673846292) (lf 3260687) (lf 3260687))) (node (node (lf 117658348609670) (lf 1117012562409111563) (lf 117658348609670) (lf 117658348609670)) (node (lf 1564735) (lf 1116998268757737524) (lf 1564735) (lf 1564735)) (node (lf 999919527894007962) (lf 981902374027870294) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211591) (lf 891795194289324054) (lf 3211591) (lf 3211591))) (node (node (lf 6509830173) (lf 864776895194464284) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768159698950) (lf 123151745351734) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789605) (lf 6789077433839769534472) (lf 15369789605) (lf 15369789605)) (node (lf 3391859) (lf 936849882931986464) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1122313) (lf 116553870114827) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 1008911876090232872) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901283135817486237712) (lf 9150503900445091135552) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986667575) (lf 8781316788803793485836) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957257) (lf 119852807815179) (lf 5435957257) (lf 5435957257)) (node (lf 31339772698647) (lf 963864884029227052) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068439) (lf 128650377510984) (lf 135804653068439) (lf 135804653068439)) (node (lf 3490077) (lf 828743699054985236) (lf 3490077) (lf 3490077))) (node (node (lf 5972959241) (lf 1117019160485757030) (lf 5972959241) (lf 5972959241)) (node (lf 35737953509409) (lf 963886874261880884) (lf 35737953509409) (lf 35737953509409)) (node (lf 12913153249393488019486) (lf 9150621008329054142554) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3342673) (lf 7305703369191469744150) (lf 3342673) (lf 3342673))) (node (node (lf 15235080355) (lf 7896161312436369653788) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 981902372551442486) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 891787497707929608) (lf 16577781959) (lf 16577781959)) (node (lf 123154362793995) (lf 8191102056431446442020) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 548883) (lf 1008892084880637963) (lf 7231952430489609371686) (lf 548883)) (node (lf 56627600613411) (lf 1035913683719208988) (lf 56627600613411) (lf 56627600613411)) (node (lf 42336231399437) (lf 136347495825462) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962059) (lf 8191102041038283653128) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1155085) (lf 117656804573238) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 981901273039798312) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 9150611986836148224064) (lf 14430134467) (lf 14430134467)) (node (lf 135255903944894) (lf 792710503452639244) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 12013723795) (lf 1117004865827602443) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542185) (lf 1008900882047959084) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526426865737) (lf 9150611993433217990732) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211569) (lf 7674593213570546450452) (lf 3211569) (lf 3211569))) (node (node (lf 15944730714125) (lf 85769423487004) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 1026943867054456884) (lf 15235342531) (lf 15235342531)) (node (lf 15101321433) (lf 6051162634893771505672) (lf 15101321433) (lf 15101321433)) (node (lf 3277151) (lf 738675003700281370) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597603) (lf 116557292929064) (lf 7674674290458467172394) (lf 1597603)) (node (lf 31338833174537) (lf 117653515960360) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 9150503897146556252218) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 7305793433487435923464) (lf 16040943823) (lf 16040943823))) (node (node (lf 7527046286980775231620) (lf 864793387331960843) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941189365801) (lf 1035951066443415592) (lf 26941189365801) (lf 26941189365801)) (node (lf 119311307415701) (lf 1008922871206674504) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178761) (lf 7674674273965792755724) (lf 3178761) (lf 3178761))) (node (node (lf 954848892909928580) (lf 981902372551442443) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 7516635188) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 8634085149367948017748) (lf 1794139) (lf 1794139)) (node (lf 3440955) (lf 7305793440084505690132) (lf 3440955) (lf 3440955))) (node (node (lf 6375596059) (lf 1053928081825628188) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276964839618) (lf 105557948629046) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15504007363) (lf 7231790284410349322248) (lf 15504007363) (lf 15504007363)) (node (lf 3391851) (lf 747687700647411744) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074183301) (lf 864785690750451723) (lf 7674737355146901635140) (lf 11074183301)) (node (lf 129204361732267) (lf 126450682740776) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972619) (lf 963875879145504832) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 6051198665889813790732) (lf 2023651) (lf 2023651))) (node (node (lf 1433735) (lf 1008911876090232843) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 1008900880973873196) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 1053962166686400584) (lf 119311441748167) (lf 119311441748167)) (node (lf 3277079) (lf 8191029990041315360788) (lf 3277079) (lf 3277079))) (node (node (lf 5972877333) (lf 1035951068926492768) (lf 5972877333) (lf 5972877333)) (node (lf 11732412989545260630046) (lf 123151745351732) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1794205) (lf 9150593984532266614870) (lf 1794205) (lf 1794205)) (node (lf 3408201) (lf 6272631657866327261206) (lf 3408201) (lf 3408201))) (node (node (lf 87046201075363972919820304) (lf 918820090991411228) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1035941177349128326) (lf 136347495497782) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 56631493189671) (lf 7969669054559328321544) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375481) (lf 936856480001851424) (lf 3375481) (lf 3375481)))) (node (node (node (lf 79791760605864921497911300) (lf 119852807651339) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1351104630041640972) (lf 116553870278696) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1008921229322190992) (lf 8486457142587358347328) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023655) (lf 6493929530858903093260) (lf 2023655) (lf 2023655))) (node (node (lf 9731940489) (lf 125353386082376) (lf 9731940489) (lf 9731940489)) (node (lf 65425170161703) (lf 7896125292435443646508) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798002144061571222) (lf 8265096220299510841420) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162407) (lf 936830091722489876) (lf 3162407) (lf 3162407))) (node (node (lf 10330573028833030733832) (lf 136347495825415) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 12953567416) (lf 1035944469373550644) (lf 12953567416) (lf 12953567416)) (node (lf 123710025162959) (lf 1026943867859796064) (lf 123710025162959) (lf 123710025162959)) (node (lf 3473749) (lf 7305739397988488773654) (lf 3473749) (lf 3473749))) (node (node (lf 1351717) (lf 8634031075386093895708) (lf 1351717) (lf 1351717)) (node (lf 12101460473106039078920) (lf 117655261069366) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 135805726941383) (lf 6272631650169745866760) (lf 135805726941383) (lf 135805726941383)) (node (lf 85765396856843) (lf 7305703376888051138596) (lf 85765396856843) (lf 85765396856843))))) (node (node (node (node (lf 1138821) (lf 1116978477548142603) (lf 7969822193439333613606) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 1116978477548830748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495239061920104460) (lf 9150449853951027707962) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 130857656139978) (lf 7305703361494888349704) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 80999653353768227677749252) (lf 119856096297014) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 116555749425192) (lf 7449600047) (lf 7449600047)) (node (lf 8043744303020015894674) (lf 1116998268758130752) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 925793) (lf 909804095509102604) (lf 925793) (lf 925793))) (node (node (lf 7748434236364146507923) (lf 963886877818667092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639541) (lf 9150638997438796218412) (lf 8120639541) (lf 8120639541)) (node (lf 6510288969) (lf 8265105231896812109908) (lf 6510288969) (lf 6510288969)) (node (lf 3391797) (lf 6789167512429386874900) (lf 3391797) (lf 3391797))) (node (node (lf 1279038238836817932) (lf 7895981168451274506268) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412161093) (lf 1117015860944044084) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958062288) (lf 7231754255613330292744) (lf 123709958062288) (lf 123709958062288)) (node (lf 3375461) (lf 891797393312579610) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630585349) (lf 123154362794024) (lf 7969876242132420296752) (lf 4630585349)) (node (lf 31339370061833) (lf 126450682724392) (lf 31339370061833) (lf 31339370061833)) (node (lf 7449747535) (lf 981886980865081402) (lf 7449747535) (lf 7449747535)) (node (lf 1076488969238724782) (lf 8191237149027105013768) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 385055) (lf 963872583899070522) (lf 385055) (lf 385055)) (node (lf 62126769446957) (lf 1117018059967332392) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775721031) (lf 116555749425224) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178765) (lf 8781559983183671934988) (lf 3178765) (lf 3178765))) (node (node (lf 5838659603) (lf 1008923973604081750) (lf 5838659603) (lf 5838659603)) (node (lf 105015911276715) (lf 1116994970222805044) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558297154224275530) (lf 9150611997831264501844) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277119) (lf 7674737328758622568468) (lf 3277119) (lf 3277119))) (node (node (lf 12819095707) (lf 954848888547098652) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 1008911876090232886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8634112179769926238370) (lf 7969660047360073564168) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3539307) (lf 828753594659684384) (lf 3539307) (lf 3539307)))) (node (node (node (lf 73735) (lf 9060139060) (lf 8191291225207982391364) (lf 73735)) (node (lf 6862972516324592599178) (lf 102259413696552) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 1035933474257174592) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 6789068428839538032652) (lf 1859763) (lf 1859763))) (node (node (lf 1695919) (lf 1116998268757737483) (lf 1695919) (lf 1695919)) (node (lf 12550824099) (lf 9150422824656682041388) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 1035951066443415624) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162395) (lf 6789095454835348815892) (lf 3162395) (lf 3162395))) (node (node (lf 3825393673) (lf 1117015861950873696) (lf 3825393673) (lf 3825393673)) (node (lf 12953575599) (lf 7516782644) (lf 12953575599) (lf 12953575599)) (node (lf 1745101) (lf 9150639020528540401750) (lf 1745101) (lf 1745101)) (node (lf 3195211) (lf 6789149499130388987926) (lf 3195211) (lf 3195211))) (node (node (lf 3422871587) (lf 1026906483658915868) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453701) (lf 1035940071326974006) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400238163494748198) (lf 6789095448238279049224) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506553) (lf 972886377069330464) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9195012228) (lf 7516618763) (lf 9195012228) (lf 9195012228)) (node (lf 95119232770189) (lf 125351037042728) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159329734800) (lf 8043744292016778559552) (lf 123159329734800) (lf 123159329734800)) (node (lf 1693419988264353848) (lf 7969669056758351577100) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 14026940553) (lf 128652189450312) (lf 14026940553) (lf 14026940553)) (node (lf 93696104703966975552176150) (lf 8043735273822407524396) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777753) (lf 8486466156383682871372) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 6272631656766815633428) (lf 3309863) (lf 3309863))) (node (node (lf 85232590831888008332066826) (lf 774704900767809564) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 981902372551442484) (lf 4765294659) (lf 4765294659)) (node (lf 14967070935) (lf 9150621011627589025888) (lf 14967070935) (lf 14967070935)) (node (lf 3408215) (lf 8781478923887937257494) (lf 3408215) (lf 3408215))) (node (node (lf 55528894341157) (lf 8412679153700431380508) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 119854284357686) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16644882660) (lf 7305649318299359805448) (lf 16644882660) (lf 16644882660)) (node (lf 837755296490422283) (lf 8191183121224739258404) (lf 837755296490422283) (lf 837755296490422283)))))) (node (node (node (node (node (lf 286725) (lf 954848888546885643) (lf 7969930278730879074340) (lf 286725)) (node (lf 125355869642914) (lf 9150566931048665137180) (lf 125355869642914) (lf 125355869642914)) (node (lf 8634004080183119200394) (lf 1117015860944044086) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2031844) (lf 8781388844198808289288) (lf 2031844) (lf 2031844))) (node (node (lf 221195) (lf 102263909990454) (lf 221195) (lf 221195)) (node (lf 95119165653132) (lf 963882476215304232) (lf 95119165653132) (lf 95119165653132)) (node (lf 6107586627) (lf 981890279399964736) (lf 6107586627) (lf 6107586627)) (node (lf 16577847519) (lf 7231817308207136849932) (lf 16577847519) (lf 16577847519))) (node (node (lf 3422740499) (lf 136348502523976) (lf 3422740499) (lf 3422740499)) (node (lf 66524279136309) (lf 8486466138791496826924) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348809) (lf 9150566957436944203852) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195179) (lf 7674584206371291693076) (lf 3195179) (lf 3195179))) (node (node (lf 6862900449933387776138) (lf 85766739132444) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 6644392003) (lf 117655261069364) (lf 6644392003) (lf 6644392003)) (node (lf 8265145767599913156766) (lf 9150639029324633423974) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3391835) (lf 8191237156723686408214) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335431) (lf 3624206347) (lf 7969876236634862157862) (lf 1335431)) (node (lf 126455515504774) (lf 94565516541992) (lf 126455515504774) (lf 126455515504774)) (node (lf 13758980293) (lf 1008908577555415098) (lf 13758980293) (lf 13758980293)) (node (lf 1957999) (lf 7453313342881852227592) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 126453166161974) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 1008926169741606952) (lf 11745452199) (lf 11745452199)) (node (lf 1531270608053633044) (lf 1026932871938015304) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293443) (lf 6789149493632830849036) (lf 3293443) (lf 3293443))) (node (node (lf 3556941829) (lf 1035944469373550603) (lf 3556941829) (lf 3556941829)) (node (lf 1573049) (lf 116553870131252) (lf 1573049) (lf 1573049)) (node (lf 136904298930391) (lf 8265123246295321624660) (lf 136904298930391) (lf 136904298930391)) (node (lf 3359031) (lf 7231952420594004721684) (lf 3359031) (lf 3359031))) (node (node (lf 86321998758028) (lf 85766739230748) (lf 86321998758028) (lf 86321998758028)) (node (lf 97926090784102505085681668) (lf 128650377510964) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913024067) (lf 5682263782215928414216) (lf 6913024067) (lf 6913024067)) (node (lf 3539301) (lf 6789149501329412243482) (lf 3539301) (lf 3539301)))) (node (node (node (lf 9463472261) (lf 126453166161960) (lf 7674728341350577111096) (lf 9463472261)) (node (lf 1400875) (lf 4832280616) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 9150593969139103825978) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 7969930263337716285448) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 1116994970222805003) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 954857684640104492) (lf 106114751783085) (lf 106114751783085)) (node (lf 65426780905495) (lf 1035945568885194824) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162383) (lf 6272568606372032331796) (lf 3162383) (lf 3162383))) (node (node (lf 86871553228934) (lf 1008926172627337306) (lf 86871553228934) (lf 86871553228934)) (node (lf 104466155389082) (lf 1008911876090232884) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610245066955) (lf 1117009263874408532) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227973) (lf 8191327227616722354196) (lf 3227973) (lf 3227973))) (node (node (lf 2214846493) (lf 7822257242551085383708) (lf 2214846493) (lf 2214846493)) (node (lf 98530627489893313900199942) (lf 116553870278710) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1603336999258325028) (lf 6051207670890045292552) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457393) (lf 972874282441244704) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1237127) (lf 4832264203) (lf 7969930299621600002122) (lf 1237127)) (node (lf 1417261) (lf 105557948629032) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 8043699256020504772672) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 7674512144379207122956) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957261) (lf 117656804573256) (lf 5435957261) (lf 5435957261)) (node (lf 11363446580124630417428) (lf 9150449846254446313516) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 118211661586583) (lf 125351842578504) (lf 118211661586583) (lf 118211661586583)) (node (lf 3375389) (lf 738671705165398036) (lf 3375389) (lf 3375389))) (node (node (lf 3825377289) (lf 126451354222603) (lf 3825377289) (lf 3825377289)) (node (lf 1581121) (lf 1053954470104891444) (lf 1581121) (lf 1581121)) (node (lf 53332690034775) (lf 9150593986731289870426) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178833) (lf 6494019608349008805910) (lf 3178833) (lf 3178833))) (node (node (lf 15235063971) (lf 8265060165114212745244) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 1008922871206674486) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577847527) (lf 792708304429383688) (lf 16577847527) (lf 16577847527)) (node (lf 3383707) (lf 6789149506826970382372) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 981870486713761803) (lf 7305703377987562766374) (lf 286731)) (node (lf 125355869642884) (lf 1008892085954936860) (lf 125355869642884) (lf 125355869642884)) (node (lf 1679437) (lf 1117019159478976566) (lf 1679437) (lf 1679437)) (node (lf 1630363545429098538) (lf 7305658325498614562824) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1269899) (lf 9328721974) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 112157702848552) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 1008911877164236864) (lf 14295916739) (lf 14295916739)) (node (lf 16510730430) (lf 7969687071156861091852) (lf 16510730430) (lf 16510730430))) (node (node (lf 12013707411) (lf 981896874993221643) (lf 12013707411) (lf 12013707411)) (node (lf 3825655849) (lf 8412724198492798189612) (lf 3825655849) (lf 3825655849)) (node (lf 53332287332425) (lf 1008918474234003532) (lf 53332287332425) (lf 53332287332425)) (node (lf 3457325) (lf 7231871355800711905300) (lf 3457325) (lf 3457325))) (node (node (lf 1286173) (lf 1008892084880736284) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 1053962166686400564) (lf 15235326147) (lf 15235326147)) (node (lf 6510338129) (lf 5534653800828964536328) (lf 6510338129) (lf 6510338129)) (node (lf 3539291) (lf 7674755344256643710998) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597579) (lf 9060286504) (lf 7969930279830390702118) (lf 1597579)) (node (lf 22542605918217) (lf 4832264232) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 1116994970222919738) (lf 114912724033677) (lf 114912724033677)) (node (lf 110620845065368920025317422) (lf 8781478916191355863048) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6346382602072256233604) (lf 136348502523958) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 119854284357672) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 1117004865827602504) (lf 117112149942421) (lf 117112149942421)) (node (lf 3514795) (lf 7969786150348663422988) (lf 3514795) (lf 3514795))) (node (node (lf 954848892909928580) (lf 1117009263874179079) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644571321) (lf 125351036895284) (lf 16644571321) (lf 16644571321)) (node (lf 136354006221012) (lf 9150566961834990714964) (lf 136354006221012) (lf 136354006221012)) (node (lf 3522871) (lf 7969822183543728963604) (lf 3522871) (lf 3522871))) (node (node (lf 4228128799) (lf 1008892084880834588) (lf 4228128799) (lf 4228128799)) (node (lf 125908377247941) (lf 1008908577555300406) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 6493920521460625080328) (lf 15369789635) (lf 15369789635)) (node (lf 3457383) (lf 7453250302382673575962) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000375941) (lf 136347495235591) (lf 7674755362948341383224) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 119852807667752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 1116994970223247418) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 5534689831825006821388) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 954868679756480523) (lf 1433739) (lf 1433739)) (node (lf 97318457409680) (lf 94562832269356) (lf 97318457409680) (lf 97318457409680)) (node (lf 103367511432038939215052822) (lf 1008926169741606984) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293455) (lf 7305586274501646270484) (lf 3293455) (lf 3293455))) (node (node (lf 2214780949) (lf 1026943869403299936) (lf 2214780949) (lf 2214780949)) (node (lf 34638576148527) (lf 112155286896692) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843419) (lf 8412724221582542372950) (lf 1843419) (lf 1843419)) (node (lf 3227975) (lf 936831191234117654) (lf 3227975) (lf 3227975))) (node (node (lf 53328528777233) (lf 8412580074508629049372) (lf 53328528777233) (lf 53328528777233)) (node (lf 127008023044291) (lf 125351037042742) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369543845) (lf 7231799291609604079624) (lf 15369543845) (lf 15369543845)) (node (lf 3424627) (lf 972878680487821344) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2751537157) (lf 116557561364532) (lf 2751537157) (lf 2751537157)) (node (lf 26941055082509) (lf 105560632983592) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298487312) (lf 7896161332227578953792) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2040055) (lf 6051207673089068548108) (lf 2040055) (lf 2040055))) (node (node (lf 3288604689) (lf 119856096297032) (lf 3288604689) (lf 3288604689)) (node (lf 34638307680295) (lf 1008900880974020652) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804116066455) (lf 1117021358502264904) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522845) (lf 855765297221861396) (lf 3522845) (lf 3522845))) (node (node (lf 5973155849) (lf 1117019160754192486) (lf 5973155849) (lf 5973155849)) (node (lf 4362477601) (lf 981901273039798324) (lf 4362477601) (lf 4362477601)) (node (lf 12913148743045081579550) (lf 1053962167089184858) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375445) (lf 7674638250666331865110) (lf 3375445) (lf 3375445))) (node (node (lf 12013887651) (lf 8265096193911231774748) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852041) (lf 1008923970718318646) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 936823494652723208) (lf 16577781927) (lf 16577781927)) (node (lf 85764591550471) (lf 6789167521225479897124) (lf 85764591550471) (lf 85764591550471))))) (node (node (node (node (lf 548899) (lf 1008892087766876188) (lf 7305739406784581795878) (lf 548899)) (node (lf 30239724216359) (lf 9150620974244193681436) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388872717) (lf 864793387868880954) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962027) (lf 6494019600652427411464) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 42333143965709) (lf 117653515976715) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228243499) (lf 1008922871206674472) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 9150620994035402981440) (lf 14430134419) (lf 14430134419)) (node (lf 991345) (lf 828739301008474124) (lf 991345) (lf 991345))) (node (node (lf 14161207443) (lf 1117004867103031372) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 9150593961442522431532) (lf 4362543157) (lf 4362543157)) (node (lf 5973385289) (lf 1035940071998275660) (lf 5973385289) (lf 5973385289)) (node (lf 3244337) (lf 7969741118750436147220) (lf 3244337) (lf 3244337))) (node (node (lf 18143888187405) (lf 1116978477548240924) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 1035951066443415604) (lf 14161633475) (lf 14161633475)) (node (lf 15101321425) (lf 6272523563778688778248) (lf 15101321425) (lf 15101321425)) (node (lf 3318163) (lf 747682203089240090) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 116557561364520) (lf 7453313364872084783152) (lf 7158066364012550996100)) (node (lf 31339370061861) (lf 119852807651368) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436465227) (lf 8265096210403906191418) (lf 5436465227) (lf 5436465227)) (node (lf 16040943791) (lf 7453367386077380771848) (lf 16040943791) (lf 16040943791))) (node (node (lf 139275) (lf 102263910105146) (lf 139275) (lf 139275)) (node (lf 62126769446959) (lf 1053965465221333032) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295802005) (lf 1026937269984591944) (lf 14295802005) (lf 14295802005)) (node (lf 3211529) (lf 7969876222341210996748) (lf 3211529) (lf 3211529))) (node (node (lf 116558702747780) (lf 981902375839809622) (lf 116558702747780) (lf 116558702747780)) (node (lf 1414164371814629418) (lf 136347495350324) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909905947) (lf 1008922872280514644) (lf 52232909905947) (lf 52232909905947)) (node (lf 3473723) (lf 7453367392674450538516) (lf 3473723) (lf 3473723))) (node (node (lf 4228112407) (lf 85769423585308) (lf 4228112407) (lf 4228112407)) (node (lf 954875284410613892) (lf 918839882200645686) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504007331) (lf 7305577260705321746440) (lf 15504007331) (lf 15504007331)) (node (lf 3441003) (lf 792723697592205344) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221666949) (lf 1008900880973791243) (lf 7969885260326791331908) (lf 13221666949)) (node (lf 102815948431523) (lf 128649974431784) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 981890277923422272) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 6124985642184786214924) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 1053947873035026443) (lf 1695879) (lf 1695879)) (node (lf 3691421747) (lf 1026915279751790636) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748119) (lf 119854284357704) (lf 119311441748119) (lf 119311441748119)) (node (lf 3408153) (lf 693635708623208468) (lf 3408153) (lf 3408153))) (node (node (lf 2214780937) (lf 123154362925152) (lf 2214780937) (lf 2214780937)) (node (lf 106115691405487) (lf 125351037042740) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843413) (lf 1026938370301657174) (lf 1843413) (lf 1843413)) (node (lf 3457353) (lf 6493992586751244533782) (lf 3457353) (lf 3457353))) (node (node (lf 2617548835) (lf 954848888547246108) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575395639430) (lf 954875276826345526) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 61029808136231) (lf 8191029983444245594120) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408249) (lf 972885277557686304) (lf 3408249) (lf 3408249)))) (node (node (node (lf 79174032212100) (lf 119856096297012) (lf 79174032212100) (lf 79174032212100)) (node (lf 1351106279510409228) (lf 117653516124200) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912791199888) (lf 8634031095177303195712) (lf 114912791199888) (lf 114912791199888)) (node (lf 2023639) (lf 7231799293808627335180) (lf 2023639) (lf 2023639))) (node (node (lf 11879456909) (lf 126452897726536) (lf 11879456909) (lf 11879456909)) (node (lf 65424633159703) (lf 8265060173910305767468) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 954875278705459276) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211559) (lf 972858889278324756) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 136348502524016) (lf 1269787) (lf 1269787)) (node (lf 12953567408) (lf 1053958868151468084) (lf 12953567408) (lf 12953567408)) (node (lf 15101321431) (lf 9150612004428334268512) (lf 15101321431) (lf 15101321431)) (node (lf 3490133) (lf 7674674279463350894614) (lf 3490133) (lf 3490133))) (node (node (lf 29140078370853) (lf 954848890426392604) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 1008926169741606966) (lf 1663051) (lf 1663051)) (node (lf 135805726941351) (lf 6493992579054663139336) (lf 135805726941351) (lf 135805726941351)) (node (lf 85771235524636) (lf 7969786163542802956324) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 1204357) (lf 9060122664) (lf 8191183122324250886182) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 94561624227880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495237412451287052) (lf 918836583665827898) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 130857656139946) (lf 7674638242969750470664) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 81000833945388945089052676) (lf 123154362794038) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 1117009263874179112) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 954875276826345544) (lf 1744981) (lf 1744981)) (node (lf 925761) (lf 936825693675978764) (lf 925761) (lf 925761))) (node (node (lf 1220629) (lf 981901273039798283) (lf 1220629) (lf 1220629)) (node (lf 4362543145) (lf 1116987273641852972) (lf 4362543145) (lf 4362543145)) (node (lf 8120967257) (lf 8412679184486756958292) (lf 8120967257) (lf 8120967257)) (node (lf 3424565) (lf 6789194534027151147028) (lf 3424565) (lf 3424565))) (node (node (lf 1279039888305586188) (lf 8264916049926136627228) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55530505183301) (lf 125351842578484) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 7453115184498247565320) (lf 1859683) (lf 1859683)) (node (lf 3391845) (lf 909811792090497050) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409392645) (lf 123151745089547) (lf 7969930285327948841008) (lf 1409392645)) (node (lf 10920724719606218145828) (lf 7516618792) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 5302214727) (lf 8412724206189379584058) (lf 5302214727) (lf 5302214727)) (node (lf 7584211025) (lf 7674737322161552801800) (lf 7584211025) (lf 7584211025))) (node (node (lf 647215) (lf 963872584167505978) (lf 647215) (lf 647215)) (node (lf 62126769446953) (lf 1117019159478976552) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232775720983) (lf 1117009263874179144) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195149) (lf 5682272796012252938260) (lf 3195149) (lf 3195149))) (node (node (lf 3691241495) (lf 117656804786262) (lf 3691241495) (lf 3691241495)) (node (lf 105015911276699) (lf 105557948629044) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224275482) (lf 1035944470044786772) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309887) (lf 7969885233938512265236) (lf 3309887) (lf 3309887))) (node (node (lf 14966579355) (lf 963856087936057372) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276964839556) (lf 1053947873035026486) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1876069) (lf 8191020976244990836744) (lf 1876069) (lf 1876069)) (node (lf 3260783) (lf 972868784883023904) (lf 3260783) (lf 3260783)))) (node (node (node (lf 188423) (lf 9328574516) (lf 8191327254005001420868) (lf 188423)) (node (lf 8633859947400709554314) (lf 954865381221548072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8781650092566125297862) (lf 1053947873035092032) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1728691) (lf 7010429357724455305228) (lf 1728691) (lf 1728691))) (node (node (lf 7600842271574581133446) (lf 112155286896647) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824083) (lf 864785691287486508) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 1053965465221333064) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195163) (lf 7231817312605183361044) (lf 3195163) (lf 3195163))) (node (node (lf 5972877321) (lf 1117015860944044043) (lf 5972877321) (lf 5972877321)) (node (lf 12953575583) (lf 136347495497780) (lf 12953575583) (lf 12953575583)) (node (lf 1745053) (lf 1117010363386036310) (lf 1745053) (lf 1745053)) (node (lf 3260747) (lf 7231871356900223533078) (lf 3260747) (lf 3260747))) (node (node (lf 6644097059) (lf 1053928081825792028) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964805) (lf 112157702848566) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012120989734) (lf 7674539163777948139528) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3539321) (lf 999907975236206624) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9664798854) (lf 9329049652) (lf 9664798854) (lf 9664798854)) (node (lf 97318390243469) (lf 126450682888232) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 9150548936441364922432) (lf 1728595) (lf 1728595)) (node (lf 16712130777) (lf 6051225687487578062860) (lf 16712130777) (lf 16712130777))) (node (node (lf 14027202705) (lf 7516782599) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 8265096202707324796972) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 963882477960216652) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326247) (lf 6493992585651732906004) (lf 3326247) (lf 3326247))) (node (node (lf 85232590957989897410068490) (lf 85765396955164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 1008923970718318644) (lf 5033730115) (lf 5033730115)) (node (lf 14967070927) (lf 1053965465624068192) (lf 14967070927) (lf 14967070927)) (node (lf 3424599) (lf 7305793441184017317910) (lf 3424599) (lf 3424599))) (node (node (lf 88255274378863047984037892) (lf 8486466129995403804700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291179273090748661770) (lf 1026943867054456886) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16644882660) (lf 7453223270889304653832) (lf 16644882660) (lf 16644882660)) (node (lf 837755301926486044) (lf 7674728330355460833316) (lf 837755301926486044) (lf 837755301926486044)))))) (node (node (node (node (node (lf 548869) (lf 954848892238331932) (lf 8191327236412815376420) (lf 548869)) (node (lf 1026915284114751620) (lf 8412724189696705167388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058124478226456714) (lf 125351842578486) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1925227) (lf 6494001586253917896712) (lf 1925227) (lf 1925227))) (node (node (lf 352267) (lf 105557411676171) (lf 352267) (lf 352267)) (node (lf 96768634421388) (lf 1008918473160097832) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107586579) (lf 9150566950839874437184) (lf 6107586579) (lf 6107586579)) (node (lf 16577847487) (lf 7305604284502109274124) (lf 16577847487) (lf 16577847487))) (node (node (lf 5570224147) (lf 136348770959432) (lf 5570224147) (lf 5570224147)) (node (lf 35737953558569) (lf 9150548925446248644652) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288983) (lf 8412724216084984234060) (lf 6510288983) (lf 6510288983)) (node (lf 3260715) (lf 7969732111551181389844) (lf 3260715) (lf 3260715))) (node (node (lf 8043492070650799079562) (lf 954848888546983964) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13356277955) (lf 1008926169741606964) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 1117019159479058534) (lf 1843297) (lf 1843297)) (node (lf 3440987) (lf 7674737329858134196246) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597575) (lf 9328574504) (lf 7674737338654227218470) (lf 1597575)) (node (lf 1035923583015338118) (lf 1116987273641295912) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 1026922976333332538) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929895) (lf 7674674271766769500168) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 95118293049477) (lf 128652189450294) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226795) (lf 1026940568519524392) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522401300) (lf 1035940071326974024) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3318163) (lf 7453232280287582666764) (lf 3318163) (lf 3318163))) (node (node (lf 5704687637) (lf 1053958868151468043) (lf 5704687637) (lf 5704687637)) (node (lf 16644571321) (lf 117653515976756) (lf 16644571321) (lf 16644571321)) (node (lf 136904298930389) (lf 8412697198885266473044) (lf 136904298930389) (lf 136904298930389)) (node (lf 3408183) (lf 7305739396888977145876) (lf 3408183) (lf 3408183))) (node (node (lf 1302559) (lf 954848888547082268) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 1117021358502264884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913024035) (lf 666607513789169672) (lf 6913024035) (lf 6913024035)) (node (lf 3359079) (lf 7231871359099246788634) (lf 3359079) (lf 3359079)))) (node (node (node (lf 10000343173) (lf 128652189450280) (lf 8781532985775163473976) (lf 10000343173)) (node (lf 58827831877675) (lf 112155286749224) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 9150611983537613340730) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 8191291192222633558024) (lf 974931) (lf 974931))) (node (node (lf 1433745) (lf 1116994971498381370) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 1008900880973856812) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151174) (lf 1053959967663112264) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211535) (lf 6493929535256949604372) (lf 3211535) (lf 3211535))) (node (node (lf 963857191810515078) (lf 1035947767908483083) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 102816283967642) (lf 1053947873035026484) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245066907) (lf 8412697199984778100822) (lf 122610245066907) (lf 122610245066907)) (node (lf 3342661) (lf 747680004065984534) (lf 3342661) (lf 3342661))) (node (node (lf 2214830097) (lf 837755300114546716) (lf 2214830097) (lf 2214830097)) (node (lf 98531217785703672605851654) (lf 117653516124214) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 195719848296484) (lf 6124994647185017716744) (lf 195719848296484) (lf 195719848296484)) (node (lf 3482023) (lf 882806686598234144) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1368199) (lf 9328721972) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 954868679756480552) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 8265060184905422045248) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798679) (lf 7969660049559096819724) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731785) (lf 117657073008712) (lf 2214731785) (lf 2214731785)) (node (lf 1387137825643986964) (lf 918828887084433452) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804653068487) (lf 1117018059967332424) (lf 135804653068487) (lf 135804653068487)) (node (lf 3440925) (lf 747678904554356756) (lf 3440925) (lf 3440925))) (node (node (lf 5972860937) (lf 126453166243942) (lf 5972860937) (lf 5972860937)) (node (lf 35738356162593) (lf 112157702848564) (lf 35738356162593) (lf 35738356162593)) (node (lf 105784551419033653416149022) (lf 1026940569324912730) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211601) (lf 7969759134248457289750) (lf 3211601) (lf 3211601))) (node (node (lf 11476983971) (lf 918820093407363100) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852101) (lf 116555749425206) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911047) (lf 828737101985218568) (lf 16040911047) (lf 16040911047)) (node (lf 9060286475) (lf 7305658340891777351716) (lf 9060286475) (lf 9060286475))))) (node (node (node (node (lf 548875) (lf 981870490002604060) (lf 7969786164642314584102) (lf 548875)) (node (lf 1368103) (lf 9150593952646429409308) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 128650377510966) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545428901930) (lf 7674593206973476683784) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1400971) (lf 116553870131211) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 1117004865827602472) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 9150593972437638709312) (lf 14295916691) (lf 14295916691)) (node (lf 16510599358) (lf 738667307118886924) (lf 16510599358) (lf 16510599358))) (node (node (lf 14161191059) (lf 1035940071326973963) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136297) (lf 8486511174787770613804) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769429) (lf 9150593979034708475980) (lf 66526963769429) (lf 66526963769429)) (node (lf 3506477) (lf 7305658332095684329492) (lf 3506477) (lf 3506477))) (node (node (lf 18143888236565) (lf 1026906483658653724) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 119854284357684) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 5682227753418909384712) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162463) (lf 7969930271034297679894) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1335443) (lf 4832165899) (lf 8191327237512327004198) (lf 1335443)) (node (lf 31339370061863) (lf 112155286732840) (lf 31339370061863) (lf 31339370061863)) (node (lf 13758931085) (lf 8265060181606887161914) (lf 13758931085) (lf 13758931085)) (node (lf 13503516619794991923246) (lf 7305766411889671651336) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7526974222789667537028) (lf 136347495350283) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040583343) (lf 1117012562409111592) (lf 16040583343) (lf 16040583343)) (node (lf 14564368581) (lf 963886874261880904) (lf 14564368581) (lf 14564368581)) (node (lf 3547567) (lf 7231952416195958210572) (lf 3547567) (lf 3547567))) (node (node (lf 116558702747794) (lf 1117009264881107028) (lf 116558702747794) (lf 116558702747794)) (node (lf 16644571321) (lf 126450682740788) (lf 16644571321) (lf 16644571321)) (node (lf 136354476007638) (lf 8412724220483030745172) (lf 136354476007638) (lf 136354476007638)) (node (lf 3359035) (lf 8191183112428646236180) (lf 3359035) (lf 3359035))) (node (node (lf 6375612447) (lf 1026906483658752028) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 102262098051126) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 6789068426640514777096) (lf 15369789603) (lf 15369789603)) (node (lf 3539303) (lf 7453277323980437848090) (lf 3539303) (lf 3539303)))) (node (node (node (lf 11074117765) (lf 136348502523944) (lf 7969930289725995352120) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 123151745204264) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 918839882200711232) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 5682263784414951669772) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 963875879145439243) (lf 1695883) (lf 1695883)) (node (lf 105564995960976) (lf 918828887084285996) (lf 105564995960976) (lf 105564995960976)) (node (lf 103367511432038389123694614) (lf 1026940568519524424) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3326223) (lf 7674521155976508391444) (lf 3326223) (lf 3326223))) (node (node (lf 1543675913) (lf 1035951068658057312) (lf 1543675913) (lf 1543675913)) (node (lf 34638576148511) (lf 116553870278708) (lf 34638576148511) (lf 34638576148511)) (node (lf 1794261) (lf 8486511197877514797142) (lf 1794261) (lf 1794261)) (node (lf 3293511) (lf 972859988789952534) (lf 3293511) (lf 3293511))) (node (node (lf 53330676293661) (lf 864776897878818844) (lf 53330676293661) (lf 53330676293661)) (node (lf 127008023109831) (lf 126450682888246) (lf 127008023109831) (lf 127008023109831)) (node (lf 125909249589412) (lf 7305586267904576503816) (lf 125909249589412) (lf 125909249589412)) (node (lf 3506547) (lf 1071957873766367264) (lf 3506547) (lf 3506547)))) (node (node (node (lf 2751602697) (lf 117656804573236) (lf 2751602697) (lf 2751602697)) (node (lf 1351106279510458404) (lf 1116998268757737512) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 101553901350691461298454544) (lf 8265096213702441074752) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130791) (lf 6124994649384040972300) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436088337) (lf 123151745351687) (lf 5436088337) (lf 5436088337)) (node (lf 30239992635415) (lf 94565516771372) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571270) (lf 136347495825480) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178785) (lf 882786895388737556) (lf 3178785) (lf 3178785))) (node (node (lf 10330573028833030750228) (lf 128652189499498) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 106115691389105) (lf 1008922871206674484) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195735) (lf 1117012562409291866) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391829) (lf 7969786155846221561878) (lf 3391829) (lf 3391829))) (node (node (lf 15235113123) (lf 8412670146501176623132) (lf 15235113123) (lf 15235113123)) (node (lf 12101460473106039095364) (lf 1026938369496236086) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15503777959) (lf 972852292208558088) (lf 15503777959) (lf 15503777959)) (node (lf 85764591550475) (lf 7969759141945038684196) (lf 85764591550475) (lf 85764591550475))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85769423388683) (lf 7453313359374526644262) (lf 77978150488493595035746308)) (node (lf 56628003282983) (lf 1053928082228723740) (lf 56628003282983) (lf 56628003282983)) (node (lf 1495239061920104516) (lf 8265006138411358617658) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411765419) (lf 6789194527430081380360) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 42333143932933) (lf 119855827861558) (lf 42333143932933) (lf 42333143932933)) (node (lf 4228243495) (lf 1026937269984591912) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 1053947873438023744) (lf 14698569923) (lf 14698569923)) (node (lf 991329) (lf 882782497342226444) (lf 991329) (lf 991329))) (node (node (lf 12013756563) (lf 963886877550231636) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023605) (lf 9150611975841031946284) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901717) (lf 9150621000632472748108) (lf 8120901717) (lf 8120901717)) (node (lf 3309873) (lf 8191102047635353419796) (lf 3309873) (lf 3309873))) (node (node (lf 1279039888305635348) (lf 774704901304713244) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235375299) (lf 1053965465221333044) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179345) (lf 6493884492663606050824) (lf 123710025179345) (lf 123710025179345)) (node (lf 3342687) (lf 828746997589868570) (lf 3342687) (lf 3342687)))) (node (node (node (lf 872488965) (lf 117656804573224) (lf 8781478938181588418608) (lf 872488965)) (node (lf 26940786647049) (lf 123151745187880) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465223) (lf 954865383100809274) (lf 5436465223) (lf 5436465223)) (node (lf 16040911055) (lf 7674728314962298044424) (lf 16040911055) (lf 16040911055))) (node (node (lf 647185) (lf 954865381221548043) (lf 647185) (lf 647185)) (node (lf 35737416605737) (lf 123152819290152) (lf 35737416605737) (lf 35737416605737)) (node (lf 972894631594852500) (lf 1035944469373550664) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3227913) (lf 7453376395475658784780) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 1008923973335646294) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629402) (lf 1008908577555300404) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909840411) (lf 9150593983432754987092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506491) (lf 7674728321559367811092) (lf 3506491) (lf 3506491))) (node (node (lf 6375596055) (lf 1116978477548339228) (lf 6375596055) (lf 6375596055)) (node (lf 1026932878448541828) (lf 954868679756480566) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15772442819) (lf 7453151213295266594824) (lf 15772442819) (lf 15772442819)) (node (lf 3457387) (lf 972867685371379744) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221798021) (lf 94565516541963) (lf 8191246189211708604484) (lf 13221798021)) (node (lf 129204227498147) (lf 7516635176) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972615) (lf 1008911876090298432) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 6272559594774731063308) (lf 2023603) (lf 2023603))) (node (node (lf 1433759) (lf 105560632983563) (lf 1433759) (lf 1433759)) (node (lf 3959857203) (lf 94565516623916) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881991) (lf 1117012562409111624) (lf 122610110881991) (lf 122610110881991)) (node (lf 3490073) (lf 6051225691885624573972) (lf 3490073) (lf 3490073))) (node (node (lf 3825475607) (lf 123152819290123) (lf 3825475607) (lf 3825475607)) (node (lf 106115691405471) (lf 126450682888244) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843405) (lf 1035945569556414550) (lf 1843405) (lf 1843405)) (node (lf 3490121) (lf 7969732112650693017622) (lf 3490121) (lf 3490121))) (node (node (lf 2885984291) (lf 981870486714122268) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575865442438) (lf 1008918473160097846) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 65427854647335) (lf 693629111553441800) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424633) (lf 999906875724562464) (lf 3424633) (lf 3424633)))) (node (node (node (lf 79174032212100) (lf 123154631229492) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292645) (lf 119852807815208) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322190992) (lf 954868681635692608) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577781975) (lf 7453160222693544607756) (lf 16577781975) (lf 16577781975))) (node (node (lf 14026940557) (lf 126450682888203) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855654) (lf 918828889500385324) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061472918) (lf 9150539935839179931724) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227943) (lf 999880487445200916) (lf 3227943) (lf 3227943))) (node (node (lf 50031738724379) (lf 136347495825419) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953518256) (lf 116555749425204) (lf 12953518256) (lf 12953518256)) (node (lf 15101321423) (lf 8634112177562782056544) (lf 15101321423) (lf 15101321423)) (node (lf 3539285) (lf 7969822184643240591382) (lf 3539285) (lf 3539285))) (node (node (lf 55528357437477) (lf 9150539909450900865052) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979623499) (lf 1026940568519524406) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870067985174806694) (lf 6789140484234552836104) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 85765531074571) (lf 7231952429390097743908) (lf 85765531074571) (lf 85765531074571))))) (node (node (node (node (lf 1335429) (lf 3489988619) (lf 8781478932684030279718) (lf 1335429)) (node (lf 95668720124038) (lf 837764092583575592) (lf 95668720124038) (lf 95668720124038)) (node (lf 1495239061920055308) (lf 954865381221662778) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 130857655943338) (lf 7969786148149640167432) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 81000834017446539126980612) (lf 123151745204235) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 981902372551442472) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 963882476215304264) (lf 48933972254741) (lf 48933972254741)) (node (lf 794689) (lf 972854491231813644) (lf 794689) (lf 794689))) (node (node (lf 3556941843) (lf 1008922873824018516) (lf 3556941843) (lf 3556941843)) (node (lf 66524816023593) (lf 105557411676212) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120901705) (lf 8486466160781729382484) (lf 8120901705) (lf 8120901705)) (node (lf 3473717) (lf 7231916391796985692180) (lf 3473717) (lf 3473717))) (node (node (lf 10537361557) (lf 8412490002516081475612) (lf 10537361557) (lf 10537361557)) (node (lf 55531042054213) (lf 1117018059967332404) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 7674476113383164837896) (lf 6913040483) (lf 6913040483)) (node (lf 3424613) (lf 936833390257373210) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483134469) (lf 123154631229480) (lf 8191327243009885143088) (lf 2483134469)) (node (lf 10920688686960707141640) (lf 136347495333928) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 6375989323) (lf 8486511182484352008250) (lf 6375989323) (lf 6375989323)) (node (lf 7584210993) (lf 7969885227341442498568) (lf 7584210993) (lf 7584210993))) (node (node (lf 81605370723245044590002182) (lf 981886982677020730) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91880723694654925561987088) (lf 1117021358502264872) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106488855) (lf 981902372551442504) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244301) (lf 675621310113693716) (lf 3244301) (lf 3244301))) (node (node (lf 5838725143) (lf 1117010364392734806) (lf 5838725143) (lf 5838725143)) (node (lf 105015911211163) (lf 918839882200645684) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224209946) (lf 9150621005030519259220) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3350935) (lf 7674755343157132083220) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 1008892084880850972) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 105560632983606) (lf 1630279) (lf 1630279)) (node (lf 195719848542276) (lf 8781316786604770230280) (lf 195719848542276) (lf 195719848542276)) (node (lf 3285391) (lf 882802288551657504) (lf 3285391) (lf 3285391)))) (node (node (node (lf 319495) (lf 102263909990452) (lf 7969930297422576746566) (lf 319495)) (node (lf 8633913991695816810634) (lf 1008908577555300392) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1712209) (lf 105560633049152) (lf 1712209) (lf 1712209)) (node (lf 135255098540210) (lf 7231790286609372577804) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1187857) (lf 116557292929096) (lf 1187857) (lf 1187857)) (node (lf 102266595197074) (lf 7527136367765052981292) (lf 102266595197074) (lf 102266595197074)) (node (lf 119311441649815) (lf 123152819290184) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277083) (lf 7305604288900155785236) (lf 3277083) (lf 3277083))) (node (node (lf 2214764553) (lf 1117018060974129252) (lf 2214764553) (lf 2214764553)) (node (lf 12819325103) (lf 954875276826345524) (lf 12819325103) (lf 12819325103)) (node (lf 1679517) (lf 8412724223781565628506) (lf 1679517) (lf 1679517)) (node (lf 3342667) (lf 7305658333195195957270) (lf 3342667) (lf 3342667))) (node (node (lf 11208532131) (lf 85769423749148) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 1117004865827602486) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911075) (lf 7969687068957837836296) (lf 16040911075) (lf 16040911075)) (node (lf 3187075) (lf 972891874627551264) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9664798852) (lf 136348502523956) (lf 9664798852) (lf 9664798852)) (node (lf 792728653582860428) (lf 7516782632) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 8265123235300205346880) (lf 5839167571) (lf 5839167571)) (node (lf 16712130745) (lf 6125012663782550487052) (lf 16712130745) (lf 16712130745))) (node (node (lf 936845489248239752) (lf 9060614216) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 35737953558581) (lf 954857686519414828) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 9150548943038434689100) (lf 48934106603593) (lf 48934106603593)) (node (lf 3408169) (lf 6789140490831622602772) (lf 3408169) (lf 3408169))) (node (node (lf 102815008792731) (lf 85765531172892) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033746499) (lf 1026938369496236084) (lf 5033746499) (lf 5033746499)) (node (lf 14967070879) (lf 9150639026026098540640) (lf 14967070879) (lf 14967070879)) (node (lf 3490135) (lf 7453367393773962166294) (lf 3490135) (lf 3490135))) (node (node (lf 125905692565667) (lf 963856089681149980) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385855918090) (lf 1035951066443415606) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1884388) (lf 7674584199774221926408) (lf 1884388) (lf 1884388)) (node (lf 864776894657298443) (lf 7969876235535350530084) (lf 864776894657298443) (lf 864776894657298443)))))))
set_option maxRecDepth 524288 in
private def p28430 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2241fd43ff81120ffa04ec0830139028604180a084a3021c1284401811210023d5c7d90f991e7e3ec87aa8efb1f643be47298fb21ca23ccc7d90f3d1bc63e886f08eb31f7c86d47418fbe1d6239cc7410e711c8e3a087228e231d0438847038e821c0a376c7410dd91b663a086d88f171e643c5477f8f321dfa3bac7990ee91d8e3cc87628eaf1e643ab46eb8f321baa3d8c7c70f6d1eb63e387ac8ec31f1c3b047558f8e1d523d0c7c70f411a963f286a48f4f1f943d847978fca1e9a39fc73f0f2d1dae39f876a8e8f1cfc3a347958f2a1f023c9c7bf0f251a8e3f086a28e871f843a146518f9e1942352c7c90ca1005e35280168d471a8c00b421f80ce087a86ac67121a942b604790ac88f7023c23d509d80a64272201c091080502ce04580b28163022c058440581221012204c0910811088e03382228443019c110422580ce0892131c08f04c5096e047825a84bb023c12e425f811e097a838c08f20e10986047826087a701a41e9414580ca05120a5c065029501f6031807c815f022c05740ad811602b20a4c0650291051e0328146891f02342474187811a061a0c2c08d03090f5603483d487af01a41eb43d180d20f42846c38f2119452607d90f2844f019c1135147855e440286fc06521bd45162db8034a27f1c7c386c7c70e194446011803107a51b7e04286de87b301a41ec46df82fa094488886de8e7b1e5439e475f8e7e1d7a36dc7df0db541ce033913e8e0b1c1412846cb811e41ca05fc6cb017d01d6022806300e941fe024907ea28703f422680dca2831bcc04f407f809601fa235c64108d544fe2f48220a27b1d24359513b80b60224354912aa2731f2c3d4513786fe449289ac0fd22691d6e3f0875aa26b023c14e80dc880f024420346c580b602fc36287df0d6601cc00287e28b1b16342b4440b8122102a899c3e908d144c606480db059944be06482cea25710d402d837f225544b602d912b87c60f1a364c0bf0d921adc03946cf8d9e02fa894c4b30a61449e06280d7059944963048400a0f3163c83c50db8d8a02fa3f1d0db04351f2e3f187cb0ca1448e029812a86cf0d9c16151218b1e11ba39dc7bf0e75447e06280d7059d438600b80bf21c21a8a384c7950e11439e04790e6a23b036c23c511b80ca070426d81468e8b1f443a247518e7e1d4288cc36f059d445e86791028de71bcc05f50e383c2080a363c6c7017d05e619980bf21c605e283cc0bf08de41e4362511582121f12126c3330499444e24185650a791cc63f18730a2231efc383510f8ed61cfc36146c18e121e5436050f9811603d413e90f88d4f1a9c3b5510d93e62dd409189b293e7048409389f2843f0a7c10f510b847a442638f87018f8e1c023c2c7e30f091f5e3ec87d68d9b1b3405f476f8fc61dba883c2d705c5441616b8336a2070b5c1705101889e03723e2c0650f8943ee16b90fa8e0b02fc8708704a1ff012484f50fd80c603ec03e46f78fa21bda35bc7d10d6d01ee031804700f51b4602e80bf0da2050a87dc2e121960cda397c7e50e5d1af63f086bca1f3013c05650f58fc21c12878c05f21e91bee0d48191017e0274379c6c50fbe1aea354c7510d4f02fc35486ce8d431bcc37d86a10d4e1acc3a790f0a1ef1b2405f50f1a1e201ca3a6c7d10e9943d60ec821aa1e7012483e471381360afc35e87e10e251b4636887d10d911c5e3538716a1e3001c1e350ef855643b6033821ea1d71efc36f50e983f2353236ec7e10db9439e0f082628e931f7c3a450e5817e438e36e90e18fc21b1a0c4c08d031101d60798074a1bf04240a246d38da61efc37c420d811e0832845c0912115437635386fa8f671f8c3d950db8df602fc35386cc841b0a9c12f4205840a007c106418b811a04440c550d980ce0aac0ef821e8f8b06fc0a246ab8d561f1286bc0210066080a396c08d03151abe357872ca197432c39750d58a461a0a869c1e903d6197a868c177032d433e3ea871b8fc61c6a866c6670786131a392c7e50e49432e3f28718a193120425150c782820be23e6c7cd0ca1431637387718fb21dc23c1c7830fca1b92861c66d0d191b5e08b865e8d5b1ab436b50c180e214246e946b18d621e0c29d50bf8f161e6439b50bd8eda42ee3f28782a17305dc19c50b78eda1de63f28778a16b048417150b386860d1416d825ca1630b8c857c6e70e3b1f6438e50ad83de0aa412e50ab8cd6141c0a084c888f70a9c12d447188e2032423d50a989fe429e23f84a0a14b007401883b49d6b3ad4136903a83c7078c0f08346a1470d641a150a189d2138c08d509f80c601ea84ec10d025513de1c784f6a1370244228838f081542662f0865ea12f04ac0178208a12b115c0e084e90b09424e1e990918bc217ac32f508f819e035401a41e583c6079432f508d80d211441e8508b88a6102a844c6810a61421e329865909e51e3e3ef878ea10b042409650838cda1a0a840c44d08f141fe03180f900f141f60318078a0f711a43a490798fbe1d9227bc09108a2100a278c4f70caa13c2210c0910712108283bc44b20eb01a41c383d280ef018c07d8076884310842248402a0e70aa412f507183ce096a307c3f70c1d1e763f1879ca0df0fdc2a0448f8232061a246c48d091e00d2113c1e7054a089a836c565090614ea835c219060e08f2834c46308ce343a833c3c307dd) (ReplayFast.packedGroup 6 0x20d443681cb02aa22842938dba90db05cc038888c906b05642a7819702ee226a403c029003604ac060907d05fa4654045808d100e20d444287f910ba224416b82e30e421dd475e89450902226c2a692351141201e4038123024221b2403c7f5024e201a41ac8b50052006c09580cd005643b48ca8835100d23b633581411d8a0be241ac8350182006c83e808b011a3af445f814102b205540e5891b1b76149449048b58052006c09580cd005643b4060907d05fa4654047808d116a1ff43fa87f105b20b8c38c87210e4a1dd445f88ed1b4605040ac880b09461204910880e91db0b640aa816b1d8a0be432384a2917f3b9c6d38ebf05e208c4776836f1dd122d6014801b0256030483e82fd232a23b442f882905aa0b8c39086ad0eea22d4045808d1d7a153445f8481128b128c0ac815d1b4d22d64608511039605cc03888b491db00a400d812b018241f48ca808b011a48e449a8ebd11da05dc6d281551da923b641c894511da072c0388da69d7b3af472681911d7d24d68ca82fd019a00ac8768935019e00b4292912d0aea4614278493585b2023c046923d05c61c6491d8ec502820bc449a81771db13b1676283331d7948f6046887510e205dc0a08ebca4770b64392872f066e05dc49a90c78cd6431a91cc2d90052006c09582fd0a9a48d443b82e30e421dd4910893b246f11fc28184a2a46b14440e586811de948ce33581410a06048c26490b7094548c62408511024e48be251922d85c648ae3918776a12f022c014801b011a425c0d2519581964652914c5630d1d489e2ef865ea44b091c19c860d0f621cd2911c5a10b814886048808d092215ec2a549598d2e1a544ac521f8ce21a0a745c195031e3a2a90ec69511853a7e0c98e9ea4372a5c541839d14e54866322864b098d07be0f681ef0cbd485e0628476a42b03f423b52138baa0f22908c4050aa2102a907c089087e1d62906c58b0b22391a905c5890ad53f567ea85890b223f5a7ead05d0b1e3f52904c45907ad481e14e82cca40b078412d51f580ca47d2901c5a10b8945c602b9170a40310442078e5ea3ff1a6434e8d88a3fb1a746b751fb990e47e634a8c84a3ef399c0ae8e4ca3eb01a427851f388b21a2a2f8c4d707261a2c2f883d2a3d719c48f551f18a6e0fea8f7c3ed07d23e0a8f6c053026147ae292857509e547a604782a701b9479e08b872c849f0b1c052828283af0a2c0eb8267049d0b0e32082c2a3cb137c8f1c1b923c304440a351df89ae476e22b83d685a311448ed42cb85a2031c16551dd8b3e170209ac47f09fa128a097c135003a04ba8edc38f07a50ef62df87990f690ece1d980210779476639182e0a3af1dbc3ce85bf0c9612828eac489096d474e1d685cea3a3432c88351cf84b20d1a8e3c5ab0c3525960428089237e12044a8c7870ee2128a492c7430ecd243e2d785ad006923de4b289250f121d84044808312a223dc4874951a38e155c4a851cd855e18ea492d1c7124a254247bc41b08c623da4a3c1290335249604280890a9a15544a391bf1249472e12c861ca3930b5c19c51c78d3625928e2c1e104b9470604480832381470e1ac868f0d1a0d04154845b0c754706232841aa37f12042a051bd80be1d3c3a690dd21ee003410d51bb803a080a8dcc38707a144e689c85d8a36f0144057435386660d4a8dac053041146ce35e874aa27b0f1c89e80729d7716c430d4eb79d76175475b4045808a02ba8d8c547091d46be33a868ca35b03e403f51ab837205128d4c38709d245b2160c29303b20b028d3c0e50082105404f51a581f201f28a2c5b9228917ce2f885f30cbd468e06b8144a343137c0a4439187260e4432f4179810e0a540bc4705810e0a541998704a33f0e2c1da519d88960f4a8cdc2a30d19466607e82cea32f10e43ac5195805205128c9c02f0255464633a85750d1d463e0e08144a31b18cc345518b803a41f28c4c1bf05420dbc1b142c985460b228c3c2a3059946162f383d2a30703f423a51818a6605f28bfc1c306c545f61ab80dca2f70a840e19142a2f31644234517786f60f128bac109028d451e0df8065228d45ce0a3803107a145c61c583b8a2df16ac310516d88ae0f428b5c5cb0cbd45a616b8334a2cf105404e5165803a427a196c6810659458e1db80330411458622583d0a2bf17348aec6810c09456e2e88602a2b300cc1db5157897216128a6d14d06c5455626d814aa2a71adc039515188b241d28a7c3630cea4536157868aa2970dec1e351418cea1a2a89dc76508d144de2e683b88ca31dfc32846c18f82427409585cb021e197c33f832a871b03dc21680b08583026c360824e857f0b0434e82be87170e341c5865ea26706cc3ac512d8cea15d434551258e4a1c62890c04720f9436e14682292125425e2ae8130a127038c01f826d0e251f9626f83d68fc71a04301471381061c4a3f0c08322811f7e02f87e28df7038437d47d980d2424a3e8c43d22751a8603086a0849b021c12647cf81d644ca3e6c43922410d9e14783668f93022489247c7811244da3e0c053212d01e603480788f7f10dc89647b780a6080a039c05b00e5027e041809e849f021c127417b810a05ea0bec08502f90f1e03083c68137020c04d43fd81120ff21e2c06107890f2e03083ca879301841e4421d80be087210dc05f0435050e02e814287f7)) (q (ReplayFast.packedGroup 6 0x374c00c80251db6082470082291c3e0dbc71882f110b607e4451521d80c6403475e806900ce009c00c921d1c7e38441ed8e392492258c925c3b90ab60eda924c84910754876034806507c63e240aa8fda909320b42338848a3b3019c032815d02d63d1a806d21d0cfe420a4b1c5f91db6476423388a90432258a7a8c4bf1ea13f9e7f382372019491e338921ea48b01a4033806307c20fb47065243a48613f428688e4a48723c427f8936a48307e44484edb8bf23b6a8eec229045a387a448c89123b948fe73c8dd0a47b39e47c7523b80ca018c91ccf571c0205547db52358462059c77e52259b92054c6d6518580ce01940318e111f7b3d8c0aa8fbc9d7b3af43369185243b487490f9221a44224dc28d88e4a443141c28488f0a43f01a4032848909e9487690e85150a2223c290ec91f0a36237a8ecc89d0432253a8c2cebd01aa030c031918508f239128c2cebd1cf201947c781551fbd3d263698f49230a46566d781571b454616032806302c2454e0a68dca9e93019436980631b86369c0a88de68da71b4c0b4815502be3b22369c6d31dd6056c75f46d3829e05947a44143843a1b4c0a1510b829e055477b50b78e360b8a464c8f103a2232285ac15502be3b3a75ec6811d79423e1ac8374a097049c88387210eea48da781d22b220d3bb641b814110453ba6118822d1fe13b6e444821911e93af606a80c308f23af276aced506060c3440e4ed590460c6442d4ebd80ca018c75e8f751c4e05547e54ebd80ca018c75e8ec59ba2055c6f64ebd82d2056c7a64e7981aa39d606184789bbf11fc6ea90b72155375609381349b8341f400f90ec981f0a343ef46a18d42086a56bc4df028d27be1bd83dd078925e60ea89718532086a4b7c1310aba04aa4b6c46922a61da24b3c04b213d254e0108027005a00cc24684b6928b423c1e9493588b20f4a490c42712370e2420145478a8e1cb2455d0d321d9219e29b817c872f0e5c32f47bb863a0c5451f466188aa184c1cb84048c931ec43c446458f4e1c62127c6610cc6199432486470c8a1a5c34a8699049e1eec39c8c0317e622ac5df919106960d645d7833702ee219a127cc0317e6464489688ab177e093c433c5591381093e1ac8baf0696093c433878c915715345fd424f855e18941ae8359181622ac4548baf0c6e18c406e8177181e4894306906f15ae09141278bdc91f71c8c3ee867a91832304090812713dd23064d7812316e122c67818f07097e3b02453c53d114b1e0c0cc488d8ce61a2a2e2c39f094e1dcc3bb87a10e46171432682e490fb0e7c43cc5a10b7d211e3238649245d21161ce85be908707e4172871f0e421e843ba85c10c96128a418c4170ec61e8a1dec5a1077a182a413c6270b46182a410c05101651ff63f88879104e21143fe887510fa033c06680c10122022c016801b011e2234421916f0c76211c142882120fa0f4c41886270b9a0c0c458488d8b7a17fa43cc8750ffa21f443c85ff10ea229445387f1019e0334048808b011e45bc31d828510ba033c060802d0b9a43cc44683d3063222c68238e2d07be412a43cc7f110ea1ff4458887d019e0334048808f10f217fc8b7863b0d36254c336868b0b261a0a43cc7fd05b21fc443a887d019a00ac87680cf01820244045802d0052023c33482190bfe45bc460828505be173487985cb07a6197c23e88790c4e168c89c487990f223ec18088c79c12404c1ef9014918319b4458487d9156212c4b382190116023c141828510fa0ac40f983012216440a458c0cd005643b43f880cf0122023c2fe916f0c7622c4455884b12ce25e44b7830f0432402480b8609203d22c6066802b21da1a544b688b110a225c444182190c4e0c0480f48a78122023c31286270c3e229a45ec5a111731704448d1d90f491ff64618695118e1ff434d88c0910b487446347fd910a1fc48ca808b0052006c046855910da1ff445e891b0a4e22e4096889092371fc4841489182462242476c123246d22fe0fb85c6916b086489c48a18c6217fa44dc89b1cf2103c73a489b8822104c7c048758fe2033406082cd06ed21c6293908290db149490f48678e7205dc19b485f9dd63b6c0c88e5a9073170441ac7a10e3d20a616a90b4902b0b54171480f9dca0644729480b8a2e19ea403c1f724451fc63f8832a8fb71dd43ed867a8fe3425c3f847f987ee14ea3fac51121911fc6015802905be465440387f50fe21fe4090885c8ff3006c060907d0ff1200629188348ff3153c046812110be208443a81770ff205040a9814f10e2148c6ef47f9811a370403888668fe3006c060907d019e00b43fc87f1101e20d44058141218220023fac8070052006c095802b05be030483e82fd232a033c016808f011a20a43fc87fd0fea1fc416c82e30e321c944078815101620d624486710fb213d240ac2d911d9203e2a7880f019e032c29185271002202c2c2881500e205042b28dd4905320d44038029003604ac066802b21da030483e9195107220a42aa886c9123050475e486d9182072c45f4839906a201c014801b0256033401590ed018241f48ca808b011a3af40a0886d11223b5445f81770a9e20e2448c1cb02b2055449d85231b7521b641a88070052006c095854f126920d64038029003604ac060907d05fa4654045808d110a21744138ebd05ae0b8c39086ad0dd6) (ReplayFast.packedGroup 6 0x1a321c1c06900c6392c72083e107ba391c71d82f5804e006421584b507690bbe068859905de016403182f5098e391c1ed83831c75131e2c980d0898b390c2098d9e85eb0bd426282ef00c601a4711868100ca373c27d83290cc619ec3e98779098e120c0a088968653050445642f585de018c0348e230d02034402c802300320bd449f852102610bd6177806300d2388c34080d11c82019c70680651b9e13ec26c82f505e219ec71787d50e3615d44378329220e0d6445d44d98aea224a262c2ef00c601a406885711c810bbe06882ef07be0fa403480650982165c7c581551fb9130603480651f0e05547ec42ef80b20bbc0684383896644a2177c0270046006417784b320190bbe034806505de0f8c6c78f7c85df0bbc1c0cf8102aa3f4a177c5971f0a05547eb4107845a3fe2068c505042203444ad41059d7a041408341db80d2019c8149245204d041e80183ed2001034634a895480b3016403480631b6a019476681551de1016602c850501a239e41ef83e507c63cdc7a081071e0a12bc718410780ce3c4c082c22d1075034602c83e507c60342069c0d5018611d2068c06501a2442c76940d180ca034485a8ef281a301942cb8ed102aa3bd202cc0631b5e36f408280d1042214946dd83e107ba034c6dc80591b65034608280631b7a14140318daf020e0f841ee8db91b66034c02c851f12b501660318059004e00642b78555084238c41da8da71b6e36a4206842d01a2022421e8d8b0df63692083c4b900c636ec26884d90b26018c4ad8e791b7210dc0ed82ef22b61fac083894e85df018c0778da683b701940318da30356369a083c0631b5e034c0338dab00ca368c02c82ef070236fc1699226820b018c6de8105042248842978dba820b018c0338dab00ca368c6d780d500b2369c0d581591b76165c6dc881d086e0f6c0778681020a0f0c26084c5020e034c0ed8083011202146c58db71b4a152449040d380c6019c6d580d301860a5c1468db1223236b20edc1ab0d9a43740ed410780c636ec6d7868100ce36ac0ea81dd020e36a43cd87d30b9a170c33d895e83b7050410e410783ba076c352410580c6019c6d580651b4601643f4893f05de0e0c14b82f121ee1b443a68013020a041c1e585d70ba6487a1c1c0631dda36fa1c0d0f70e9a0f2c009838307021b4417a921e85df175414c90f70e9a0f2c009838307021b4417a82ef243f19ec35287d2a43b36ec1f08db89ddb1a246d8450580c6161c45485051dda39e46dc4eed8b0e3bb28c2c71f0e02090237dc03f0df544f62ad9128a26f196432984f49ddb0354061850508f23bb2894c023003204c2776c8a900c63bb47bcc51b1c893bb610884b10a61375e30286030b52173a282c8a9042201946eb850522523bb41ef8f791f3739e40aa8f809ef308448948f4981aa030c23c8fd29ddb035406180691dda11e47ec4eed81aa030c034806508f205547c345058d2e14141f283df1bae22a410880d50186019c0128479205a416475e9005045a213a75ec5cd236914161088ebd0a321434282892f129a24fa75ec8a901aa030c034847920bd3a6638d82e89baf22a406a80c300d2375c23c8f3a9baf22a41ef83e51cf23cdc7a084af07be39e479b80671e2608447188f05045a375a743c3df208938c60138019226d375e34b884e9b2336447cd81931d3136460ca818f1d0d363e0aa8fd092eb01a40328f4b029e3bc2454c467042222a24b1c37f07f5034606880230abe061a4a6c675243d24f649e8da71b1606446d2493d927a36440c98dd6927b06540c78d8e919307ec2e348a98d2e25d2451c8331c45001600a80052279212638e82e09083167c2df483387c60fa4820481d80d22074411c3e307d23cca40ec06900c61f9e6da83db1b650bae03280631e91084640e86811d7a01a4032821105d61f9c1f183e9104605940ad8ecd09663df2411c06900ca3dcc820814f09663c9a3f3c81d0422148c34080d501a2019444488e5028223247bc854f0b090bae40e82110a460bac47888890fce2392175c81d0422148c3408ebd05d6119c49e88a90fcf050440e86811d7a01940318dcb061a2122175c89d126e3bb441d4211903a1a0475e806500c6009c00c88a312c638c41dc8211113a23c448f82eb1299084640e85290972009c00c8ebd12c60ee43408211105a0194031882310662104175c39f1c420bac6e6421192c617fc2e882111112119c4544211804e00641dc806900ca018c02c830d0422372c7108e23027210dc1bd83db07921f9c46f88f30e960e8c3514eed80ca018c0a0830d1b9538c675e88a312c62074340802700320ee47188edb91e21a6c47f4e3180d20f8c1f48ed52081258e4b19248914720743408ebd00ce019401380230032228c25c8e311db63bb40b2815b1d863d74806c12d0abe0ed2776c06700ca008c00c8f5b029e04c47854edb80ce01941f488891db63d6c0aa8fba9db700ec1f480eb00d2019c032815b061a3d7c039843706f61acc3a483c49c63019c03180651c12371c0ab8de291932224186882c914714a440ec8a3201a3af440e896323092076451881d201a00640128209230a08b491d48a3a43a20b242dc127094d207690e900d00c6420c336881d119237ba40ec06500c6374c011801910b63bb440e921f026220cc0938dba90b7019c0318e1100ca))) (q (q (ReplayFast.packedGroup 6 0x6e40888186a01b1f5438d876f05c6401632784a29d1b0d6474650018d02379a75ec6691d793f9e2d089549e633cc43208f2a86273f9c18982ff14ad3f9e5368301177d3f760a090c089fb13f427f8b7c9faf00d416e8fd5892a197a7e9c481237e42f42504fd19e3a3c2c1148efe9f431c743c347838f06251a7cdc2c7050d3e2e8e490cb22053e161cf90a89e933d247a6c69d0d3e2e627a4cb450d362d22799c3d10bed3cbe1e18f3c9def0bfc40a4eed875e3ba610085ce9da7286c0948d449d931c741714ebd8f561ed274fcf2b1dd6163c79741db83b6129a27ec50d09fa2d42746c6910d1e19cc3504e798d361a7c5a44e7586560dca723c66d0d1d390e34d8d409c833bd47a0858f1e8938ee27d8e3b0b1216447ea849f1ded38ee71d905b0b163f4a71dc49f1e86162c779496d81d625b22f8c4dd0be105e60d881788e0b06c4382471381c61c4a161c0f1058538c621c920a86a70a541a947d181d61f421c1c03f0705219e1198ee88f7706cc433432186421eea717c445242537a607291669b7b11fc919424d852a09323e6c0ef0f990d9e07683668f9311043e447c7887a1f1a6dbc1e90445141621a850481c306f43f5403d807a03826d8c1112355151e0de85469b4b148c9234d9f837a46c26c7c615215936361529070981f1754002499f810a021c8e4498f88b60aa406e497b88ae135c8dc49758cae0d024b8c1fb04e5257e0ef90ec92b7049c91b495583f217024a7c7990b81253634d887a926f0bf41bb492f86b21a32492c29f0449247e3ce86fe922f00bc00e820891770074018924a9153077c111489787224672449c40322dd1a8622a82a90c2e18ea002c0050d4121be029813290230e8490146fb8df63a7c7d046bf81fa166a2b7c3a1073e29c22a3c1190a8d01160798044808f011c84245218b9a078410345198b6a00d2282c37d081e0fea254c5e712690e067f3823109510bae1758381132e07e44cf438183ea07dc4d742eb92f6263c0fd897c81a70f9c20a804101ca10dc1bd80d313de1d2c3a687430ed20e94288846881a70f9c20a804101ca140c28383a5124a11a2061c07d213e032401083d080b317544b8402580ca030c1758059004a034c1f2810582be3d3a069c06500c6374c1ee8dcd01a6041206ac1631b85030e032806305d601642b783811b860354061847907c601947a64381804a057c2b782eb00b20354061802700320e0423985050a410e0601282eb00ca018c28c8d8d032a15bc2af8381247d1466175856f00b239e428c85208adf16642b746a78d7e1bc40fe456f80b20bac069852180ca14841ef83e31f010bae012814f102215bc01282eb029a21bc2cc802510220534353486f81aa030c34085310ab611cc35348378902128240ec59908f113660ea84d8902315bc17584af004e00641da855721111fae2a481868fd3126c32f46fb832a063c746456f804a053c2b74105a442009c00c8105129a0ed22b7c02502a615ba082c06900ca13c42ad856304220414286851312b515be0318025029a37ba175c025023a0baa28cc027003210bc2824059804a146408e897500b11466012815f00b1141625783b487030e0440844a9845a3fca1c0c58f115103860ca80e10139041648f8519125d034e01380190aaa141202cc02500c601a40328dcf029a37aa012c0d50ade030c23c80d3020a01a403180251c4638841ed8e26804b04140698381004a1a0402c856300d201942b7852f0a6212a433a84f88d4f01a403185959bd237b41ed8dea8adf009408280d3004600642cc85550ab204b41c0452180ca018c6e684c187b637421c0c063103a36e2069c02501a6166406a8e7501a70e041f480d309810e0e136809e8703041406980690add034e1c0855701a50e061f183df020a01947cd8f4881a7034c1f183df020a01941c04105804a0414340832a85eb055472842ef8d4e11b20edc7770e460ba2082c2eb225200942598eeb00ca3b2403181551b5d0346127867a804b009c0118019004a155c2ac8555076a0344096810481a3008c00c812d00d2018c0688db507d63cca068c3e507ba36ca012c02500b2158c8fa80d5018611cc21580d12442041603480631b763cf41ef8f3881a3009406a80c3227a11ca012c0590ac647d4034802505ea0e0c17780d103b6148482f8fdb07d2163c08290548a4301a4032924307d60fb48298f87096a12f448b42ef8ac60e0c8fa806305de490c1f283e109760f7448b84b51c6d0bbe2b191f500ce019401282ef07be0f8c82c902d1f1e3af42619005045a20da1c1c023003215642aa812c85eb01a417a83831e7a0fb479d438387ca0f8c7a042f580d2018c90e8db485df158c8fa806500c637bc7228dd30b1e130c49b40d18ac647d4034806500c637ac71f920d1b9e12f449b405980b20344177838305ea0f8c1ef83e50a4241742ca90588baf07643ef4597906a171a17ac05901a20bbc1c1806900ca0bd42cb83ed02ba3e1a2cbc06920be0fa429090548ae30a4c878456f9fa201a403281551ef90bd6068805905de0e0c2ca806920c60fac1f6905705ea41821c1c2ef01a201640348063070615bc71f8e3d07ce1484719456f80c615bc72283db0a4238e22b7c06307c20f7471b8521804e006425a85058aae0ed226cc229181d0e0e02c80d105de16541c144c78c62) (ReplayFast.packedGroup 6 0x210e16a81270a22210a521c31514854c9e2d0860ca64b0b54181932383f622f248fc91f04854c861868b20a5cf0e7c973531f8e361b5298ec5a30cd2189c98dc2190bb14c66861845b1c8d4c5e00f802f0261496e92d84c8a62b00cc24d5063894a418c43c531385aa0c0c91852e7a5ce4b42988c3f7082d2ed60fd924c95bf313c56f8bb5250314341cf812706064a02987c66d25314a060fd81daa227120c2b2928122254b161c883d8992f418c2e348499d92325c2af855d0cda21246998cf317ca4c3c859928f02ea060c5b785631a4a0b541fb853f0f0e0c0c38e92c4a61f325c424855d20a331bc34e8d34909319b464b855f20a242cc1ac928f02ea060c861856308b621245b08d0117ae4c2e093830305aa120429e8fa105c52126861930b090214f43c387710bf218ec151837105fa21241cd8515106d4c2e5fa8b87199a0c0c28a930a909333745768a7917962d4c96781f505aa2122986c2d5090248ba985cbf5170e3334984c2d5024e0e6c916521388c6105a828cc970aa641442af906520564a747a482d5073619b494c921309f620dc3bb8723260f049c17152fd809a04c2832cd0d0d3a319a828cc7f0d3a358a815cc570d3a337a64bcec90d36157c2ae866d192e4bf48598359251e060c0c0817f21864af4943814508e232ec6958cf51a822f9c23083f70a3641447c6906505e2134481582ad11554bf664b869f0d36157463b4c6597722d0c63282d51adb049c9164b3f967a128459f4c978aa63b24336869b0abe325c8598359250e4a3c0bf90c30b0214442fc863b0d220a8c1a0837105a60bf497e8ba5246235b297ec69b25fa4c1c9188d02a60f1a6c9188b0b19aa2ab4093839b03ea076a64bc69f0d36325c6348c850942317a982c51b0a0e32ba981c5150a063302980c51b19794bfe28a8b52a5fb2e3c5b384a116b54bee312856324914be61ca84088d23036c15491af0b0a1a4297bc11502914bd623392f380e23912978c6730d194bbe24991b0a5db496c83652eb88a6101a974d0bb0a794a2e232928aa5cf1e1c3b88836a4d30b540fa9268a5cb11942308c5ea5c7158c970c34b1c8d42ae24185652155492e093924a9d933b240c1910b21670d6485952df88a6101296ec39b21513b2676492dd256f4adc5cd52dd9d924ace34b92b2a5ab18943454ec99d924b5496dcd650d3635ba96ac6970d2a358a764c55d0abe4b54764869b221636248948d1909020fdc90592d98f0e1dc4961c1270fe93b262ae8d371a1e4b0c6bf8c0507ee0b54885920b0f0e0c0c0938ec8909321243c352d58d2e1a546be855f25aa12048858d0d07ee482c3c3871d18062c4c16a830505c207d455b425d83c20972921d243235d4b5e33a928ea41714ec90585408fb71f6c41b52d58aba44a2962d2c505c1128624083f70a1a0e6c23084a1082e4b4e3b08772a5a3120429e52cf890241ba966c01f00660ed2632cc550736319218fc31114520c7c58f52cba13613ba964c5110a2a3382963c2b904dd4b1654a81f515f94b0e6b284811a6d218e0128862a41b0c6c18a920ca5831a5c43f52bf88ca119c5a652878cda0d6494790c308b616140659286a57b101c95dc45308aa492295ad2b525731a5c95bc69b17514ad65cd92b38d2a2e62905c17524154ac62d186270c194abe1a18345011e4a9a905c56324154ab6046808f06894aae285851f19814aa60648584a54f0b6c16e803494870c0c18c8a42a54b442c951c3591ce942ce1a28343011e195c85952a1a136101c88c84f8a417482c947520da41a2f0294fc35906e5097614e825ca427484c94e5287837a4a1a94ecc030d3a2eea909c2ff24254a6e1818c00a5330c9434150b386b242cc1a2929785521a3294ac5852527116c346529181b616126c7c3411b1e197a947c3590d1d4a36232846119a94a2e2308aeea51307d4170528781ae070c859528583ca080a941c71b0ef54a063c3877d2155496e3be87869d1b3a3492d527f8396065a93ec099216148ee0fd923aa4f700c4010812aa4f301c40b95277868e0d0c153825ca4eb196c1a050b185aa048418190b1033549ce02a83b6a4e319dc32f483990720ba2937c1fb03ea2a5a936c3a1073e32a2935c127094549a618082e0a4cf069408e82e6a4cb015c1dc51d78742475a931c3a1248b49143b984a0a4c3008483e525f8ce2197a92ec811106a491a92dc35912e9496628a85c4a45b48b4253525789b2395290ed21d0f4549561d08878a4a70e842df525185aa19a4352524f804a237a926c2d505c1492e916895aa49319b4345524785aa0bfc17052458f4221e2921c6250c150e5e1ca8396a47f0c040ed523b83f2288a919c0990839488602780aea43f08641cd9012a43b1dd42535213860229aa906c30114dd482e32b90a2a14f0e84853497592ea1a3a3c1c783237d480e8628134a36319d432f51ab8cde17da82dc0c70192416a8b3c1cb1399456e28e851f19b144f685f8338a25344a434d86951a6d44a669a86971a89446606c8144a217442c34e86990d3e3602885d10b0d2e1a54646510b99361a6c64750f1853a098a860c031004204c285ec021041142d62498034a15b19dc27750898a4a19c427750858ce616a42fb5071a19645a2831c7750f45418622a82a920b5417633985f6a0b7098c019840a8a1f143c2898cdea0af)) (q (ReplayFast.packedGroup 6 0x237c2a788e8826b441c9158134803320ec00c92c0913b0d2c914452b81d201ca00cc87f0a5622740a0855d003121fe0128888909f01a40328f4f09863f6a25ec5b1239512ee25e84bb0b163d2a194c83b0d2e0ca240cc61708090ca6194866d10fd0ca633688f10cea019c032893f065620641948f5a9033213c45682190ce625aa00cc83b00ca008c00c88190256072c0908ebe91e319b44568301109d227634b883a8d4b0b5c352483b907623c4186889c91e300944785061a396096493a42c385220b0a1a9c1b106a50e0e30b906081c7038c1c15235845a48d299dc2c7058a037299cc8fb220d4cde1ac8375058e42ca99ac66d0d160abc72346398ce618e434653338252441a998c05507694cb686890af220d2ef634682a9177a0d1408b8186a64b120409184a3218a4342985c373260b0d741ad80dca603113c34552e9850e0a141628262a5cf028c7cd515380a201540d250318c3a36342fb4fef890212927eac055026109be123826e9d5b1b4c6f391531b5d1916322860c865f0cbc7f84eab8cee3f52046c08d011e0d1a751cea320623ab41358ff49d473a8c133826d1d553a8e75182691fdd4b9612383349bd301046f452d5861a0c6459a52c983761cb28ddc02f23754aae0828ef51b760554768529d952a08646984105a53204146e95299829a053c6f75297854e098a940c3950805499e03281bf022a42d40a345358e621f2c29a8336a4bb0aac110494588ae0f4a433c38712891c163828df710ce3f92923c51d255508f60fa823ca43f07d4881517d822a197a1c6c0510719419e06c83d29a4b138426a865e8e0b34943824473889a11ca416c025105941961568220a067145c28e8cb2a0574b249808d369a4b08dc1148e0898fb11841f94c69a48e31f2515c46320cd1f0e28893048e0b402c4338e1686ab0b7c32f4309948628a41848a2a821b0434087865e86430b5c16a8bac863f044c27a43138d024112183c1d90e090b0618f8320804f154c2ac85ab04b2187431084550abe100c1ca83890b9e07cc013803306aa02441fa8625031a181c31a863122fa4a0487680df01460b4c32b8283056248542ae910b1a4a419434087c30d3607cc1328c69060e0c4c75990192066411402082c0860f2d2451e8ba1060e2cca634d2a1062631a23e1c2d3252e487c94c902b0c861f0c38d878524ba499a94ccbd718ce0bfc94e521f98062adc66f8d791a1a34d4189921e98d34a8496a8c6917ba2a3494c8d14a5ab4b942308bd119d24a6453f52a196ce11845ad529d97ae319c5438d09253341ac88482e0a057118c8155297946e2e545a98b6f16562d8494e8b989a4b0e2469292990d024a8434d9296a5a3119c9468ca0a52f2fec6818aad1ad20c4c9469296a5432ca45a18a35171e2e2c95f8307860e4a5a692cd61199a358c5fa8d25154a340494ec2190736118c811529b8a1a416294bc21920314a1e33c910aa5030d04343865ea4bb05d419e853f0ac625d218fc31b063d45f631a80dd06c249721aac5530abe09642d586210c3a11540488403004e096492d8355068a05fc06e82c503420a0a1aac35522f949760bf8344a4b7028c163828298fb31f463c52478a2e142c6364f819a8a140c6ae4c7d8a0631f27bec59705c137367c08dcd07c63df2917c4f5231e13ba906c6790c0947f60fd81f9144d419632b92989fff0e1c1ea4905804a24127b8c67925453d2634a869918ed171609385c49d930d648c8446da21e11b275aceb51ffd359e3ad87668943120c2504d0b86c205fc1a148bf873e22fa645c39d117d321e0a08c838d023dc2632c69d1751301e8fe8c86977b0d7c94b83408c9319248374bbb8d36360a59fd2eb254116ce18c8ab88a3319dc32f85b30a312c2e0198206929f158c96a4321a41a0c845a5418383063b2245cc7410d75117631b845c9093160434544a18cd622e20c1c55d0942060c4248671129e42cc947855302ea158c5858bfd1a5e2e4c9858d5e96171a6c69c8c07173a4c4c6b3494f8aba253a56fd22b0949253e25081830ce22b7c4a78b111a662e5c600929b21664a3c2a981fb265a120416a82e102ea158c584d2e90e31253e2508adf030616842a98b090ce242cc94781750ac64cac58584810a7a1e1c3cc894f03f621f45764b0b95fa4c945f24b09a65a2c2245cc14111712b7e2ae8ade95c70e841cf8caa95bf128485981830ce24a3c2b181750aa61a6c56f8ae316164b649684b0b9a822bfc9928be695c734ac5fd8b0b2502335256fcb77171e2d6c28892e68d070b54181924a830712848598183250d128642484a10d06322434e8d729023049c28a922e8d072124250869b0d3e3242250c5530abe12842ae8adf0aba1a0c34e8b130aba41943418f4903f61a7469a925d25391a0e2d08ae318ce2d146378bbb18fe07ec1d082d510221a0c3d184fb0eea20da56fcb11191634cc6858b9718020e840fd92470e3e1e8446448b9a4b614f2341c66d0d060bf445c44a18aba1282358c6b10f3512862a993310d3e12845de8b472626320a250c5532662157c34f851118ca2cfc56f84a126262eca632cbb916860c0c63253318d361a7c63b528385c64a0c264532f817e1e4c2b3532d970e2fd46668d2503f60c0c92cc12724b14cae5b78b53090249161cf851524894ca672393190b094c1e16a8303260d) (ReplayFast.packedGroup 6 0x47da83cc445088e11047308e6926f2398a368c4c307910bc622c83d8843b4d6487641b5886a0df41fe4143866605f2005c1b500ba0bc400590f70da21bdc008821c8017002c0068142a0b741f46c546d7822645f217ac2f51b15186621c907889cf01a419f854708ae070c8f493c51cc642342a4905b09ce1cb430c86d6a78b0cfc22b81c323d2037c153805d011210d4367875f02b2399c4bd84d71cbe48041e8837d07fa00cc9e1c60704c54f060ac8e66a77f018c07c80dca6a706b41478758a3c3021c14a90f6a26b0a341498e59226a395a075d3bf01d5446e0d381ab0352393472784db23c103ae0778061086a02248d28e5926aa03ac3b490f7035a06bc0d581a91cba39a47268e4f02224d4c6e1911b1ccd4d4e32086891cd5455e0e0814681d710d43a6887f097203bc030808926aa03ac73481af0b1e130c05f8e4d0f26478c9a98e4e81d71d3443f84b922ae06ac0d480eaa2af4d540308089086a03bc363875b0eb21d943a6915701de10d4733917924af259c9005157886a022487f8e5323be39849e0858712ce01f472f80c501920f6c282887f0a66455a8efd1df0ba217bc92b53c1886a1d944b38e5f24020f6c234535585120a2c14682911cae39549aa8e6aa77f0f6c4b38e5e81d739348f18e4e80e703ac03953bd86fa01fc72f45d7810e175a8a4c2290462394c6c58c0f22923992607cc0f21fe362a9ddc5d5088a1d3437b83c7002a0162607c0f1053208c41f18c0ea77318b4206860708094e360df814b028a136c00e8e6707c20f9473280771b15489e2ea837b088a0f2a8e8d1d1220917962f29226a06740cc71c83e320b140ce1ed83df1c8940ae8158e838a3e40ca42fc48927191376741885e89a71374269865e9d7f138c27390d29cdb05740b3816b1d7d09ae736826b04ce39ca736ce6d04d23d529dbcc7913a204a45a5527189da197a4ccd2711332049c4cb52718242048c562521fa4023cda89fd13f1e7e104c732513f882a103c7314dc3886e16441f0846e93e300841e9413380aa04ca4d8c34703760d024c1c9f1024e26c24a8c48112a214ea369c6d303a2072c4c146d394d607244c64185822e06120b0c6d31d5a05846d381511b853e4e24492709dc7120409184a28df71bec7714edf84d609a477e4ed78132107a748c08b011e0a0a407c80f1dad3a3e7478f9303263b9270ad21f227e09ba6f9c1931d2136466c88ede9b2f04dc17c4d959b2a37cc6c982671b2d37ce134826b1be936566ca8df304da38529dad18505c94ece019803105bd4ec6047809122dd3ba61d88ee8a75f0a149d6c0f5015d4eae34b869518054ea634a8b48a74f2e142338b50a74b28dc5c981f7158d48ee91d8b0d03ea2ac2874d0e915414e8e32682e0a1f707e487d47af8d5e1eba9d0d33b06e94e7e63c939d8d2a31da9cdc01504354e6665d869519794e5e0528286a72b10b48db5393941e04a469b53918d3633829c7c9f7024e26da24fc043093d4e3649a84f8a7170b5c1238338a71316c430e531b8cd24c6a9c3d1090479176616a866904320c0494485d9270b1e5c38c53838c6218729c0c5df0bce197c18f922ea6ff07e4180937d85aa22f29bdd3770bed4de626b908ca2b3007c8ac5377855622aa81dc3e920754dd63189248a6e719d42c1868ea6e3116c2298ebaa6df1244940536d84320b6417b536b8b1e074a074c05b01d20a2c05f53698cee4d9e26a88aaa2f749248bd90c2a6cb15342ac81868d6312042d083a10b7e0fdc35847f989061fe27cbc0550255038612c83450682196c08b80e10c413a0e9b28e8303263e5a15fc715057d4d960ca8e829cff06540c78e7ea6c7140c69f4c0f888a303a9b0c63b08b61a3a9afc2a904c53e6622583d69d2f4c143474e859d0a064c0c78e969d0b3a140ca8f989dbf3b7c7304e959d2a3952771ce671dc6064477a4edd9dba06447774edf9de2064476f4e959db206447734e839d2a063c7414b2d8062051a56acabb147e07ec5134ac383ea07dc5cf46a78d4e2cb40fa8ad48d4f07e40fb8ac2807f00fc13686a701c54d76086812aa6b707bc12d5359805e05229abc4531235368e0ac8da2a6ab079c83953538a6e15a29a8c533030d4d3e2f1865e8cc719943318bc6a69b031406c8474a68f00749a3534b85b20cda8cac1c1029505860b086d32329082e02b80350756082a9a4c087010a3a029a3c031076d4d16019803105be0e2a9a1c9c10d2a270a0abc14d02ae396a3a3c7470d8528264df898d04322822152c1e7054a43b28d1c8df044a04548d1518b82960524062918aa68311441c783d8a37b46f41e3800f002a1f7a99fc48909e545e61f09178a5bf0e2496f533d888e18ba965c10902914b061568224a55f06fc0a550b7824e42da91ec1291029082e02b820aa45319d4345857b1eef114c2014f4b8cba195c2794dd5892a13d24f7c72f066d25ae84592ca927f42fc29e48f180ca4abc088803488d703c423546c980b61b2246fd0d3044522b621b84bf13dd21fe21e837f0789127e1bd83dd093e0e92427c5ab0c3912ee3b7875280333b5400c802511c9006641d806900ca21fc00c88ad042212ec108883b109e163c0a08065247922b641d850710fe050400c806506563dda00cc87f0032218c0a083290422158c347834b10761594335802505aa0be4393876f1baa)))) (q (q (q (ReplayFast.packedGroup 6 0x39847348e630ebe14dc3dd837f066607342004143816e045408985e50ae243ac05b86930222393c0d8834b017a395408a8113020200c4017861309da0bb473186f9103a422c72b853302850bb601880b709da1a4c0888e4f017606c405e8e5500be044c08a86130ae21cec875834b020200bc183881d1cae1a14199817906a6197c0be835105e60bb42ce85390f561b9c1b4819c860f017c30386850cbe185418344ed816e1a4c0888e4f010a02ec0d880bd1caa017c0188113022a184c367875f0ae243ac1a58101005e39a43ae8e630a6e1eec1998e57103a1854303865f08020dfc73084ed05e11d7672792110df3017c3038617060f0c1c72b46138c2639a4221843f1cc2398c0f5c2f103d649c2309c5f31cc2184c21e8e628be713a41784571816e1a4c0888e4f036202f472a805f010a045408980bb006202fc3de8e690ae210dc21a8e611cc613a42f993408ae300c40898115016e044472781b1010a02ec05e8e5500be1a4c05f80290046001421980dd0f7a39a437c834b005e39948a180fb1cb2362c118875d1cc210f473186130ba215c472b86171039184e31d86130d0a197a3dec4431cc21d762f989348d27008c014800501be457406e844f1cc902de0888e4f03620d2c05e8e55022602ec0808023005200bc0028e6b0d26037c8ae80dd1cca112c22684491cc239a473185d50a6e02dc3de875d267a1f1c0e6c607103a395a05bd15d1cca113473484491cc614dc05b90eb0f2605ec2b481cd1ca11a4e73581111c9e06c405e8e5500be021405d86930e0e02fc87b87930e9a287c25c8e311cc217549138e2f0796397c00a87df12ce01c46c54e318972044472781b1006213a426f8e691cce38c48ce8e64943f00140a54707822604442238445088239a47308e6321424d02349c0050d2619dc0a546939cd6044472781b1069602f472a805f010a045408980bb020200c4017865f0b62207472b81d906661c1c12886091cc6287c05f90eb02fa14cc8458692943f044c0888031088e10ec2228e691cca398485091608e0f021405d81010e0e43d487586c702fa111422085331cc2426c731481d8686098a3f2c40105270cc49e14289800a052c33b934e817702ec14480bd805e43b205dc289006200740118029000a395414c828d1cd6396440e93bf1ca2362c75f92a7017618ec50f85e48177395414b8e5d053239ac05d86891cd102ee72a82931cae0a6473586171cc6181c14b8e5d1d7e0cfc7278331103a008c72887e51cca02f405d81010b1e14dc3dd86e30ebe1cfc20083ff0ace0dfc90084b92372398275fce55051a396400280290512207414b8e5d004603741498e57005e11ec1638362943f045450f481d9caa0a6473584551cc6116c73480230fca39941498e57052e397405e80bb05120404017863304c60cc419f8e4f0a6e1eec371873f0ad2163c72847e5853239ac002844f22691f8e34386150cbd134e3c9856c83d711540f4c6132421079e3f18ebf1cd207a40f584d31cce079c019801f07a639ac72b80c908a2398c311860920b616241f6912d19b91f8e01983d48c3306bc30c46c99caa17a4113452b846214aa362c4db232914be25c85330acd14b62e887e289b30a8c88041c18972052a0b4c36f1ca205a472d41a79ca203b488d91df21fe394a002d367034e207473280051cc203641f48e5f20ea179c2968e6a834f207473281a7086a398c21c8e69000a39840e093791ccd070640e8e65034e10e473481c11c9a08760ac8e50834f2074732915d0d9214bc6c586c5103a39948ae821d1caa069c06290f3234a394c26c8e588d8b2074732915d000a398410e8e5501b2022404280b91cc6393c1c781b90376393472e800b09720f42297ce510a5e021472781b9143d14be10e8e550fca0014730852d1cd6179c40e8e6522ba1b2410e8e55034e1b141198e5b0fc614ba8aec0ef1ca11b262e886c91b16001473080d9018a49841e946c98ba20014730881d1cca087472a805f034e03648af83d305a20de41c38e631cbe0224900803b0a5e43dc364874504660e9c72d85bd22b9457e10e8e550fcb0a5c9ac4005843a39549b48e4d037e397414b81a70372393c042881d1cca3944077805f20f2362c1f1843721ee1d343f293c7000a0f1c116823306f6394c72d915f1cbd4f1e9b48e4d037e07042e88e470c054f1601d8e5e8ad7163c2b5539b87b645da9b4ce5102aa4d9a40ec81d26cf41e46c55359a6b2397240ec52f01b2031440e5359837e460650f8e50a0e707bc1314dc184c6102c19891808beb03b4728421d843a37046c5421da0e6035c296852f1cd6089410e85f526cd41ce83c9072a3ef17bc1105073a0e639ac2968d8aa0e741cc062801f20fa39446c58a1f82aa3932133ce571ca6396413f8267143d370606280d71b8145f60de868ea0f3031403e507381ae41ca3f2ce671ca203140b5807d1b1514b6296852f9cce05ac728452d9ca2035c0aa8e4d0a5a39541129369043914b606c907902aa39340b48e5b0d0245f473080e7034e016c0df8e5d053606e47278085017e1e4c366879521ee1bdc3a681c11cd21f9499e86070a5e12e4296452f9c5e0f2c038939a8a5b39a472781a701b214bc29685870a9a15a429b8e630ab6101a8bec4df0a5e155429647e58ba217543f28e60a0f3111c83c8e690382) (ReplayFast.packedGroup 6 0x396472e8e571caa17d4199805f00b201bc73085f31cd207ac73187bb087e4392037c0050296008c00a8e6b055a39541548e5703b202ec00e80c70546396403c805f0222393c1578e5d066617d408983490286021408a8101005e099c037817d0dc243ac38480bf049a110c1328e69040e13ac8b5406f803a008c06380151cd60ab472a82a31cb201e41548e5700de076405d821b20fa362c02f85f50286044472780850a6602dc35a86c7087a10dc1e08e631cca14ac21093c4816f14cc01180151cd60a8c157811302220aa41a48e4f1cba395c199801d018e39641568e5500f2099c0ec80bb20fa362c06d8031005e43d43a1824d04a209943038207081616f42e68e631cbe0dfc1fb83df00760e9a03cc23120b501be01180151cd60ab472a805f0222393c1578e5d0552395c19981d9054639642fa814301b6021405d810100621bd437b90f50dba43dc128817d087a181c03c4059802a39ac08a81130bc900560a180230222393c0428115022602ec00a8e59053e02dc02c91a51b1601bc8488e6080df395402f844505e61b1a02cc0b70dea008c00a8e59053e395402f81111c9e0a7472b81d90286021405d87070d8e02f47308059234a01bc6c540bd8046036c88840b78222393c01180151cb20a8472e829d1cae0ccc14f8e5503b2050c06d80bb020200c487a86dd04a205f4303860900f314cc2058e62802b005472a8113022a00bc1448222802b008c063801d002a08c48a48d8b00f2398200ac5f5016e39a4223814300be04447278085017643dc3a686cd21ba001405e8e610baa016400a81c1079502f601180db022a044c01887d8816f00c405e843b088a399405b8e60817b017c2fa8143004604447278085022a044c05d8031003a1b3438b90dd017a39740b48d8b1ca20d9c32080771cc905a60a1805f0222393c04280bb21ee008c06d8031000a05a473093bb07ca4554733416989d20f4205ec0db054e395c0ec8059017a39820a1c11102d2393a05ec4e905d9008e72881b31cc2073473580310046111c21d8e691cca02de27491608047044472781a903d202dc73181cd1cd606c40148023000a050c06e80df017a395402f808501760404018802f017e1b3487587950bae18bc72b86071b8107a60d98e61028600c42e883d2836702dc73181cd1cd600a401180050286037406f80bd1caa017c0888e4f010a02ec01885d5088a39440d486cd0f2a4844303862e816f073473581b10052008c002814301ba037c05b8e5d017a395402f81111c9e021405d8101005e11040d98e610baa39440d480bf0d9a07a42eb90eb0f2a39a472b87bb052618ba0d9c143022a044c01881b305db42441ec41b3839a39ac2208029004600140a180dd01be02f472a805f0222393c0428113017612e48508e69036614dc26980be83d34e348de41cd836200a401180050286037406f80b71cba02f472a805f0222393c0428115022602ec0808031005e1a1c344865f1cd206cc0f48e63087e14dc05f86cf21d61e4c3af87bb0ada0cc425c81cd04c6395c2eb85d10c75073630385b108020bc41bf8e608363050c08a8113006206c43ec8e60836300a401180050286037406f80b71cba02f472a805f0222393c04280bb020200c40d88e6b0baa45242228e59277e03f46c58e511cca08cc0d48e5b017e1b343e8918921d61e54731833102fa14cc3178607081506c60188111022604540a180290046001406e80bd1caa179430980df016e397402f8e4f010a02ec343865f0d1239a40d986cf0ebe06c40f48e6283630dfc29b84010c0e18ea0a1c0b71cba02f472a805f0222393c0428113017600a40648433039a050c0d882ed1cc20c1c735914708b611541a98e64860f452472c91a51b1608cc72d834723110bb60d880bd1caa07340a18e5703b210cc06480b71cba017c0888e4f010a02ec080845708a211647348e631cd606cc29b86090d9e1b7c3af83310f924ef46c582330462396c8c48e58836302f472a81cd0286395c0888e4f022a0bb4730845708a21164734854b1cc639ac0d985370c1206c455542ed860e399405e8e55039a050c72b843300be0444727808501760bb4735845b08aa0d4e7348e63036614dc05f87930b190bb60ec84330222393c05d801d00b2175437e85d70ea206cc1768e6906fe114c7314307839a050c72b8433019202dc72e80bd1caa044472780bb0052112c8a3844d1cc239ac73485d50366175a0e6c1cd1b160bce0738e50839b394407691a51cb1050e0888e4f028605a60d48e50828710cc06480b71cba02f472a805f0222393c04280bb003a02fc36690f70d9e43ac86e874d0ebe050c73581cd08a211247308e650baa0bb400a837b00b2397c8a48e59235a0b3c0b48d8a85db03243df905a839b04447278085017610cc05e8e5500be02fc87586cf0ebe050c73590f70e9a0324080801d005e398c0d8826306621eec7348457089a398473285d52256416a0d8ce631cd610cc04280bb00be1b3c3af90f70e9a1b343ca8607238e06c429b8e6908ae11347308e650baa0dfc31683c708c60ff20d8c4330062007420083ff06fa10341db8e5e828710cc080802f08b2116c22a8e611cd2398c29b87bb06fe1f9205bc0bd1caa017c0888e4f010a044c05d8101005e0d2c0d880b70d2615c487581430866116422d84550d9e)) (q (ReplayFast.packedGroup 6 0x1bc89d4dbd83760cf40c24db581fa113c03c4d8b97962ffc1e18bec9a37031406c847898df445c33d434186b20d023efc7df210d303e181904a977b3b7c0024ba79eea05347e54ba5834a154c9644b97810e0a2c87b4b8d81fa11e25c1cafd0d362bfa5bad10904852d961d0921d24a52d66241817709d913fe27f90a909760fba5a5c45512352d1e2cf88449663102c2fb41f184ae16e40f8497983960c644bc4ae3a4564322555c1cb0a224c92544ca8925fe2dba544c51b0a222d3a53dcc6f0d3631da50fd1070e421bac0e590d093df1a7462149b38bf22e4a4c1c69d173125e60909107263e25c628d927892c709143189388927f0e1c4a24921873202f245ec5a32635228e4e78121169120e622a8402905f05dc87d47e587d60f746da47df928a44da18bc177266642bc18b445183f211423e4c93f26951f1e85281328f871a7462647bd9e0643223ddc9ef0ed91ebe9d48b4a8f574e3c091812116f11e5616b82508ebf36042888d448ebb14542888ca28ea31a04775474f986e271c0948b38852b0a5c14a90088e8f07044ef4743a4560b9a39dc6570cba41ca38bc58123e51c5634d8d188e0f119c2318d00872704241c946d188861b4237ec0ef1b8503a604380e888d710ec235469181ae1a4237cc43d12c506d620781b48def10dc9cd46f581064d220c5c1b903151b8607b939486bf0d7c5de46c180a61b02348c35b0d211b7e0a9929884fb153c097417d84fa05f236ec2a90c2e47120f4c1e90d9340cc1f283e107ba38da0f4c1e90d920fac1f38e3c8d93414c1f68e3283d307a482a46b591464122155c2ab044917d62fa8b970d362e92349c66926d91a1638682748c931a047e5462f9b3e13d22fac5f5166118b60b08613a34a0dda2fac613170615d42fa46138ab226cc2fa85631b7a15545ba460985b2431a2facba50bea15542ac85570a9a16645b286090c26118c5ac4613971a26cc5ba812f02463d0c79f8ef30a6e07247708b4720ae3b3c59881411706464476481bb031117d65d285550ab2155c2cd85f516ca2dd44d993352492113c31d85f916b20ecc1cd812f0246145479c46098a9a155c5d292bd0beb1a545d345f38db21e020f4c1e920bd0c5e094819686170c5c5a48ba906162cca18bc5f3177e0c5c60945f385fe0c1464d45d79f9e3dec0aa8e2c8b87170c06e857f1d2d170e2be918c8b6b18c475d458d8b6216d413144218f864c0c65985091a3509ae210826b1ce115c68dd886e87234ecc1c8456f89ea0424917456d8432050417d430782820c1a297c3590c62430a296c05509664294098452b9f763d6c0aa8e0889db0fdc324860a851346bc30e834b0511139e1df84f489b301041d287470139134e5718cbb073a33d2228c2d71ef911262f492c0888319cc2bb843f8c6e1a2a219ce37082238d21ffc89b1efd0f661ec83ff15111086049826b1ea609b47b2440b87220f42200c2ab22fd0ffe90d83d9073629ea1ecc56f24350f2e4c1812302422dca1e3c6730d1d0f068a6868e87274b2c88a937302890dae224840286d310fc8f8436781b2485a1a9c24725610d261d09062821f043c85a4333a6da1ebc98d432d8216061a189c04d015d0c1e090830302de4c7c40a42f583f220e2179d2d1251a340a177d3a716f90bb6310828508aa2482133c1f904ce0ba2161c2c305da37941168fb885db08dc1148de285873ed46f082311f650abe12c8284853b0c4c82c429386b24c62144c2450669099e41a85c284a307e445e421d843a048c09389b4843b27d40908b76840f286c0908ba883d701740308ecc82a305447678f7502ca37420a8c1511b72056c795415182a2053c71341e9a0660fa471f41e78b6216ac2fd41d981fa42020e6c2d703f64e2c123897103260b9a0e0c1291e06129a0d9c2d5249506c612c8620834f04bc756417d81ea013c058855f21f1055e0dd81a4801703bc8cb4005800a393400582f480e700ec1f480728287179c90440eb80ae1734104401587c601ca005c00b1cd6005473084a90042427a00ac00b1cd6469472c935521fa39948ae8e51000a39340d5805d086e0564733815712ce43fc72f8e5307b6005487b874d0a5a05a200ac087105e395c11486c88017469472c8e51000a393400593c11cc243f473280eb1caa45240a1400ba1fa399421d8625234a39649aa915d1ca2001472681ab002a39540be80870112021472b8e631c9e423416884b90ba2002c72e84e7111905f687e8e650876469472c80051c9a05f4734821d034e399a0bed0fd1cca457421d80051c9a01748d28e5926aa39440d586cf0e7e19042c782ef081a05f4731908d0a5e13da0bed0fd24ae399200ad0fd1cca17bc0f38222800b0054002814482d310dc1ed914a81d739440758e63086e469403e8967213e05f472c80c70192397c00f80210e9e1d34148864107b608843ca876908d617449dc41439cc239440b48e55181e175472989790dee1c540a1416982d21c543a6817d886e01f44b3909f018e397c00f83db06f608842e883c682d339440a1c2c306ca0dac1968e5a817b16ac2e740bb8bce41d425485fb0726173a05bc387095101e623a855708f101be0d7920e80b303f426c40238c2e4d7a00ac01d002a427c6c54015a30202ec08080310222044c08a8e4f010a008c0a180151cd60a8c15782a9055a) (ReplayFast.packedGroup 6 0x11fc25287770e463bdc5e846d78ab20e8e34e83a28c7b16dc977459d9112472a276d08d0bed07160e2855109d915fe34d87e089db253c2768e69197513b64a789d7120a0714276857b0afe2d3431e908309f6303c2b183a123ae1dec3a38cc908fe429c931877319d61e8492988410b3a486467483bf0dae39aa3a3d1d70ef60e842b1866d0d362774660877308fe1e849319253108233742ce921919b618c41df90c326f61b5e2a285b48c7b0ecc17e863d084214a40a588f915560e8460e8f8302823322276c1c509da1b5c34d8caa89db07144eb855316aa253c1d08747210613ec474869b13be048c5b284a70c9613b2474c9d902462d942d0859f17991d1e4eb8b55129e11c41d98905038a0bf42a9812f0e8e23a471d87e18fc22f2a3a3c3a1182a30743a38b5a983b0e842288830982b28b40e08984981f32ac34d8ca2979b336c9ba8cdc95572aac64f4b55929e2d3629e8ce495570bf48258b4c89db1dcc3d09263108213b24eed0a713b71a6c66049d7929e275c9c88cee93af253c34a8e58929f15340e24905838a30ac2a6834891f328b46078a748e871d0c93542a784c64d7c153868c862f16c481841c5838a0c5c65d85571cd10c5e0e2831719aa30ac2af855713be2aac66f48dd848a4e0a418c69b16a51f865a98a7926fe337231ecb2120962f1a306c69b179514f634d8cd8862f0c5c30281c50abe155c29e860d1cfa157c2ab87bb0c7a1eec0bb82fd0d362d4c53c8bcb03f24dfc2ff8f8b12c633723ddc69b13b118f60bb908309f61a6c5e5837305b23b8c1a587ba8c1b333c4ed8aab19b114f62ab83498d36309218bcce7038a30546cd855f0692317c5ad89df062a072418b41c7838e488a276cceb26ea33a21fccc5f07471a7c66f43498aae09be34d8c56838f09bc3d241c59ce218f41a48ca1183a32ac65488dd193a32942d085ff14e21a6c651855913a6048c0e284fb21060bf417a8b4c838b12040919063074605dc2d090c9264a1dcc3b68777038e07143d087b121761cbc37685c10a8214f40cd81f707f2158c3f082490c190d26738863d106213b46588cd519a61a6c66685ff0ab2275c091834908fa11fc65f919123d644b42f286b182261f12276c8311ce218f4358866d11f216841de8cbb0d3632cc2ff855913aa05dc276847d090632bc89685250aea179c27744ed89da41bc312878d21861ce41a5934b178923e64188e710c7a1ac465c8ceb24da120434d8cdd11f215644ee8123094a1dcc3b687a121761cbc929853d0c9a158c970833691f305dc2ac89dc906339c431e86b1199e32d46718ce50d36336441892cf0f1a1ce447c862521860d2c9a58bcc91f34b3c3c687390f0e1dc424084ed0c9a0cdc1a591911986256c5aa483182ee15644ed46b19852309c60f8c23077b0e841fb86b125f60ef231ec905273239c42fd867311f218f466a8ceb07ee0e844a7463d91fe39c447c83a11d5a0fdc43c83bd0c7a20c2756c69519d9253e358894f0779315e34e8c569ce339c474485b50bfd3a7601793149d1f05dc04c819a9d1319549408545231939c673885ff0b6216d427b8e6a9cfb1a6c6664e718bf619cc2d886310b6a1a3427b937a9cd719b431891ab26ee430a734c69b1965397e31992489b4b1a7462d44c78ce6131a6cdccd50d3a3152673ccbb0d3a314260acc2b0d3a3052482ccad0d2a32aa47fc69519ad23e6673869519c923d632d86890c3923ce12c9275036102ce0598821009e02f2474d3750bfd23962e4865e911b197c444c019228912f631884bc90c715dc8c6483b8c6a1a32306c673078e1a2c1a58625066a1934306482d8c62223236bc54d0aa2328a219c33f03110e9636b8146869b10cc6cd432987be408a10ac37b0749084611c82331fd506ce16c8215069a0bda034cf091b5a08b477e406782463b0a00cced5003101961e19026804b026413a4019804a0064482869511fd018e0a082d52505006603180250032239492788890366218a00cc0630032149472f4019804a01a4032883b04220064194856309f2493c444886309224c4c47440639b4a0094033806500c6239447988f51db6149c4448141105a08647b191d91b8d23ce01285f911e620b4444886326fe23e2733cdc704523712732c22d1eb1398e29984029cbb1e7438d93a312a923e672e88f89cc3049c77b422f845e37d272fc57523e9397603480670b62396e318905c8e2308dc70841cd8f361e9439787110e460732245c48b091d396634b8cde9caf1a5434b8ab68e770a9c39d4e559caa30742328c2a9cab11842338c309ca71a6c6264e5185b20b5c59546c58d8a393e9578e46901f48ec9d241939c9e203a0c7c18f03260644779418f800a063c74e4e4f9d1e06540c78e7c84df1c441374e4d8132001271ec1a503061cb2630ce3d18be1a546304e3d8d321a746774e35810602247444e338cbe15162a28453250101be2c7806e9927324c34e8d82888b11141e44a27856e0af458e409f886a1044234910f013d17a62f4868c9137053479144998cbe125e24c849700690ffe44d83ff1cee10547c642bb9582289c15d8a6e88df10ec320846e90df466406d8b8c826721bc09985ce9c6310bc8db4e2f836211548e54de5873a484a6e1c2590505206622a88188def1bdc8d991a6931f023c4c74dc1810a44ca037c43501de))) (q (q (ReplayFast.packedGroup 6 0x5b480d815d1eb505b60b6815b1ec5382e70683dd1c153e567ca8e0f07d6408a7cac3ed07ce382a7c9d029204a0f6c8164f8da02a0f8c80c4e138456384a5ecd08d0bce471a5eacbd517b13e1e318884e872b0e542f2421f843e43bc1ba47118e22477470082311fe91c4680787111fd13dfe1d981e89ef740ec81e4f659c2240941f4902c961717345854f599eb2383c1f08e0c9eb30f941f690269de73bcc7084ecf9c2240a41f1902c86530ca47674f538d2a1a5c6be4f3f83ee37e2585cb0b07713c0e2f5840a9de740941ef902884bb09dc12e4edf87a207a276dcb1d0d362c52119c23b047208cc7f14ed59bf637fc1ed8df89d9f383c70583db1c193a1e119832986520fa41f1902086530ca4813483387d20f7c7c346b58d6a20cc7438e269d7f11c40f44eb1a3b648249244eafa55e46543474ead9492050454845c18572170274bc39f243a21f274ac4611a3120ce41983db1c413626151863a8977118c25d4d7f9b121a6c6bf4e7f88c601c425dc39b02460fcc25d84a69cfb40046f744ff87360f0c27f4e7183ea2932156c2ad0d1916fe3ce876f0b7e39ae32584a49cd3023c04582849c774e5c06e4e358a262d6a714d26709e137ce32b935f0e761a326cec075235a0a1a188c3111b3a1a6428b939c9b3b19e46504b4983f24932188cb490d2a0c42451c5a91f250c466ce83110cca19ec3ea871b0d32228a6cfc1c9112136762ac92869b370a1487882869b1f088c00f909e98fb01c463e4b498d321a545df4af588ce2bd2451cb4911462052673c55922152d962338d069613160c5b249cf8246049c4d24891939e07445064717912207248b38c888be31c5c2f8446f8b522c22078c0f108dd15ae21c856a99c703bc67149cd81de2732414c303105110ce0dd84328e2f19d438b4ce5810a38d239dc33b0e750bb6176861c866719a419940bb88b202ea1afc0d706bd03b60769352801706bc005456b835e15aa671c43722f127360d7936a91e34ab44784891939a074450346558d2a22421d1c65507450eee02a83ba99bb18dc4ee44ad8cbe0e2c256933097ab0e7c5ea4ca18aaa442a23cc47908610f3601883cd194133668d7858111d1334e1ac87a6999f0c441918a56999b145c5f34cc18aea166a18fc31f0cbd32fe28585171a450f1e1ac83c690631a544184cb98a0227fa65ac697173132be2269300995746448e6912c975f0b545d74ca99d2a39fc6f98f94994b0c6c1888a28994700c4650c493245d31761ba81c3037e13c20c3c67306b242cc2a6928f0d1a06f40c34c5b81ee488262cc3f7048e02647544c57a68a0ed2627c39b1a2130a60849156984f035c9484c198d323062611c84f22de18cc201412d821a04b2154c2a92409147628b851d1a69307e06380db08ed305611390650c391d0e8f18742981f38a4796815f1f992c262d687de816300740584a79891213e2452cf7502aa389a450c1c301b9224634c8b4890631a5c506482f9612441a3f0c45b13ad1eee0f991028e87042437d460d88fe04a43a1451989261462304c465194d17060fb81c689db13b475d41cd8b4207342e0453d85aa22421a4c3f7090605dc89e854084df22942a041c58c1a07141378605181e0d2467289df182a337c0e58b5b02420c0c41487210dd6065c2a785ff19aa29fc0bb937f185614bc67543078396141c1834349838a181460a87bb0a7a19b460f83490c12148c24490d50a9e17fc17e87e106964e0486147e18d362d4c666882f14f11826302860d182a1eec60f853d0c120c0c418460986920b64304834b21861a6c5a987e10c622282304c69b16a6330441491250c11307e13786050c1a305429e869b253e0bf45a987e105aa14bc45047bb982a1eea60ec8f906ed1eee60787ba8c1b2f443068c158aaa0712584c17716111e9e9b0868c8f371e6c3d39326981f15740e2401980321a325e6c17f11f12d962c080dc81ff03fc4744b5594fe1a6c53c40638cd60c0c03144c5898a10442078eae898b410c20a8eb0869b0d34262840f082a36725a6c31926412cf64748e74887f19d42c0843e96634b249b9872c950329fc34a8a8091930cac1bb43f99192197a137c3f904dd228666d924114f10fe663081c50a4e4c3a137c26f07f115fe9d9840a8747196432e8b30838b18141d181c5253e0bf42bf8cb5169e29cc5e281f905aa22449bf8cb70a5e32e22bfc1c507460d643028e47253e22842ff852f169a2cf42b182fd0afe2f4466f8ddf05aa3324918857b19a92cf65a9869b16b522860e283a306b2181472390c3052619b4956854d0af215641af80dd06ea23e40c388a1266d2b761ac9295251d2aae34a8cc8830f367c0c382dd1b1d263e0a08f82803300644c749dd80324c2a24cc0190931125e00c84968b8700642e1410f8032043a28cc0190a31016600c805893af00649d0490f8032243a4e5c0191fad253e00c8e96920b00648bd420b8032082a47cc019267523a600c9304919300649534889803247a206ec01901b900d600c8034891b006424647478f661ea21d1cce70746317c13783a30ab2155c59e8c59038a313c1d087470ee61e844208c5b24aa317425e88c915b91d1e4e58123094a12042a68c5487470e8c2ab86d70d3a277c6308b5b025233942698747199221b42a682fd17a2335491e848115bd1d1e4ef8b5b0252) (ReplayFast.packedGroup 6 0x96407089748fb70b5416b8a408fa700e4906478594be3f9c620467b836238bc201466584b223cc1a2906108aa2f3229ec39b18f9147e1ce81c488f307e429e440188f23dea1fcd3b3072d0eae34a821c813f039404f4339870238346fd42ed821a04ca01ccfb30072147c9d5411b8b56046a01cc51f1cae0eac2ae80388237426472d40398d2a00e41d585590a3900e634a83ab05da0c4440587db0fba199433d87d30e4a15643ea876f05aa00e419c83990b9e196432d86530b5e16a415392e90ffa0a040d081a3108e0b1408d83f90f4d0ce633c8697225220dc6b1403980720e642e7865b0ca616a48e140398cca19ec3ea87b30f0a1dbc01c835910b6350469a8d2b07ee482c836864b2486348a01cc0391a050bb61d585591d0619e41d5880b0fba009c17684010c050bb63ee83ab101616ac05e82ed004e1f6c34a86650cf61f543b78731048a0e6447d833922d205d41a59339023a069413c837491f730ec41b8c36908f16bc48780a725d1202e34a851f0fb6416428e88fa8fbb154c1d547dba566147e2ac83ab8756329419183aa8a1f04a4423900d0cf50eae1d586950a1e2f9c59989c10252093c666867b0faa1c6c3b790048a1f0eac34a850f16ee424410e90c48a1f19941d586950a1e2d9c71a8b5b0cf60e6c3ea876f043a129a287c51f0d2a143c3ed8665247a1c8c3ee880a8fb7285c4c989b505aa19942a68a0309021f6c50982190b4644e492886250fa644b465c80d08fb716a42e789df0732144c3ed450f8d2a0eac65a850f219d2b7e2bd92d68d2304a456f923c8a3f19e430180bd075642949668dcf0b560c446e6882d0b6a429c9ab43ab8aaa0c3c1d5441d81f20a1a1fcc34b1b2d0eae188841d0a9e1a5434b85550cf2093c6eb8cdf07623ef428f86910cf22e6433d87d50e622f64303808f1bae0ec41d584ab0c06172433983f920e52f661228d7d04b2180c6219169069618c48d78bd88d0b1a1438f48fb8cca23ec934441d8aaa0c3c86885550d2e1a54418824f2756337c6868b991626026493481f50e3e1c8c38687610fba09cc33d854f048a358c86a90b3083943561fa83f722de3d4a869c463257e2d4a868c5551cad401640a82e3200a2f9a862c2d5060a43141714e359c6a2dda867d3ab060a03443ea88310e360c1433c923d2251431686780d0a16b4b4c91950b387ce106a853c6750af6409494782de8a171a5428f850b1991428624a8675063d10062d584008673472419c82d9166542662f384f7238d424628f85171975289e33c86028577289c15d508b9d3a434a532ca650d3a29fa843c5e1226d421603a90fd0861187e30f8260805b00a4016849aa1034ec48324edf9dbe071265fc0c5255131a6634869d197d41a6247905709e538a671484eea08719cc3014e1b8d2a3432706c3811c1a08a470d44ed8b6213b2513ca271936289c8214dcd8b5619cc6e6479b8f36488a832c6350c66037282ec2a51ec519463358650a0b7189c60050598d2e2c4a200c6730c6210042da84f70bed414e0f782a68c730d6c31c48b585b222d2821c2b915c940f634f8ab6a0770ce48df9039848a40ce1fa916e8a8719cc31885430b6940c633986310b6a20b4346845306ba16125ecc63117b2373c8424d878b6218c430e82a509d92f665ec86048e8f209c3a3931c907720ec6c34d7b9af61a6c6c35029977635d2729ce531889409e34a86971885194632890aa861f395c18793aa81ff03fc1ba4d3794361a6c50747158e2a343a033c2190282019a1b1cd370742343a129c631271220b4978825306c538ce33985b1105a38cc2da5025892246c2807d0c511d91f0e3e18c1a9f2b4cd431d4b6588c62d927c0cf951a313226644869d0d3e35ca76ec46708c62792644cc890d363242742c6210c3618d49024c959d0a3b7400242ad84424974156483b8d3a32521b1c57906c51b2e8c78f80841b1b2c106868c8c3f096c23d883a8b6f187430f85b708053e063e2868e831306240dd917c821f00d4087810909e53bee319861a807320dc67a4015807200523f4cbbd1df50e2e1c587e88a87150c3454c198d2a3062200c6310ce620b4200868c829f3bbc1a6814f07fd32fe65f8f80a0030b448a8861a9fd7036c1104fd784d6053c6ca4fcd8926497a7ded3af050132a68348ca8909319d431988489f2b0e846a24d658d36359269cc46717b9313e6278d389ef734bc1cd8d0688f30e741cf8cf28123022c04880c1019e11e27b2d13117193cd652b8e1f8d36293a70ecfcd09e538667ca8f64967f2cfc70c83eb07da40e270cce1d07ce386259fcf7b1c3d25ae84d922f006225aa204cb3f0062102214fc29f11553bc64c986951329064e0c9893c9d9b48e41168fbc9d9719dc84c856e939b1bbc4e64595a25a113c65544c189823b2c2ca814d0fcd14667558519006924d61688935238d208e4118f3707be3cea765c14f1d963b323f3c7e71b713bbe89f921f1e693b3677783df1de13b2e0af81551d960f7c7664fcf9b5208a46d54fcd81b2437a1dcc03107713ee67dc846108ce2a327dccab708c62a1a7dacba506e93e367c791ef1ba532a66778cad08ca33820c9c193045a32a276ad08d2412471a6e7c2a50892213a6e6c63109d920ce7c68e088983373441984c11b9d3a1e7438ed49f671a546674da19c72368420a8e4482db)) (q (ReplayFast.packedGroup 6 0x345a473c6831ab122f62ac8d7a875b285445e8399075a34fc9b181c0917b285405e855103e635ac881817709061c647c590bb11730914819854091433dfc0e2484f909e26940918b4e909f273c09089d48fd317341d9473d938604a45f4438187021c4236bc509219915262a48f768d530df4209836911720272226c44d114118ae2598fd48bab050434085d90baa462c9658e3f1fb6057c79e45d99d163ffc1ea8f99006205247c645d58d023e222d3cfd7047708ec3f445a5803e464a29dc53b0b4a37b41f08dee8b4b0f8c1f28fde8a773f646f583ed1fb5143e31583fc879345dc1e490470baa404a1a8cad506a22b0c8fe8aca86a32aec5618b16869f1a54036423d847a4c8451642b38d3601b211ec31906062912036c06d19de08f44ef86970ab2337a11ecb5b047a155415942f782420ba2159c06d1cb233ba11ec23d00da33bc65d90910a1d09068389106847b0c0c5e8406d80da2d6a0d9c66d052617e409ec3591f3e04e4346406d8cda06cc615834f18be0d643468625253e29fc17e829317a2071448088fd0bf233a40368aef1f3e04e66c4837480db086433482d524d207d42ec871f0e3216942d387010e4a08f412082fb05ee0acc036813d02720d4439e8016869f29fc1a789db15dd0d3e0d98c2b038a0d3c65d8bd105fe0b5433685f919d229fc29d923d0dae277a29dc6690432071438f87190f5a1c9417b834b0d1a3e7c31288bd19d50d3e1b2834e887b3e7c3d3434f97a24c3c293852319be0ccc183884e83672f440e285f919d229fc5ad866d0cd2086418082d7038a240447e88e70e3e1c643d690bb0e4a1a4c17d81b306960d3c0a0868d0d1e0ccc31285630af6160c2ee931b117a33543258ceb0a76420443f843d01be1aa2473c303260e239c65d49db97a22d6c0e2926903ea0adc38f85f90e0241ac67448e7a20e0484427c55d13bd0cce5a88bc719920ccc5758f551ea23e14662433386662aac665433399923d44662884f198e168c7ca88e7069630847aa8627066629d2427cf6d18a63e54473835d06963dac6618c2105aa3d547a88cc514ea1a4c393871b0e620b848b481f3048a213c14082c72101239e7b68c5326323efc47388fb818a23ea473ccc911ce3d4c4ed4a1f8242287a7dfcf6d1f7e314a7cacf6d18a63dac66183591f2a2bac7cf8fbf86ea33247b68c531ea20b143d386950cda332a7cfc0270fb93e567a88cc51eaa33247c2ca751ef70ae410c938724d119161238645220d3db634e8cc89ed716f47a885fe9ed30ae470a479983f24b1c385871d0f324a24326895489db4e2415284ec9eab29d41808bc69ea333240e285f90d2a332a70ac1f51c2939ce10081ff0069367e6d881a4991b01f484f80c5003a0512448c01d0d951c1644881cb1b3e3232117c22f0e09389602b80511b35376e7128e2b0a6e376a736c3d30bd61f64271840a8ccb0d6433287dc8363473c32d81b08aff15fc1e84e0da63a4e1440a4d678f9e359c2824dfba2b203aa0b4c41520f605a26e3c10d23d91f3e21a840f0f9d371619e82de9b470cf48f349d39d3a07921c0c9d30702368c1148e0d097e371a6d1cdfb097e37121c0c381046e08c47a846df82ce48d40ae8ec281ab4aac7368da30dbe03526d1ce6d1b46369a732ce651ed63db473980d31ed13a4e803903f045240ba732c1591d25372628185071529274e4e984bf1eaa39946e44e939f863a4c7df80d31f813d4e72390c30af24192798c14925ee00740188d409e3318c42764efd8bf20712770c0db225d11ce65f84729dbb0a94492827e877300741dc4ca7872e100a64fca4f02822a8220ec075083a01f2246c48d096d29c615090c293a738347f9444f85564b04861414f889e37ca033c14f178629c44e98c9d194e019c64f4e95843205047614d9194460264543493d927a063c1f18d909d170f5c1ea80c924c13a1e02d80611c45396e7988f1c95ef476c904868a95eb2bd4230846316252bd657a8af69c6b113c9244443a02a110c80e4e139e563c941ed8f269c07380c560423384662a3a6f9cf952491325664a8d9107b6063e0c78f9f031e3a2c77049d9992a1bec1ee8d908b5f02f46cd422b84563a1a1d7c9d91dba2832054c01f04020ebc05480bd25d10c6e2d781ff0b9d08e618d823886474b741cd90b486370c6c19142399be62ae2119c31916d1077e0ef8c14845708ac1944211846608447094235846a08e2717d0af0339386e69f81291429380e18c8ba89be70c645cd4dad9f0a28ca18ac31506320c745a1431594d20c5451a4bbd977a0c7418c8b44977b28dc18a8a6a847700145de826d1e3108e677e823b1b5108d611a82391b5908ce1088e02845f37cc119822f1be137ce11a822b0472381a6e6c1771721208e0bb91048fcf208c3f34d978d3a2d126bfc51510b535062ad83b7096d342e1cf8d0a839b07ec0e64d0b88ce4a6a654cca91b023a546774323864628da3f0c3591a164a3c3f0868c8ccb19946e14d23806642f2666c0d116ee2e3c3ea84810ede08742514cb98e8244ea65ac5bd2419329634b8e1a975f0b5c5d744a58742129263ec53309ed094e25e825297b30d642634bcd81f611d228fc5bd0a3d2d267a98d7e942f07b46f9490f86022d2247dc0c113ad1866077861891eb0cec47a484791f20a02289c5130a1d202e2bc89d68fbb) (ReplayFast.packedGroup 6 0x3eec03083b701f640640628015014a1f343b2878f0ad614ac0af84b911e50296007900b1f7606bc07c8e0901f6406421c83b701be03243148169202601cc3b4879108d215a42068533123501ce1db80c50e9a111436884b91eb6057c47940159c123eec0d7808301f6406421c83b701be031400590f70eca1d340b5846902be406c2068f0b0792015425983890769003e041806101f6406421c83b701be031414880f10eca1d646e081b71f4a3d6c08881448013000480a8061203a0edc07d901901ea402c7dd8009202e0224007901f0522190430c400fa02e0dfc7dd80f5201603cc704806101f6406480e83b70c4a00540079012802b10e401d87cf081e25b43b4876700de08dc3a2875b05160e9c3cd81b4801f405c7dd81af01ea402c0798e0901f640641db80c9018e003c804828b0fa2174431d916f0389003e02890171f7603d480580f31c1203ec80c800f002a09ec29040159c1208bc00a8fe4801f0dfc044806101f6406421c83b70192031406386b30e9203b489583c52022174425c84c30c763d6c3438615074900267dd81af01ea402c03080fb203210e41db80df00121acc35c86b70e921dac5cb807308d203c48048379081a206480f40099f7606bc07a900b00c203ec80c8439076e037c004846901e2103480f809f20120a2c5cb800f0e9a01ca04fc819072a1a82007c0f52016018406f80c9001e0dec363901321ea01440eb4073876e03ec80c80f5201603c480f843901be11a42068fbb035e03cc70480c9018a0f143df84b9098617447ad86a1201203a43c985690a662cb420140099f7603cc03080fb203210e41db80df0ed21d943a6800900163704007852b1f4a0f1425c91e2801303d480580c9051e0a441459011203e402430b8009080a1a1c1cb400981ea402c14590090522407c0798e0901f6406405284270dba404c1178072800340740008009202e0e3c04f8e0901f2402c148828b203e402440c86170aa2426a04fcfbb013e057c78540b783223e9204fcfbb00d6031405b400981f6406421c80c5013e1da43b386b70e8a1d6c35e8009201603d407c8ea51f763824208803d1e1602de0b5852b2036137c8ba400981f6406414782910516404480f9009016e3a9400485051bd214cc29b818d08663e9205bc0f31c12407c1db80fb203202dc809803b081e01cc1be81b5074e08dc3cd409f876e03ec80c80df08d210442078ea5202603d48058291013d000607d9019203a10e41db80011d4a03cc07a8e0920160f840788269203e405c05b87cf20250f86704805b1f7603ec80c843901be1d946e0816b0a563e948f2901a84d30edc07d901901be11a420684f7076e03ec80c80f1203e179c33090252681000607d9019203a10e41db80df0192020c0008f5b00ba06dc3ac86cf0eca1cfc234840d082a1044809901709ee14cc2b384b9237100060008fba813f02dc80f4009816e404a000c08301f6406480e8439076e031c1f084b908da1d04005805b0002002470480f92016423480b8411013e0ff4132826d04d2181c7f291c5201111b61db80fb2032037c3b284690822423480b43e1a03a06bc04180fb203210e41db80df07c21d6499787650a6611a4206841108d90f861db80fb11c623bc26f859a876f131407d9019076e406c1f0901507ce404c7dd91a902b23d6a2f5cf0b0216405a262c0fb20320edc80d83e720260f8480a80c920ea17ac05b868a88db13dc80b43b7876e03ec80c80c908da02dc0a185e70972135c47382d1203a03e407984c520163a947dd87eb0d761e3c2b5446d876e032480f86f308da404c83a85eb0d1511b6379901d01f6406421d80df07d2382407c80f320163a947dd8641082a1fac2c7846c8de703ec80c843b076e037c06480c512f64de426b9013202e0f441f48089081e00c470480f901e62b5c7dd900b1d4a3d6c3f5829100ba06ac37943b781f64064419901507b6259c80941d78712206420283b72012181c2e681d71fc91fae07190ff1fc9042e0c681911f4a042c3f54969a2ea3d6a07dc0fb1203031445e48fd8a56057c26d8c291e150f267048fbb0a56057c78591750972137c1e4901491e745d478548e79c12406441983e920ea404a45ecfbb1c1214ac0af90df1e152226966831a9077029c14347f9930e0484518478b93fe0f0c509401991120062342ced317510eb6999871921761cbc8df903923910c8e41d81339af6155c45e83ad064631240998d1701c236146bd86850e3242ec2a68ec91ad635641fb848324151a1645e8a15174620a460640e191e6038474643ad86460d646244323974622f450a8d7b0aae15342aa8d171ad634fc70d81770646441439987370ee21bac3c58fef0336104c8df4323974630341a5919111cd09d60908829039638ba139c2b924d207d434241339af604cc2fd419d8eea39aa099cba3117a285458c819d1b0a16ac13985570aaa345c0598e1b0132001409982dd0216428a139c54d1ad622f450a8c0d17462c64624817711fa22f40ce8d85120235646068ba306060eb20cecb191202356445e8a150a9a35ac5d18c0d12d223dc2ab85551a2e34fc70d809907ee0c8c55e926903ea1c7c38c87210e1a1d8485d86eb04ea09cc20d87f9033a0a2c15c86189203155c45e8a15181a2e8c2a68d6b1632345c04c90b102ee3b2462448fda4fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42e3538a29143a07ec528410383361bac38740fb861a28da079c4611a7103b67d992d51f6628fc1818a5881d3048c0908b2481cf2d3452240e39666086451e40df8af6391a052c0a50ca902de3c387332075029606f80e901da02dc51386310c7220b433980a4816f037c07685ab01d22ce40738b8f0cf24acc2ac809b136a2ccc0ff8a3d02ee333c071834b098e2e8460a80b681c703a459c82d901da038c5bb80e7171e12043e483370ac61ccc41687290d262e8205bcb33065602da076cccf0bea03a459c80e7171e038c5bb92b301da26d40bb80f30f0e4b3c2ab8b6681e7038c5bb87d70a2e0342078c3591f3d03a607480ed8ab24aca074cccf0caa038c5bb80e90a022e1476492b281d3039c0718ccc81cf153495940e38aaa4aca06fccb5173902de10c8000814b3e1c18b93711b1a4d6c27183a280df44c40374015a6de005204fca4306120c3418e8b1e813b2a545f28b6f06020b5404e8d31013e4904697409f96de027c57e8be5152a027494e8cb300e202944448223016e02fe87f841c814b2a545f28301014a34cc04e8d310abe27b40908e0d1a69029654a8be5013a4a746e78cb300e2029405b896721fe02f205bccf3196634d423884631c1d029654a8be5013a4a746e78cb300e216ac04f8afd0abe3bb44f6812f213e04846d5409da25202748949051016e15445b780a51a6616c454a8be505aa243c38c852f206218c43978289186902de6598d35152a44a45b78cf308e2118c2fc8d2f076610040fc8ffd21fe01c471b40a5952a44a45b78be526fe027204fcbe5013e34d45b78a95060249a40fa8f7b0e3e34c438685b111ba4b1a050c30d0001027e8948be516de34cc69a8a95060249a47bd871f1a621e847f3809d8bf234ba04dc5570fa501ce18882cb057608141a882c1065d01be16688e92335018651b869b1479016e3ed82e28097089433988aa808f0bc49d992c4807b08d477f8f1d046e36ba01dccd92281008e22587d8802b13dc27740138b920432008c54f212900060008fba801f042431540078a3a1d7a000c0071c12000403e400780d6057c0b5852b1e16406c08491a1001e01ac0b5901b002a40740af8f0b0a560424073901500263e940118007025e1274259854f2026231c01d837b025649ec0268ea503221aa426c8415202e10341b59018800f06fc0c680d7019640740d7810901ce18ac0a4806b118e404c8088fa508864054084805b0972135427080111d4a0134003888d03de2072011c06b1179004e0358db10a55003e0078ea500d605ac80d8015203a06bc0af8f0b0a56042407388bd222a36c496591a101ae3e9425c901508860644009862b118d004e008862b2025004680880370106016c00091770e961d3435e90f701360a3c13282cd2015003e32d865700d605ac80d8015203a06bc0af8f0b0a560424073805b0002013445e81bf03723e9496591a1001e02bc84e812d23a612cc46381c4801f110c80a84b9010a404406b804d011600040c6800703da00d41bc800f078a1d3487b828f0536402c80f827905924b5c12d400f9066231c216934c800f40540429009052a05e48f086cd002600443a68709049a0f141328833071a231a000cfbb000203140038f5b029a3c2c03d852a800f044c0a2400180023824007901b02da059c78580c521bd0006007901b00020edc07d901901be03140798ea51f7616440119013082a001c0c6819503223c2c7d2810b065a405c299843519721412003c0f31d4a03ec80c8023202610540039015001e406c7dd80f9201600041db8de90d861dac235901f02b2050c2748f5a8047001c80a800101920e1c736400781e63a940418fbb01f2402c007901b000203ec80c80df0182008c809804b000e103420890170712151496f93570a9214cc7d28191035200f40bd8101020622347ad84eb22ad00f621b80610b221b8c87586db0ed602fc37786fd056a074a003c0fb203210dc7dd80f31d4a003c80d8001076e031467187690ece1d343ad86bd007a3c2c0238007078a12e425f8968808f03cc7528fbb007a3c2c06f80c5013a01bc0c681910a660cb47d240239f7603cc75283b701f6406406f84150082338c3b487670e9a1d1435e88ad042a127c04e8f5b093a3c2c0c68046801f0004007901500463a94039809f202603ec80c841501f2402c1db80a1203e11ac3b386bd0fd5028603080fb203210dc20a80a11f7603e4805808301da1aec3f540a18d12404204fc96700e70054000406f81be031401e809d0df217aa011c00101e600567dd88fd1c11003e00080c909ae3c0c8ed4001800203ec80c901d0b1e3eea004c5cd0bfd000680e8001202a00247528fbb001e020c03080fb203210e41db80df019206bc011800b0d8e1d9400a90f508d238242068411082a03e480b90132016012c0eb4023801e03ec80c8439076e005470480f920160a3c1459011201201bc3b487670e9a1d6c35e8023202e0dfc208887f06d20fec2618fa50a663d6c19f818a804703ec80c80df018e185c03980e31fca07848e2802304ca0cfc05b80a080e7103420a88190712404a037c3b701f6406406f8469081a104404f9016802b01ac480400f80c203ec80c8439076e037c80f800f201603e47dd8e09002a405c1bf841108d201bc3b4876700e61d6c2874015a03e003c80580f91c12) (ReplayFast.packedGroup 6 0x2e6418e80970bea01dc39a80a9172a16c40b2866f0a5e18c411a84ed1ca20a2205bc30d0d2502a60d786951736025c2fa8dcf146e2cac10c80fb000201dc3b98681015215442af855b170e26b404e8a891dc502a651b8b5300e2025c2fa85ab035a2d8423890d3205a383c5448ee9213d01de0b2831d012e17d40d681850ab602742af89ad0aa22e1c3d6866d165609245c985ab0bf203c40548a37172a373c11a818916a619a410c81771ca202dc3b8824b03e617347d3823f1f5601dc2118dd90c360f7c31285dc847f1eb438083db07d21774320823e849716ac05e8399200210ac6ce8f59106d092604b85f5030a156c04e85510f4209241cf8b52849306b418e88770b8e21040f98b95206218c42da803b08523e6a0c2c0970bea1d843d08b61030a2e4c5a98de5168e0fd42da8b94830b06b418e80970bea03c451b85f9172a16ac3368b610ec221dc5a990d308e206142ae85531656373c04e888904320e6c8119213200242942e683f505be4b9c6ce8efb0cbe0e2c4a78f5909a23b3a0c2c47116c2434c5a981ad063a025c2fa80f10bf22e542d5866d0d561d843aa88770492153c04e88890736484c20f83f50126186c31286350c86170c15880c5050e080424c8497030a152c2bd8b7d09fa28aa124c9ad16a606b418e80f1146e19b45c3856105e2427c0388235031205dc6ee4097812e059634a8b9a812f05945c98249035a092c4448b61013a2cac18e85f9012e2e541118b5321a611c451b87a90e8e08641cd876f07ee408c8548b87214a17248538b7c8497092404e831d02ca2e4c5958551170e28dc24085f9012e2e543d485a30c4e19a445a87b30f9608d495882d3048a0d02124c2490ab62d82124c54f170e0fdc124409782ca2e4c59585f9012d09260b28b93165617e45ca8747146d025e04b8a3682cb32d45cd85a10b7a2d4c1248b6121a611c41ce88450f461d5c3b1824b013a0ecc5448e9707e6059414e424b96c2153c9888b86849315445c3855b265506b612481ad04960ca62d585fe863b365c5cc424b946e092c5a9429b924a0aac1b8424b958e2e6415c8249172a06b49598b9b063a0a6c40780bd2002092c3408b2b1b9e259c10c80711c0e38447b28f58849706b418e829b101e373c1258001061a2caa125c24904962e5218ec249172a06b410290d7126a077c18e8f6520fe2cac10c85cd06510c765638b99057209245ca8b2b21fe08640388e06853709240d6831d0536373c2ff431d84922e545958925234a08640388df085372b1c5cc82b904922e547f1824b84322caa124d2b317362d4c2fc8b99146e2b1c15c8b2b146e0c340388a37158e2e4c40782430dfe1e7464588bf05362d820d6d2b3173606b44c18b45158e2e6451b82b90bea092494f82fd16a601c42fc8b93101e247c4034249835a4acc5cd8ac7173228dc2fa82350b8226ca0d6c1ad158e2e6451b85f5172a168c124823506a61ed43cf931b165509269598b9b13062d1443b866d19a60d64063806f06e906b651b8b990bea4acc5cd8ac70c4a189c5ca86730bf21a345c985c1046a0d646cb40fb81f62caa04bd31d172902561fb8177265a474488381ad0e3e1c6439087b121761cbc375906f0a7e47240cd864b090a121c124824b012e0254305844721c10bc62d5802107623ba461180bd240a3a1406d840282673b6c34d8c05256e442c1808f7b02664a947298f6916920bc441643178cea217c184d3b30c790bc676d92b7254a394c16b85b305e20d2c3448c0506121c9c8638d53062e1c6439792e5169216c41444317a56e49a455c4309a56e4a9472982d70e361cc45da92e5066a35d45a482451f0d0bc695b85b31b023b6c9528e530ce61a343188b491ed22ae2172c3011c290b667709182859b2dd48814291857207d45ba9288849b07e42e3883505c9028610c80a0846b093414885f9166e30fc6218a5f046a0a4215acf2b0d023d02148c291187a309459b82b503f2297a15acb37056a1e8c3ba855b059302741cf8d7e856b171c1cf829b8ab6027214ac1f9057a090c72e86fe8523309461e8c2f166e2eb452f8269873a07e42cb890e849b0a446214235852209342e88235184909365d6830104320c846128071049a02740938515276a07cc9168301073202f47068c40849b19c41348523091247544b3824c846b30fc5d68c39046a0f0c28485d485231a54622428f93de305a11ac28f18722eb40a082351c8e46548618143184a3dcc1e18c3f0bf218c461e8c4126fe297a147c321046a2eb461c814106964abc86387270e561e743bf828f1872492461281431ee60f0c61f85f926ea1e1461e428f975a30e43358563210613ec26684c9184a192c1e18c3f0bf230f44aa8a5e84d312c403d8a5f184a01c413484890ce20932134cbad18724b2c7ee424d8ab630bc5d68a5f184a17e461f8c4308e2086423188df1c1d08d61818bac842b04bc0b041ef8d3231920ebd0650b39074e97690aa8373048450741b788ae47ca0dac325089e00020d7c5d10bfd0456292912d022a33020d4d2af06e9053e924814f0b3504563368575232206a43e28115006212a427741a989e23d2c2f3889682f32afc0bc85f4832b0f0c2ea418ba46e216c1cd833282f7286450283f713d105e61808c1082db16b42e74169a1ae438c449412d82ee0eb2088c35706e9)) (q (ReplayFast.packedGroup 6 0x39146e8815317da0b5412642a78a363914233846119f9038e238833305fa2e046ab8bf119f6353c03882d508c6146c1488e45017e2c12024c5d100920ccc2ff807101c6012419985d10abe157405f85590842222423882231c8a384410c80f317d9038e2ac90830ba2157c024833301c601c417e8471054e2b445808af50432146c26642a783ea0a9c10c918524d10a9e5f9869b17d902c628d83c88093038c2e886710aba0a9c25f81f50092157c05890c10ade12144a290df09e502c62ac85d10ce2237c2ff80b108de13d4279865f128a0e1c86b93b3017a060a058cdb1034a01d405883750f8a46ec03483c502c61c42058d12701ea02c20b3c1671b29012615385d10ce217fc2af865d0cb2157425285d1092612140b48049092212542ac83ed1c79121606c912707a631720b4c49509ca05148938c5c8093174433885ff0abe124424a865d0cb215742568049213e467c05e80d5223205a2024c5d10bfe01242e78967090a454a024c049009e367c06a44ad8ce212966e384ad0b9d0a9e84182a706de425c25242a78ba219c42ff855f0aba222474884cf054e16ac013865f27660b7c49a81131ba9133e24984951ce620ec01a42a78ba219c42ff855d0abe222411180bf054e13cc26781bf06e9133e86f81450226197c2e584c58e2201a4161c16305850a9e74885d10ce217fc2af855d1112160409e82a724b623a41ba44bf897e15742628115170513368168e45055603c2262c07121060bf428a81270abe15642388af5079112fe2e890830ce2157417e8ae9159a086426287190e4212fc3ba864b0ab22bb4288926a898b420c09385ff05fa441c56c855f0ab22b9c238818315da4a2c6e78511205912fe16a86690e4a1e5c92882fb0bb611f409b84e689773c4c0028f0f0dee3c32259d2ad0fe112969b9931913ad127e97c896a816336c486f81450162069224cc1090fbe0432243d08306de1c4448b91ed0f8a0352071c5d1089e038a037c36f00de031c3d340e38ab201dc2af855d15121a6c071848716cd125e48b91ec890f01b42388461205912166d880d488db0504235c3c30a1217647c492cb1e7911a67808f0707ce3c12223c219060200021f5cef31c160fac1f29020845b0f541eb80331fd5084610880011ff608b4715444585720092221c3a1192e129214dc21906020a6c000443983f20bd432693b4886b03443ea871b05d21a5419b4433a20e08d2216d11303a614e43284429a1fa0352118c71100d21b7c21481531ccd01a60348fcf046e08c477c43ff87fe05741a644298dbe4892213c5e722da4922151c2a314e1041e0838e2688471b540b8441d861a08643408000881f08645eb4405891215ba1fecdd500690fee7328fc511363dba1f6c07501a90f167db8de102ce3b921dac55b1bf647521d8c51b1fbd0bde5eb83b517fa2f2c1d882f6876b2f2c5eb85f9180611c45278bff08c60c6403883b5078a157424489bf02420f846dc927b0ade12a449a905b1c910f864b3807b23a90f26722807b05690f165e58a4f00e22fb46c5850920be030c72243b58ce219fc5f68509209d0bde1ce85c70f4a1c8c1e289bf076a0bda1e2c55f17ae157404e83a10b8e1e8c3ba82c917950ede2ae8528876b0c6452743b183f2293a1d6c69b00ed0e9e06480cf0c6600ea101c02b0036080a1d2d2bb08090e5e6d98f3707da3ce2133c129033b07e41748267033a1c821cac69b01390e362d58ed51f9a24d21c5c51b0a2a02721bfc7f90246049c4be412b91820e741cf89e302422d7a009c05524f604ac009927284931a6c0cbca57032e28941c4899302ca28f40c28ab7025e09d404c855b1519065e1c48993030a2adc0e58a3d049228f41c48993030a2adc0b2811d0d2e2b0452b88150e421bac0cb812f02ea0dfc52b866d0712264c0b28a3d030a2adc2ad83071546153c2918489155a15bc0bb84f714c206c41ac835f2186179c66943898aba0e220b2c38b0aba03ae0c2838d132605941c58a3d030a2adc4258a5706fe0e54291855b23aa2a3441482750e42024c04c86eb144a06bc0ba92d721460a4c2c182db11f203ac1434395947a061455b8307154505961c581650a9e2ab21c7c6811ee905961c58a6102ca15744c94165830a2adc51e8165143d0e2e0c2838b071b395c560438b830a2adc1c581cb0712264a1c5c06d153628f40938185156e143477a81650ea10e2652b8a3d1536061455b93130aa62ab20b2c16514ad0dfe536818520790df61808f7a822f045c6e2437991523b721b8c96721090dae652871486d330643e143518226052219bc0a5175106ee0dd8da2866b01ac766432f8a3614f2196c5151cfd0c7628a84ba8513015c585424b825212040bb882f113a4742124c30314ad08fe2aa812e830b15640c241af824249fa0c2ca570aaa059454d821d147a205439087750a9a2ab48648515015105961818a3c81f7412c07d904b0152142454a8a8308c21a5c54e84b90a5229240a0866d1d5e11c47c740fb952a2924183855f130d02a60548b5481e346941ba40a98ab22d544c28a810a9a29dc11e80a910e229cc0918a651502420c27d929f145a1ef452d40a9838a26145408a2d148a17e44148a7d0e322a042a68a770ef21c9433482d505fa045419984830282431c92882fb0696174c7238563099d025e289809c80ef) (ReplayFast.packedGroup 6 0x12cc047816703da07c43d34167a10619c42ff846f0b9e0dbc25992e920024d141fe408f8bfe007c00e92e905be0e3458484f081170a1c037811d0116023c118807d213e031c00f908f04b5023e256867100de022c0b38db1011e00bc00e8031022649dc19489ca82cf04740ae826b005e0074018849505a2096c130909f1332213c06d871107a6197c19c85ab07ca0f7446088bb1e7d022e037811d0ce2022c6d8815302ba09ac08e8671003a427c38882d102ce2662168c4950062007424291d484d70514062807d0989057632e811327660e1c9174153868e035e358834481170474338808b13323a8c0a9826a811712248ea84f5127e13ca037c11d044e36dc11188a9044a249400f802f0066031c06b80db213e01bc0a283791002169c4cc404f889e013a037c2810159013e07186710092057402784bf05a201bc04584cd245e13d40898430899b43e424a84ad0ce212fc06a408b80de19c425f82d100d2022c917865900d203d42ff8e310b9d022e07a808b0ce2007424a80ad09de0b14584406f8bfe420c33884bf05a21334267836f00de0b1414284d126e6129226cc38b1c8113460178dd502260c7c6d885ab103901be8418671097e0b44266836f0966449c252831f0b5601ba267d08306de12cc33884bf194617fc2e5831f1ce6449c252431f892a0c7a266c671097e0b4403484cf09e213bc32e84cc899f19c425f85ff099e46ec8c780d4899f19c42e58ca31d22428473944cd8ce210c424a84ad8f8a0dd2218d22f22d6245a1fdc5cd22e10b468d2896700ea01f484f90ff21fa031400e814507f608a4153cee51e0e05660ac8ec0809f038c3388049021e12b4027410fa4f604bc1e9894509123872027c04901c6043c33891d501aa1394274804f21060a9c25d84991b620b442a58431005e00c4089865f0bfe172c2d7806906de23c2218c14501b201e4218859b0ac10a9e266814501b20f4c1538390899b00c48dd83d3226201a225dc0c5019244440a24499803a00841c3d0670289013e84184e509d219c4027836f1c8d013e034837503ca013c3e28209022645aa087c67120ea0e1c06780d908ae043c24c84a5828a035224cc49509e6044c47288ba821f169402a810e82bb038c338804902ba12ec1c384a509323e5a252c967094912ee4b386710999057607186710092057425d84cd894a12fe202812e8977469403a807b21fe43f47848005097609b477c415d82ba12b603e909f019227c20aec2d1095a46741e9894501b2057409790df267d05767868dab1e2a3c4c7888f1702ba16247618d671b6214dc76c44ada4f612966d58f1502d63b9a245c3d51ffe254a242c65f0b923502098d0fd096e03142458c9481c70ccc071804900e204c421f8219090a259c03e8e8b231643f406382251f26058c0a98f46890b04742428223005e127e0a480d4890b38440b18de2887f2c9c09089bc82630ccc03880e30092420c098843f090a49ec1ea85a50446127c10c89bd17da146c0e58dee893f04bc19983eb0cfe156c009448580e236ec28d867f17da08646d591a301a910fe19991a512ce01d403e807b21fe3a2c8c590fd018e08941fd8183043208a45f6851b1e0d060e7898f1507ce3c32098c3330092060c09889a883070ccc03880e30092420c17e8183137a086416a93b503ea266c05f823f07ff36ec28a855513d5060e19981318262259c03a807d00f6427c74590fd018a00749b28c9482630ccc03880e3009215540978dbb0a2a2f8410c844f1b55038e199804921060bf44fe8b8117e220a409087210d5a038c07f85551a9d03fe0e5897081c72e044fe88290e421dd409083331a3e1454986818b1a92154467d404981c601242af848501fe00743388dd50bc2427c08680d481ff121409886710bf215741d99083094a0dbc256811501fe08140c18553093e0ffc03a807b1f6903fe252811508e2121484190970aba02fc07f92fd01a903fe1b7843f01fd12b684184a506de04c42fc855d0766071408a8471095a01d403d80bf03062e92256c1e9167e17bc1148e18894b1574078855909490ffe23880d52472068c1ff44a588e217e41d981c503d2179c86144859b62121433881690d95124e03881c4890b17e42ae83b30cb2196c2f08ecb0ab206942388075088707a40e244019c0a37fc3208df487ff0e2c1ff875d193905a60898eaa826304c40b480d500ea03c484f81a50aa6007429792c882d319c42d8811508e210040b4865f0aa6044c1e4922e880317e42ae80bf0aa622841e4c5b10bce13dc30d41318ce215742d8810d0262007c29782df1c650a9e893811080930124153908305fa157c2ae83c900da302c69e8d150a2a4c221e4c04901c615742af82a7022a1a6c1e443f388ce18221e4d08305fa342466d8471013a118c038812707160f22126c4430c9e0932153c2a717422d5c038855d16e614542af8b6308c60e6c1f987530ede20dc2a98b8a854f17e4153806d173a01c42af855d07662ddc26985151c72469403a90ff017e3ad456442a78ab20eb20abc2d50521038e2af85590092420c07185f908020ccc038820508e20ccc2a9855d08420a9c03a80f100fa01ec84f8157197e00744168e3c854f0a9c70090e900ed10062388333017e157421083b300e20a9c2008e38878b01c41538d5100ee353467c839d08c6))) (q (q (ReplayFast.packedGroup 6 0x1ac4be80a9234a01f403d909f21fe0f8406380c5003e0074518837f21da051428a831d000a0a9c0c18f231e7207541cf803e80130124004866f0bf2022c009802300a246944b3807500fa01ec84f90ff07c243f4062801f003a0514843811500ee2a240588375050e197c16f833b022e3a8c37d89968163124424781c50df6269c68589b480a30454058866f0bf201dc028891701fe179c2f781c50a360ed409e40ffa45e197424483fb038a03fc0f44051816219bc2fc80510cb2196c2f085df0bc648bc1688a89027b121c8d7405180ee02c433785f900a20714038851b1b760c7c9178489043a119c72280ff9a361292028c07701620f3c2f780d509d20144038851b0e22392c5c68def0b1e3912028c0b10cde03542728db100ee0f342fc806d134a072c0288a89109e3bd2028c55b23aa350423892bf00a2063a058c66f0bf204bc20287c1079e17bc11f81c500ee01c428d871101fe2e344da84671c89008e2fc81c5135e01c401180b1025e03fc28d855500ed03fe0978def01d315540e58076816317e401181c500e203a40588dba81d3146c28a80770aaa2dc2011c1c5234a259c03e807b213e43fc1f090fd018e007c4608b7108d243b428a818304523c8a009c08b001217e40248013038a02c401191a512ce01f403d909f21fe43f4063801f08d243b40c182291e463c7c1f38f20804719bc2fc81c5079a008c84380e9091213cc06a827d00e24d7402a804d0aaa156c7bb8471069a34446838b651ef103a605885f9038a04bc0388dbb022a0e2a011c0b101d204bc0118557210602c4074812f004617e417e812f038a04f407f918f122e0ee40b487e70bc6076403440ff825e07142a890ad01fe12540a28d1b0a7639042c585911e8504f609781c50bc213a40b48551028a346c26c80ff813a2ff46af838b2619008e2fc81c50766008c2388397189e2d940388db8804719bc1e685f9004613a48c78573063e1f9c48b84750bc603f403440238b364d340a284950226008c84440e98cde17e41c9855b23aa4d1c36540b18cde17e408e88c10ab647541f093470d960352009d083001219bc04585f900920bf40fc80b1002603a409780ff109e023c16a8291133202fc09e891702ae0e7c09080d51b621f141ba82b104ee0b340a989c482af0124004808b01fe19bc2fc90830162004c07482fd011e0b540fc8f7c827b420c0fc82fd011e0b541488999017e38040fc81631bc103fe8418049001219bc2fc808b0162004c074812f03f203fc03e909f21fe031400e8f071dca05140ac40ff809200240458013210619bc0fc80b10bf203a409783cd1b5236ec9328db301fe1f940e240ffa10619bc2fc80b1002603a409781f905fa3a6437f82430bce18fc6df40e983f20bf41f080e9023a10143e08e990bce1bfc12182b10ab61554238840081d312241e6855b23aa15546a08399268e11c402b85c7245e37fc3d285e70e0638143208242802702c40fc90830cde0f342fc806d01d212241f08013023a156c8ea854f0aaa3504028934708e2015c6c9922f1c0237fc27b8dfd0242146c20889e4802701b40fc82fd1d321b542ad855500260e744f380ff1a19004e1f0813d0f82004c6fc413d876a36a2074c1f9025e087407484d3076636cc87f8f0081d3420c17e806d043a07e4074925913e903a684182fd03f23a6436a80ff05d21c843ba8557059102c62fc849281170ccc03880b102ce07e409e8009066617e4024908305fa022c10280e912ce43f42348157024227fa0abc43f05aa09a41488af30ab62662074c1f901d236a4047821d02ae2662045c13d001217e484182fd017e022c074cf3101d1022e84180090cde02fc0b3813d01620ccc2fc804905fa06a404589eb024e0ffa0d4c333024236ec17a84390a2a16841078f191a41059e09e80b100120ccc2fc804921060bf44fd8bef1aaa01c4090882905aa1c8414886ad160603fc6a68555017e347428a8dba827b420c024812f001201ec96585f905fa03a2058c0090bf2012484182fd01624b2c097807b01d30ccc2aa855b08e20f12058c0e900120ccc03885f916fe02c45b58515073e36ec4b38f38816303a4199908300e20bf4058413192ce0352058c3330ab61554238807705de02c2074c04913520ccc08e812316d603a44b3807500fa030c09840e9801217e408e80491352048c5b580e39e620352056d2af232a391a045c9a913f226f44f5884313f501be0a481a9003a4eb2027cdb10c5e13c2004c04901c619c4027811d00de022c87f800923aa0f2c427808f043238641f5844b233a0e4486b813d1a45023e07489bb024e268a045c6712106022c04780ad06de03d416285ff1c6202f43d3415d82260b42056c06f011601d4056408f811601d4037808f015b0b0c388408f80ea03d4056801d011e449c0a2408f823a0352045c11d0116469406a808f2106022c1b786711b6205741a283430cba044c91784bb240d0576045808f0ce205742ff91a5023a19c48939131028a00c424a82d107a6213c32f85c903d203f403c408fa106022c1b7806f0ce217fc142808f02ce07c444881ec83e319c401786ca83db420c33885ff06de12cc97485af0b5640049a2831f0069059e6d882550686197432d8113245e173c24c8866811f420c33885ff058a0dbc21e90830ce20a1416282c706de) (ReplayFast.packedGroup 6 0x462c08585650cda4a3c4d581890df5042e7a28f91029a3f82075c0090972393c06a40698aae01a2074c12f01a901a6034855f00c6156c00b80090972108407480eb01fe0414783808f0796213c1e18219200608b47f4410583ea26647918237045236ec6c78f1481ff17e407d82eb0d4e0c1c91d40fb9e0e3fd44cc82b9043903ae0318069001212e48d2912701d503a600484b9237643fc24f406980c601a487f80090972420c33f80e90b96035497b83510cbd03ae0a580d481d3018c03490ff001212e448b849e80d302fc2a8855f00c6156c00484b900d2465406a406f802e00241ba8381036e23a2034d08300d217e433f806e81630a94492828080df005c00484b921063abc7238eb1089e0dbc1c04069802e002425c908300d219b4757928f1c8e40c4924836f089e18cc023838080d3005c84182fd1c8e49241b7844900de01a2056c5030a0e0272037c8c1011e44340fc937c80c7156c01fc55f025d00de063911c80470b54335856c8033050419a8dd2802f002401b8019210602b408e801700120bf401f8f3500460b541838815154a1c64241872500c64b8c8634023828228d403b81cb215617cc0b74019802e006401180b10ab601ba058c019002e002405880090032005c514812101d229442ad8a4701520e740988f3881d312e42fc8a530152122c79740b182823b4409080e91e9d005e011803f131a00244bf8017023a25f4056898b0906159403140ad8a9e006201fc5550031005e841802312fa25fc16a80090032153c4c5803f024a047c00b85551319005e0a0866b0fde1fb425c82fd215610b40e98781070a1abc86382fb052e077400b90dd043617442e985d5015100fe2a7898b12fe050425c8ed1232a15547a28565131900660118009097204bc1bf80191b9200fc4bf897d131a261c0a08ddf1da2158c727403f803200246e4802306fe04bc01f805b0162293a02dc3070d06027201fc0b100ed0066011837f025e002425c803f003228a44be8141015900662ab9083001212e4011803f01d60dfc09782fd12b6412c3b68725003225fc4c0814105aa431c768834b01fd006600490830972008c01f80eb12b61ddc391837f025e0bf440a924b00b6291c169806f07da001404c8a1d0cda0d64851928f06820a4c0de88fb003101be00484b9029201bc3a140eb86fe04bc4c38ead015b3b440a4814b0e8600740628557015d00fe01b80088047002401180378a1202a2011c55d006e17e42af8009007e008c5148a3b1462050425c80a9073617641e190551f1242940a440238046420c0568a5d00120bf42ac80fa815b02b41ac800909720dd407580ffa3c60d441a140eba34a0412056c0370bf2008c54c800909723ab40564023a106002401b85f909720bf4093924b05aa294c01180ad88d602a203fc6670cd6294a01fc0370bf2157c00484b9145e291c5458a83024e11b4054403781d6420c2af803700120bf42ae8a2f05aa492c5414037801212e40568023031a420c1b2807f06de03fc01b8f57021601d401f403786ca420c011836f006e43cc01f403784ca3dbc0c680c7014639ec0858f5712be3d8c1468713008200dc7c189671ba5042e73d8f6f03e6436c82e827e81ff008c841807f06de3dbc0cb818d06ca081407f8f57021603dc73d909321b60a2c7b182a51ecd042e011819701fe01fc84b855f0ab2307c23b844d1c6901fe0cb80230abe0dd403f913101fe156490a40ff840a3d5c2ac8f8f08ca203a03fc37500460b1c03f8a39007e44842ae8ed1024e2a5a03fc375058e03ac0118009007e01d403f8e7b0aba3e0c2a985590742104c54981d3013900fe06a80230abe157486083bb007d03ae1248559149d008e2ac8023001100fe1ec8f82804712e41248c9e802708147688f070282042a004c03f0abe00fc2ab8009002628cc0118a91131204bc0758aa0807f002484180131466008c5488a4b05fa00fc54240eb824e1444058c1cb1de900fe16a8333024e0e6c28a922c8047002400981970d36155455040138012004c011803f0ab6065c0588115072902c684180a9007e156c1bf82fd0aae154428a819701264c3470f40938d362a92045c69b0aae0272028c3b90d95013e2ad812e807f092401f4049821e12fa01fc1152106012433880a90bf200fc17e809d131a0bdc2388fb907c2048440a82d50e3e1c643b0872f0a9e2a94027839923aa043c0f4404f950e20fc20f84172622024c6c883f5156a19948b78235048a42e2024c03f21060bf408a809d131a0bdc5438ab10242205438f87a10ec2065c05485ff073a379443c83f50b6a2ad201fc115131a293c54388290e421dd4054839b1afd008e00980090046420c01f82fd0ab2293c16a8553154a120440880a8807f15742ac809c8047002412440138012004c2ac80608027004c0cb823f0759004e84180a912fa0bf4009802314620dfc28a82b5007e03ac233855700ed00fe0548a2f08c603aa011c0a90ab61554517807708c2072c1d84013802600fc1bf401380261b84054897d0ce2008c02780491462145437d4049891248bc0ae84f48047117c1cc80a9077e41dc2fc8a39004628c401fc55b0aaa11c2011c5150b7e1d4c1f740138152004c8ea8a3106fe14546dd8f39073e0fa41ef8a391e823cf42fc844b00f212ec214401380f6059487e896700ea)) (q (ReplayFast.packedGroup 6 0x15644bf4047806a25fc52780350d360e2201dca29006b0bf404f8613013e00d407682fd21060c3433e831910ba0ddc1b9804702c24abc5a685230075011e18680e705fa027c01a8377008e36d407e82fd013e03b41bb830d06e60a8418c885d089a4922023c07105fa0dcc88a830d06323b14023855900ed011e2338b3280770a8417e81611b6206fc26a84df034a051414f855f02fa03d4852822b195e037201ac30d063203b417e809f2106268c01a8161169a01c401d85230a4a023c03b81cb1b4d00ee9578372806b03b417e9083096204ba015c43300ed008e0188ca1005600ec1848031074e156c2a784030b6a008c1788600804700ac01d8309074e153c2ad84030b6a00c40118c230bf5008e011802b0036156c2a78019074e00ec0188403006a16d402384890d121f8c0898316808f16d48e385fa804700c473a401b8036008a01dc55b0aba00ac01884890076011c0f391b0808f00ac6de87dc807700ac2a7803b04b219d48e781b1068a13dc47a8a788077096482b80d7239d005612c867510921f742db83610d1241a400a81b0805700ac018c523006100ce6bc8219180500c6023930e805700ac2aa895900560c441958377058e00ec66e8602805715742aa855b08e2122433a8ca10ab600c42a784090056007c00e82df1662155402680ed065632a47d8904d1e5600cc0bd404da36219d482980210036007c02a8053009a16bc13f85bb058e179401d4031a5463282015c32b1942156c2aa867509124a7c2a78189081232a4238837701da4eb47d8904d005600c475940338242373459d402b88e232a47e5401980660062011c02b2762008a00cc5b904ae0062020c2e1066d00c60c8817a8047082473440198c3a20e4310401785c201da009c8c1133207dc1bf4009801212e401185f90026245c0a490ff0081004e00c80090972004c0238023009e00c402b909f00fa007401080c50192005c0788553034a02fc0dd849b080638f42f28eba802f008c02b91a5001212e48c580310032004c02384210bf2005c02d80ff00c603ea02dc0bf00af002425c80230cde3abc020c01901a900c600c8009097201d424f80470026002425c802300ea013c23885f9076600c402b4019808e04bc0d18019008e008c2fc80090972004c03d804f08e20ecc03384428033011c01185f9092e01ec00484b92596013c00984710766108400b83350032368471c8bd51785008e011807b001212e401180c321fa259c2278013008e02b48c58075009e005c02d8069000a3b447a08f151e723cf40f58083027e050409d80e5082a010421b837b17b6084c10b90e080b7008c00980090972016c33680750aa6069465f81bd20fa4ca456e801d1749016e011866d00ea4a3c72391651749008e0238013009e005c004908305fa19fc2ff80d300b602744ad81270eda1c940378bcb0046336a037c4b901d24304998806e80b7420c0048017009e004c023867f01a612e4210847101b21a6c036805b1fba17548f183510d921e2c8a9919e81b3002400b804f0026011c23884b9084203645e792f518150366027804700121a6c0368be717ba03cc27f40d389721084238807701a6038c06c8b2116462ccc23384fe81c72d5c5d083f325e5036625c869b032a01b2069cb2516e62d7c5bb8141043211947c791a3205902be16287a6808f15740234057838a109c0f44047808e43fc023804f015e015c2e69162815f011c841867f015e172c069810d2245034e00484b9096e4bdc06a40af801212e402387c101c501be2fc83d51d7d019e2f7822c808f019c00b80090972420c3368e4724924a3c757836f0892011c1c089672106019c723836f001212e43368eaf002e4924224928f008e0e0403a854f03120a1c1c0807500f612dc32c85cf038a276417585091d263d5c2619002808f06dc2f3804680cf004c02780090972153c613806f00ce113c2f7804b21da3bf4255801f08e6427c0f4406f8026153c00484b9197e420c87980090972465436080d480cf420c00484b90026153c65f866d232a019c84787f100fa01ba033d08306de12cc0578033004249ec033848c815f004c2a7866d2106002425c8cbf06de430c8c3804f26520d9c98c8c27015e16948908313096a3b7c2fc843d0b5d02be00484b90026153c841836f009e4ca41b39319197e019c25b86590b9e01f476f4067801212e48ca8130802715542ac804f001212e4009814b232a031406c84750b35004e027800900ce17e41d98013109e023c0958509131d004e03385f9025e071400b80090a1203a405f801280cf013c00b80090972034c061908d07ae08b47ff83d51f32032401080af025e12e403380e91fba023a069c12f002e002406983cb01d614240748ed100ea43fc8d2814111622cbc143810481d72d5c65b8683179d03a603885091b75034e06990fd01d1034e09783ed025e04c4069812f21fe0352069c12f01aa1534097804f002e002403e909f234a02fc2cd80c7003e00841ba82251eee0d6423d80691d2a08ec7778ace80d3023c1e5821902823d8c7af8f5d1cde034c7b040638d4e0504034800500263b1c281826d1589013e2ab806320f2013c031800909720dc422985510b09018e00484b9009e465403180d4809f15440274069933207dc460404f8abe013c004806900ee141c25c80eb00ea) (ReplayFast.packedGroup 6 0x1be034805580aa250a034c0850112020c3c14063809a000c031405b80b61ffa026c555000a006400180850112021c02686e70dd21b9438e87b121761cbc03491bf0a7e150443585630c96120c4cf9249123222dc31285250aae0054308892680d300640018047101a2344439891d02523bdc44c404d8032000c042808300d201344068873128e2472034c003008e021404187ff10c2251c466404d80060214041804d03920662026c7f3100a01343fb40678d3a205a01dc483039209ba00cc019008e15347a688608033011c042808300ce01a400c854f119a251c09486e70e3a2054180882a80331a7c03480670a66011c0428083007601bc39086eb0032066a037c0191ded01a62a6889f008e1a7c443406780061534031c8130006011c34f87fe80b71a7c40940198a9a048403b40038006001602388db0d3a25da001c0470ab200142a98019000a000c34f80850112215444f80770aba02748df87870e3a49a441e404d810a02248df8fa11cc1006634f8942801b049c04e400591ae1a6c46940038112020c04380030aa6001400680191d5233947239249266a4b240dd802f02321f8c1314019a57600342a9800300321bd4336855f1c8e06ec6534019801a00142a98383249100360028553000602140418087001a06f40e18ce51d020e0c861400d8aa60014001855f001a114c9758f7706121612006c66d19ca1cb48f38547005e197c00c85850062003200cc0830112021c75480db08b6115c2c6804d11ed00162af85530006001433692bb257a329c12c8019067a1bd202bc09d024e01da00cc2af004e41843308d230cf500160018083003200142a98089010e3aa4672833f02fe022404193291c8e3a6c0448083029a058c73b84db1d71006600c8003033e3392026ceb704423a9a00cc55300064aec20382af0032009c8da40038aa6000c2ae800d810a02240068943051e027403b91bf217e267a006c04d001a015634f88d0801b0214044800d237d013634f88cc801b003434f8860801b1e3439c899f0d3e22ca001c1a10146029c0558265016a003400180b901020214044808700aa154c95e8fad04f609e40268fa30bf23ebc2de82271f5208a40fe86f1057d01360d085531912020405380a300aa02ac2ae804c80ab473c12c82dd068a0d840eb404d810a022404392bd1f5a3e7413c8faf06da232c46888cd077a2352023c0470ab2011c026800909f6015402b87f3024615344b2887280af002429284fb0aae015c2a680850106049c4b2818b101a1ddc376894680af021404188031216403c4a34055808e01340048527010a020c43588052162223a027c03505c5013602680470aaa24c42a6881b010a0224041894b237e1e343768947110101362ac8047808e0154026894b1102015c4988055008e013444080830aba206c13a88ae809b013c02d894d006a022404280630a7e150432786470c9611f483680090106019c294855d009a2022033c5630012022404385230ce24a3c8a08e47116e1894447834b133e14d439a87270f620be43088137124e13e4424863106120f4a031c009010a022404187870f121e343be87610dda06bc03188f700d2019c291880511c2157c4848461083501a604484830aca074c36b888a80c701a400488e100c6148c199406980120224041806300ce148c402855f1212118420c839d0bf2248a033c9190aba2022031c009011212e40e985290aba1fda02dc00909f6259402b81230fe6016c2af886880b7002427d8089010a3f4c1cd886480af022404292d9237d013e00484fb010621cc02b89330a46247447581271132013c13a890d0abe2032027c0890106013a02bc87300ae247444c83070aba203202bc95b0eee1c8c983889880ab011c4ae894300aa24e4241800909f60214044854100ee1e3439c899f046a227c336928f0ac6128202ac00909f6148c03b809d024e2592027c4610736129c9698418809b09d444a4047810a020c023804d1102013c462899f0e6e1bac02a881b128e153c49840559102013c462899f0e6a1d842af8913238225da027cadf1282013c2a9881a809f220404280830a9e24c40949203128d01364a68553009a153c3fb8805009e1fec98390cb133d013e3368359251e037c2b18ddf101101362a78085010604840cd86e70ee21c7400484fb006a2054171864f0946223a023c085010601dc2a988132162227a01dc8d10a9a234a01ac035049200ec18180ed006a0bf403b886d1466420c0a0866b09f6149c0548a3108fe013451d85f91472011c3bd84c90ac6013c3b987a110fa4dd42fa404f80760c0c01a80ed00ee0bf48418527146202a40268a3b0bf228e44368dac808f00ec181803505fa03b40268a3b0bf228e403b90830a4e28c427d886d14661dbc8eb88ed008d013617e803b060603b403b886d006a28cc8418527146211fc05484fb0cd605041e184cb0ef61dbc47692dd008f25f42af8a2e807700d40cb8e1f006a00ec07380ed05fa420c2938a4910da19f45298a4b0bf211fc52892451b0e295201dc0ed0076013c02a403b809a011c07685d1007600d417e80e700aa21b484184fb14821f6c5248a4b0c1a01fc1e188ed08fe07cc3b9876d0eaa1de435284cb0b46167c0ad8a5514a224841f84055806a3cd2027c2fd10e1013601d8a4305fa4a7a023c035008e)))) (q (q (q (ReplayFast.packedGroup 6 0x3c463b8c510116318c2318f4918f203dc6398bb71682299c227821906fa111c570868114f6156403282d9269a00546368eb1078602ec2bb8bcd06721fa41f540bb8cda49240a783c10176420200ac54d232215d42ca8015229d01966608f4918f203dc6398c5118da3ac4032408b811631da07bd39f18ee0e5463b85f918e200d45db8b4105aa299c07b8ae126461e644b18c7481ef17e45338c7104a631d45a0937f176d03c66388035176e2d0423c8a66817703dc6e140a780a64a12040c08118de409a04ad0d72376126a01dd0ff12ce173a008c5a90b9e19cc8d680a700761a34345836f012a12d4255855502c200449bd409585da42948c78160807719cc2d480a70072173c8d681890bf218e431885e7169636d405d825f0076025417680f11392286c50c8995134203ce01a8f68812b16a42e791ad056217e425a80f1012902ee31885a90b9e012c6cd85e509564b32053c6730b52474c17685cf084a16d42ab82b10bf218e405d80ff06de1a3c25980f3050a0b1c58480a6817719cc2d491d305da173c21591ad031217e407880bb036e46e4346868b09d20dbc0b040f18ce603c407d836f0bd103fe8d680ed0a6240ac60740fb927a064c05440f39062025604a89a081e324f411e84dc812b26dc4e48a1913860b944ca404b812a012c30140959cd2196c2e786570cba002434081b3095e0dcc1ae8095085e1094143828511f23bec8294095a14a4b3416f404b8bf2196c2e7809500964a8c50b404b8cb6173c04a865d0c72012c07886370bf239a414082c7167903c6734865b0cae1a342fb868b0e760d7422b8846812b195c2da863109da150c42484251235000e00180948017000c00540e980061a8a073c0030eb1039672a823481c74afc95040e1846a1a5c72940df874207e401a824c81b71cbc85d817711724722058c8a9016103660948ae305cd035e18d80bd252d034e0fa844481731a0435a40a7a0e63a74131409f8d3a022203fc07f016a018c04f808881270164482407f816a0c5498783250a4e17e4227807f01563ac427d866d1d5e029c04980d2814f28d40538b28816b018c0558009022a13ec05a8b8916f617e451a8b8b07862ca422785d5014102d60048527022a018c05c8d27024e018c6a38035001213ec0558aa700e22fdc16a8141016902e601a8009015617e475880b901a72f8c5268bf917d6049c03883c30d023c9c03d8e22817302ac758803509f619b4757844f01261a0403f409385aa19ac0a08093024e11fc85b86d50ef605c4265807107862aa2049ca931a5208641e18f5e811302ac5c7803517f60b5404480930012061408a84fb0a4e01c46a58d2b0282049c05ad0b70845024e5fd8b8f261e14942938d4b0d0634aa044cd63016a358c5fd8b8f001202246a58529060e15745014089955a00245c78bfb05aa00c4695808918761a0494f4089806a2e3c0558979017e280c1cd855f1a05018e0318093171e02e405580891a5614542e281f9032d02fe28a8d6c81730bfc5fd40938d3a018e04480ab00c62e3c6958c8500122fec27d819703f20c042e2406380c629a40448a93149a02ac34d839f011216f45528035001219b408a8eaf0aae0ecc6418141153d018e05580890b7a19b40318b6d168600d41cf869b00122ca403b81151d5e155c5bd83b3190d018e2de80ab00c607e40498035015607e400484fb0b89024e5219258811302e404980890012149c1d640898126022405c409381a602fc05c88710125034e06b8324817f155405580b9006a01c414a81f90b7a19b40188eaf017e31fc1928c7b1772119c06c814121fe372a05fc66d00623abc0558071006a034c06b855d01b243fc3e080bf02a103667fc90fd1bed035e340800881a702ac2ad8706817f156c23840b9817200d42918d4b0a4e358c5fd86c5028202fc23882f3071d02fe5c78d63060e157c50140b9801232142aa869f1ac502ae055806c816b1a7c64240178d2e1f5438d8016815b0c145fd405586b2015407040ab814623fa053c0a11715028e34e8c5500121a045e480a9038a17e4668844f0141027e34e8c8081131a745a140878d3631fa042c1cb1dd5020e4e1899513420df450d401780ee0c8400b4041975e0102040c697035901fe6a48beb153e111c5bd406f8cda410a034cbb116760c04531406783a20272031cbe3072a32c469382690aae33c202dc54d1ae901561ac866504b225d483080a3068a06f4832404d8656111a023cb69136e0264565403b8bea2da44db8b911676316456540059d06228c8ad4003800a00ec4a4887b00061a5c4ab85550ab224a403488168077000c2a680050d2e255a002c6950007011c01d8003000a048443040058076011c00180850106235c0818047007620ac00288530106021c15c8270807700ec002869d10ad00ee00181c90006021404181990dce1c7401d8825000620a440f403b8106021c15b804d007609c2026c1c9000500ee001870f0dd602140418198803307d40cb4003808e000c03387fe800b000c023804d00b6013400c804700aa011c026800500c600c404280830076234c46785650906072c453403b809a00140318031010a0224041869f007624e2031c04d0032000c02380850112020c031887310c21fcc03b886b0902073c1374063809a0064023808300c601bc04e8275111d) (ReplayFast.packedGroup 6 0x27e2ac80350a4e027a055c0a3002e003405380350a4a149c07e80f9018a02e48528559028e00d404f40a3801a029c07a80fd01f2032406286bf0ab215d4142855701563ac48dc80a28157005c2aa855703d242943e3814701a9029e00682a3014e002416740a7801a19b429380170aae164c2cc9249014e397c22c807d006a3b8405c829318ae4b3471240a79cd20a8c336894f223e0372006c287001a0202051c0170882153433681e90b36179c1e485e10bde15d486183a30e76197a006c5550ab2155c2cc800d006a005c29280450cda2bdc05c91b7214a0314051400d8b3214942ac8557008a15542a684410bf20ecc00640a3828e027e34081a6801b00d400b866d017200341af857e801b005c01a80b91d62027c34085ef045e003204fc5e70bfe02f431d409581d21d2a044c54d00090206004930e80c71544002c005013e02040448c7e800b00d405580a7081a001400484fb002e018c29180b508c211c404a85bd073a02fa04ac0a7002e02541cd80a3000a002427d80b1146a02b451040b18162030c5c740b1814e005c04a839b016a001400484fb10b61dcc3aa832e812b028c002800900c6148c00b8be316da2bec69582d5012a2a4a051c0050012018c29180a7002e03041cd8be316da349c2fc8a930162028c69440c1816a001400480630a46029c20680c1111217e41118249000a00242fc80c317f62e3c0518d6881871a6c05a40c1814e10340558471002e02d423080050012018c29184fb017f0ecc14e40b58156001400480630a46029c27d801717ea01dc984809c80c702ac0318005076e0022056c017024e02fc0ed82d51ce1029e05380ab816a0012053c0630abe340c34d8d0081030204002409f813e0016053869923f60014053c0630ab24b6a044c55900c5021e231801680ff0e7c00b406380c601fc603869900c647e203fc07f00c64c3a03fc0870a4a01fa043c0a7010e02246b740878d3a018c04340a780c64a1a052cdaf0186259c87e8e12812b01c41484063812a018c05280a71a0a02ac5028aaf015a0cb469640ad812a029403185551ac9029e04a8063014a155c6b240a58d2a025603180051add018e05a80810012018c5fa8d5f154a17e404a8d6081031a6c044407987d2005a036c3ab0f55005e00b80a500da36940538017014a01e40048115010102a6093923e814f01b400b80a50d36336a052cefd00f1005e03c85d100da1a6c0528009002e01dc0548bcb089e028e3408446802f01e405280090a4a0ccc293823d00da1744336854d1d5e156400b80a3109e04bc0548e9516422f144dc824b1756164c94740a5815201e4036869d047a17445d982190369026e2e8829a812b1744227841c8103149c075833280f30d3c630806d16ba01e44f0808115e21a6c670855717a632b404c82730151020603c8907056633840408c2d0a9a0154045c0bb00de03c2040c2b319c201e44f08b5d047a240c0408ced0a9a155c66b8555195a000c0948cbc81030acc6708555197a01e44f08b5d047a07142a6812d19ad01e60368559272101660978ff702563bfa020c035008216f40e28059073e17d403c899113e6067203cc5f504ce065a02cc39f0bea1a6c505826715690106721809c805b00141884029864e111a00bd08b055900460dc8076801b04bc0cb837f006a396a002d20d00b2001404d81ff0aae0034513821f0236289c9068059000a16a42208f71013608040ff8029002215d428c80c100f20102008d20d144e16a433980290cbe0164002809b1ee218e487380110aae110400685550402315c0ff855905da07cc2058017005a025c1ba828324ce316c260402980b24834002809b1ee2289c220867303fe19e416f80290073025c46440178cc60292008c07520fe0a0a002c0fb1ee2483402c85bd0102005c00881ff040200e427d850b011600a43fe82df0009022e163835d06b623e458481b71c5100e618780111ee20342008cf71002e004433c8dd68023483401c855f00b20b1c0068e310022289a00bc0811ee2483402c801700720a04143842f01ad005e7b881f3002e491c02c80231d05020633c8e7480b301642af85570ab6022a02cc0fb241a003401c8f7100b216ac7428e8907f2079430f8c2280b302042aa920d01023dc401c80fb00b215dc657804080b33dc49068081007207cc006805919561564056405981023dc443a80a706ba19e404a912d01fe016446440ff810215d49068f71007201060f9859b09f63ecc0204095a41a16a47b8803901f6003404a40ad849e0292053d20d01023dc401c80fb001a1a348c881390b520252040c0811ee2483401c81f3061e02b2040cf71241a00e40f980fb014e0c3c04040a7a376080c27d850b09120794053820b096d02568dd8094815b3a0c040409593a602541aa40a58a161a540528baf020603fc056830501b22f9a081c0a50a1619e421a8c6f0e9d03fe0528305138103ee3398a2681ef4a4c34740f186be334a068c1f3008102ee2208359078e4ab440540418cf203443ea86950e36010204bc8f9058e15e44a7404180820292045d3ab0d2e1a549598831060a025c0364081849e0202006c5530a9e153433c85310a9e04bc33c808b001a3ecc1958f2c801b153c2a6800c81171534741400d8d2e00349594017861e005c06840658906036a00ac0f718e6)) (q (ReplayFast.packedGroup 6 0x64008817901d6001c885830b0022020404481bf2619001e764803101d60044040801902f24a7c01182fd000e4c32018c03100221a7488581170053155c01440318d363b240884023832a4b5a00cc1531d924ad2008c0310c0a00c402485550ab605bc23880110b9a475487f80ed0656054426f80b28023004401885550ab60daa008c045002200c42ad855500a60cdc00c8023020900660b784710132006475040538062155434d802302210116018855d0aaa0622008c55b0aba0114018855500a6173c008804923aa00c42aa855b02de11c46dc8f37038a17c479d40538aba156c01188208093157425a84b100a6173c32985a90091014e0868053021225ba086c4b1096a00c423785cf004604b430184890cee228c08681e505bd04b62ae80ab096a12c423785cf0f6e00bc16d81e303c226c49a8401180221a6c0b340b3a08a389c0e290488053054c044806f19ce0b54059805b005204b4045813902ca00541fb8481029205ec2d4844105da06e416083271e5105262d18ebd104d02ce0c780890326120467383a10d3a02cc0b29063011504b634e8ce7026e048c040830b066e442c044848101d6027c34840df816600a402d8ce70d3a02040b68190816700a402d8ce7027202cc0a5855502ca005406f80b881671a6c0a44029a2161554096815302ba16ac673806f05da03a40b28139029a00a40598e4d01fd00a62d591cb097a112408b817b005202e20aec153025a16ac0ae83690d3a472c25e80eb089205ec014819682bb054c2d58ce70aaa01bc17680b30d3a04dc09181791c9a0412096c12d02a707bc3d7412d858202242aa8ce702a604b434e80e8825b02242aa812d0325054e091812d0101051e09f813701aa04f407980f8822304cc08a40ada1ae02b207bd2a319cd009e0138604811b0224885404b88aa06e2013cce700de4a3c673802706b2423c03792ad01ee23e404681110095046e34d815282230d5c0de811104ba0d12057c06f023202242ac81630256051c0c280af049603e208cc559016d02fe0df809f094d02ee6d781c51e4d02be03780bb211e0d6402a80ae80db15542ac800d00d902de19b819f016e022495a40b7834a04f40d0811d018205dc95a8555023201bc0e485f503a205ec431815d0236068408e806f012e0dd41a5934b0e661ca405b80be83a311042da81cf87f2398a0e4c337034204740ae83f7259e1e243c687b10e72209c0bd8441012e0dd41a5934b0235005e1ed8016838b0f7c00b41c387c6005a0dfc515002d06ee2338016837314cc20340058a9600120dac57d000906ce01a8250836300d416641af806a1e520c3c0bb030d06b601a8e0c835300d4920408d811a1f820d3c5432061061e5ec8186834b155c95a41a1834205ec19b92b900ee02ec0cf41a180de4ad419b81a10ba215342ac835f19a6067a0d0c15d066e01540cfc69d0f5d06767e486811fb5066633683f9074906562bd80048327005434e80808323442c2a6800509020cdc18581230d2203aa0c7c1370d3a04e20c5c461002d00b6016939280b700b402d4011805a00420c4c02d1a6d011e016804680d300b40344185805a08ca041c02d0105060e0168e02826700b4099417f805a1cf20bec02d0d0905ee016832282f300b47694171805a0d8a0b7c02d195105b60168f8082d300b415d4167805a081a0b2c02d276d058e016891482bb00b4441415b805a21620acc02d12e5055e01688d882a700b46ae414f805a354a0a6c02d1835052e0168c8e829300b464d4147805a33da0a1c02d17bd04fe0168af8827b00b45b4413b805a33fa09cc02d18d504de0168d18826300b4687412b805a27a2092c02d141d048e0168a1a823f00b44d0411d805a2cea08dc02d166904660168b78822f00b45e04115805a2ae2087c02d10a1042e016884c820b00b458e4103805a2c5207fc02d15c903f60168d8081f700b460240f9805a30ca07ac02d15b503c60168c4c81d700b460940e9805a274206ec02d1391035e0168a6281ab00b454740d1805a2c1a061c02d1595030601689b6817f00b451f40b9805a29ba05ac02d140102c601689f6814b00b4496408b9692155401685f501622864076808b02420ba4390877523fe32646a180a511da312c7648d5a811700b40458c4b0aaa05e4052408b805a15348ff8c99016217d455f81f501162c6a052c02d0a9a00142fa80b1143202946a140b18ab22d22056c3a902d902ae2a78004814f154c002409f8736005a02dcc93013e016c2af8a1080b74a8c6238bbb1aea016c002855501da2e7c69d80a580de092a04fc0a5013e2842052cd131b062e7c0528b17013230241398aba814b2e7c6048d8312c22aec195809b06461a6c1b98d7506ba110460e409f8ab240a2040c02d1a8901c601a845080b3178c2f6865e802701c400b400d8102164c040800d12ce1494362809e801b020401a80a7002e1494336800d002602e42fc8af6802701f487f80c90bf202f46f9400d810200d492480a7002e1494293800d040a1a040a186b500d601ec05285590026155c02c40a78b320202051cac902522bfa006c081001a43fc2cc852501463ac42fc800d0a4a028c75884411a460f42051c527002e028c05380350171029e2ab83b28147003400b80350b9a02e2006c5570146149400680a701f2032406280ab22e6) (ReplayFast.packedGroup 6 0xc0068047253e08d4021800b013a091c0248a0d032e04a401a81f51e3615c47f64049800600340798ab3131a189c2d18129006a1912022c0431ae62c346b880f315610106001804305ae011c00680410366288c12381fb039a071c3cd863f1419002e2af855908e2156401a83770abe002c83f8049032e00b47138fcb02aa3dd40018047001214a43f4804480930ddc005907f0092004c713404980060ddc2af800b20fe07cc1588043008e002429487e9014e004c01881b109ae137c63e80e502c2376c0c091ec8017000c2af8373008e002400590a50a5a1f14316400b8006156402380090a520ddc01a86130abe11c41b982a1031a0d9401884d709be0124860804d095247dc0058197005a014a005c00100be11c410881070bae004c14c8de700162732024c003008e00242948471006a00c426f862c808b137c01840438006010c0238009001a14a2021c0030012149403b80430376011c071819716ee004c022855f043a1fd403140458006002429280770086038c3bb86d90abe000c004852500ee010c0dd803509f6011c10e89b5039605ca021c0030086002429280608087000c0048525006a011400984df09aa19c4023868100923a1c7138e2308e2346c0a290df022636bc02185f92346157c1e580a1011d010e001810100121a0425c80470bfe0ee448b85e500b238846fb8e2d00020dec913804303aa0252026c047262d01260248002808b000c00480450006013401a80090a4a00e4029c0030c921a04452404d800600243408003008e04bc01a800909f6058487e8003174e0ad2025c69b00ad011e0018009008a000c00480470cfa1a040088eaf02c1011e00184b1001100e62af8470805b06ec0438a8680571c140978eea805317e4001402780ce0052012d0830005001e0068003800e156c0014007800e0694001401b9cd223e471d4007800e000c2af92a5225201bc070800300c6049c07691070e421dd4961824b0249001e2ab8003804a060c0038025066e0b5c00d80810006049c91880a7024604bc1958084804b1a6c001401b8006004408d80030b0e4ad42ae80030b0e062434d830701d5000e00d813701fa022419b8159000e01b42ac86030306048c01280030115006e00d808b004e00e4014802b0aaa00b4057806f0ab201b40448007008e02c405280350005011e0448007008e00d412540478ab202d43419342805b15542ac806d0112001c8c8834b006a441c8e8872102ee1dd40958055016100ae013800700520b5c00d808b026200ac0bd86270b46011c04e802d07ee12040a480fa805b00a404580a7005a014c07d404780221574055814f16b20492015c131004e011c003802905ae006c04585a9047200ac008855d01563ba40a7812507ee120c0bb83490a8209143c38fbd0e3a1eea015c0270262001c0148331013a08e4093802b0e421dd405f4047800e009c01c80290036022c02d81af022a001c044806d0ab217f406a8ef1021e042c33984410006025c49b4039804e006c885818f0ab20224003808b058202dc34e815701d204840014027806a006c0458007004e01dc08180f30229009e003808b011201b40138247007204f42ac80c1008e3a3c374870d0f6209c431f860e8073001c123806d01120cc488382410e3e0d2c3d8835302f64bc4312860f028d009e0368089000e030c09f815b0006156408f401b81da006c013910a8037006c2ac80b7004e155406f40278036001c0148027004a180a013c0070662009c31885b5034e0c249144027803600a4013811502f600a407d8dcf009900a608c8076804f001c01380250bf9009e003805b004e00440b880710229009e16b81a702f606a408a401b80360444003806d220e1c6439086eb004a05ec2fe85590e5e022400380270696464401c80830052036c24180d0807304ac032813a805301b40448e8f0105009e04480071046020a012c06d01120cc433986310882131c2d8834b048209140e78622803701dc0368089027a030c00383310ab20304023817703361ba43b080871dae106c1cc851f07ea0fdc02d808b22de02f415491c6800f006c01380072546063a003c039006a001c0828337032e07d407b8123004a1c2c38e816705d1001e34e800725461eba003c69d000e4a8c07f40078d3a00e400381f5005100e6158908f02d1001e34e800700534a8c05c4007826600a40bd80072546022401a82cb007218c4045804b07ee0c9c81a4039806a0c9c81b4007888219cc01a80070c4a4bc449782cb00e60c9c2d48ff121ae43647994029826600d4014871f00da0ba2014c70d01a615640414027803603e407a811d01ae07d4078806901c201b4174871f0e1a034c2ac80dc8037006c01383690036009c44280290c0619cc22080388053006c07080278052009c9524053835a0452013c027030e180a014cca1011a442c013806f0342022c02983f7032600a403c87210f720264312912d0d16158c634895081330fdc0d0860b0c9a013a03cc1a1004e00a402981930eea015604f8fee805305f4014817e80a704dc01481428037014c0d0801b01be006c650405380a601bc07081d10c05014e04480e10112442c00dc01b00a900c601880b280930024022c6810c2500c60188e2103864102018c01700f2388a011c0bb1e49001e07b8006803307cc06c40078062))) (q (q (ReplayFast.packedGroup 5 0x29aa007c0350036003c713401b806a01ec7958c8d174d003e7e5806b02d6057c452904f1e56003c08491a10165006600184fb0d02067473e81c51f8d005e04e807f013a01dc02b81bf24590036002821d005500260fc807f0151001600180090d020012005c04d12ce43f403e909f1e4a3cac0648021002e0f4c7934005806a011c005812f0006006400685f9040a0014022803b001213ec02082b500363fe2006c003008a17fc0cb8005003200340058047025e087479584711eca43f4056803d233a0a24011401b8086011c094926f014500160238045253e117c002818b003600d40248c370076018c50f804280930114021929f175e000c021803b0252002427d82e30e421dd48648062803700d40018043007601140238cf502524a7c61880050016002427d87bd026a33f40ca812f1d3d006600280190316012200cc003008a00ec023929f0086002427d804f01960334067892b1222230c031801b05ae0062027c00300820114336804306e60d74027806317ba0ddc0cb88f901364aec0db81b508ba3452027c00306e60d2c02a804500864a7c5d78053001213ec86487770e46013a02ac053008a00ec023929f008630dc67a806302ee00d48e84053808a011c005821c80930114023800b043a000c02080470016002427d8035025e0ad2020c003001a11c4215809100060dcc1ae809306ed00ee01a8047253e002c021803b008a271c82589f4807700140058041000a4a7c005803b0d36271a01dc0030016011c09780050086002427d8249008a27d410e803b0f7a43f40ca8e9e808b1a6c00240418d3627fa01dc00b008e087402640058006011c94f800d0cda002c021809d046a00140208035008a012450385ab05da015c01d804d802636ba024c07f00e101160018047001a0274021800909f6010401a929f046a07041cc866d04960014022809f0bf202f42d5806303be2f5c2238d08808b000c0068047013a19b4021800909f6092c0e0807f013e018c683404180060034023929f046a010c005809d0cda002427d898d006a092c0e08063013e2a1a002c003001a002c0208005141501060208045000b00d4002404580060034005898c8083000c006929f046a002c0218035035e001450385f906e60aac5048000800b000c020800d008e4a7c11a8043013a19b400484fb0252092c99980630e421dd41b9837709460d2c163847d08fe47440cc8175000a06d40ca893b13b90106001800d008e4a7c11a80430016027402080450bf201244ce8b131622288c5878129035a2b4a024c0030016003494f82350086010402285f90cda08340248d7d1aee2ad41be8c008093) (ReplayFast.packedGroup 4 0x1ec063801f0aba43b402b8fd08003002c0038009009a000c002800d0abe0084132800f004a004c0b08dcb1bce14b402e81ab01de00c471085ef0bce00042eb843b0532039c35d91a703463662006c00b001e001c0048077009a00142af80131b96385c01d8087180635cc0a082d51aa2004400b400b800e00e400240098d3e002c00480150aba0012004c053093a000c01284fb001a065c01480090055003600381bb001e43f4238803f02c1002e34d80228007001c006803508e2003c0058003000100362af80048017002c006802d0376103c684400d832e345410c8bdc8017062c0438033032d00160038005001600d403a807b00fa427c87e80ab018a0074007935109ba156c013400b800a05842588024800b001c0028055006a003400580570376003c87e8214801700d409780290015001601a80070009011e097837f00863baa002c00d009604bc7758047000a01fc7928967042900ee6868a87057a00ea016c02d08e2003a02ac0070035009e1d7818b0376279a00dc1970d361a7400d4005800a009a029c0051cf1013e0028324809b00145de4003889e000a024c00510dd011e0028716808b1b140014043800a1b4a020c525000500f63388002802b001400a403b800a319a015c0051921008e0028bbe80430014165401b800a)) (q (ReplayFast.packedGroup 2 0x8bc2af80428013001c00080250082002468d8145022600146928049006e00bc876803508e200442e5822f0abe011a004c001004a001c26f803d000a00d401885c91a4a044c3654007804a01140004005991a0002001c01900490006003801b000e00240018005001600a4000400b809a469403e90ff213e) (q (ReplayFast.packedGroup 1 0x940028007002200f426f8009006a000c0288030800700940038035000a002400084d509be010401e80111a3600dc2388049028a22ac1dc89170006) (ReplayFast.packedGroup 0 0x4f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28430 : (runProg 6 (evenMask 217) (s28430,get4 s28430 0) p28430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h90 h91 h94 h100 h110 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s28430 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4076 u100 100),Z7547,(R u1 Z3 1)⟩,⟨Z909,Z5027,Z909,Z909⟩,⟨Z1897,(R Z5490 u91 91),Z1897,Z1897⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6802,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨Z194,(R Z4307 u90 90),Z194,Z194⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5136 u84 84) u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),Z5626,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z3117 116),Z6920,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z387,(R (R Z4503 u100 100) u120 120),Z387,Z387⟩,⟨Z1396,Z5278,Z1396,Z1396⟩,⟨Z2245,Z5725,Z2245,Z2245⟩,⟨Z3512,Z7087,Z3512,Z3512⟩⟩,⟨⟨Z631,(R Z4907 u84 84),Z631,Z631⟩,⟨(R u1 Z1674 1),(R Z5385 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u127 Z2444 127),(R Z5850 u120 120),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3724,Z7267,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4128 u84 84) u90 90),Z7605,(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R Z5065 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1951,(R Z5523 u100 100),Z1951,Z1951⟩,⟨(R (R Z2770 u118 118) u125 125),Z6840,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z271,(R Z4344 u91 91),Z271,Z271⟩,⟨(R u71 Z1163 71),(R Z5158 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5655 u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3318,Z6954,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z452 12),Z4564,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u12 Z1413 12),(R (R (R Z5315 u90 90) u91 91) u100 100),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2269,Z5757,Z2269,Z2269⟩,⟨Z3569,Z7123,Z3569,Z3569⟩⟩,⟨⟨(R u110 Z687 110),Z4935,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1729,(R (R Z5409 u90 90) u120 120),Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z6727,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3780,(R Z7303 u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4166 u84 84),Z7741,(R u1 Z42 1)⟩,⟨(R Z994 u52 52),(R (R Z5088 u84 84) u91 91),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u7 Z1993 7),Z5568,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2888,Z6866,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z318 71),Z4396,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1205,(R (R Z5190 u84 84) u120 120),Z1205,Z1205⟩,⟨Z2204,(R Z5673 u100 100),Z2204,Z2204⟩,⟨Z3378,Z7039,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z503 12),Z4615,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5342 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5783 u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3620,Z7163,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4963 u91 91) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1771,(R Z5441 u91 91),Z1771,Z1771⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6748,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3824,(R Z7437 u80 80),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4263 u90 90),Z7824,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1074,(R (R Z5112 u84 84) u120 120),Z1074,Z1074⟩,⟨Z2041,(R Z5596 u100 100),Z2041,Z2041⟩,⟨(R u57 Z3020 57),Z6894,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4475 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5237,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2225,(R Z5691 u100 100),Z2225,Z2225⟩,⟨Z3447,Z7063,Z3447,Z3447⟩⟩,⟨⟨(R u12 Z558 12),Z4688,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u127 Z1595 127),(R Z5366 u90 90),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u110 Z2396 110),Z5818,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3675,Z7222,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z843 65),(R Z5000 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1823,(R Z5464 u91 91),Z1823,Z1823⟩,⟨(R u116 Z2642 116),(R Z6779 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3868,(R Z7483 u80 80),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4087,Z7568,(R u1 Z11 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5037,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1922,(R Z5497 u91 91),Z1922,Z1922⟩,⟨Z2735,Z6808,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4322 u91 91) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R Z5142 u84 84),Z1129,Z1129⟩,⟨(R u121 Z2112 121),Z5632,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 Z3257 127),Z6926,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4515,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u12 Z1400 12),Z5285,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u12 Z2251 12),Z5733,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3524,Z7096,Z3524,Z3524⟩⟩,⟨⟨Z649,(R Z4912 u84 84),Z649,Z649⟩,⟨(R u65 Z1692 65),(R Z5391 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,(R Z5869 u120 120),Z2459,Z2459⟩,⟨Z3738,Z7274,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4136 u84 84),Z7614,(R u65 Z28 65)⟩,⟨Z971,(R (R (R Z5073 u84 84) u90 90) u91 91),Z971,Z971⟩,⟨(R u110 Z1959 110),(R Z5528 u100 100),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2832,Z6844,Z2832,Z2832⟩⟩,⟨⟨Z292,(R (R Z4358 u91 91) u120 120),Z292,Z292⟩,⟨(R u71 Z1171 71),(R Z5167 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2166,(R Z5659 u100 100),Z2166,Z2166⟩,⟨Z3328,Z6976,Z3328,Z3328⟩⟩,⟨⟨Z459,(R Z4579 u120 120),Z459,Z459⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5319 u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5763,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3575,Z7131,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z707 7),(R Z4943 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,(R (R Z5415 u90 90) u120 120),Z1744,Z1744⟩,⟨(R u121 Z2535 121),Z6734,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3786,Z7326,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4178 u84 84) u120 120),Z7749,(R u65 Z64 65)⟩,⟨Z1038,(R (R Z5092 u84 84) u91 91),Z1038,Z1038⟩,⟨(R u71 Z2007 71),Z5579,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),Z6877,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4422 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),(R (R Z5205 u90 90) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2212,(R (R Z5677 u100 100) u120 120),Z2212,Z2212⟩,⟨Z3385,Z7043,Z3385,Z3385⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4639 u120 120),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R Z1499 u125 125),(R (R Z5349 u90 90) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2336,Z5791,Z2336,Z2336⟩,⟨Z3642,(R Z7192 u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u12 Z770 12),Z4977,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1790,(R (R Z5446 u91 91) u100 100),Z1790,Z1790⟩,⟨(R u116 Z2589 116),Z6753,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3833,(R Z7446 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4271 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R Z5119 u84 84),Z1079,Z1079⟩,⟨Z2052,(R Z5605 u120 120),Z2052,Z2052⟩,⟨(R u57 Z3033 57),Z6898,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4482 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5248 u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2233,(R (R Z5699 u100 100) u120 120),Z2233,Z2233⟩,⟨Z3455,(R Z7071 u80 80),Z3455,Z3455⟩⟩,⟨⟨(R u12 Z563 12),Z4701,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u64 Z1616 64),(R Z5371 u90 90),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R Z2425 u63 63),(R Z5829 u120 120),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3691,Z7240,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z851 65),Z5010,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,(R Z5471 u91 91),Z1831,Z1831⟩,⟨(R u116 Z2646 116),(R Z6785 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3939,Z7497,Z3939,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4094,Z7588,(R u1 Z15 1)⟩,⟨Z919,Z5045,Z919,Z919⟩,⟨Z1928,(R Z5504 u91 91),Z1928,Z1928⟩,⟨(R Z2745 u61 61),Z6814,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4332 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5148 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),(R Z5640 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z6933 u80 80),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4544 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u12 Z1404 12),Z5294,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u12 Z2255 12),(R Z5740 u120 120),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3534,Z7101,Z3534,Z3534⟩⟩,⟨⟨Z654,(R Z4917 u84 84),Z654,Z654⟩,⟨(R u65 Z1700 65),(R Z5395 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,(R Z6716 u80 80),Z2472,Z2472⟩,⟨Z3753,Z7287,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4144 u84 84) u100 100),Z7639,(R u65 Z32 65)⟩,⟨Z976,(R (R Z5078 u84 84) u90 90),Z976,Z976⟩,⟨(R Z1973 u118 118),(R Z5539 u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u127 Z2862 127),Z6852,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z296,(R Z4364 u91 91),Z296,Z296⟩,⟨Z1182,(R Z5172 u84 84),Z1182,Z1182⟩,⟨(R u110 Z2175 110),(R Z5664 u100 100),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3341,Z6995,Z3341,Z3341⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4583,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1447,(R (R Z5323 u90 90) u91 91),Z1447,Z1447⟩,⟨(R (R Z2294 u76 76) u100 100),Z5769,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3591,Z7136,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z719 7),(R Z4947 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,(R Z5429 u91 91),Z1758,Z1758⟩,⟨(R u121 Z2544 121),Z6739,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3801,Z7357,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4184 u84 84),Z7782,(R u65 Z68 65)⟩,⟨Z1049,(R (R Z5096 u84 84) u91 91),Z1049,Z1049⟩,⟨(R u71 Z2016 71),(R Z5588 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6886 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4439,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5213 u91 91),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2216,(R Z5682 u100 100),Z2216,Z2216⟩,⟨Z3425,Z7049,Z3425,Z3425⟩⟩,⟨⟨(R u12 Z549 12),Z4655,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R Z1577 u63 63),(R (R Z5354 u90 90) u100 100),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z5799 u120 120),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3651,Z7202,Z3651,Z3651⟩⟩,⟨⟨(R u12 Z777 12),Z4989,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1813 u100 100),(R (R (R Z5451 u91 91) u100 100) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2613,Z6759,Z2613,Z2613⟩,⟨Z3854,(R Z7461 u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4280 u90 90),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5127 u84 84) u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2077 u100 100) u120 120),Z5611,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u121 Z3047 121),Z6905,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4486 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,(R Z5256 u100 100),Z1358,Z1358⟩,⟨Z2237,Z5709,Z2237,Z2237⟩,⟨Z3491,(R Z7075 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u12 Z570 12),Z4716,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5376 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u127 Z2430 127),Z5839,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3710,Z7249,Z3710,Z3710⟩⟩,⟨⟨Z859,Z5016,Z859,Z859⟩,⟨(R Z1842 u52 52),(R Z5476 u91 91),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2651,Z6793,Z2651,Z2651⟩,⟨(R Z4052 u84 84),Z7512,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4114,Z7592,(R u65 Z19 65)⟩,⟨Z926,Z5052,Z926,Z926⟩,⟨(R Z1946 u46 46),(R Z5518 u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2764,Z6831,Z2764,Z2764⟩⟩,⟨⟨Z267,(R Z4339 u91 91),Z267,Z267⟩,⟨(R u7 Z1148 7),(R Z5152 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z5648,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6939 u80 80),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4555,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u12 Z1408 12),Z5305,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2259,(R Z5750 u120 120),Z2259,Z2259⟩,⟨Z3563,Z7107,Z3563,Z3563⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4927,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1712,(R (R Z5400 u90 90) u120 120),Z1712,Z1712⟩,⟨(R u110 Z2491 110),Z6721,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3763,(R Z7299 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4160 u84 84),Z7707,(R u1 Z38 1)⟩,⟨Z984,(R (R Z5082 u84 84) u90 90),Z984,Z984⟩,⟨(R u7 Z1986 7),Z5552,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2869 127),Z6859,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z309 7),Z4384,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1195,(R Z5176 u84 84),Z1195,Z1195⟩,⟨Z2189,(R Z5668 u100 100),Z2189,Z2189⟩,⟨Z3359,Z7023,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z496 12),Z4595,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5337 u90 90) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2313,(R Z5776 u120 120),Z2313,Z2313⟩,⟨Z3596,Z7148,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4954 u91 91) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1762 u100 100),(R Z5435 u91 91),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2551 121),Z6743,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3808,(R Z7412 u80 80),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z88,Z4245,Z7808,Z88⟩,⟨Z1058,(R (R Z5100 u84 84) u91 91),Z1058,Z1058⟩,⟨(R u71 Z2022 71),(R Z5592 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),Z6890,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4461,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R Z5223 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2221,(R Z5687 u100 100),Z2221,Z2221⟩,⟨Z3439,Z7055,Z3439,Z3439⟩⟩,⟨⟨(R u12 Z553 12),(R Z4664 u120 120),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u127 Z1583 127),(R (R Z5359 u90 90) u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z5809,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3661,Z7216,Z3661,Z3661⟩⟩,⟨⟨(R u1 Z823 1),(R Z4995 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,(R Z5458 u91 91),Z1817,Z1817⟩,⟨(R Z2635 u52 52),Z6766,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3861,(R Z7469 u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4300 u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1105,(R (R Z5131 u84 84) u100 100),Z1105,Z1105⟩,⟨(R (R Z2081 u100 100) u120 120),Z5615,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3071,Z6912,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z366 71),(R Z4498 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1364,Z5266,Z1364,Z1364⟩,⟨Z2241,Z5718,Z2241,Z2241⟩,⟨Z3503,Z7082,Z3503,Z3503⟩⟩,⟨⟨Z620,(R Z4724 u120 120),Z620,Z620⟩,⟨Z1659,(R Z5380 u90 90),Z1659,Z1659⟩,⟨(R u127 Z2437 127),(R Z5844 u120 120),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3716,Z7254,Z3716,Z3716⟩⟩,⟨⟨Z879,Z5022,Z879,Z879⟩,⟨Z1885,(R Z5483 u91 91),Z1885,Z1885⟩,⟨(R u116 Z2694 116),Z6798,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨(R Z4064 u91 91),Z7526,(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4079,Z7548,(R u1 Z4 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5033 u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1919,(R (R Z5491 u91 91) u120 120),Z1919,Z1919⟩,⟨(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),Z6803,(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4308 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5138 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),Z5628,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6922,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4505 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u12 Z1397 12),Z5279,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u12 Z2246 12),(R Z5729 u120 120),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3515,Z7088,Z3515,Z3515⟩⟩,⟨⟨Z635,(R Z4908 u84 84),Z635,Z635⟩,⟨(R u1 Z1675 1),(R Z5386 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u127 Z2446 127),(R Z5860 u120 120),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3733,Z7268,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4130 u84 84) u91 91),Z7607,(R u65 Z25 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5066 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u110 Z1952 110),(R Z5524 u100 100),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R Z2771 u125 125),Z6841,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z287,(R Z4346 u91 91),Z287,Z287⟩,⟨(R u71 Z1165 71),(R (R Z5162 u84 84) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5656 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3319,Z6955,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z453 12),Z4567,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u12 Z1414 12),(R (R Z5316 u90 90) u91 91),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2271,(R Z5758 u120 120),Z2271,Z2271⟩,⟨Z3570,Z7124,Z3570,Z3570⟩⟩,⟨⟨(R u110 Z696 110),(R (R Z4937 u90 90) u91 91),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1732,(R Z5410 u90 90),Z1732,Z1732⟩,⟨(R u57 Z2518 57),Z6731,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3782,Z7314,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4168 u84 84),Z7742,(R u1 Z44 1)⟩,⟨(R Z996 u52 52),(R (R Z5089 u84 84) u91 91),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u7 Z1995 7),(R Z5569 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2901 u52 52) u54 54),Z6869,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4412 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1207,(R (R Z5193 u90 90) u91 91),Z1207,Z1207⟩,⟨Z2207,(R Z5674 u100 100),Z2207,Z2207⟩,⟨Z3380,Z7040,Z3380,Z3380⟩⟩,⟨⟨Z519,Z4623,Z519,Z519⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5344 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u110 Z2323 110),Z5784,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3633,Z7164,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z751 71),(R Z4964 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,(R (R Z5443 u91 91) u100 100),Z1773,Z1773⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6749 u80 80),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3827,(R Z7439 u80 80),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4266 u90 90) u100 100),Z7827,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1075,(R Z5113 u84 84),Z1075,Z1075⟩,⟨Z2042,Z5598,Z2042,Z2042⟩,⟨(R u57 Z3021 57),Z6895,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4477 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5240,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2226,(R Z5694 u100 100),Z2226,Z2226⟩,⟨Z3449,Z7064,Z3449,Z3449⟩⟩,⟨⟨(R u12 Z559 12),(R Z4698 u120 120),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1600 u91 91),(R Z5368 u90 90),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2401,(R Z5820 u120 120),Z2401,Z2401⟩,⟨Z3677,Z7223,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z845 65),Z5002,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,(R Z5465 u91 91),Z1825,Z1825⟩,⟨(R u116 Z2643 116),(R Z6780 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3875,Z7490,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4088,Z7578,(R u1 Z12 1)⟩,⟨(R Z915 u90 90),Z5038,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1923,(R (R Z5500 u91 91) u120 120),Z1923,Z1923⟩,⟨(R (R Z2740 u54 54) u61 61),Z6810,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4323 u91 91) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5143 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z5634,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6927,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4519,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1401,(R Z5289 u120 120),Z1401,Z1401⟩,⟨(R u12 Z2252 12),Z5734,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3530,Z7097,Z3530,Z3530⟩⟩,⟨⟨Z651,(R Z4913 u84 84),Z651,Z651⟩,⟨(R u65 Z1694 65),(R Z5392 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,Z6713,Z2461,Z2461⟩,⟨Z3739,Z7275,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4139 u84 84),Z7618,(R u65 Z29 65)⟩,⟨Z972,(R (R Z5075 u84 84) u90 90),Z972,Z972⟩,⟨(R u110 Z1961 110),(R (R Z5529 u100 100) u120 120),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2838,Z6845,Z2838,Z2838⟩⟩,⟨⟨Z293,(R (R Z4360 u91 91) u120 120),Z293,Z293⟩,⟨(R u71 Z1172 71),(R Z5168 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u110 Z2167 110),(R (R Z5660 u100 100) u120 120),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3335,Z6978,Z3335,Z3335⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4580 u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5320 u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2291 u76 76),(R Z5765 u120 120),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3578,Z7132,Z3578,Z3578⟩⟩,⟨⟨(R u7 Z710 7),(R Z4944 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,(R (R Z5419 u91 91) u100 100),Z1746,Z1746⟩,⟨(R u121 Z2538 121),Z6735,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3787,Z7327,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4180 u84 84) u120 120),Z7753,(R u65 Z65 65)⟩,⟨Z1041,(R (R Z5093 u84 84) u91 91),Z1041,Z1041⟩,⟨(R u71 Z2010 71),Z5582,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z6878,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4427,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5206 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2213,(R Z5678 u100 100),Z2213,Z2213⟩,⟨Z3386,Z7045,Z3386,Z3386⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4643,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1553,(R Z5350 u90 90),Z1553,Z1553⟩,⟨(R Z2347 u125 125),(R Z5793 u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3644,(R Z7195 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R u12 Z771 12),(R Z4979 u100 100),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1791,(R (R Z5447 u91 91) u100 100),Z1791,Z1791⟩,⟨(R u116 Z2590 116),Z6754,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3835,(R Z7448 u80 80),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z141,(R Z4275 u90 90),Z141,Z141⟩,⟨Z1082,(R Z5120 u84 84),Z1082,Z1082⟩,⟨Z2053,Z5606,Z2053,Z2053⟩,⟨(R u57 Z3034 57),Z6900,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4483 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1349,(R Z5249 u100 100),Z1349,Z1349⟩,⟨Z2234,(R (R Z5702 u100 100) u120 120),Z2234,Z2234⟩,⟨Z3456,(R Z7072 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u12 Z564 12),Z4702,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1623,(R Z5373 u90 90),Z1623,Z1623⟩,⟨(R Z2426 u63 63),Z5830,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3696,Z7241,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z853 65),Z5012,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,(R Z5473 u91 91),Z1833,Z1833⟩,⟨(R u116 Z2647 116),(R Z6786 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3947,Z7498,Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4095,Z7589,(R u1 Z16 1)⟩,⟨Z921,(R Z5048 u120 120),Z921,Z921⟩,⟨Z1931,(R (R Z5506 u91 91) u120 120),Z1931,Z1931⟩,⟨Z2757,Z6815,Z2757,Z2757⟩⟩,⟨⟨Z247,(R Z4334 u91 91),Z247,Z247⟩,⟨(R u7 Z1141 7),(R Z5149 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z5641,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z6935 u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4547,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1405,(R Z5295 u120 120),Z1405,Z1405⟩,⟨Z2256,Z5741,Z2256,Z2256⟩,⟨Z3546,Z7102,Z3546,Z3546⟩⟩,⟨⟨Z657,(R (R Z4918 u84 84) u120 120),Z657,Z657⟩,⟨(R u65 Z1701 65),(R Z5397 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u110 Z2481 110),Z6717,(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3754,(R Z7293 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4150 u84 84),Z7647,(R u65 Z33 65)⟩,⟨Z978,(R (R Z5079 u84 84) u90 90),Z978,Z978⟩,⟨Z1977,Z5540,Z1977,Z1977⟩,⟨(R u127 Z2865 127),Z6856,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z298,Z4371,Z298,Z298⟩,⟨Z1183,(R Z5173 u84 84),Z1183,Z1183⟩,⟨Z2177,(R Z5665 u100 100),Z2177,Z2177⟩,⟨Z3351,Z6996,Z3351,Z3351⟩⟩,⟨⟨(R Z491 u90 90),Z4591,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1461,(R (R (R Z5324 u90 90) u91 91) u120 120),Z1461,Z1461⟩,⟨Z2295,Z5770,Z2295,Z2295⟩,⟨Z3593,Z7145,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z720 7),(R Z4948 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1759 u100 100),(R (R Z5431 u91 91) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2547 121),Z6740,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3803,(R Z7398 u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4203,Z7798,(R u65 Z69 65)⟩,⟨Z1053,(R (R Z5097 u84 84) u91 91),Z1053,Z1053⟩,⟨(R u71 Z2018 71),(R Z5589 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),Z6887,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4443,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R Z5215 u91 91),Z1235,Z1235⟩,⟨Z2217,(R Z5683 u100 100),Z2217,Z2217⟩,⟨Z3427,Z7050,Z3427,Z3427⟩⟩,⟨⟨(R u12 Z550 12),Z4656,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1579 u63 63),(R (R Z5356 u90 90) u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z5800,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3653,Z7203,Z3653,Z3653⟩⟩,⟨⟨Z782,(R Z4991 u100 100),Z782,Z782⟩,⟨(R Z1814 u100 100),(R (R Z5452 u91 91) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2629,Z6760,Z2629,Z2629⟩,⟨Z3858,(R Z7463 u80 80),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z164,(R Z4283 u90 90),Z164,Z164⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5128 u84 84) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2078 u100 100),Z5612,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6906,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4490 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1359,Z5259,Z1359,Z1359⟩,⟨Z2238,Z5710,Z2238,Z2238⟩,⟨Z3498,(R Z7077 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z572 12),(R Z4721 u120 120),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5377 u90 90),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2432,(R Z5840 u120 120),Z2432,Z2432⟩,⟨Z3712,Z7250,Z3712,Z3712⟩⟩,⟨⟨Z864,Z5017,Z864,Z864⟩,⟨(R Z1844 u52 52),(R (R Z5478 u91 91) u120 120),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2656,Z6794,Z2656,Z2656⟩,⟨(R Z4059 u90 90),Z7515,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4115,Z7593,(R u65 Z20 65)⟩,⟨Z940,(R Z5054 u120 120),Z940,Z940⟩,⟨(R (R Z1948 u46 46) u54 54),Z5519,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6832,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z268,(R Z4340 u91 91),Z268,Z268⟩,⟨(R u7 Z1149 7),(R (R Z5154 u84 84) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2131,(R Z5650 u120 120),Z2131,Z2131⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6940 u80 80),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z436,Z4556,Z436,Z436⟩,⟨(R u12 Z1410 12),Z5308,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u12 Z2260 12),Z5754,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3564,Z7108,Z3564,Z3564⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4928,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1723,(R Z5401 u90 90),Z1723,Z1723⟩,⟨(R (R Z2505 u80 80) u128 128),Z6723,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3775,(R Z7300 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4162 u84 84),Z7708,(R u1 Z39 1)⟩,⟨Z987,(R (R Z5083 u84 84) u90 90),Z987,Z987⟩,⟨(R u7 Z1987 7),(R Z5563 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2874 u120 120),Z6860,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4386,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1197,(R Z5181 u84 84),Z1197,Z1197⟩,⟨Z2194,(R (R Z5669 u100 100) u120 120),Z2194,Z2194⟩,⟨Z3372,Z7026,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z497 12),Z4596,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1484,(R Z5338 u90 90),Z1484,Z1484⟩,⟨(R (R Z2316 u46 46) u61 61),Z5777,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3610,Z7153,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z745 71),(R Z4956 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,(R Z5436 u91 91),Z1763,Z1763⟩,⟨Z2556,Z6744,Z2556,Z2556⟩,⟨Z3809,(R Z7413 u80 80),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4254 u90 90) u91 91),Z7809,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,(R (R Z5103 u84 84) u100 100),Z1070,Z1070⟩,⟨(R u71 Z2023 71),(R Z5593 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z6891,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4463,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1279 121),Z5233,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,(R Z5688 u100 100),Z2222,Z2222⟩,⟨Z3441,Z7058,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z554 12),Z4666,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u127 Z1588 127),(R (R (R Z5360 u90 90) u100 100) u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z5812,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3663,Z7217,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z825 1),(R Z4996 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1819,(R Z5459 u91 91),Z1819,Z1819⟩,⟨(R Z2637 u52 52),Z6769,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3863,(R Z7470 u80 80),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4303 u90 90) u120 120),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1108,(R (R Z5132 u84 84) u100 100),Z1108,Z1108⟩,⟨(R (R Z2082 u100 100) u120 120),Z5617,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R (R Z3095 u52 52) u58 58),Z6913,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4500 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1365,Z5269,Z1365,Z1365⟩,⟨Z2242,Z5720,Z2242,Z2242⟩,⟨Z3505,Z7083,Z3505,Z3505⟩⟩,⟨⟨Z621,(R Z4904 u84 84),Z621,Z621⟩,⟨(R u1 Z1663 1),(R Z5382 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2439 127),Z5845,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3718,Z7256,Z3718,Z3718⟩⟩,⟨⟨Z882,Z5023,Z882,Z882⟩,⟨Z1893,(R (R Z5485 u91 91) u120 120),Z1893,Z1893⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),Z6799,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩,⟨Z4067,Z7528,Z4067,Z4067⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4083,Z7557,(R u1 Z6 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5034,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1920,(R Z5492 u91 91),Z1920,Z1920⟩,⟨(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),Z6805,(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4316 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5139 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2100 57),(R Z5629 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 Z3254 127),Z6924,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4506 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1398,Z5280,Z1398,Z1398⟩,⟨Z2247,Z5730,Z2247,Z2247⟩,⟨Z3519,Z7090,Z3519,Z3519⟩⟩,⟨⟨Z646,(R (R Z4909 u84 84) u100 100),Z646,Z646⟩,⟨(R u1 Z1678 1),(R (R Z5387 u90 90) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2449,Z5864,Z2449,Z2449⟩,⟨Z3735,Z7269,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4131 u84 84) u91 91),Z7608,(R u65 Z26 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5070 u84 84) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u110 Z1955 110),(R Z5525 u100 100),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2825,Z6842,Z2825,Z2825⟩⟩,⟨⟨Z289,(R Z4352 u91 91),Z289,Z289⟩,⟨(R u71 Z1167 71),(R Z5165 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5657 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3325,Z6961,Z3325,Z3325⟩⟩,⟨⟨(R u12 Z454 12),Z4571,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5317 u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2274,Z5761,Z2274,Z2274⟩,⟨Z3572,Z7129,Z3572,Z3572⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4940 u90 90) u100 100),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1734,(R (R Z5412 u90 90) u120 120),Z1734,Z1734⟩,⟨(R u57 Z2521 57),Z6732,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3783,Z7322,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4172 u84 84),Z7743,(R u65 Z62 65)⟩,⟨Z1023,(R (R (R Z5090 u84 84) u91 91) u100 100),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z5570,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z6874,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4415,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,(R Z5198 u90 90),Z1210,Z1210⟩,⟨Z2209,(R Z5675 u100 100),Z2209,Z2209⟩,⟨Z3382,Z7041,Z3382,Z3382⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4624,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5345 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2332,(R Z5786 u120 120),Z2332,Z2332⟩,⟨Z3635,Z7167,Z3635,Z3635⟩⟩,⟨⟨(R u12 Z759 12),Z4969,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1787,(R (R Z5444 u91 91) u100 100),Z1787,Z1787⟩,⟨(R (R Z2585 u54 54) u58 58),Z6750,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3829,(R Z7440 u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4267 u90 90) u100 100),Z7833,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R Z5115 u84 84) u100 100),Z1076,Z1076⟩,⟨Z2044,Z5600,Z2044,Z2044⟩,⟨(R u57 Z3022 57),Z6896,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4478 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1312 u58 58),Z5245,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2230,(R (R Z5695 u100 100) u120 120),Z2230,Z2230⟩,⟨Z3451,(R Z7068 u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u12 Z560 12),(R Z4699 u120 120),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1606,(R Z5369 u90 90),Z1606,Z1606⟩,⟨Z2402,Z5821,Z2402,Z2402⟩,⟨Z3689,Z7227,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z847 65),Z5005,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,(R Z5466 u91 91),Z1827,Z1827⟩,⟨(R u116 Z2644 116),(R Z6782 u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3881,Z7491,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4091,Z7581,(R u1 Z13 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5039 u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1924,(R Z5501 u91 91),Z1924,Z1924⟩,⟨(R (R Z2741 u54 54) u61 61),Z6811,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4324 u91 91) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5145 u84 84) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),(R Z5635 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6928,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4523,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u12 Z1402 12),Z5292,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2253,(R Z5735 u120 120),Z2253,Z2253⟩,⟨Z3531,Z7099,Z3531,Z3531⟩⟩,⟨⟨Z652,(R Z4914 u84 84),Z652,Z652⟩,⟨(R u65 Z1695 65),(R Z5393 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u64 Z2462 64),Z6714,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3741,Z7278,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4142 u84 84) u100 100),Z7623,(R u65 Z30 65)⟩,⟨Z973,(R (R (R Z5076 u84 84) u90 90) u100 100),Z973,Z973⟩,⟨Z1963,(R Z5530 u100 100),Z1963,Z1963⟩,⟨Z2848,Z6847,Z2848,Z2848⟩⟩,⟨⟨Z294,(R Z4362 u91 91),Z294,Z294⟩,⟨(R u71 Z1174 71),(R (R Z5169 u84 84) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,(R Z5661 u100 100),Z2171,Z2171⟩,⟨Z3337,Z6988,Z3337,Z3337⟩⟩,⟨⟨(R Z488 u76 76),Z4581,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5321 u90 90) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5766,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3579,Z7133,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z713 7),(R Z4945 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1755,(R Z5424 u91 91),Z1755,Z1755⟩,⟨(R u121 Z2541 121),Z6737,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3789,Z7337,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4181 u84 84),Z7754,(R u65 Z66 65)⟩,⟨Z1044,(R (R Z5094 u84 84) u91 91),Z1044,Z1044⟩,⟨(R u71 Z2012 71),(R Z5584 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z6884,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4431,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5210 u91 91) u100 100),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2214,(R Z5680 u100 100),Z2214,Z2214⟩,⟨Z3388,Z7046,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z547 12),Z4650,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1564,(R (R Z5352 u90 90) u100 100),Z1564,Z1564⟩,⟨(R u126 (R u110 Z2377 110) 126),Z5796,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3645,(R Z7197 u80 80),Z3645,Z3645⟩⟩,⟨⟨Z773,Z4985,Z773,Z773⟩,⟨Z1805,(R (R Z5448 u91 91) u100 100),Z1805,Z1805⟩,⟨(R u116 Z2602 116),Z6756,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3837,(R Z7449 u80 80),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4276 u90 90),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1088,(R (R Z5124 u84 84) u120 120),Z1088,Z1088⟩,⟨Z2054,Z5608,Z2054,Z2054⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6903,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4484 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1352,(R Z5251 u100 100),Z1352,Z1352⟩,⟨Z2235,(R Z5703 u100 100),Z2235,Z2235⟩,⟨Z3458,(R Z7073 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u12 Z566 12),Z4704,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u64 Z1626 64),(R Z5374 u90 90),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2427 u63 63),(R Z5832 u120 120),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3707,Z7243,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z854 65),Z5014,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1836,(R Z5474 u91 91),Z1836,Z1836⟩,⟨(R u116 Z2648 116),(R Z6788 u80 80),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨(R Z4049 u84 84),Z7502,(R Z4049 u84 84),(R Z4049 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4096,Z7590,(R u1 Z17 1)⟩,⟨Z922,Z5049,Z922,Z922⟩,⟨Z1937,(R Z5509 u100 100),Z1937,Z1937⟩,⟨Z2758,Z6818,Z2758,Z2758⟩⟩,⟨⟨Z262,(R Z4335 u91 91),Z262,Z262⟩,⟨(R u7 Z1143 7),(R Z5150 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),Z5645,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6936 u80 80),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4548,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u12 Z1406 12),Z5296,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u12 Z2257 12),(R Z5744 u120 120),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3547,Z7103,Z3547,Z3547⟩⟩,⟨⟨Z663,(R Z4919 u84 84),Z663,Z663⟩,⟨(R u65 Z1703 65),(R Z5398 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u110 Z2482 110),Z6719,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3756,(R Z7294 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4152 u84 84),Z7691,(R u65 Z34 65)⟩,⟨Z981,(R (R Z5080 u84 84) u90 90),Z981,Z981⟩,⟨(R u7 Z1981 7),Z5544,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2866 127),Z6857,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4376 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1191,(R Z5174 u84 84),Z1191,Z1191⟩,⟨(R u110 Z2180 110),(R Z5666 u100 100),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3352,Z7012,Z3352,Z3352⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4592,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5325 u90 90) u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2308,(R Z5771 u120 120),Z2308,Z2308⟩,⟨Z3594,Z7146,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4949 u90 90) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1760 u100 100),(R Z5432 u91 91),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2548 121),Z6741,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3805,(R Z7400 u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4227,Z7799,(R u65 Z70 65)⟩,⟨Z1054,(R (R Z5098 u84 84) u91 91),Z1054,Z1054⟩,⟨(R u71 Z2019 71),(R Z5590 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z6888,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4455,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),(R Z5216 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2219,(R (R Z5684 u100 100) u120 120),Z2219,Z2219⟩,⟨Z3433,(R Z7053 u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u12 Z551 12),(R Z4662 u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1581,(R (R Z5357 u90 90) u100 100),Z1581,Z1581⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z5804 u120 120),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3656,Z7204,Z3656,Z3656⟩⟩,⟨⟨(R u1 Z814 1),(R Z4992 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u100 100),(R Z5454 u91 91),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2632,Z6761,Z2632,Z2632⟩,⟨Z3859,(R Z7464 u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4284 u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5129 u84 84) u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2079 u100 100) u120 120),Z5613,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6909,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4494 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1361,Z5261,Z1361,Z1361⟩,⟨Z2239,(R Z5714 u120 120),Z2239,Z2239⟩,⟨Z3500,(R Z7078 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z599,(R Z4722 u120 120),Z599,Z599⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5378 u90 90),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u127 Z2433 127),Z5841,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3713,Z7252,Z3713,Z3713⟩⟩,⟨⟨Z875,(R Z5018 u120 120),Z875,Z875⟩,⟨Z1871,(R Z5481 u91 91),Z1871,Z1871⟩,⟨Z2657,Z6795,Z2657,Z2657⟩,⟨(R Z4060 u90 90),Z7518,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4126 u84 84) u90 90),Z7594,(R u65 Z21 65)⟩,⟨Z943,(R (R Z5058 u84 84) u91 91),Z943,Z943⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5521 u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6834,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z269,(R Z4342 u91 91),Z269,Z269⟩,⟨(R u71 Z1158 71),(R Z5155 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,(R Z5653 u100 100),Z2136,Z2136⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6941 u80 80),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z440,Z4559,Z440,Z440⟩,⟨(R u12 Z1411 12),(R Z5310 u120 120),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u12 Z2261 12),Z5755,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3566,Z7118,Z3566,Z3566⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4930,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1724,(R (R Z5405 u90 90) u120 120),Z1724,Z1724⟩,⟨Z2507,Z6725,Z2507,Z2507⟩,⟨Z3776,(R Z7301 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4163 u84 84),Z7723,(R u1 Z40 1)⟩,⟨(R Z992 u52 52),(R (R (R Z5085 u84 84) u90 90) u120 120),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u7 Z1990 7),Z5566,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 Z2886 64),Z6864,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4388,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1200,(R Z5185 u84 84),Z1200,Z1200⟩,⟨Z2196,(R Z5670 u100 100),Z2196,Z2196⟩,⟨Z3373,Z7037,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z499 12),(R Z4610 u120 120),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1485,(R (R Z5340 u90 90) u100 100),Z1485,Z1485⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5780 u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3611,Z7154,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z746 71),(R Z4957 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1764 u100 100),(R Z5439 u91 91),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2560,Z6745,Z2560,Z2560⟩,⟨Z3822,(R Z7419 u80 80),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4256 u90 90) u91 91),Z7812,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1072,(R Z5105 u84 84),Z1072,Z1072⟩,⟨Z2024,(R Z5594 u100 100),Z2024,Z2024⟩,⟨(R u121 Z2963 121),Z6892,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4469 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1280 121),(R Z5235 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,(R Z5689 u100 100),Z2223,Z2223⟩,⟨Z3443,Z7060,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z555 12),Z4667,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u127 Z1589 127),(R (R Z5361 u90 90) u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z5814 u120 120),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3666,Z7219,Z3666,Z3666⟩⟩,⟨⟨(R u1 Z827 1),(R Z4998 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1820,(R (R Z5461 u91 91) u120 120),Z1820,Z1820⟩,⟨(R Z2638 u52 52),Z6774,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3864,(R Z7471 u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4304 u90 90) u120 120),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1114,(R (R Z5133 u84 84) u100 100),Z1114,Z1114⟩,⟨Z2083,Z5623,Z2083,Z2083⟩,⟨(R u116 Z3105 116),Z6918,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4501 u100 100) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1394,Z5270,Z1394,Z1394⟩,⟨Z2243,(R Z5722 u120 120),Z2243,Z2243⟩,⟨Z3506,Z7084,Z3506,Z3506⟩⟩,⟨⟨Z625,(R (R Z4905 u84 84) u90 90),Z625,Z625⟩,⟨(R u1 Z1666 1),(R Z5383 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2441 127),(R Z5847 u120 120),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3719,Z7265,Z3719,Z3719⟩⟩,⟨⟨Z887,Z5024,Z887,Z887⟩,⟨Z1894,(R Z5488 u91 91),Z1894,Z1894⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6800,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,⟨Z4068,Z7541,Z4068,Z4068⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4084,Z7561,(R u1 Z7 1)⟩,⟨(R Z913 u84 84),Z5036,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1921,(R (R Z5496 u91 91) u120 120),Z1921,Z1921⟩,⟨Z2719,Z6807,Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4319 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5141 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2102 57),Z5630,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 Z3255 127),Z6925,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4508 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1399,Z5283,Z1399,Z1399⟩,⟨(R u12 Z2249 12),Z5732,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3522,Z7091,Z3522,Z3522⟩⟩,⟨⟨Z647,(R Z4911 u84 84),Z647,Z647⟩,⟨(R u65 Z1689 65),(R Z5390 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,(R Z5866 u120 120),Z2454,Z2454⟩,⟨Z3737,Z7273,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4132 u84 84) u91 91),Z7613,(R u65 Z27 65)⟩,⟨(R Z969 u91 91),(R Z5071 u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1957,(R Z5526 u100 100),Z1957,Z1957⟩,⟨Z2826,Z6843,Z2826,Z2826⟩⟩,⟨⟨Z290,(R Z4356 u91 91),Z290,Z290⟩,⟨(R u71 Z1169 71),(R Z5166 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5658 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3326,Z6965,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z456 12),Z4575,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5318 u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2280,Z5762,Z2280,Z2280⟩,⟨Z3574,Z7130,Z3574,Z3574⟩⟩,⟨⟨Z705,(R Z4942 u90 90),Z705,Z705⟩,⟨Z1735,(R Z5413 u90 90),Z1735,Z1735⟩,⟨(R u57 Z2522 57),(R Z6733 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3784,Z7324,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4176 u84 84),Z7747,(R u65 Z63 65)⟩,⟨Z1032,(R (R Z5091 u84 84) u91 91),Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z5575,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),Z6875,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4416,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,(R Z5201 u90 90),Z1222,Z1222⟩,⟨Z2210,(R Z5676 u100 100),Z2210,Z2210⟩,⟨Z3384,Z7042,Z3384,Z3384⟩⟩,⟨⟨(R Z541 u76 76),Z4631,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5348 u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2334,Z5790,Z2334,Z2334⟩,⟨Z3641,(R Z7189 u80 80),Z3641,Z3641⟩⟩,⟨⟨(R u12 Z769 12),(R Z4976 u120 120),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1788,(R (R Z5445 u91 91) u100 100),Z1788,Z1788⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6751,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3830,(R Z7445 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4268 u90 90) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R Z5117 u84 84),Z1077,Z1077⟩,⟨Z2047,Z5601,Z2047,Z2047⟩,⟨(R u57 Z3032 57),Z6897,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4480 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5247 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2232,(R Z5696 u100 100),Z2232,Z2232⟩,⟨Z3454,(R Z7069 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u12 Z561 12),(R Z4700 u120 120),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1614,(R (R Z5370 u90 90) u120 120),Z1614,Z1614⟩,⟨Z2423,(R Z5825 u120 120),Z2423,Z2423⟩,⟨Z3690,Z7234,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z849 65),(R Z5009 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1829,(R (R Z5470 u91 91) u120 120),Z1829,Z1829⟩,⟨(R u116 Z2645 116),(R Z6783 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨(R Z3927 u100 100),Z7494,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4092,Z7584,(R u1 Z14 1)⟩,⟨Z917,Z5040,Z917,Z917⟩,⟨Z1925,(R (R Z5503 u91 91) u120 120),Z1925,Z1925⟩,⟨(R (R Z2743 u54 54) u61 61),Z6813,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4331 u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5146 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z5636,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z6932 u80 80),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4535,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1403,Z5293,Z1403,Z1403⟩,⟨Z2254,Z5736,Z2254,Z2254⟩,⟨Z3533,Z7100,Z3533,Z3533⟩⟩,⟨⟨Z653,(R Z4915 u84 84),Z653,Z653⟩,⟨(R u65 Z1698 65),(R (R Z5394 u90 90) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,Z6715,Z2463,Z2463⟩,⟨Z3750,Z7283,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4143 u84 84) u100 100),Z7627,(R u65 Z31 65)⟩,⟨Z975,(R (R Z5077 u84 84) u90 90),Z975,Z975⟩,⟨(R u110 Z1968 110),Z5535,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R Z2851 u63 63),Z6849,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z295,(R Z4363 u91 91),Z295,Z295⟩,⟨(R u71 Z1175 71),(R Z5170 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u110 Z2173 110),(R Z5663 u100 100),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3339,Z6993,Z3339,Z3339⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4582,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5322 u90 90) u91 91),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5768,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3589,Z7134,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z714 7),(R Z4946 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,(R (R Z5428 u91 91) u120 120),Z1757,Z1757⟩,⟨(R u121 Z2542 121),Z6738,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3792,Z7347,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4182 u84 84),Z7759,(R u65 Z67 65)⟩,⟨Z1046,(R (R Z5095 u84 84) u91 91),Z1046,Z1046⟩,⟨(R u71 Z2013 71),(R Z5587 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),Z6885,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4435,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5211 u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2215,(R Z5681 u100 100),Z2215,Z2215⟩,⟨Z3390,Z7048,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z548 12),Z4654,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1565,(R (R Z5353 u90 90) u100 100),Z1565,Z1565⟩,⟨(R u126 (R u110 Z2380 110) 126),Z5797,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3649,(R Z7198 u80 80),Z3649,Z3649⟩⟩,⟨⟨Z774,(R Z4988 u120 120),Z774,Z774⟩,⟨Z1808,(R (R Z5449 u91 91) u100 100),Z1808,Z1808⟩,⟨(R (R Z2611 u118 118) u122 122),Z6757,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3840,(R Z7452 u80 80),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4278 u90 90),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5125 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2055,Z5610,Z2055,Z2055⟩,⟨(R u121 Z3046 121),Z6904,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4485 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1355,(R (R Z5255 u100 100) u120 120),Z1355,Z1355⟩,⟨Z2236,(R (R Z5705 u100 100) u120 120),Z2236,Z2236⟩,⟨Z3469,(R Z7074 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u12 Z569 12),(R Z4712 u120 120),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1637,(R Z5375 u90 90),Z1637,Z1637⟩,⟨Z2428,(R Z5835 u120 120),Z2428,Z2428⟩,⟨Z3708,Z7244,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z856 65),Z5015,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1839 u52 52),(R Z5475 u91 91),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2649 116),(R Z6789 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R Z4051 u84 84),Z7508,(R Z4051 u84 84),(R Z4051 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4111 u120 120),Z7591,(R u1 Z18 1)⟩,⟨Z924,(R Z5051 u120 120),Z924,Z924⟩,⟨(R (R Z1945 u46 46) u54 54),Z5514,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2761,Z6829,Z2761,Z2761⟩⟩,⟨⟨Z265,(R Z4338 u91 91),Z265,Z265⟩,⟨(R u7 Z1146 7),(R Z5151 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R Z5647 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6938 u80 80),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4554,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1407,Z5301,Z1407,Z1407⟩,⟨(R u12 Z2258 12),Z5745,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3550,Z7104,Z3550,Z3550⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4921 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z5399 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2485,Z6720,Z2485,Z2485⟩,⟨Z3757,(R Z7297 u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4154 u84 84),Z7696,(R u1 Z36 1)⟩,⟨Z982,(R (R Z5081 u84 84) u90 90),Z982,Z982⟩,⟨(R u7 Z1984 7),(R Z5548 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2868 127),Z6858,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4383,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1193,(R (R Z5175 u84 84) u120 120),Z1193,Z1193⟩,⟨(R Z2186 u122 122),(R Z5667 u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3353,Z7016,Z3353,Z3353⟩⟩,⟨⟨Z493,Z4594,Z493,Z493⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5333 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2310,Z5772,Z2310,Z2310⟩,⟨Z3595,Z7147,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z723 7),(R Z4950 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1761 u100 100),(R Z5433 u91 91),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2550 121),Z6742,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3806,(R Z7407 u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4243 u120 120),Z7800,(R u65 Z71 65)⟩,⟨Z1056,(R (R (R Z5099 u84 84) u91 91) u120 120),Z1056,Z1056⟩,⟨(R u71 Z2021 71),(R Z5591 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),Z6889,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4459 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1242 57),(R (R Z5219 u91 91) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2220,(R Z5685 u100 100),Z2220,Z2220⟩,⟨Z3437,Z7054,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z552 12),(R Z4663 u120 120),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1582,(R (R Z5358 u90 90) u100 100),Z1582,Z1582⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z5808 u120 120),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3658,Z7211,Z3658,Z3658⟩⟩,⟨⟨(R u1 Z817 1),(R Z4994 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u100 100),(R Z5457 u91 91),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2633,(R Z6764 u80 80),Z2633,Z2633⟩,⟨Z3860,(R Z7465 u80 80),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4288 u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1103,(R (R Z5130 u84 84) u100 100),Z1103,Z1103⟩,⟨(R Z2080 u120 120),(R Z5614 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3058 121),Z6911,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4495 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1363,(R Z5265 u120 120),Z1363,Z1363⟩,⟨Z2240,Z5715,Z2240,Z2240⟩,⟨Z3501,(R Z7079 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z609,(R Z4723 u120 120),Z609,Z609⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5379 u90 90) u120 120),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u127 Z2435 127),Z5843,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3715,Z7253,Z3715,Z3715⟩⟩,⟨⟨Z877,Z5019,Z877,Z877⟩,⟨Z1879,(R Z5482 u91 91),Z1879,Z1879⟩,⟨Z2665,Z6796,Z2665,Z2665⟩,⟨(R Z4063 u91 91),Z7523,(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4127 u84 84) u90 90),Z7596,(R u65 Z22 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5059 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5522 u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6835,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z270,(R Z4343 u91 91),Z270,Z270⟩,⟨(R u71 Z1161 71),(R Z5157 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,(R Z5654 u100 100),Z2151,Z2151⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6942 u80 80),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u12 Z443 12),Z4562,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1412,(R (R Z5314 u90 90) u91 91),Z1412,Z1412⟩,⟨(R u12 Z2262 12),Z5756,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3568,Z7120,Z3568,Z3568⟩⟩,⟨⟨(R u110 Z685 110),Z4931,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1726,(R Z5406 u90 90),Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z6726,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3778,(R Z7302 u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4164 u84 84),Z7727,(R u1 Z41 1)⟩,⟨(R Z993 u52 52),(R (R Z5086 u84 84) u90 90),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R u7 Z1992 7),Z5567,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z2887 64),Z6865,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4392,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1203,(R Z5188 u84 84),Z1203,Z1203⟩,⟨Z2198,(R Z5672 u100 100),Z2198,Z2198⟩,⟨Z3375,(R Z7038 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z500 12),Z4614,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1487,(R Z5341 u90 90),Z1487,Z1487⟩,⟨(R (R Z2319 u46 46) u61 61),Z5781,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3613,Z7158,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z748 71),(R Z4959 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R (R Z5440 u91 91) u120 120),Z1765,Z1765⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6747,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3823,(R Z7436 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4260 u90 90),Z7823,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1073,(R Z5108 u84 84),Z1073,Z1073⟩,⟨Z2030,(R (R Z5595 u100 100) u120 120),Z2030,Z2030⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6893,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z334,(R Z4474 u100 100),Z334,Z334⟩,⟨(R (R Z1282 u90 90) u91 91),Z5236,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2224,(R (R Z5690 u100 100) u120 120),Z2224,Z2224⟩,⟨Z3446,Z7061,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z557 12),Z4686,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u127 Z1594 127),(R Z5363 u90 90),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z5817,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3670,Z7220,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4999 u100 100) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R Z5462 u91 91),Z1822,Z1822⟩,⟨(R u116 Z2640 116),Z6775,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3866,(R Z7479 u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4306 u90 90),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z1123 u94 94),(R (R (R Z5135 u84 84) u100 100) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2086 57),Z5625,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3106 116),Z6919,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4502 u100 100) u120 120),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1395,(R Z5274 u120 120),Z1395,Z1395⟩,⟨Z2244,Z5723,Z2244,Z2244⟩,⟨Z3509,Z7085,Z3509,Z3509⟩⟩,⟨⟨Z628,(R (R Z4906 u84 84) u91 91),Z628,Z628⟩,⟨(R u1 Z1672 1),(R Z5384 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2443 127),Z5848,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3722,Z7266,Z3722,Z3722⟩⟩,⟨⟨Z897,(R Z5026 u120 120),Z897,Z897⟩,⟨Z1895,(R Z5489 u91 91),Z1895,Z1895⟩,⟨(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),Z6801,(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120)⟩,⟨Z4071,Z7542,Z4071,Z4071⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28430 ok28430)
