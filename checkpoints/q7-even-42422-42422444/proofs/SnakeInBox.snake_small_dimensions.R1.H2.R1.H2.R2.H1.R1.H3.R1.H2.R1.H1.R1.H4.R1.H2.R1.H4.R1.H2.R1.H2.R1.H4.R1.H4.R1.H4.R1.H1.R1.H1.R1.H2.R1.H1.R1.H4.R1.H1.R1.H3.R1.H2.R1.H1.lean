import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s36256 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (node (lf 10773348923200854310916) (lf 1008922875233206300) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314768067) (lf 8855473088855513284672) (lf 129207314768067) (lf 129207314768067)) (node (lf 58830516477995) (lf 882806691161735176) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 119859653066816) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 1008923978502946900) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363537) (lf 909828289731313684) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12013756563) (lf 1080958477897957420) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 900814488306401324) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368585) (lf 1130525561388253192) (lf 14564368585) (lf 14564368585)) (node (lf 2105581) (lf 972888576092618784) (lf 2105581) (lf 2105581))) (node (node (lf 120407194837147) (lf 125359359090788) (lf 120407194837147) (lf 120407194837147)) (node (lf 1613893) (lf 8855401025763917086774) (lf 1613893) (lf 1613893)) (node (lf 141302345490641) (lf 138001058660388) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490077) (lf 130854635896942) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3178845) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 8855464061865049227292) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551661581) (lf 8634031099575349706824) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742797) (lf 855765302456254476) (lf 7315742797) (lf 7315742797))) (node (node (lf 385041) (lf 1053928084040663068) (lf 385041) (lf 385041)) (node (lf 35737416622125) (lf 136352864600136) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307530437) (lf 1053965472469172310) (lf 119311307530437) (lf 119311307530437)) (node (lf 679987) (lf 104465953898518) (lf 679987) (lf 679987))) (node (node (lf 1220741) (lf 105562444922938) (lf 1220741) (lf 1220741)) (node (lf 2039993) (lf 981879282807177260) (lf 2039993) (lf 2039993)) (node (lf 122610379350219) (lf 1130525561656688652) (lf 122610379350219) (lf 122610379350219)) (node (lf 1157561459784024256) (lf 104465954029606) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 33537319477269) (lf 105563585773596) (lf 33537319477269) (lf 33537319477269)) (node (lf 1026937276696404162) (lf 1026930672914726970) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15369789603) (lf 138001461362730) (lf 15369789603) (lf 15369789603)) (node (lf 3162411) (lf 999917877283504216) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3457387) (lf 4630814725) (lf 4630814725)) (node (lf 129204361715875) (lf 126455380754476) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040714443) (lf 8634103157169387765832) (lf 16040714443) (lf 16040714443)) (node (lf 7584211051) (lf 828753600296828940) (lf 7584211051) (lf 7584211051))) (node (node (lf 1695903) (lf 1835015) (lf 1695903) (lf 1695903)) (node (lf 1080961229026328720) (lf 131955623329876) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511432038939215151126) (lf 1053967672163516516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 7453232287984164061210) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 981890281211904064) (lf 14429905047) (lf 14429905047)) (node (lf 106115691372703) (lf 1117015864433901612) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241869853) (lf 138001058545686) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 882806693443436586) (lf 3211529) (lf 3211529))) (node (node (lf 6375596059) (lf 8412490002516081475612) (lf 6375596059) (lf 6375596059)) (node (lf 126458200178888) (lf 1080992560946430010) (lf 126458200178888) (lf 126458200178888)) (node (lf 129757741858980) (lf 138002669437008) (lf 129757741858980) (lf 129757741858980)) (lf 3424567))) (node (node (node (lf 9740205138888510980100) (lf 3449251) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90673421238059478307651596) (lf 12885426234) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 132506252353743) (lf 1117010363385823308) (lf 132506252353743) (lf 132506252353743)) (node (lf 1080995317913796814) (lf 8191264172823892541452) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14026940557) (lf 819749693805658123) (lf 14026940557) (lf 14026940557)) (node (lf 12349489300) (lf 16107962480) (lf 12349489300) (lf 12349489300)) (node (lf 66526426882121) (lf 9150666053121420951658) (lf 66526426882121) (lf 66526426882121)) (node (lf 2039929) (lf 8191264180520473935898) (lf 2039929) (lf 2039929))) (node (node (lf 118757323341960) (lf 136348770959436) (lf 118757323341960) (lf 118757323341960)) (node (lf 140750441922744) (lf 7822320307239519846454) (lf 140750441922744) (lf 140750441922744)) (node (lf 6376087583) (lf 1130525562596212762) (lf 6376087583) (lf 6376087583)) (node (lf 3326223) (lf 972881984928546864) (lf 3326223) (lf 3326223))) (node (node (lf 1335331) (lf 900805692481929244) (lf 1335331) (lf 1335331)) (node (lf 14564335817) (lf 8043735284817523802176) (lf 14564335817) (lf 14564335817)) (node (lf 7584145481) (lf 1130534363252768862) (lf 7584145481) (lf 7584145481)) (lf 3342661)))) (node (node (node (node (lf 548869) (lf 3408215) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 8855392004271011168284) (lf 11611185285) (lf 11611185285)) (node (lf 1053962173196812426) (lf 954873077803089992) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13355929156955920744490) (lf 882809989696618504) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 81000834017446539126980612) (lf 100064886702087) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 128655746220096) (lf 7449468967) (lf 7449468967)) (node (lf 14698602707) (lf 1026943874570682452) (lf 14698602707) (lf 14698602707)) (node (lf 141303419117745) (lf 972881983049498644) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 46731190509587) (lf 100064886882358) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651925142) (lf 7379562415175108132908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950553) (lf 1130488178260787212) (lf 16711950553) (lf 16711950553)) (node (lf 7986864223) (lf 7453232293481722200100) (lf 7986864223) (lf 7986864223))) (node (node (lf 8043492070650799079562) (lf 136354475368568) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042054213) (lf 1117015865104990262) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976714764496) (lf 1130496976098770982) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244321) (lf 972888582535184458) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597603) (lf 3277151) (lf 1597603) (lf 1597603)) (node (lf 126456052433063) (lf 9150638988642703196188) (lf 126456052433063) (lf 126456052433063)) (node (lf 5436465227) (lf 8634040106774604464200) (lf 5436465227) (lf 5436465227)) (node (lf 7584194605) (lf 7453160222693544607756) (lf 7584194605) (lf 7584194605))) (node (node (lf 385055) (lf 11543863340) (lf 385055) (lf 385055)) (node (lf 11215908654132681342992) (lf 1835084) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510330671253) (lf 9150611998930776129622) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023635) (lf 909831588400414742) (lf 2023635) (lf 2023635))) (node (node (lf 14295474325) (lf 119856096297018) (lf 14295474325) (lf 14295474325)) (node (lf 1414163272303001642) (lf 1080958476085723180) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 122610245066955) (lf 137998641659924) (lf 122610245066955) (lf 122610245066955)) (node (lf 3219847) (lf 972878685722574886) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 119857237147676) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276495052932) (lf 131948912148538) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772442819) (lf 1130525563669954602) (lf 15772442819) (lf 15772442819)) (node (lf 3309867) (lf 8191291228506517274698) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (node (lf 1053936882281627786) (lf 105565330604086) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1712209) (lf 9150620998433449492552) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 855780695619272716) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140957193) (lf 15301959780) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 126458199326806) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 1080992568462671978) (lf 122610110881943) (lf 122610110881943)) (node (lf 974951) (lf 7453277323980437848090) (lf 974951) (lf 974951))) (node (node (lf 963870386419851410) (lf 109956263641095) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105565935485086) (lf 8634112148975479734316) (lf 105565935485086) (lf 105565935485086)) (node (lf 12839352759550854397980) (lf 1130525562327777302) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3326217) (lf 936853187506864170) (lf 3326217) (lf 3326217))) (node (node (lf 14966579355) (lf 864776894657544220) (lf 14966579355) (lf 14966579355)) (node (lf 5436416069) (lf 7896107289032050409536) (lf 5436416069) (lf 5436416069)) (node (lf 1892455) (lf 138002266832970) (lf 1892455) (lf 1892455)) (lf 3440955))) (node (node (node (lf 13490004101) (lf 3219847) (lf 13490004101) (lf 13490004101)) (node (lf 97318390292621) (lf 14362001466) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353681) (lf 125359358771276) (lf 132506252353681) (lf 132506252353681)) (node (lf 1080995317645164718) (lf 855768601528057876) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 936845489248239752) (lf 954857684640038923) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1499191) (lf 131956697071716) (lf 1499191) (lf 1499191)) (node (lf 123709622509781) (lf 1130485978969063432) (lf 123709622509781) (lf 123709622509781)) (node (lf 140754200477880) (lf 909818389160312864) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 118759605043336) (lf 1053958870366240852) (lf 118759605043336) (lf 118759605043336)) (node (lf 5033730115) (lf 8412616117599299239990) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195679) (lf 138000118136864) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277077) (lf 8781532981377116962864) (lf 3277077) (lf 3277077))) (node (node (lf 3422871587) (lf 1008916278163341340) (lf 3422871587) (lf 3422871587)) (node (lf 119311039013001) (lf 8412679173491640680512) (lf 119311039013001) (lf 119311039013001)) (node (lf 8121000009) (lf 855766401699463176) (lf 8121000009) (lf 8121000009)) (lf 3260747)))) (node (node (node (node (lf 548883) (lf 3277145) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 1008926173768138780) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162635) (lf 1026930672914759752) (lf 59928820162635) (lf 59928820162635)) (node (lf 9224444023324234498250) (lf 999903580008464392) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 95118293049477) (lf 819740903416971292) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040468655) (lf 116561655005256) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 8855464092651374805076) (lf 14698569875) (lf 14698569875)) (node (lf 9445818464107209818288) (lf 7453178242589612261398) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1243039678052057092) (lf 123157516566539) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12953526455) (lf 9150449846254446313516) (lf 12953526455) (lf 12953526455)) (node (lf 51133398212635) (lf 1130496974353940492) (lf 51133398212635) (lf 51133398212635)) (node (lf 25636487262) (lf 104465954013220) (lf 25636487262) (lf 25636487262))) (node (node (lf 1286173) (lf 1053968765970890854) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 9150666024534118629430) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214430691536) (lf 138001461329958) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3195173) (lf 1071971072872398928) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3424613) (lf 1409359877) (lf 1409359877)) (node (lf 32438613270563) (lf 105564659515436) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449731147) (lf 8412697192288196706376) (lf 7449731147) (lf 7449731147)) (node (lf 16175177963) (lf 855768600991186956) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187979) (lf 12886040640) (lf 1187979) (lf 1187979)) (node (lf 132503030849709) (lf 16107044940) (lf 132503030849709) (lf 132503030849709)) (node (lf 990909030104334484) (lf 1080987070501879898) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056371) (lf 7674755344256643710998) (lf 2056371) (lf 2056371))) (node (node (lf 10256777031044682629126) (lf 126453166161978) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414162721943142426) (lf 9150539918246993887276) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224371956933029675210) (lf 1130514567077117972) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3285391) (lf 999903582021730342) (lf 3285391) (lf 3285391))) (node (node (lf 120956816408716) (lf 131951865233436) (lf 120956816408716) (lf 120956816408716)) (node (lf 14430101705) (lf 1117010363385823290) (lf 14430101705) (lf 14430101705)) (node (lf 6778806341) (lf 138001461411888) (lf 6778806341) (lf 6778806341)) (lf 3522861))) (node (node (node (lf 11074183301) (lf 3391859) (lf 11074183301) (lf 11074183301)) (node (lf 33538393350187) (lf 117659958689846) (lf 33538393350187) (lf 33538393350187)) (node (lf 12396716465226540220488) (lf 981901273039798348) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 110620845065368920025317422) (lf 909828289194442764) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214731785) (lf 15704342539) (lf 2214731785) (lf 2214731785)) (node (lf 1466531) (lf 125358956118106) (lf 1466531) (lf 1466531)) (node (lf 14430134423) (lf 8855473108646722584676) (lf 14430134423) (lf 14430134423)) (node (lf 7986667575) (lf 936849887898239002) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416376969) (lf 1117002666804314119) (lf 12416376969) (lf 12416376969)) (node (lf 35738221944865) (lf 9150666019036560490540) (lf 35738221944865) (lf 35738221944865)) (node (lf 15101305045) (lf 1130494776270176282) (lf 15101305045) (lf 15101305045)) (node (lf 3260685) (lf 7674755355251759988778) (lf 3260685) (lf 3260685))) (node (node (lf 999903581552459926) (lf 1053928081825677340) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4899512329) (lf 8486403099391829803072) (lf 4899512329) (lf 4899512329)) (node (lf 16577847527) (lf 138004682752110) (lf 16577847527) (lf 16577847527)) (lf 3350935))) (node (node (node (lf 106507) (lf 3441021) (lf 106507) (lf 106507)) (node (lf 130304007577741) (lf 15435874362) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898670224) (lf 1053967664244621388) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584211025) (lf 104463537012756) (lf 7584211025) (lf 7584211025))) (node (node (lf 1812127763) (lf 981879286095626284) (lf 1812127763) (lf 1812127763)) (node (lf 1396180759362289686) (lf 136354877866086) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 136904298930391) (lf 1130494775062216712) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056427) (lf 12752191520) (lf 2056427) (lf 2056427))) (node (node (lf 50029725442067) (lf 1026938372113596502) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624713411) (lf 9150485880549023481910) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926708973774) (lf 111058526748704) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277079) (lf 7969930285327948841008) (lf 3277079) (lf 3277079))) (node (node (lf 15235063971) (lf 981870486714155036) (lf 15235063971) (lf 15235063971)) (node (lf 50032947060803) (lf 9150566950839874437184) (lf 50032947060803) (lf 50032947060803)) (node (lf 1621361844068057160) (lf 7453223270889304653832) (lf 1621361844068057160) (lf 1621361844068057160)) (lf 3490125)))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 10847144912192639614982) (lf 1026943870812586012) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928551710733) (lf 8043735289215570313288) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444022773874507946) (lf 8191264170624869285896) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 774704907479523466) (lf 954848892238331932) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819226791) (lf 125357748158536) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632900) (lf 8634058128869695373398) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958563) (lf 7453232285785140805654) (lf 958563) (lf 958563))) (node (node (lf 117108525670547) (lf 1053942377691824182) (lf 117108525670547) (lf 117108525670547)) (node (lf 136902151184567) (lf 8633977040986658373676) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765570287955625001034) (lf 104463000838156) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17249018049) (lf 828755801064947750) (lf 17249018049) (lf 17249018049))) (node (node (lf 15944730714125) (lf 1117024658312331376) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377215173) (lf 1116998268757737530) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181492323) (lf 1130522264866586662) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 936856487383924804) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3342697) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 117659287601196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 1053965471529648200) (lf 14966989007) (lf 14966989007)) (node (lf 16175177901) (lf 104463000141836) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302667) (lf 14228217940) (lf 1302667) (lf 1302667)) (node (lf 132503030833297) (lf 15034122324) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775720983) (lf 8855473103149164445786) (lf 52232775720983) (lf 52232775720983)) (node (lf 1126035161941164210) (lf 909811792090497050) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12282159251) (lf 136348770959418) (lf 12282159251) (lf 12282159251)) (node (lf 4362575917) (lf 8634058105779951190060) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956382669815962) (lf 1130493676490096662) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3449251) (lf 8781559997477323096102) (lf 3449251) (lf 3449251))) (node (node (lf 2214846491) (lf 7379472334386467536924) (lf 2214846491) (lf 2214846491)) (node (lf 15503909071) (lf 136354475212858) (lf 15503909071) (lf 15503909071)) (node (lf 107598678076771388835266596) (lf 1130525564072607792) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260721))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (node (lf 59926403964941) (lf 126456051843126) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396716465226540187664) (lf 1053958868151468108) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507192058063) (lf 972881982512627724) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5436088337) (lf 16107266160) (lf 5436088337) (lf 5436088337)) (node (lf 12416606373) (lf 136354072559706) (lf 12416606373) (lf 12416606373)) (node (lf 9076798002144061571222) (lf 9150666049822886068324) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 1071961175254482970) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563844233) (lf 15033524300) (lf 14563844233) (lf 14563844233)) (node (lf 106115691389105) (lf 7379562420672666271798) (lf 106115691389105) (lf 106115691389105)) (node (lf 1826911) (lf 138001461231642) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 104465954111536) (lf 3211535) (lf 3211535))) (node (node (lf 1297054836638056464) (lf 1008911880116764700) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 5973286921) (lf 123158187835456) (lf 5973286921) (lf 5973286921)) (node (lf 7584145509) (lf 1130534361910591562) (lf 7584145509) (lf 7584145509)) (lf 3522881))) (node (node (node (lf 1155211) (lf 3359103) (lf 1155211) (lf 1155211)) (node (lf 1062944631225090188) (lf 109964048269376) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 1080990361923141708) (lf 5839167571) (lf 5839167571)) (node (lf 7583965233) (lf 7453232284685629177876) (lf 7583965233) (lf 7583965233))) (node (node (lf 14161191059) (lf 1026915282369413164) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 819749694074175532) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885015) (lf 138001461084168) (lf 16711885015) (lf 16711885015)) (node (lf 1711431637323710524) (lf 111063425695776) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 85231410240267290920763402) (lf 1026940571136852058) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1728707) (lf 8412670160794827784246) (lf 1728707) (lf 1728707)) (node (lf 1008928926440472734) (lf 138004682096672) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195163) (lf 111063426596938) (lf 3195163) (lf 3195163))) (node (node (lf 12013887651) (lf 1053928081825824796) (lf 12013887651) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 1117015865776078912) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 59930565173291) (lf 7453250292487068925960) (lf 59930565173291) (lf 59930565173291)) (lf 3260753))))) (node (node (node (node (node (lf 90117) (lf 3424597) (lf 90117) (lf 90117)) (node (lf 11611185315) (lf 8412670146501176623132) (lf 11611185315) (lf 11611185315)) (node (lf 981897982089117834) (lf 8855491103254022799424) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13355938164705535475786) (lf 909828288926007304) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 15033958464) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 8412679184486756958292) (lf 14698586323) (lf 14698586323)) (node (lf 141303419363505) (lf 936849887495585812) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14161240211) (lf 1116987274916986924) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 954857684640153644) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885013) (lf 1130534357481406472) (lf 16711885013) (lf 16711885013)) (node (lf 2105565) (lf 999910174259494944) (lf 2105565) (lf 2105565))) (node (node (lf 120407060603027) (lf 126458870718566) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042021443) (lf 9150548930943806783542) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890961617) (lf 138001461313572) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522845) (lf 936856486981271620) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3162463) (lf 1597579) (lf 1597579)) (node (lf 100067236438178) (lf 9150611967044938924060) (lf 100067236438178) (lf 100067236438178)) (node (lf 100344827939107644646129676) (lf 9150539933640156676168) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742765) (lf 7453151215494289850380) (lf 7315742765) (lf 7315742765))) (node (node (lf 385035) (lf 1080949681804935196) (lf 385035) (lf 385035)) (node (lf 62126769446959) (lf 14227767372) (lf 62126769446959) (lf 62126769446959)) (node (lf 117112149942421) (lf 1080987070233444438) (lf 117112149942421) (lf 117112149942421)) (node (lf 13651122103079349665842) (lf 909828289865531414) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14295408773) (lf 9328754746) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 123156845658156) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350171) (lf 1130534357749841932) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162371) (lf 882806693175001126) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280084) (lf 109961632350236) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 954873085387358340) (lf 1080973869248479290) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15772475619) (lf 909820591069544490) (lf 15772475619) (lf 15772475619)) (node (lf 3195179) (lf 1071975471321563224) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3506539) (lf 9463472261) (lf 9463472261)) (node (lf 783720904639398026) (lf 128654404042796) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1827023) (lf 8855464086054305038408) (lf 1827023) (lf 1827023)) (node (lf 62129856929839) (lf 7453232280287582666764) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1695919) (lf 1835019) (lf 1695919) (lf 1695919)) (node (lf 8855301943827497320592) (lf 136353669906516) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14564384979) (lf 1080989269927788644) (lf 14564384979) (lf 14564384979)) (node (lf 991351) (lf 828755800259641370) (lf 991351) (lf 991351))) (node (node (lf 118208171532435) (lf 123158188351552) (lf 118208171532435) (lf 118208171532435)) (node (lf 864796144030826654) (lf 8634103141776224976940) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241820749) (lf 138001461198870) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 909828291207708714) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 8633850931400998748188) (lf 6375596055) (lf 6375596055)) (node (lf 126458200178882) (lf 1117024657037197370) (lf 126458200178882) (lf 126458200178882)) (node (lf 125909249589412) (lf 138003608961118) (lf 125909249589412) (lf 125909249589412)) (lf 3522871))) (node (node (node (lf 9740205138888510980100) (lf 3506553) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90673421238057828838834188) (lf 13422362682) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132506252353737) (lf 123159932780620) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080995317913796782) (lf 855766402504769556) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11879456905) (lf 819749699509993516) (lf 11879456905) (lf 11879456905)) (node (lf 101167016476820) (lf 16644833400) (lf 101167016476820) (lf 101167016476820)) (node (lf 66526426865737) (lf 137998776573974) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147481) (lf 8781559990880253329434) (lf 8121147481) (lf 8121147481))) (node (node (lf 118759605059732) (lf 123159530528852) (lf 118759605059732) (lf 118759605059732)) (node (lf 140750441922736) (lf 7896107283534492270646) (lf 140750441922736) (lf 140750441922736)) (node (lf 12913148743045081579550) (lf 1130534358689366042) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178773) (lf 999903582692818992) (lf 3178773) (lf 3178773))) (node (node (lf 2617548835) (lf 7822320292945868685340) (lf 2617548835) (lf 2617548835)) (node (lf 14027399305) (lf 1008922877649125440) (lf 14027399305) (lf 14027399305)) (node (lf 8121016393) (lf 855760904141242376) (lf 8121016393) (lf 8121016393)) (lf 3162443)))) (node (node (node (node (lf 548871) (lf 3424599) (lf 548871) (lf 548871)) (node (lf 15369347237) (lf 9150539909450900865052) (lf 15369347237) (lf 15369347237)) (node (lf 8634058124478159274122) (lf 963880277192048712) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962059) (lf 909831587460890632) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 81000834017453136398098442) (lf 10469212171) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879702699) (lf 131954281152576) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 1053965472334954580) (lf 14430134467) (lf 14430134467)) (node (lf 1153054011731837136) (lf 7674755343157132083220) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 46731190509573) (lf 954863185889493046) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076626847213796245654) (lf 1008911881190506540) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885001) (lf 137998104789004) (lf 16711885001) (lf 16711885001)) (node (lf 210014640652382) (lf 828755800930730020) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 981871590655615114) (lf 1053967664244621323) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 55531042086981) (lf 8855464076158700388406) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564942040) (lf 1130500274633703462) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277089) (lf 999910180299456586) (lf 3277089) (lf 3277089)))) (node (node (node (lf 873787397950750852) (lf 3318163) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1035927981531652258) (lf 9150666010240467468316) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6376005711) (lf 8855401035659521736776) (lf 6376005711) (lf 6376005711)) (node (lf 7315693645) (lf 6125012663782550487052) (lf 7315693645) (lf 7315693645))) (node (node (lf 647199) (lf 475147) (lf 647199) (lf 647199)) (node (lf 11216124826914795126800) (lf 15301640268) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 990910679573217476) (lf 9150639020528540401750) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023603) (lf 936853186164686870) (lf 2023603) (lf 2023603))) (node (node (lf 14295408773) (lf 15033524282) (lf 14295408773) (lf 14295408773)) (node (lf 1414163272303001626) (lf 1116987273641558060) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 122610245066907) (lf 1130494775867523092) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 999900283486847014) (lf 3227907) (lf 3227907))) (node (node (lf 121506572181645) (lf 15033663516) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276696404100) (lf 136347495530554) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15772442787) (lf 1130534359763107882) (lf 15772442787) (lf 15772442787)) (node (lf 3326251) (lf 8781587038866296668234) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3375473) (lf 10000375941) (lf 10000375941)) (node (lf 1053937981793255562) (lf 109963377180726) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535523156041) (lf 8855491107652069310536) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449960551) (lf 7453277316283856453644) (lf 7449960551) (lf 7449960551))) (node (node (lf 2214731789) (lf 15435874315) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 131955757547606) (lf 3959873587) (lf 3959873587)) (node (lf 16577667287) (lf 1117021365481701482) (lf 16577667287) (lf 16577667287)) (node (lf 974935) (lf 104465953931290) (lf 974935) (lf 974935))) (node (node (lf 10134659209) (lf 109956263641099) (lf 10134659209) (lf 10134659209)) (node (lf 864796144030826654) (lf 8855473077860397006892) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305051) (lf 1130534358420930582) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 972881984525893674) (lf 3178765) (lf 3178765))) (node (node (lf 12819095703) (lf 900805692213379100) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 8043681241621995257920) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 138002669486160) (lf 7449927719) (lf 7449927719)) (lf 3473723))) (node (node (node (lf 13490069641) (lf 3375485) (lf 13490069641) (lf 13490069641)) (node (lf 95119232770189) (lf 14630469690) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898670280) (lf 128657893703756) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1076488969238724782) (lf 7453178241490100633620) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1204243) (lf 954857688331354156) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 136354743648356) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441764553) (lf 1130488177992351752) (lf 119311441764553) (lf 119311441764553)) (node (lf 1153058410315055288) (lf 936839987327189024) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1269787) (lf 1080980468130512980) (lf 1269787) (lf 1269787)) (node (lf 5570650179) (lf 8486403093894271664182) (lf 5570650179) (lf 5570650179)) (node (lf 123710025162959) (lf 138000520839200) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162391) (lf 7674755358550294872112) (lf 3162391) (lf 3162391))) (node (node (lf 11208532131) (lf 8412616103305648078876) (lf 11208532131) (lf 11208532131)) (node (lf 972891882211803272) (lf 9150548936441364922432) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8121098313) (lf 7453160220494521352200) (lf 8121098313) (lf 8121098313)) (lf 3293515)))) (node (node (node (node (lf 548899) (lf 3342681) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 8412697168098940895260) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1053952271081635912) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234498218) (lf 7674728314962298044424) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 6346382602072256233604) (lf 85771235573788) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 117661166649416) (lf 11745452199) (lf 11745452199)) (node (lf 8043744303020015894674) (lf 9150611997831264501844) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731607728) (lf 909809593067241494) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1220755) (lf 123157517262902) (lf 1220755) (lf 1220755)) (node (lf 1515703) (lf 900814488574951468) (lf 1515703) (lf 1515703)) (node (lf 52232909905947) (lf 792710508083281932) (lf 52232909905947) (lf 52232909905947)) (node (lf 210014640652382) (lf 909828290805055524) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 18143888236565) (lf 1080990363735162982) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853827) (lf 900825483422728250) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859683) (lf 1130511269750145062) (lf 1859683) (lf 1859683)) (node (lf 3227941) (lf 1071975470918910040) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3457381) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 109962706092076) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 9150566955237920948296) (lf 7449862223) (lf 7449862223)) (node (lf 15906726117) (lf 7453178237092054122508) (lf 15906726117) (lf 15906726117))) (node (node (lf 1302673) (lf 13422911560) (lf 1302673) (lf 1302673)) (node (lf 132504104607919) (lf 16643981388) (lf 132504104607919) (lf 132504104607919)) (node (lf 990910679573102740) (lf 1117015867520909402) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1859795) (lf 8191264178321450680342) (lf 1859795) (lf 1859795))) (node (node (lf 10256777044239291965446) (lf 128652189450298) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362575931) (lf 9150548925446248644652) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956933029675162) (lf 1130525562193559572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 7674755353052736733222) (lf 3293443) (lf 3293443))) (node (node (lf 990878240020267148) (lf 136349911810076) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503843529) (lf 123159932780602) (lf 15503843529) (lf 15503843529)) (node (lf 7315693637) (lf 1130514568956166192) (lf 7315693637) (lf 7315693637)) (lf 3178801))) (node (node (node (lf 13221666949) (lf 3424627) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 119858981978166) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396576851988690042896) (lf 123159530078284) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 132507192090855) (lf 936849886958714892) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3288473609) (lf 15704612970) (lf 3288473609) (lf 3288473609)) (node (lf 1466515) (lf 126458467762266) (lf 1466515) (lf 1466515)) (node (lf 16577716439) (lf 9150621013826612281444) (lf 16577716439) (lf 16577716439)) (node (lf 16712130791) (lf 909831588668850202) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563860617) (lf 1117002666804314123) (lf 14563860617) (lf 14563860617)) (node (lf 1441187618913386528) (lf 864791188308705334) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101304989) (lf 1130496975293464602) (lf 15101304989) (lf 15101304989)) (node (lf 3293453) (lf 7969903260431649685546) (lf 3293453) (lf 3293453))) (node (node (lf 35736342749213) (lf 1116978477548388380) (lf 35736342749213) (lf 35736342749213)) (node (lf 5973352521) (lf 8633977051981774651456) (lf 5973352521) (lf 5973352521)) (node (lf 16040911015) (lf 1130534361507938372) (lf 16040911015) (lf 16040911015)) (lf 3375425))) (node (node (node (lf 221195) (lf 3473789) (lf 221195) (lf 221195)) (node (lf 792728653582860428) (lf 15704342586) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8855446076609906933904) (lf 1080989262411497548) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7584210993) (lf 909808493555613716) (lf 7584210993) (lf 7584210993))) (node (node (lf 10134659219) (lf 123156845395979) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 131957099724906) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272279) (lf 1130496974085505032) (lf 15101272279) (lf 15101272279)) (node (lf 2056411) (lf 111063023042592) (lf 2056411) (lf 2056411))) (node (node (lf 50031738724379) (lf 1053959969877868630) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 1080963973643862070) (lf 14161584323) (lf 14161584323)) (node (lf 8265145767599913156766) (lf 138002265882656) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293463) (lf 8191291214212866113584) (lf 3293463) (lf 3293463))) (node (node (lf 11476983971) (lf 123155771916316) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 1026943873228505152) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 828753600028393480) (lf 1925227) (lf 1925227)) (lf 3178833)))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 1335429) (lf 1335429)) (node (lf 10847144912193109417990) (lf 1080987066341130268) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 51132727140421) (lf 1008922878185996360) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941613) (lf 8781559980984648679432) (lf 1941613) (lf 1941613))) (node (node (lf 774704907278172292) (lf 981870490002604060) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040452263) (lf 126457259802696) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632852) (lf 9150566962934502342742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974947) (lf 7453250300183650320406) (lf 974947) (lf 974947))) (node (node (lf 14295408787) (lf 1080963973643681803) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 8855337969871575646252) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287955625000986) (lf 138001461116940) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 17248952545) (lf 7453250308979743342630) (lf 17248952545) (lf 17248952545))) (node (node (lf 33537051025421) (lf 94568469331996) (lf 33537051025421) (lf 33537051025421)) (node (lf 117111478853765) (lf 109956263641146) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504023779) (lf 1130525563401519142) (lf 15504023779) (lf 15504023779)) (node (lf 3260711) (lf 972885284402954308) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3359083) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 119858310889516) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040730831) (lf 1080987069293920328) (lf 16040730831) (lf 16040730831)) (node (lf 15906676909) (lf 909804095509102604) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433739) (lf 14362001419) (lf 1433739) (lf 1433739)) (node (lf 132504104607889) (lf 125358553464916) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641470487) (lf 8855491117547673960538) (lf 52232641470487) (lf 52232641470487)) (node (lf 991349) (lf 972862187813208090) (lf 991349) (lf 991349))) (node (node (lf 14429642899) (lf 105562445021248) (lf 14429642899) (lf 14429642899)) (node (lf 4362575901) (lf 1035951071141085228) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 1130494776001740822) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 828759099868315690) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 774704902915325980) (lf 2214846487) (lf 2214846487)) (node (lf 117661570236610) (lf 1080989262411497530) (lf 117661570236610) (lf 117661570236610)) (node (lf 125909316706469) (lf 1130534360165761072) (lf 125909316706469) (lf 125909316706469)) (lf 3309873))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 128655075131446) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226405969936) (lf 1080980466318344268) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507192058031) (lf 999903580276899852) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5436219409) (lf 16643981319) (lf 5436219409) (lf 5436219409)) (node (lf 12013838485) (lf 15302656100) (lf 12013838485) (lf 12013838485)) (node (lf 1777753) (lf 8855491124144743727206) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 7453367395972985421850) (lf 16577781943) (lf 16577781943))) (node (node (lf 14564139157) (lf 125353654517836) (lf 14564139157) (lf 14564139157)) (node (lf 141300197744817) (lf 1008911881861595190) (lf 141300197744817) (lf 141300197744817)) (node (lf 52232909938767) (lf 1130511268944838682) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244303) (lf 909828291610361904) (lf 3244303) (lf 3244303))) (node (node (lf 1297071879269629980) (lf 8412580074508629049372) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 14027399365) (lf 1080969471202000960) (lf 14027399365) (lf 14027399365)) (node (lf 8121016421) (lf 1130525566220091472) (lf 8121016421) (lf 8121016421)) (lf 3547567))) (node (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 1062946280693858444) (lf 12885524544) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107603027) (lf 1080992560946430028) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488510795824) (lf 7453250299084138692628) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403111059) (lf 1035922481624170540) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669463) (lf 7084369473998944649260) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622493385) (lf 1130514566271811592) (lf 123709622493385) (lf 123709622493385)) (node (lf 2105595) (lf 118760007204896) (lf 2105595) (lf 2105595))) (node (node (lf 85232590831888008332066826) (lf 1053962168901124186) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1859779) (lf 9150539923744552026166) (lf 1859779) (lf 1859779)) (node (lf 1004422578034032798) (lf 1130494776941264932) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244315) (lf 114361961480272) (lf 3244315) (lf 3244315))) (node (node (lf 15235113123) (lf 1080949679992700956) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385855918090) (lf 8855464081656258527296) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 59930564976683) (lf 855780695350837256) (lf 59930564976683) (lf 59930564976683)) (lf 3293521))))) (node (node (node (node (node (lf 155653) (lf 3473749) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 8486457122796149047324) (lf 125905692565667) (lf 125905692565667)) (node (lf 1053955576127045770) (lf 9150639008433912496192) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13355938164705535475754) (lf 936849886690279432) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 125357211287616) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 9150548947436481200212) (lf 14295916739) (lf 14295916739)) (node (lf 132507191877809) (lf 909831588266197012) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7748434236364146507923) (lf 900819990360948790) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 1080958476085575724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904298930377) (lf 1130484879725854732) (lf 136904298930377) (lf 136904298930377)) (node (lf 1941725) (lf 1071967769371164704) (lf 1941725) (lf 1941725))) (node (node (lf 120407194820755) (lf 128657893974122) (lf 120407194820755) (lf 120407194820755)) (node (lf 46734412161093) (lf 1008926175512969270) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345441489) (lf 1130514568150859812) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178785) (lf 1071964475802632260) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335443) (lf 3211615) (lf 1335443) (lf 1335443)) (node (lf 126455515504802) (lf 8634112140179386712092) (lf 126455515504802) (lf 126455515504802)) (node (lf 100344827939109294114897932) (lf 1008923977697640520) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194661) (lf 5682272791614206427148) (lf 7584194661) (lf 7584194661))) (node (node (lf 647179) (lf 1116978477548142599) (lf 647179) (lf 647179)) (node (lf 35737416605713) (lf 14362001484) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510599237829) (lf 1117015867252473942) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056439) (lf 936849887629803542) (lf 2056439) (lf 2056439))) (node (node (lf 1745045) (lf 116557561364538) (lf 1745045) (lf 1745045)) (node (lf 33539064422427) (lf 1026915279751970860) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510733439179) (lf 1130485979774369812) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 909828290939273254) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280076) (lf 10469605404) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026930679425286276) (lf 1117002666804314170) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15504007363) (lf 1130514568553513002) (lf 15504007363) (lf 15504007363)) (node (lf 3244331) (lf 7969930296323065118788) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 131952938975276) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1958095) (lf 9150611991234194735176) (lf 1958095) (lf 1958095)) (node (lf 7584211047) (lf 828755799320117260) (lf 7584211047) (lf 7584211047))) (node (node (lf 927837191354318986) (lf 1835147) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1080969475564880016) (lf 15034138710) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14967054551) (lf 1117018066946818148) (lf 14967054551) (lf 14967054551)) (node (lf 8121147479) (lf 855777398023864346) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782145171) (lf 1026926277485690944) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565935550638) (lf 8855464070661142249516) (lf 105565935550638) (lf 105565935550638)) (node (lf 6241820701) (lf 1130514567211335702) (lf 6241820701) (lf 6241820701)) (node (lf 3260681) (lf 936849888971980842) (lf 3260681) (lf 3260681))) (node (node (lf 10671579287) (lf 9150359765465805717532) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 900825483691229248) (lf 1646665) (lf 1646665)) (node (lf 1062975421309026468) (lf 138004682702958) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359035))) (node (node (node (lf 1188989884648439812) (lf 3539321) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 90673421238059478307602444) (lf 622650) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 123709085524113) (lf 1026940568519524428) (lf 123709085524113) (lf 123709085524113)) (node (lf 8855513644349823500462) (lf 7453160227091591118868) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14026940553) (lf 94567328596012) (lf 14026940553) (lf 14026940553)) (node (lf 11946721428) (lf 126459138850916) (lf 11946721428) (lf 11946721428)) (node (lf 1549287205854937160) (lf 16845881461) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1693419988264583256) (lf 909817289648668704) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 972878684649324680) (lf 1026937272601968724) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 140750441873584) (lf 8043681236124437119030) (lf 140750441873584) (lf 140750441873584)) (node (lf 123710025195735) (lf 137999715434528) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195157) (lf 1071961176730878000) (lf 3195157) (lf 3195157))) (node (node (lf 2885984291) (lf 7896107269240841109532) (lf 2885984291) (lf 2885984291)) (node (lf 14564270217) (lf 8412670166292385923136) (lf 14564270217) (lf 14564270217)) (node (lf 8121098341) (lf 7453115184498247565320) (lf 8121098341) (lf 8121098341)) (lf 3195211)))) (node (node (node (node (lf 286731) (lf 3490135) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 8043744272225569259548) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 981894675969966152) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962027) (lf 936853185225162760) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 86321394720901) (lf 10470121500) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879702695) (lf 136352327729216) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 1080987070099226708) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837104) (lf 8191264177221939052564) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1243008891726479364) (lf 963870385144250422) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653869361651826838) (lf 8633941012189639344172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9150593986187843240136) (lf 1130493675819008012) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 25636552814) (lf 7453250307880231714852) (lf 25636552814) (lf 25636552814))) (node (node (lf 981870491076804746) (lf 1053967666459263076) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55531042021381) (lf 9150611981338590085174) (lf 55531042021381) (lf 55531042021381)) (node (lf 1153045214564942032) (lf 101166210785318) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293473) (lf 1071967774337515594) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1089541) (lf 3342687) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 100067101294636) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 9150548940839411433544) (lf 7449747535) (lf 7449747535)) (node (lf 7315693613) (lf 6272586616372495335436) (lf 7315693613) (lf 7315693613))) (node (node (lf 647215) (lf 1138746) (lf 647215) (lf 647215)) (node (lf 11216124835161333678096) (lf 15435874380) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 990910679573217428) (lf 9150666042126304673878) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056419) (lf 972881983183716374) (lf 2056419) (lf 2056419))) (node (node (lf 1237015) (lf 125351036928011) (lf 1237015) (lf 1237015)) (node (lf 1414163272302936090) (lf 1008922876306948140) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 122610245001371) (lf 1130496974890811412) (lf 122610245001371) (lf 122610245001371)) (node (lf 3252619) (lf 1071957877524906022) (lf 3252619) (lf 3252619))) (node (node (lf 86321998758028) (lf 125354795368476) (lf 86321998758028) (lf 86321998758028)) (node (lf 14430052547) (lf 123159530078266) (lf 14430052547) (lf 14430052547)) (node (lf 1876069) (lf 138001058758704) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 8781623070961850581072) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 12214435894) (lf 1417261) (lf 1417261)) (node (lf 62127843434569) (lf 9150639012831959007304) (lf 62127843434569) (lf 62127843434569)) (node (lf 61030076833871) (lf 104465953816588) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288473613) (lf 15436177510) (lf 3288473613) (lf 3288473613)) (node (lf 3959840787) (lf 136353804124246) (lf 3959840787) (lf 3959840787)) (node (lf 14564384919) (lf 1117024664016584816) (lf 14564384919) (lf 14564384919)) (node (lf 974903) (lf 882806692369694746) (lf 974903) (lf 974903))) (node (node (lf 12416376981) (lf 963880277192015879) (lf 12416376981) (lf 12416376981)) (node (lf 105015575691422) (lf 8855491092258906521644) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832853205) (lf 137999044313114) (lf 14832853205) (lf 14832853205)) (node (lf 3195149) (lf 999903582290165802) (lf 3195149) (lf 3195149))) (node (node (lf 14966579351) (lf 981870486714007580) (lf 14966579351) (lf 14966579351)) (node (lf 5973286981) (lf 1008916280579260480) (lf 5973286981) (lf 5973286981)) (node (lf 16040911075) (lf 138003206357080) (lf 16040911075) (lf 16040911075)) (lf 3506491))) (node (node (node (lf 109960827576452) (lf 3391869) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318390243469) (lf 1835066) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322158224) (lf 131956428636236) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1974385) (lf 7969687075554907602964) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 963864887586111532) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 128658296356966) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384981) (lf 137997836353544) (lf 14564384981) (lf 14564384981)) (node (lf 136905708208312) (lf 909820588183601184) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 50029859676187) (lf 1117009265149542484) (lf 50029859676187) (lf 50029859676187)) (node (lf 6644392003) (lf 8633977046484216512566) (lf 6644392003) (lf 6644392003)) (node (lf 123710025162911) (lf 16845832224) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211543) (lf 8191264192615101841456) (lf 3211543) (lf 3211543))) (node (node (lf 11476967587) (lf 8486403079600620503068) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 1008926176184057920) (lf 1663051) (lf 1663051)) (node (lf 1621357445350457416) (lf 7453178234893030866952) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3375437)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 8634058096983858167836) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 1117002666804346952) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 7969876220142187741192) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 702640716170477700) (lf 864776899690758172) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12819226795) (lf 119860189937736) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 9150639019429028773972) (lf 1744981) (lf 1744981)) (node (lf 1153054011597390000) (lf 7453223278585886048278) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14295408787) (lf 1026920777309929483) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 1008916279237083180) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 1130500272888872972) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018097) (lf 909831589339938852) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143888236557) (lf 1080992562758418538) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571876035) (lf 1026926274868150330) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913040483) (lf 1130514568285077542) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 1071978769453793374) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3506533) (lf 4630585349) (lf 4630585349)) (node (lf 58827831894059) (lf 11543347244) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 1026943873765376072) (lf 14027448523) (lf 14027448523)) (node (lf 15906726061) (lf 7969687071156861091852) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433745) (lf 1138764) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 117661971955796) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761367) (lf 8855464095949909688410) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 101165404782618) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546408279781031942) (lf 131948912001035) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094124077) (lf 1008926174841880620) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029609626) (lf 1130488178931875862) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3318163) (lf 7969903258232626429990) (lf 3318163) (lf 3318163))) (node (node (lf 120956816359564) (lf 774704901707366428) (lf 120956816359564) (lf 120956816359564)) (node (lf 15503909065) (lf 1053962166686400570) (lf 15503909065) (lf 15503909065)) (node (lf 6778560549) (lf 936845487368699952) (lf 6778560549) (lf 6778560549)) (lf 3211569))) (node (node (node (lf 13221798021) (lf 3506547) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416811) (lf 15033876534) (lf 59926672416811) (lf 59926672416811)) (node (lf 101553901283135817486237712) (lf 1026937269984591948) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192090831) (lf 1071957875780075532) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5435957257) (lf 16107044871) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 128657491050586) (lf 12282388643) (lf 12282388643)) (node (lf 14967038103) (lf 8855491123045232099428) (lf 14967038103) (lf 14967038103)) (node (lf 16712130775) (lf 936853186433122330) (lf 16712130775) (lf 16712130775))) (node (node (lf 14564139159) (lf 116557561364556) (lf 14564139159) (lf 14564139159)) (node (lf 175926223011888) (lf 900819985864540214) (lf 175926223011888) (lf 175926223011888)) (node (lf 14832803997) (lf 1130500273828397082) (lf 14832803997) (lf 14832803997)) (node (lf 3326221) (lf 8191264189316566958122) (lf 3326221) (lf 3326221))) (node (node (lf 35736342732817) (lf 7379562406379015110684) (lf 35736342732817) (lf 35736342732817)) (node (lf 48933703852041) (lf 9150485886046581620800) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 1130517869235929162) (lf 16577781927) (lf 16577781927)) (lf 3408193))) (node (node (node (lf 352267) (lf 3506557) (lf 352267) (lf 352267)) (node (lf 1062946280693907620) (lf 16107044922) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1080987069898621072) (lf 1117018059967332428) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129856716849) (lf 7453223277486374420500) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 123156846174252) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 136355146301546) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762043081) (lf 1130500272620437512) (lf 136903762043081) (lf 136903762043081)) (node (lf 892989) (lf 114361557975072) (lf 892989) (lf 892989))) (node (node (lf 50031738740763) (lf 1117010364661170262) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235326147) (lf 1116992771199696950) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926708973726) (lf 138002668584992) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3326231) (lf 8781623053369664536624) (lf 3326231) (lf 3326231))) (node (node (lf 12013854883) (lf 1026906483658948636) (lf 12013854883) (lf 12013854883)) (node (lf 58829979639883) (lf 1035951072483262528) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030211084363) (lf 7453232278088559411208) (lf 61030211084363) (lf 61030211084363)) (lf 3211601)))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1117015863360159772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 8412670170690432434248) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194667) (lf 7969930263337716285448) (lf 7584194667) (lf 7584194667))) (node (node (lf 139275) (lf 123155772432412) (lf 139275) (lf 139275)) (node (lf 16040583343) (lf 128656283091016) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726246480931749908) (lf 1026943874704900182) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974931) (lf 855780696290361366) (lf 974931) (lf 974931))) (node (node (lf 1286293) (lf 1080963975456096310) (lf 1286293) (lf 1286293)) (node (lf 1581241) (lf 9150485875051465343020) (lf 1581241) (lf 1581241)) (node (lf 12765561280206010400794) (lf 1130514566540247052) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17248952513) (lf 828759099599880230) (lf 17248952513) (lf 17248952513))) (node (node (lf 51129237069837) (lf 100066027552796) (lf 51129237069837) (lf 51129237069837)) (node (lf 125907571875973) (lf 954873077803057210) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772459235) (lf 1130500274902138922) (lf 15772459235) (lf 15772459235)) (node (lf 3309863) (lf 936859785918808138) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3391851) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 15033794604) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695947) (lf 1117015866312949832) (lf 1695947) (lf 1695947)) (node (lf 1957999) (lf 972854491231813644) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 14362435670) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 126458065109076) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 65427317907479) (lf 9150666044325327929434) (lf 65427317907479) (lf 65427317907479)) (node (lf 958565) (lf 7453223280784909303834) (lf 958565) (lf 958565))) (node (node (lf 12282224791) (lf 954868683447631936) (lf 12282224791) (lf 12282224791)) (node (lf 4094009373) (lf 1053965469650599980) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 1130496975025029142) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 855780697632538666) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 7822194192156302082076) (lf 6375612447) (lf 6375612447)) (node (lf 126457663258818) (lf 1053968763756265530) (lf 126457663258818) (lf 126457663258818)) (node (lf 130307497435301) (lf 16845881528) (lf 130307497435301) (lf 130307497435301)) (lf 3359031))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 131953610063926) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085573321) (lf 1117009263874179148) (lf 123709085573321) (lf 123709085573321)) (node (lf 131407411994831) (lf 7453367388276404027404) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 9731940489) (lf 16643981323) (lf 9731940489) (lf 9731940489)) (node (lf 12416491669) (lf 15436873830) (lf 12416491669) (lf 12416491669)) (node (lf 48934106603593) (lf 9150639029324633423974) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577650871) (lf 7674755346455666966554) (lf 16577650871) (lf 16577650871))) (node (node (lf 14564139145) (lf 128652189450316) (lf 14564139145) (lf 14564139145)) (node (lf 106115624272048) (lf 9150449851752004452406) (lf 106115624272048) (lf 106115624272048)) (node (lf 6376087639) (lf 1130514567479771162) (lf 6376087639) (lf 6376087639)) (node (lf 3260687) (lf 936849889374634032) (lf 3260687) (lf 3260687))) (node (node (lf 1297071879269629968) (lf 8633941003393546321948) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 14564270277) (lf 1116998268757835840) (lf 14564270277) (lf 14564270277)) (node (lf 6913040457) (lf 1130534362313244752) (lf 6913040457) (lf 6913040457)) (lf 3195205))) (node (node (node (lf 1400971) (lf 3408255) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 116561118134336) (lf 1433647) (lf 1433647)) (node (lf 5704933443) (lf 1117021358502264908) (lf 5704933443) (lf 5704933443)) (node (lf 132507192107217) (lf 7453277320681902964756) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013723795) (lf 1053936877918584843) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 7379517379178834346028) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272277) (lf 1130517864806744072) (lf 15101272277) (lf 15101272277)) (node (lf 2056429) (lf 909834881834975264) (lf 2056429) (lf 2056429))) (node (node (lf 85232590957989897410068490) (lf 1080983766665396314) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 1008923976489680950) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212113) (lf 1130496975964553252) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277083) (lf 118760007991384) (lf 3277083) (lf 3277083))) (node (node (lf 1351717) (lf 1116978477548535836) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 9150611986836148224064) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801099) (lf 7453277314084833198088) (lf 61030076801099) (lf 61030076801099)) (lf 3342673))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 286725) (lf 286725)) (node (lf 15369281699) (lf 8634031075386093895708) (lf 15369281699) (lf 15369281699)) (node (lf 1053962173398212746) (lf 9150666030031676768320) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13355938164705535279146) (lf 1071957875511640072) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 81000833945388945089052676) (lf 85771235328007) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 126456722931776) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 9150566961834990714964) (lf 14295916691) (lf 14295916691)) (node (lf 132507057660081) (lf 936853186030469140) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1220629) (lf 100060658843659) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1116987273641410604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272265) (lf 1130485979237498892) (lf 15101272265) (lf 15101272265)) (node (lf 140754267504860) (lf 828753601907441700) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 711654513434574986) (lf 131956428857456) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55530505183301) (lf 8412697182392592056374) (lf 55530505183301) (lf 55530505183301)) (node (lf 9445746397716005191888) (lf 1130534359360454692) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3211553) (lf 936859785516154954) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597587) (lf 3244383) (lf 1597587) (lf 1597587)) (node (lf 126456052375714) (lf 8855491083462813499420) (lf 126456052375714) (lf 126456052375714)) (node (lf 1695823) (lf 8412679177889687191624) (lf 1695823) (lf 1695823)) (node (lf 7584194637) (lf 855766401967898636) (lf 7584194637) (lf 7584194637))) (node (node (lf 385031) (lf 1116978478823964700) (lf 385031) (lf 385031)) (node (lf 62126769446957) (lf 14630469708) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307415701) (lf 8855464093750886432854) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023651) (lf 1071957876451164182) (lf 2023651) (lf 2023651))) (node (node (lf 10537312389) (lf 117657073008698) (lf 10537312389) (lf 10537312389)) (node (lf 32439015923739) (lf 1053936877918847020) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733373595) (lf 1130488178797658132) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 936849888703545382) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663780156267462668) (lf 116558702215196) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8412670170696942895236) (lf 128649974612026) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 1130517867088445482) (lf 15504007331) (lf 15504007331)) (node (lf 3260715) (lf 7969930299621600002122) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074084997) (lf 3309935) (lf 11074084997) (lf 11074084997)) (node (lf 1053937981860438154) (lf 136350985551916) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16040845519) (lf 8855473093253559795784) (lf 16040845519) (lf 16040845519)) (node (lf 62129856897103) (lf 7453250294686092181516) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1187857) (lf 15301640203) (lf 1187857) (lf 1187857)) (node (lf 1080969475564863632) (lf 125358687682646) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 135804653084887) (lf 1080990369439416422) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147447) (lf 7453250302382673575962) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782210711) (lf 1080969473014235200) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565935550622) (lf 9150611975841031946284) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241755165) (lf 1130517865746268182) (lf 6241755165) (lf 6241755165)) (node (lf 3293449) (lf 909831589742592042) (lf 3293449) (lf 3293449))) (node (node (lf 12819095707) (lf 7379517370382741323804) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852101) (lf 7822320312737077985344) (lf 48933703852101) (lf 48933703852101)) (node (lf 129757741613220) (lf 138001864179780) (lf 129757741613220) (lf 129757741613220)) (lf 3391803))) (node (node (node (lf 1188989885118226438) (lf 3187075) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 97318390292645) (lf 14227767354) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178546321) (lf 1117012562409111628) (lf 132505178546321) (lf 132505178546321)) (node (lf 1080995317913600174) (lf 828747003763834900) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14027202705) (lf 94567328743468) (lf 14027202705) (lf 14027202705)) (node (lf 12349374612) (lf 128658162139236) (lf 12349374612) (lf 12349374612)) (node (lf 1549304248486510664) (lf 1130480481410842632) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 140754200477912) (lf 101166210138144) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 118759605059720) (lf 1035944471856726100) (lf 118759605059720) (lf 118759605059720)) (node (lf 1597507) (lf 1008916279908171830) (lf 1597507) (lf 1597507)) (node (lf 123710025195727) (lf 137999849668640) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227925) (lf 7453367408067613327408) (lf 3227925) (lf 3227925))) (node (node (lf 2886000675) (lf 8043681221830785957916) (lf 2886000675) (lf 2886000675)) (node (lf 114912455598217) (lf 8634031095177303195712) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584129097) (lf 7453151213295266594824) (lf 7584129097) (lf 7584129097)) (lf 3244363)))) (node (node (node (node (lf 286739) (lf 3227993) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 9150548916650155622428) (lf 15369281669) (lf 15369281669)) (node (lf 51132727140427) (lf 123158724706376) (lf 51132727140427) (lf 51132727140427)) (node (lf 131407411765419) (lf 972881982244192264) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 95118293082253) (lf 774704907143184412) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819243183) (lf 13422395464) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 1117015867118256212) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919390896) (lf 8781559987581718446100) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10182981046450943836164) (lf 981884783653765174) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 8855301941074556616748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1130494775330652172) (lf 1794139) (lf 1794139)) (node (lf 25636552798) (lf 7453277329477995986980) (lf 25636552798) (lf 25636552798))) (node (node (lf 981871590588432522) (lf 1080989264223535204) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926090784102505085681668) (lf 9150639002936354357302) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564909264) (lf 138001058676774) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3326241) (lf 972891881070067792) (lf 3326241) (lf 3326241)))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 58827026571307) (lf 11543199788) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 1008926176720928840) (lf 6375989323) (lf 6375989323)) (node (lf 7315497005) (lf 828747003226963980) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370723245044590002182) (lf 12885426187) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 15704342604) (lf 106114751783085) (lf 106114751783085)) (node (lf 972894631594852500) (lf 1053965472737607770) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056403) (lf 1071961174986047510) (lf 2056403) (lf 2056403))) (node (node (lf 10256632915856606773254) (lf 125353654517818) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11584825526706189451290) (lf 8634031084182186917932) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 120410684874907) (lf 138001461182484) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260675) (lf 909831589474156582) (lf 3260675) (lf 3260675))) (node (node (lf 120956816408724) (lf 126454307012636) (lf 120956816408724) (lf 120956816408724)) (node (lf 15503794371) (lf 1117009263874179130) (lf 15503794371) (lf 15503794371)) (node (lf 7315693667) (lf 104465416757296) (lf 7315693667) (lf 7315693667)) (node (lf 3457325) (lf 8781650092559614853200) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3359091) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 116560447045686) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 9150666034429723279432) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449960527) (lf 882806691430170636) (lf 7449960527) (lf 7449960527))) (node (node (lf 5435957261) (lf 15704342535) (lf 5435957261) (lf 5435957261)) (node (lf 1499315) (lf 15034171482) (lf 1499315) (lf 1499315)) (node (lf 14967038163) (lf 8634112179761805312100) (lf 14967038163) (lf 14967038163)) (node (lf 7986798647) (lf 909828290133966874) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563860629) (lf 123158724673543) (lf 14563860629) (lf 14563860629)) (node (lf 1581121) (lf 9150638997438796218412) (lf 1581121) (lf 1581121)) (node (lf 14832853149) (lf 1130493676758532122) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 1071961176328224810) (lf 3244301) (lf 3244301))) (node (node (lf 14966841503) (lf 1026906483658801180) (lf 14966841503) (lf 14966841503)) (node (lf 48933166948361) (lf 8412616123096857378880) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504007335) (lf 138003609010270) (lf 15504007335) (lf 15504007335)) (lf 3522875))) (node (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 130304007577765) (lf 15301640250) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080978823360086160) (lf 136354475212876) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 62129856946225) (lf 101165002129428) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1812111379) (lf 981879282806915083) (lf 1812111379) (lf 1812111379)) (node (lf 1396180759362289702) (lf 131956831289446) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 123709622509769) (lf 1130493675550572552) (lf 123709622509769) (lf 123709622509769)) (node (lf 140754200232120) (lf 909823886718533664) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 32437539397651) (lf 123159664746582) (lf 32437539397651) (lf 32437539397651)) (node (lf 1614019) (lf 8855337975369133785142) (lf 1614019) (lf 1614019)) (node (lf 122610245099679) (lf 16845881376) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227927) (lf 8781560002974881234992) (lf 3227927) (lf 3227927))) (node (node (lf 12013838499) (lf 9150485866255372320796) (lf 12013838499) (lf 12013838499)) (node (lf 50033081294923) (lf 8634058116775067467840) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361844068073544) (lf 909801896485847048) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3457357)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 10847144907794593103878) (lf 9150566931048665137180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132458688525) (lf 7896161336625625464904) (lf 51132458688525) (lf 51132458688525)) (node (lf 9224435015574619766954) (lf 7674755336560062316552) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 774698310208405636) (lf 85771235721244) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452267) (lf 15034024008) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 9150666041026793046100) (lf 48933972254741) (lf 48933972254741)) (node (lf 974965) (lf 828753600967917590) (lf 974965) (lf 974965))) (node (node (lf 10537312403) (lf 1026920779927552054) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 8412616112101741101100) (lf 12953526455) (lf 12953526455)) (node (lf 50033349713947) (lf 138001058463756) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018081) (lf 972881984123240484) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129505521691) (lf 1117021359777448042) (lf 51129505521691) (lf 51129505521691)) (node (lf 125908377182403) (lf 1080969471201902650) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181475939) (lf 1130517866820010022) (lf 7181475939) (lf 7181475939)) (node (lf 3211559) (lf 909834889619652676) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3309929) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 116559775957036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712335) (lf 1035951073020133448) (lf 1712335) (lf 1712335)) (node (lf 16175177957) (lf 101164465258508) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695889) (lf 14227767307) (lf 1695889) (lf 1695889)) (node (lf 132504104607917) (lf 119860995244116) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106587159) (lf 8634112174264247173210) (lf 48934106587159) (lf 48934106587159)) (node (lf 1728691) (lf 104463939665946) (lf 1728691) (lf 1728691))) (node (node (lf 10671546515) (lf 131950724382778) (lf 10671546515) (lf 10671546515)) (node (lf 4094124061) (lf 8412697176895033917484) (lf 4094124061) (lf 4094124061)) (node (lf 9224362949183415074970) (lf 137998775877654) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3350935) (lf 8191264187117543702566) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 7084324429206577840156) (lf 1302559) (lf 1302559)) (node (lf 15503909059) (lf 1117012562409111610) (lf 15503909059) (lf 15503909059)) (node (lf 59930162274341) (lf 1130517867491098672) (lf 59930162274341) (lf 59930162274341)) (lf 3244337))) (node (node (node (lf 73735) (lf 3539315) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 125356540198966) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716465226540220432) (lf 1035944469373550668) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192090799) (lf 909831587729326092) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3288604689) (lf 16107044875) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 131956025983066) (lf 12282388627) (lf 12282388627)) (node (lf 16577650839) (lf 9150639028225121796196) (lf 16577650839) (lf 16577650839)) (node (lf 16712130743) (lf 972881983452151834) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416360585) (lf 119856096297036) (lf 12416360585) (lf 12416360585)) (node (lf 175926223011872) (lf 1026920777309962294) (lf 175926223011872) (lf 175926223011872)) (node (lf 1008927827197329564) (lf 138001058578458) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3162383) (lf 8781559999676346351658) (lf 3162383) (lf 3162383))) (node (node (lf 10625612834976808796176) (lf 8043645193033766928412) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5436416009) (lf 954868679756578880) (lf 5436416009) (lf 5436416009)) (node (lf 1108016365720846502) (lf 1130525565817438282) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440961))) (node (node (node (lf 614411) (lf 3539325) (lf 614411) (lf 614411)) (node (lf 1062946280693907596) (lf 16643981370) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 1053968763756265548) (lf 1728595) (lf 1728595)) (node (lf 7584194609) (lf 828753600833699860) (lf 7584194609) (lf 7584194609))) (node (node (lf 12013707411) (lf 1026915279751708683) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 136355548954736) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384969) (lf 138001058430984) (lf 14564384969) (lf 14564384969)) (node (lf 761917) (lf 130854232637472) (lf 761917) (lf 761917))) (node (node (lf 50031738707987) (lf 123159933182042) (lf 50031738707987) (lf 50031738707987)) (node (lf 1663171) (lf 1008922876978036790) (lf 1663171) (lf 1663171)) (node (lf 1008928926708908190) (lf 138003608223776) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162395) (lf 107764891713604) (lf 3162395) (lf 3162395))) (node (node (lf 15235080355) (lf 1035913683047907356) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 1053965470992777280) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030211084331) (lf 855777396815904776) (lf 61030211084331) (lf 61030211084331)) (lf 3244369)))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 8634103132980131954716) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132727140365) (lf 8486457146985404858440) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315742821) (lf 828743704692031500) (lf 7315742821) (lf 7315742821))) (node (node (lf 253969) (lf 1026906486276390940) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 131954818023496) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400518164) (lf 1035951073959657558) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974899) (lf 7453277321781414592534) (lf 974899) (lf 974899))) (node (node (lf 14295474325) (lf 1116992772475125814) (lf 14295474325) (lf 14295474325)) (node (lf 16711688377) (lf 954857684640301100) (lf 16711688377) (lf 16711688377)) (node (lf 12765570287405265141786) (lf 1130517865075179532) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17248821441) (lf 7453277330577507614758) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143888187405) (lf 10469457948) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182341) (lf 123158724673594) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 138001058709546) (lf 15369789635) (lf 15369789635)) (node (lf 3326247) (lf 972891881472720976) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3441003) (lf 4630683653) (lf 4630683653)) (node (lf 129204227498147) (lf 125355869110316) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972619) (lf 8486529204579442917448) (lf 14966972619) (lf 14966972619)) (node (lf 62129856929895) (lf 7453223273088327909388) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433759) (lf 14630871130) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880044) (lf 128657088397396) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12618104422856315822162) (lf 1035953273654001764) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 958549) (lf 828753601236353050) (lf 958549) (lf 958549))) (node (node (lf 14429708439) (lf 963875882702389312) (lf 14429708439) (lf 14429708439)) (node (lf 106115691372719) (lf 1080987067414872108) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241869901) (lf 1130500273559961622) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 7453277332776530870314) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 8043555121041219354652) (lf 2080595991) (lf 2080595991)) (node (lf 126458200129730) (lf 1080990361923141690) (lf 126458200129730) (lf 126458200129730)) (node (lf 129757741859012) (lf 138002266783818) (lf 129757741859012) (lf 129757741859012)) (lf 3408183))) (node (node (node (lf 1188959098322862084) (lf 3424633) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90673421238059478307651620) (lf 136351656640566) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132505178595529) (lf 123159664312396) (lf 132505178595529) (lf 132505178595529)) (node (lf 131407411994799) (lf 7674755338759085572108) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879456909) (lf 16644137080) (lf 11879456909) (lf 11879456909)) (node (lf 12349489316) (lf 15705309290) (lf 12349489316) (lf 12349489316)) (node (lf 66526426882133) (lf 9150666050922397696102) (lf 66526426882133) (lf 66526426882133)) (node (lf 1117028512710705334) (lf 7969903251635556663322) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 101165137297544) (lf 131950724382796) (lf 101165137297544) (lf 101165137297544)) (node (lf 1153027620231119024) (lf 900819986133090358) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6376087631) (lf 1130517866014703642) (lf 6376087631) (lf 6376087631)) (node (lf 3293455) (lf 909831590145245232) (lf 3293455) (lf 3293455))) (node (node (lf 1297071879269613584) (lf 9150449837458353291292) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 13490495625) (lf 7896161332227578953792) (lf 13490495625) (lf 13490495625)) (node (lf 8121098343) (lf 1130525566756962392) (lf 8121098343) (lf 8121098343)) (lf 3227973))) (node (node (node (lf 1663115) (lf 3441023) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 117660629778496) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 1117024657037197388) (lf 6107619411) (lf 6107619411)) (node (lf 132507192107185) (lf 8781442893991406600212) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161207443) (lf 1053936880133685292) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 864785690750566444) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762026697) (lf 1130522262853320712) (lf 136903762026697) (lf 136903762026697)) (node (lf 2056413) (lf 936859778536783904) (lf 2056413) (lf 2056413))) (node (node (lf 87421711769747) (lf 1117012563684425818) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235375299) (lf 8412679167994082541622) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179345) (lf 1130500274499485732) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293467) (lf 122058542874718) (lf 3293467) (lf 3293467))) (node (node (lf 1315075282931302404) (lf 8043735265026314502172) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 129206509461699) (lf 8634112159970596012096) (lf 129206509461699) (lf 129206509461699)) (node (lf 61030076604459) (lf 104465953783816) (lf 61030076604459) (lf 61030076604459)) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p36256 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x65405780870eae219c3a5510980f2010c0494bbd8de219045de51078dfe052c0d751058dfe010c02281b2969719045a550fb886a43ea39bc0af0e6e1d82881c75b015d44063ca90fca1ff078412550fd83ce085a87dc07921f31bcc3788406a1ef1bec35886a506160d941a250f58de64332879d059052a43c6012824aa1b30a5412550cd89aa15ea83ac6f30de210c48118db2937f01ec83a47bb8f7642bc83f8dc5137e367c6e287bb137e0a6437d8075219a0d941a2834905d20bfc0db81cf038e4362877caf3046629d286ac05f000a04ba869c8690f6943366e287bb137e36b259cc07f086a03124dfd0af20fe0a6437f86f30de20bdc1a68223017203040db81cf038e00a40f081eb0362102c8668b391ad6355468a8d7f1b3a36e46d981950a2a095c4df4b3980b2439486990d51672093c1298d0ca1ab0a0c6b98d1d1aba375c06b81950866437a869c6ff03621bcc6888d7d1aa635a46d28da904b6065428a89bea19b072c05c907f21a634f23ddc299219a07ac86a82991b8a1bec3dd81b7039e072c0e38365068a0ba48774c0390b21dba600c6f11806192c60050ef80f2432c8728dad21b30a0c6a08d6d1aae016407880d7025e4364876c76f21d721643ad47bb85321bec82f47358e6a1eea874c4371b4d439e2ff8ad4a1cb01cc03a8d52a1c735540df8d3ea1c3354c0df8d3ca1a3219c3b550cda19a0a6435890d10445437e02c909aa1bb016401980d121b7017c837c0af20de1cfa86ccd411b86016421980aea1af0a6486ac2f704451df6422877c96730a1c03a86f30de210c42ff8b3904721e8c3948759015e035c6a685151aed434e012907b00521bcc37880c1039e072c2058d3f1a7234d46a28d49049e17fc28a8b3896932d343228b48a19b1ac486690d185ee0b7a867c6f11486192c52050cd80361bf414c8079219609d48338096a1971bc40f9824aa1930f6c1d250c7869e075a862c35905ee0d12861c2e9069e42da860c28100b602bc839875b069e1cb41a28799217f0ba410a50bd869e42ee1748344a17306fc09750b78552407410a50b590ce1e52859c8690ef142c6078851502f542be37e86f104ee09ec03e8295215b07b412547e990d21d62398c17b0ef21df439487310eb21fa4057800b07ed418637d9060a1570d2406290a9869e109c853c1d7015e42968378784a1471bcc850c07b0315427e05982bca13b1c9439f805ea13702bc84cc7570e4a425e3c281d8a0f7071c82c4dd381ae41ec02d81d70f0a1e243c587250e5a1cc43ab87950e861ee4057821700ce017c15685c9089a00d46ee8fe91ba542563b888450f35424e097805f21231dac433873ea11f0c741a2508d821a422e3c3908990d21d926e2d089063a3712844c3450626371283fc6f100fa41fa843c7350f39421619986f8a10721f441ec86f107942063ce80af0e6a1d7a83ac6f320e941fe14a8246a0fb1d3c3968767021941ee0db86f3037206ec6b18d4b20f301ec83a507783ce085283ac0fb031d41ce1549071815e1ecc837c8670ead41b60258092a0d71bcc378842f20d3408c6ec5067816602d41a650658532418e0f58222862b0c543745061816a038c82fc36506914176024806c868f0dbc1a3505b80923f9a82cc6f320af01ec0c743478d5e1a941de83bf088613621a2c347017e0d123e1c6f1053a19ac39dc0c1069107de39d87c283eb07d40fb86b88fa71f4c1ab505582820c2a0d1c1730345414e361870ea05f40bc3e25051859e0b82827c7150dcd4136807802a8e7b1cf43e9504b8d9a1c3a824c4812071411e1ab82f1208b1f4c3dec87b0f79410e0618578a083073c1a5503f86420b8281ec11f035d40ee24084ed2073155408f84aca06f0c7409282e08dcb1aec37250358daa13e438c831f0dd5214e42986a290072184401503380a20842818c81d105e1f3240ac87b102940be43d885a8e731ce43e082f0a05b0aec15980c490970a54121447590f221ec425446b88d602dc23a502b8b7e1c1425550298d9a0bba813c6bf09ba11e424c50258032009c1d14ff186ee3fc2811c07f087a0ddc20550218e2e1bba80fc2ab203b1e5480dc8670f65406605980b70aed405e1de86d9077540564228770a02702f401550118df220c44308870a01f07bc0f886b8a01b1b6421e83bca01710f41dd50098d161a541489007888e0312802c6a70d661362801c7190ddd400636986ec9047219c4114fff8a0a1bba7fec43908e53fee071806c9ff3219c3f94ff782263fd6101802a9fe70a443344ff180fe10f42014fef8df61bfc2c845818b0215f43834fed99f614546804feb89b21b647f44fe380fe0dc47f14fe9886e0f6c2bac36f077915c62ba80c10ae13f7e21b8fde9fcf03941f3806c9fcb10dc1f183bc9fc710d42014fe1886e0f8c1dd4fdf87c611ca7eec48b091a1adc7ec82de9fb71be41aa886d10de1f527ecc20f040e00aa7ebc53f07e6188428c86f9102a3f5643d886a9fa70a5c1234fd183e6090a7e7c62107e6181a7e6c25f1f971be43d7884d10e53f2629f83f30a39117622e846501893f1e3868fc590b63f0e43d88789f831c5c18d85090dd53efe0818188991b323426f8ca29f7b1aec36386e49f771214243802a9f733ee43118af29f73082c5224fb785960ccc1944fb588fe14627d9c2a70c52097a7d8c44f18dd) (ReplayFast.packedGroup 6 0x42940ee51c5880e3722521c1c71485470e1a7824d057947068d98d06a37f1bcc378842f204635128afc1c7017e02e402b86f30de245646b780d100be1cfc3a0886710d21d5c3a691bf01460a041428db11b42457c8d9824b049a346c0128085032206328dfc1c71ade03440e48dcf036e015c37986f12046372403b842f015d431e0db80b3017e1bf413c8d65218e0af28dec28503ce01d4378875d0f3602bc10e85c90c9a19ac8358de0a3770a3c8b051b998061dea856c82b0f5135fe3788d7f1b3a01f485651b785f245ba8dac2910cd546960f691a48fbf21643ef51b380f21bc41348246a3631d640574ff9815e11647fc8756a35f0a4434551ad8eca04328a0c6f3228204bc03d80eb031946ae03e917ca353037c15e51a7832206548838d16a34b1bc403e82670491468e89b81d6a1af07ac86b51a180ae03240428061233f44d43a7519d81e204ba8ccc1c7051e0d2282cc6590df61bf48cc418b80f61bfc379828d057a02cc06f818b20b203d40da519b86260b828ccc4370d15465e1998354a32b0a2c125517d8de245f28c9c9bf0d621a940af906d061146460e190530656463e43e918d90de1f1a8c5c05701a206ec0eb812f2313300c3c4516d8dfe1a9437d86f10d5e45b28c3c7fd0fa21d528c2c7a910561d4a8c1c0df04da0af2883c079220d460637f81af0de2265c5148d05220f037c1369106a2ff217c3eb47378e6e1ff28bec1f30526092a8bdc28d044545e637c885d10de21b28bbc019008606d40c65175829a0d828b9c6850ccd45c61469062a2df0d641a251518d6245428b6c4b90ab213642c58ca0a1e743cc6c5516b863a0b7a865c87d102f21bc40b47d398061e923e2d1550f8a21ec3e9485f90c2217a842c75f015d2a266ac8a43937e350a467c9bf1aad2006406882f110512f64378800826b04d46be84bc903f047417044bd8d620b848368d56826b1bc437d8135053e12f4544866f863a0d8225ecd59137e1bc453986b10d4a0ccc337915514b612f4184466f8de229cc199873c826b35bc6ac8ce50de229cc3798ad50df60d8c6d88a8906a236f409a824d22be368412a84bd0f8a21ec4359084826b36c46de835101ae35644df8d4303761bcc3788ad511a21bf4521881f1b4209dc13f91571a5e03b425e87cf0cde1f6c4428134897b1bc453991550626296a09ac70d0e221b3425e855f0269207e6ac89bf0de229cc46986b10d4a08b419687cf0fb622143378dd10e1a0a5c36690cb061e296a337c7cf0fb6221440f87c510f621ac37986f115aa19bc21984310e1e1a7428f466f85061bc46728a730de62b5446888cf20e219bc842d0850a7e2aba8b4c40b1b91406e1258da08f431e8480d82a8a2cf0d646ab473d86aa1cf43e25165a25237228b1cdc9086237428afc07b0de2457a8b0c1c70699457e1248247004a02fc82c515d83c209228adc3d1006a018a4dfc1c5137d455e03d86f322ad456603d86f3005e00c468d8d2f22af03d40d4818ca2ab0b2c19550cf90f621e482947658eca21a43a04d61853e1ab43528d611b8a1eec2eb90cea2a341b417050619aa617fc6ae505f816641827f6cfed19d535868a8829d1afa1bec14f905e82eb05d42b08d60a2a71a543335151853a35f414f86f10182072c33585d321ed453e21d80c4a29b09fc1408d88a26710bc899514b83960be41a6514981ba4422836c0f520f5349e05980b920d934168a48d271a0a064c6844d27833e065469351499a5235340cc8d0aa28f0c8c18d8344a28b35cc0dd8d44a27f44fc1a65123a24634d40dc8d36a28706dc6b481b90376354c4df8d3ca28304bc07880ed1a4d1fa611c80af0fd21e8a847c8670f4135f6189908e9a1b35f46868d10a27f0c441a4513d869e0d12396c6f30de2408c6d2472580b60a0c057875b0e5a1e643ab87250f6643f483b82e9068a0d3c32282aca18301f414a86f1048e092c12681e1218144ee1a782aca27321643cc4d7d84b6094c6be51378f1244d642c8742a25b1bcc378902319f5447e02d911ea1e7371414187bb226a44dc879912d039626fc17c8d51068a359c1a781b902a205346788d2b00ae064c853512d8f7643cc89b8d3b225a06ec6b350f38de201bc03980751aa236240e390f2a26f035c6b3512d8f7634ec02c8dc5226a0a0c05787570eb61c9439687850ede359c8968059025e0ba41a2834f03b944d637986f1086244ce8118d94826b016405790ed026944b607580f1225944c606d80aea25f21ec3e2512da0f63542895c0c1069944a637986f1224f01fc203512581ae034c6765123837606fc6a650d38f46434c15551218ce6172c66d4d0d849e343288fc03100bd4476434874ca0e341c41554fd585d241da427c6a30df23f54427511b8eae1e8405781750479446688a870ea22f1aec82991158df23f5443c5113a1ea376a883c04d012541ce03b911300b6072c87a8da90382441c05790730eb60d3c39683450f320ba410d511381ae35a2883c1cb21ea36a428a81c100ee016c4df824d0e5202bc06380d3019a33cc688910722111ca6126807700b61d643ad87290e5a1de43f287990436085c174800f0026419c1a6817b07ee02ec0c88083013234423cbc07500b6079c87e82390f2e444643487a2a1d743ac3cc510f80b643f287ac44321e944366ca8cfb21fa034c80f510b8372)) (q (ReplayFast.packedGroup 6 0x1e744158d231b9210bc28a83528eff030405f86f10b9219ac2e58dd08e6704a4258435399ca01cc0db80570ebe1ccc3bf80af02f6034c0c8833b22660d4c00a87d506d60db46bfc86f10a21a8a695d01b036e015c6bf8d2b042935fe06080bf01721bcc3788281050a0a246d88da11ba2092c8d986670052346c342840b1b9637242098a4c9acf1ee410c80c1017e1bcc378834505d2348c6b985151ace0a0414282891ad635a46bc91b30cce342c3428d7508262a9a6b3c057036e472c695c79d10561dcc8ce4d238de6345e37890229487093411b47b99ace086686a8a43043203440db805720d6019c02f915b078a0f6401680311b263664695836f094e0e8a10cc0d100ae086468b90f90f121e2c42c88450e861dbc3cc875d0f72017c0db8057000a04c425a80d1018202fc02b8067078a348c6bf828521fa17241e04d23805e001c001802d01a206dc06080bf00ae1bc41408d23055a02bc10b81910cda191c3338dd29a4706dc06080b3017e02e4378828105520ab40578217049a19b432380930cce348a87cc1b71b0303440ee4d1781a206dc87c421984320ba40e780d1036e45bc6e18d171b0243e6694906b8e8621643c481dc9a2f062c6ab807301a206dc06080b900ae46948d38d9f21320a14057842f21f236fa10cc18b036e431c68b8d551aae0d6410c4d17836e431c068805700e603c48ce918b0ed61dc40c8819510ce211410c873f0eba1e6c694906b06b2345a694c0571a51345e68b91071b01435652180d1031606dc02b90d51b22431c6ac8db101e246748c5876b032206544338d7b1a361cfc03091070066360a86aca4321aa3642892d1350f6d43560c580d1036e030402b86ff0df6356480d807301e244940c881af036243540eb804b06c61e2442c872b0e861dbc09884b522be018400a83c506ce0eea8afc0b3017200cc6c1826d012d290e1a78a4305d20d1486a91259af64494899c0b3017200b401780951a3544960c58d5901a206dc02b80610e8621643c4915ea03702fc05c86f103c2079c80d4d7b825a062c0e886f3078a35ec6e591331b8e0f3c6e684c50afe15c26bdc3d51af64492899c18b1ab203c406881b700ae44cc098876b10ce1e148afc1d9016602e48acc193032a34bc68d804b012944ce06084b5212543560c582e9068a3564078812d03a203440db80c100ae1bcc0c881d90f1221643a1876f1a9e04c41e284b50ae244946e5857f1b9a0f3c86a5125878a03041e590d59b8e424e1b783ba9af713146e64d4f81a2343e02b806694870d3c068818b036e015c52182191aa201cc8ce876b0ee2219c422873f0eba19340578d0f1af634a6019805e9a1f034405980b900ae017c016802f1a1e441c0498d8b04d645323a6c02f22491936899874c843303440c581b7218e19346aa82191a9e46946a9828521250866068818b036e030405f80570de2078c84990d5051220ac6b1879d043119360db90c71a52034402b919d0ed6219c39f864d1a2a00bc02f50c781a20a04849464d80ae06dc8ce8771108a1e6c3b588670e7e034406080bf0de21934849805f0512001c01990c7043308642e4866aa24b065404250c79b5646946c3464d80ae06dc8ce8771108a1e9c3cd875d00e6034406080b3017e1bc40f38285015e08742e482bd0cd6093411c91bd0c9a073c6e8506b836e030405f86f11afe079c14280af043a41d42e4866b1b75290e52186ff031606c4694c057036e34a48ce876b10ce1cfc3b888450f3603440db80c1017e015c378909300be0a041428289000e00cc6bf8219236617243358daa9a5303440c581b7017e424c14082851aaa46cc6a94a43831606440db80c10172015c37986f11aa201cc078919d0ede21643bd817b1486101c6ca4a438a2a1d366cd81cf1b21062e0e3915f1b22030405f86f12356478c3a6906b03151d3603a80770e59062e8d581c71b42071c8ac874d22d2290c0e381b7017e02e402b86f30316063401280eb025e1dc4422875d015e0a1c11285d31ba11d3602e80d1224a03248638d6a831701740c591cd038e062c8e98191036e015c05787571a52219c3a6878504a607646b551d384fe36c20c5c191038e06dc06080bf00ae1bc40c590c71a5202bc14391d29a5345a452181b700ae1d5c3ad886710b21e143b7812f01da0764694515786260c22694cd0b22ae34a2863c16b026a030405f86f101a203546ba8d0b21f6477c6b9418b832246ac0b58135038e06dc02b86ff0df6020406481b50e9a09341178257015e1d5c43387850316431c8f2c2dd06c11d3606491691486071c0db80c100ae02148d0874f0e9a0f1442c88690ede1d6409980af096a0a1c6e885d30781478e0e481c71b9d478606080bf0de210c48e88de0a2d3457c0e391691b21456e02b915aa2671bcc3789132a0d710cc8e8906aa3bf17fc8b98d78a3af1bcc37890231b0945a68eb9168a3bb408c6e4516985d2071c06080bf01721bcc3788223005245a28ebd1ab02d604d40e391d723b717fc6d051d9817e418a8ebc1c7018202fc8eac6f123a737448e8c5d30cd5473e1a782c4a39b03448928d6aa39702fc05c86f120ee085487fd0ff1ad1424e02b90d510561e7410a800f000e424a86ac0570e8e1dcc86a50eb886641aa10dd0eb043547268118d72a38f06440ec4d659ad246946b250a5815e) (q (ReplayFast.packedGroup 6 0x1dfc8e88dbe8eff030402b836700121dfc1dd4d31843246ac6cf4d278eb221a43f2877921ca06dc37986f11a4e05ec0088da11ba2408c8e88dc89a4f02cc05c819122b235ba3b0c761015d08ee6a485151a8905c610c80c1017e1bcc378823b039e290c0b890231ba6458a5d3cd4b08623512521cd33050e47520b8c18b043246ac87281b700ae02bc11d81710eae219c3c281cf036e07646b74237839e361a0b8c23b039a290c84e817106a635e20b8c21923563494056817102e606448b2818b21ca06dc0608057032606545d38431225235146988d1d220e349c6c2824d0066079411b87a510b21cac3a1876f002a01848ef8367078a12d41dd4ba782e61bc483483f507de2e9a692c72d086236aa521c23b039e08648d5909d23ae08ec0e7909d031608648d590e5036e015c37986f1015e1d5c3ac886710d21cfc3d18d872046364c0b98191039a073c8b2818b043246ac8728193032a290c6e891e3031608648d590e500ae08f40038d7b00c1290e6928d07220e290a6c3c2191a6746ac6d0423b831608648d590e5036e015c8f38d211a66074484e8dc5050e02bc3ab875b10ce21643c2876f0476361c6a490bd1aed361e11d82192356479c0c58d3303a242746e282871a4243940db86f30de214548118d7321be351211dc18b043246ac8728d21036e015c8f38d3303a242746e28287015e1d6443487a30de61bc40c88173047605cc0c8818b043246ac87291651a4206dc02b91e71a66074484e8dc5050e02bc3ac88690f461bcc3788515204635cc0c981951a6234748838d27049a361a699c1cb23d1348606080bf0de61bc46e990eb23c2359211dcd772046064c0ca8dd71a6634842ff8d27049a08ea834c6f30de241a28f4c6f30de2373c81185151b91479e39685151b51478e2ff8dc8a3af36841438dd0a17b075c85e919c9b0f062c10c91ab21ca08dc11d81e51b0e17fc8eb4d399ad2064c6964a439a7a341c69c8d2703ca290a8efc0570261474e06080b301721bcc3788407012a347428a8d20a0c308648d5818b1ac704d48308d62a3a317fc1fe51cd816602e404a51cb85d2088a8e4cdc51ba147066c98d76a37f43146e15169a26a1fda8b2c219018202fc8b28db11ba61eea8b2c219018202fc37891690cce1eec8b286731ba1459610c80c10de202fc8b486670f7645948d586f121de36828b2c2192356030437880bf22d2199c3dd915f018237448df843122c946fe0c58219235643940db805720e1469e3ab80aea2d31bec37e909d0d19457e8e98da0a1ff41c46d0824f1b05427610c80c1017e374e37891d08433374c0e582191b21359e0f390f88e9b42743ab4219a1fe030405f86f10e9a19ac2e48dd30396359c10c81b700ae2a246b7901b1b9e01cc06890f922671bcc378842f23b943fe06086f1017e1d343338dd30396359c10c818b0dfe1bec8998281050a2a246b78da11b6246cc34281b11a36163487f51339ba6072c6c850ff832a26aa3a6cdd303961d346cccdd1051236423a6cdd3039637446e981cb1ace1d346e74d65a046375a3a6d0ff1ba6072c3a68d651b32364489981cb203544ce21981b700ae01cc057875710ce1ecc0e590f9017e02e43788da11b62091c1268645055536666e981cb031635626b2cdd30396062c6cc8d588e9b10cc87f818b0de61bc43a681351aa2359481190609acb062c0db80c1017e02e402b86f1049646cc01481e11a1201c401780af1a5743e43ab85c910ce1cfc695474d886643fc0db805700e602bc3ab88670e7e36643a68d291ac91d3621990ff036e015c03980af1b321d5c433874b1ba6072c03980bf01721bc46d08247236609343a68d1a9b3310cc87f81b700ae01cc057875910d21f943d187791ba6072c06080b90de61bc42038073086606dc37986f11ade364480d8ce51b9214542ff8bb504720fec1fe8325064e1c246cc50ff9ba6072c86ac0d11add374e6b38219031606dc05f80571a6a34ec6a480730f7246fc6e98d3d21aa352c14485cb21f2034c06491c11a7d435610c818b1a6a359c6a480b901821bcc37880bf1ba634f412580290816351428a8d3b237e1ee403981b700ae1bfc37d866b0cce172486a90f9050234fc342858d159d43e684082169ba708646b38d49237e34ec3dc818b1a6a01cc0db80c1017e015c37882851ba6352c33586670b92085c3ce882b0ebe02bc86ac0d301aa34fc3428d469ba7086469d82851ace35248df87b9031634d40398ce3036e015c37986f11a46351428a85ff176a1c2419283271a6e0344057875910d21de43d187e504720fec1fe8d998c5e00441b5836d109e065c0bd4d67843207340e78d428f7302fc05c86f103c2079c1258d3c86a71bcc3788431239108661a982191add0d4e05f82191b2635dc1a987b9031603043788d4d1ace36641408285051235ac6b48d7920fe0adc3334d998316353403981b7018202fc05c80570de235b41ac8d6b01a636646bc866b0cce172433682ad0f6e21643cc821721fa43fa6cccd6b086643043928d6886a708640c58d9306a635326c9c1cf1add0d4e05f812d043235dc1a787b9018202e437986b10d4a1bc46b3830f06a60a0414282891b6236846e8824b2366199c0148d1b0d0a102c6e58dc9082614545534d2b877a1dfe1e2806286a734ac17682eb203603c402b877f042e) (ReplayFast.packedGroup 6 0x373c67281c1204611146e48d99239202bc3ab875910ce21a43a587790f461f9469080090022004c1b5836d02fa05ec19b8d3f1b420c9c2ff823907f61c24317840f109d34fe3788175048e346c1268413011134868e883f71b42104c0ba8d1a98c7015c6904ba79a3605d46d043538826318a047c171011e0d4c06380d101a6032406a8d6f1ad6342c14780791aea0fd621c80c486a705c437d835307ea2e9c14c8349069a0bdc1b24ba787ea0d4c8d58dd10de61bc48118d7922be458c87643f586a61bcc04781711ba215dc2bd805d051a0fd4862834d05fe42742bf816687eb37441a9828d1ba644a48b1916486a71bcc04781711ba215ec25a816b0de20fd431e9159236636ac81190f5224643dc8798d3f06a641d45d380f1218e477c174876b068a219c1a7878503b934fe0398057015e1d5c3ad886710b21cfc3b791d5052a34fc392805f1a7a00140984d3f9a7e478e07891dea3ab05c489f51b3a2b21bcc04781711ba215ec35886a5051e0d241a6835920a945661fa863d0de61bc4693915887eb1bcc04781711ba215dc2bd91c923660fd48e2d1c9237f0a740b883490df644fc1b243f5811e374437981710af615dc8d984b500e61bc46c88db11ade408c87a8177229a06e46e48d431b4243b41fa80f103ce477c3b5877110ce21143c287a703b205cc11e51b38dfe1bec3788291098a199c3428590a2cb290c87651599b3243b28a5c6f30aee15ec37f86b10d4a1bec1478349069a16441ac84c9061543b604786f302e237442bd84b500e6015c87a8d4301e206fc872c0af21da04c286ac6fb0dfa1bc414e9152a17b112437981710aee15ec84ec6ff0df641862628590a03b05ac0dc91231ade378617f834c9bb31bcc378840b80fe102a6e8c443011d2efe577864b15e52ef65de864517812ef65de8bbe9b570a0c1448d8a9b0f0a340624d858536454a6bdc3cb08a535e614d8dd29aef41ac0334d6780ae172487c440780fe10fc2034d158dfe1bcc37d84430af615dc06284c501ce16423afc4390af505de37d86fd0de20a5c33382190d29023e37986f1204605dc04780d11aed05d614591b2811f023c0bb8de11bae10c46e7875f1b5217fc0ba8d9b237e1eea0bac08f02ee37843af8da900e605ac3788d151b721c940ba8a729a2b05c41478d1506911d7e039817100ae1bc403e917d052a366c125834d0512078417482150f3a20ac3af8d31015d351605b82c49a5710d42034a2585d20d323dbc07f086a039c06241778de21bcc81181768e9b1bc43208645177a05cc512418b805e02220bbc515011e43ac0e080731bb205dc0c58da51b920a6414782371a55062e0bb85150e9905de04785151bb205dc6d2828721d607040398057031602bc11bc0d11ae5062e04785151bb205dc6d28287038205c402b875b10b21dbc3cc8dc9069a0ba40c587b71b2905de04785151bb243ac0e080731a8a05dc11b4d4581a603246d991b31a3934ae6ca87251b651d3614a8dc8846f015c378807d22fa092c6ca802903c207b41448d85015e00cc695418b80ae41da0bbc0bd011e14546ec90eb038201cc02b86f122fa092c6ca81ed0512361405780330e99023e37986f10316023a0b6d1350f49023e11b8d45011e10ec11b8dd702ee01cc0b886f10cce1a146dc82191b5234c413f80d30de219ac2e480571ba6366c0f390fd21f21e641fa88590f4a08f2047c2371a8a08dc6eb8ddb085211140478da902da34c60dc8d76855b0ab480e907682db1bc433585c9046e375c21480d500e6015c6e98d9b050a359a047c6f10cce19b411b8ddb01aa05dc039817100ae1bf403e917d048e092c6cd824d03da031415c8db904f60a04838808f02da267a68ac3591b851ede17f919d047508de37986f10a2a08dc05d80c3053a47123bfc0d30192345211bc51502e2015c37882370876199c335866d0d0a172410c91291b9236946d9834901a609fc1a782ad0f6e21643cc90fd1ba6365211bc6f30de2111489386f1088a199c0bb851502e21bfc37d8dc9069208dc816858d125508de37d86fd0d29086637e86f100fa091c12580c503da08620bbc17302ee08dc3bf8d311a8b0a746e74d319a9205c46e7834d06920ba41a7918b1aed1dfe37986f10316145411b817702e605c411d8dc9053a0d341a482e9069e462c6b94237846e373c14e914b1b8508de28a86f30de2062c6e4829d229636fa10cc0e104f5062e03f8441080d05c60b880d301a208646b5818b218a35b20c5d0d502e3086406080bf0de61bc40b890231ba641820b8c171031608648d590e5036e030405f80570de61bc43bf81cf039a290c84e8237204634c43bc88690eb2458c0574d3182f603c46a14237a13a1dfc0e786f30de208dc693d02322c508de0c88237213a02fc06082190efe073c52181cd02e2062c8d590e5036e015c37986f1015e1d5c3ac886710d21cfc3f28dd12046350c6b78dc91af64744690c00900c108de11b877f843246ac3bf909d017e03045218dc5050e45948628d9e8eff427410c91651a4205c40c591ab21ca06dc02b80af1a4e43140e58dc5031608648d590e5036e015c057875910d21f940b886f30de234c4811877f002203c48e88d448eff34c437886f32046062c10c91ab21ca06dc02b80af0eb621643b7875910d21f943ab88670e7e05c46a091df096a)))) (q (q (ReplayFast.packedGroup 6 0x15ec26a84b51a8603c48ef876b0ee2219c422873f0f36017c87e80350b9235020bbc0130de61bc40bb8d268e13004c38486f30de2377421890231ba9018e83a8dba8027001c0478cb900261f946e287bb0f6e018c394c05700ba1bcc3788a6b15aa192c11985ff0c82408c8864063800e004c3f287bb0f6e371465c8709011e01cc0b5817100ae1bcc37880631a42318c6c48ad50c961904396907321c202bc39490709a43004c3848cb9086e018e6d3829500c51f9600391bf0025018e0b8834d05d20d241a780570de2369c03e917d20fe092c6cb824d03c20a0485b401399721c24003808f00e6015c37986f11a42018c8d5915f015e1d6443487790f461f946b38d331b9647248118dc9213a17fc8e88011002605ec11c8191049a094c68d80e1013134ae03f8d2a9a6734cc0314d678e12018c6e5843b1af135067f48dc680c71c24690807300ae35046cc80af0eba2114414875710ce1cfc0478dcb1a7e34c47f48dc7006a018c1e283cf0782373425a84c50ac6373a698c6ad0d4a175a0bbc445000e05c40bb8da09a4306e46b74d1d8e12372a65cc0071a3a35f46d64c63852a0862384c0070de61bc42248709084e10b4214906921aa4772384c449000e023c37986fb0dfa348434887091b8a318c33a8ad698c7001c69087090f7637143db807302d605c402b8d8b18c602bc0e090e321ea36e2631c17100ae1bc43ad88590f32318c6ce807d052a092c1a681e1217d318e37886f3204636cc04790e68e13112400386fb0dfa3484348808f1a3a359c63181710de61c246908d991a3a112400386fb0dfa1a44047807300ae1bc48e48d91197219d4698807d0b9241c487c824d22b9318e68e8449000e1bec37e8d210d22023c6318d67a35632e637986f12392368433a90231971318e2218c630de21bcc0478d210892001c37d86fd0d2234748118d99018602f403980572392372433a8cbb20e217fc1268d65848e3682690c4491a42001c22290d49a4311240038d41088a34826a0c1710de611146a08709837e1c226a0cd1d088a001c039817100ae1bc46c88177050236840f38d670cd6198405d80b50cda41c41268253049e346c6c1804d012d34c633a8a429a431bec37e86f11b0934760038db0997337242ff8cba94871bcc3788cbb0c9632e23dbcd991b563712192d14d050a362a003c08f02e21bcc3788007051a0c9421387b71ba647242188a4301ce0314327897a948744a46ea47b7884e10b42148d7920d10c96003828d02e240741928007051a46ac047807302d605c402b86ff0de61bc45218349069a0d3c17482ff1a42374c6e28d41050e02bc3ad88590ede34c407387b7018a01e44bd81b10bfe226c6b981951a3935060b88da71ad234f407380f1018a462c03c81951a213486039805721d2348414380af0eb621643b784371a63015c8ce8d4694870c94003828d011e05c469f8dd31b96472407387b714860312690c445086e3772192c007051a05c480e83248e13318c8668d4287f715ec8308576864b0c940038171051a0d3417f82e9218a0fec8d587091af24722192c3fb000e0a3404781710de61bc41928d792392373c8118d15148742746e4432580e6015c1fd8007051a290c057875910d21f948d5808f0de61bc46908ce51b42472481183251b9134861fd8d79000d32c6209895687f7001c14691ab02e20fec1a690c5203a0ba417f84451b8a1c2603980571b3e0a1c057875b10b21dbc8ce8d4088231bcc5d943fb87f6110c63143fb800e46ac22291d7011e01cc02b86f30de202bc3ac88690fca33946d091c92046110c6e48dcf064b17fc6908bb507f60dac1b68327064a1c242078411109d318e0e08dce800f05c435886a5000e0a3c1a4834d06b20c2c6588d311aca43d46314d65851e3714875843122261edc87a8dd69a63109c224914b1ac932c6003808f1a6232c483b8dc5051e05c41a483590de61bc46e0902301ce36fc062807d12f617fc6cf5077851e05c41a483591bb63702658cd31000e0a3c0b88349011e1bfc37986fb0de211248a5858d195e25dc8168667196219046e24d31817a001c147817120ee34546985077800e11146e2828f02e20d241ac8d8f1ada05c41478349069e41da6b6c171051e0d241ac8d6ca0ef01cc02b82892149086e10d80ae9a6307046984dd1850a41da003c6f30de2001c6e58dd1084e376c6934dd1800e372c039817100ae1bcc6e88dcf1ade10e40dc8ddb0af6366425a80af0eb643d442c8d430ede478a6e8c0071b96039c6728d91011e01cc0b880570de61bc40e08dd11bb636648e480af0eb221a43bc87a30fca408c6e4909d018a0a2c6d081e70bfe47445da823907f600441b5836d064e0c94384862f02f6151c427509d8de61bc403e91db12f5376e378829122e537460038d3f886e372a631c4270de61bc4148866720461a146ed842f1ba9001e00384432179002643487e4800f023c03980570de61bc40048d651b9e36440e090231b92001c6cc91c9015e1d5c3ac875b10ce21a442c873f0fca1dbc69083670022318c1e283d50776373425a84cd0262350a003c1710de20a44333866b1a7e17246d083d7050a001a6b2c6f30de210ac2148d64800f015c057875710ce1cfc031800721f134fe378807d048e05f615c80c48013023c03980570de61bc405e80c3084e) (ReplayFast.packedGroup 6 0x21e443e887b10de21ac3e388510a923edc1898b848a9317ec30083270df21a8c0cb840f08f215225d3c3c508b1233e12680968fcb0f8c03647b78eba02ba3bfc151061d1da62149130846f08dc6ac4325800e33ac20a84131ab63f9c6af4237846e06dc05f80b9000e1ab435286f100e633e46c8805b20361da46cc91c922c60c946d08ba7049600a42eb8fe50b96372c06790f8864b1da48b191c91b3208dc6c8901b1b92001c67c81b7016617fc3bf81d11b261edc1f1832500b6001c67c80731a36032c057875910d21e8c0368239008e095c6c147b7846e36446e48769239217fc3bf81d11b26458c6cc901b00b6001c67c8073036e02cc05c822f015e1d6443487a3047209343db8043012d1ede6e58dc90dfe1bc468d81b1082606544fc477f8166073438447699b92001c67c8237016602fc05c86ad0dfa1bc40318dcb0ed208b48d2824b174e360c2e0801b082601b455583df0b6a371a3b4cdc900c6372c2148237017e0304378866b0b92364480d805b00e606dc0b8822f21f11ca602191cc86a71bec37f858d0de6369c68891e706a50ab60ab81ae846f356411b82ad0de201f4145824b0036001c37d86fd19f2472407180c51a2a1c9439491e91a7e1a2c3388a428e53038c1d9806c8e4b039c21b80c487eb039c1fa42ad800e1bfc37986fb0dfa1bc411b8d631b4233e46e491c901c617fc15687090aee15ec262859107c601b402280470086441468282791b06346c12b89c28e13001c67c86f30de247a417b83e300da011402191051a0a2852156c44305590c96021806c846f356403186ff0de61bec22283fb00c60a44379823701c6031403c8dc923d2372c6588d1a85ef1bfc37986fb0de2163465742ad886e372437d86ff0b1a373c37986f10a2a47242ff8cae846f001c67c422f9b9603646b7418f800e33b406c8cfc82e336841428d90802714546e140078026001c0b88299069a0bdc8a880130e4a001e37886f32046004c0b886f30de208bc03d818f004a436411789bf002608dc0038dc4811f21143b44007811e001c09a91430bfe451211bc013119e46fa117c8cf011e027c0548013000e05c402b86f11aa23554117807d20fe0a54125824d06920d340f090c2845f001c047809f0152004c0b886f10f6e354c14e8349069a0d3c17482ad0cda1114333408f9a46004c003813502e21bcc04791ab05320d241a6834f05d20bfc1178709046e0c9403d90a3031e1f940c880eb00c61dfc2ff8dc4845f004c047817105320d3417b91ab0e5208bc0b88013069a01748c9422f802605c41a48007026a1bc43db8d5304fe08d41178d55088a199c81682b711c91ca6009808f02e20a641a682f706921bec63183650de601ec0b8818f01d60094851819100260a641a682ff05d20d241a791ab00ae1ca43bf80b7084e01d485580af1a5a34da631c013011e1c960b88299069a0bdc0038d56811f004c35886a5011e0c944df87e50c9f46648dd835906150c9606880071a99023e00981710de61ac435286f1011e09f41a4834d069e0ba4327807b137e428c0c7830b03220094075835904960c943bf464f802605c413e8349000e354414091671aa9023e0478013000e04d4392864f1b891c9604784271a4a01ec0b890a3002641b4467829d018a318c86a408f9a4a004c6938295011e01d403b8da4811f001c09a88cf002634946938295053a34746e28057015e1d5c433873f011e17fc3928d949a4f1bcc03d8171031e03ac01290a3032226fc00980570de20d241a6824b069e0ba43bf8075015e1d5c3ad886710b21e143b781d7025e34da692c8cf0026001c6aa8d5d1aa2349421891c49a4b001c6ae8077002605c402b80af21821d6c3db8d5310b20a743cc8fd50699233e009800702e21ac4352828f06920d341ac88cf0615004e00381710de61bc46ac807b031e009c00984091b91004e0038a891ab21bcc03d8171031e03ac01280130fca04d403b8d251b2246ac6d0915f0bfe472414d8d331a4e015c69680ae9a67109c6bc4d2d80ae1d6c42c876f239604ba692c00715123494693c1bb1add34960098db1000e2a246ac86f300f605c40c780f51a5e1f9488f873f10ce1dac3ab828100ee03ac02b80af0262109c21784b50af6373a690c67508a91cb63968d4a9a3b36cc6ce85ff1b7532e6231869498c71bfc07081b48fcb03440698d6a811f1bcc03d8171031e03d4696911f1b11004e00381350de61bc404791c9002617fc8ee401380260a2c6d047298dfe1bcc39447b7800e358a3bfcd3d231635a2396c5ff1a79023e00381710dfe1bcc1488d5900f6428c0c780f5088a023a394c07b2146063c07a808f811e0312384c0d101aa35d2047c0df0369018e21d8dda8027001c0b886f30de235646d0807b21e2063a003c1710de61bc40478007018e034c06a801300c61dfc6db807921f608dc0bb8dc5086e318c8738d9c82ef0a748a740638026001c0688d6c8027018c0478007019203540098dcb0de61bc468d91c921f6439c6e44063800e034c6d8800701922e9a009c00701a6004c21d8ddb1b61004e00380d51b95001e0478171000e004c21380ad02ee1cb46e287bb00c61c2463187291a490ab602b82ac8e5b001c8df8177802605dc37986f11a4d05de00984271af234740bb8013015602b4213817100ae1bcc8998d911b9e)) (q (ReplayFast.packedGroup 6 0x5c41478013869a073c8b780128437004c6ab408b84361a94358808b046e0c2a117c6f30de208bc11d86f102e61d34513423b8de22ef211bc6b102960b82117ca430c8a32da10ec6411485086e0d0808b85d205c414780770dfe1bcc3788359236e0d2489180b9039e08740458135043646940ba907f045e06c4126801b0476451c0ab8d0513ba274450a8a2913f20ccc28a851123a6106488b421b85d2022c0b8828f06b20d2405980b90dfe086c156804302ae08da156c171051e0d641a480b3057a04d40e7829f0dfe1bcc37e86f10d5e06c413c8047228e05740ab9181095a341435d8a0713ba274450a89f90a7a0ccc8e984191fb5086e174808b02e20a3c1ac8349039e001c7f6818f8de61bc456a408b843a05c414783590692073c05c91b72246086c03b86ff031e46940ba907f045e06c4126801b0476055c8a08d050ed61dbc43388590e961dec0458d4d21624702045c24d00ee0ab4684832501150ab603b80f102f6474c1f9808b8196022a11dc00719d633b47f68cef19ce03c401c8195019602140bd874b046b219c3bb418f82e20a3c1ac8349039e02e48db91230dfe1bec0c7823b055a0a142ff82351aa2366c6e2851500c6163420842ad82e20a3c1ac8349039e354c6c482891b8a018c1568352847705c41478359069246dc89180b9031e08740e78077047617fc6e28063055a1c241768d4d238235d4685815701e210bc28a84131a0a1cc2156c171051e0d641a486ff055a1ca2176c0c12246086c37f81b10bea055c8a08771108a1d748de864d015d08ee37f86f30df6354c6d4851502ba055c2c581af1a7228420c7c00719e233cc14285ff031e340a10ec171051e0d641a481cf018202cc8db912304360a7c03b86f30de234ec69a8d3719c61ee46a4823b085e0af412682f71a7a0bb41428bef04722ed419987a50f520c9c1aa885910561f543cc87eb10de08741fe88510d920dac1b686a285ef05c48db828f06b20d240e78d350476338c69b829f0dfe1bcc0ba81b11a0e06544eb89cd13e20ccc20c84171fb50bb603b86f11a7a1cb414280630cd6351c2e480d9210208720b8c1711b7907a603880cd04b600e4042417182e207a40b5800705ee46ac8af8a8919f237246b78db100b206ec0ab807701ae34bc076815d1b9a0bb40e48dcf096e103a176c1e902d62a246b781711b6237240038cf90f6606ec02c91ab22be1bfc17690a2896f10bc8f042f782e207a44df816b000e086c5448cf91b9236446b78db103761ecc0ab807701ae0a0469780ed02ba373417b90a30392373c899840f8972439217bc6ff1ade3644140800719f206ec10d82ed832206d406e806d05da0f8c6e542ed81ae01dc84c876885d703b4097417182e207a46e4816b2356368409a85ff05ee4722117c6f1232906860038cf682e307a46e4800719f201ec37f86f30de205c40ba828b049600940c681b502ae36f20b8c00719f21ecc071806d078a01dc6b7816b151206ec6c889bf043604d40b88da10bfe17ec30091c900c6372c1178429015e1d5c3ad886710b21e143f9876f1b7a10a40dd800719f233940ab815d1a5e3734076812f0262114c0ec82eb05da12dc20781a1109d1ece022807b0dfe1bcc8bb421b80b2016c69d418f80ee016c00386f10522018c67e818f085202bc3ad88590f32086c10e81e103ce092c679421b85221bc42e484450cd507a66ac81e92356001c37e86f1043633e46e48db11b420bdc8e485ff0f66039443c806d008a011c021910504ea343468289c290f3001c1f18cf88f6737240f491ab1b42086c17b91c90bfe36c40038cf90df61bfc37986fd0de21a446e58675178232ec0b98dbd055a289a3cac139020915260f58210843707a4003828d0a9233e43d981e90f2a001c67c821b0a911ece21c80e307c601b400b801d1a2a3f842b6846c84371bec37e868b01c60a348d586ff0de61bec37e82c505820d8410d8279008601b418b815d045216443cec3b50ae11e5617b81e88e1317d46ba80cf1a1517d606c80cb1a3d15260f491ab000e33e46e48da101c60bdc8e485ff0e110bde2228d78846f06bc04a421b862e45c20f4c1e91ab1086603e8fd283d308dc6e486fb06c635bc10c9163239236c406b81b91b220a0402d8ce500e61ab435286fb0dfa1bc434685d705ee19cc2e591210a2e144460090f9043617f42fa835103d21b3442742f7a39236c435686a50df61bf434685d70ce6290a10ccdbd1b6235bc06b8d910502016c0038cf90de2086422382f701ca0f8c1fd8d8303c61524336879d017202fc33585c9042e1e5443387b3055609341278d6490430a5c335479d81ae06e40038cf90de615ec87a84b51a8603c4098876b10ce1e143d981d9055606440ca824d2212346a2a4c4470372016c37986f10cce198405f85c90af643d410b84b51a861e74078882b0ee604c21fdc04700d90bde22386fb0dfa1bc417b80bf22a50bde37f86f30df60fea10ccd6f0372001c67c80731b9e10bc17b843b0a920a5c10c815103a115260038cf901ca10ec6d880d700b60a04057875b10b21e646d0854921fe1f1e02387e48a930a0402d86f10cda19842e490fc85ef35bc0dc80731b62035c02d82811b9e10bc057875d108a20a43ab88671042145431e86fb06c6339437f86f31b96163417b8bed1766158c1a886cb0e1a) (q (ReplayFast.packedGroup 6 0x3bca5e0c4270c8e031414e8f04977b18943f54a4383ce09fc1278a4304712ed602180dd00ea0d3c117872897671fcc2294b85809a025a521c1e70f4a1e4c5214b35a02216e2544c29d0189290e01e81fe944f19e41f18e8a942b1d8c0864a0781e206e43a7875118061e2c09781d705d20d3c1a1464fa0fa021210dcee900c6193c6fa821b1e49233e89a8d0e8c0306e40c980310c01086e4678e79140e093c10d4a1181c2025a503c27f01ae086c4fcc1e5006605b611c816d00bd233e06b81b9032600c402f86010e7e0d3c86888cf0689193e77480d70372018c3278e4304a6065479281571cf200dc4dfc085137e1d424eec03903ca275e04291850471193e774807901ba3c9406b81b904fe01d40a881571d3239e402c819313ae3c241fd864f2135275e06b827f049e07944e8c239139b1e9c4dfc78b03b1193e32781cf1e6e10ac10e48cf85d20be43d48e9890f71be43ec835686eb0dd41b986b890f307043f14877853a0d2a43ac27f0066093c0f282390f4a1e4c0ff48738e2a1bba438c7930f4921be0a88e9a90db0b74772479ba35a017a186c7af0f3640543d44305860a1aac186408b8386022a435c1c121bd12de02b84b68e5309fc394486980b643e2433c0cb221521860df919090b3136c8b648578376437242ad00d09b1214e0908ff690a303546bd484d88561162424c07123410bae0dd82ea908f06ec8ef418b80e2062a3cbc2850f2d017e02b805e80cb015c032406180ae01822dcc6bd0b7105e60398178842b016c10a408980e2022211cc075047105ee039817a810b01c404243f980ee0fe210bc05b042d04c602c813082670164099412f80b204ba1fbc07707ed021e0388086893f1afc24f449d8d7e127224dc6bf093508f603a823c89331afc24c484586723eca418c86110a5202e430880a8f8321843e0482f90c220c23f5c86f0fd51eb643787ac8e572164395480f90b2203a3c9c8590f251d9e42c87668fc7219c8d3472390ce1c8a3edc8670fc51f663ed87d88f9f1f6c3e747b18fb61ec23c1c7db0f052076417881c901b20bc4064807905e201a3f8c82f0fe11e0641787809083213442047ef909a1fba419c84d106520ee43d883a8fa31f4442448398fa220e2416c7d11059204e3e888128ffb1f443fe47e18fa21f82415c82b108d20de4158836905321144144811908a20423c5c8450f151c9e43487268fbb21a43ee479190d21e4237cc8770df1212e43a86f88fd721b437c47b990d61be23dac8730df11ece43886f88d47215c351472f90aa1a8a00ac72f00291cae39580148e4f1c9c00a47238e460052300c0d100ae18023d7c05b1ba11ea6078805921711e8e02791cc8f4301f4425479981ca3f7a201c07f0805026e03c809a812f01e404b440580fe1012204c07f0811184e3788612849701f4125424380fa090a122c07d0489091e03e82468ef301f47e8424980fa0922299c6f30a65185e37886168a6b1bcc29a45378de614da298c6f30a61025603c8094812701e4049409980f2026230ac6f10c29186637886188c231bc4308477780f63efa0c4c07b0311061e03d8186831b01ec0c645398de614e2009c3ed0025001e003912c8ee31b4c827476f86ee402a3b5c0471ff51da60038d008ebb001c67f475b800e33ea3acc00719e91d5e0038cf28e9b001c6764743800e33a2398c00719cd1cb60038cea8c9f109c062829d1e7210b410e406380c63cbc7af8ef91da6193c70587211d0a05347bc47298f4208e2390c0d70372064c88f87098e8621643c481d88c9f05447bc464d87c63e72300d1a300bd17ee16e8e3e86d7034c01880ef06d517d63d288590e860bda25bc3d51aed10462d4802a881f0b7478643fd8e421c1a1b6c0d306d746b488f4353909a1eba192c2dd1d790bde069911e85db1b5437342ad855a06540c98e22855b38ec0cc8e72815f0544767406380c63cbc7af8ed31e8e3aa4140807303ce3be406b80af1cae094c0ca82390f5220ac3a98085006e3a1411dc1571ef102be7698ef901e206fc039823701ae02ba11bc04301ba08be03c88ce815f079c140805b04721e5c3d287a30b922164434876f0eb21ed409880af055612d421383c107c619e47ce421d87c63cca033c1571cd5018e7978f5f1da63d1c7058ea91ef2019c0df80d303ce01cc140805b00c603c40df80d303ce01cc140805b0062447c39f88670e461dac88d80150262109c1b384b5046d019e0df80d303ce01cc140805b1df208bc0c980639d0a08743cb82390b921e943d1885910d21d0c3ac87b500be019c05782ab006a018a10ec24f043908de02d823707861cfc2e48867220108de02f8067006a0f148498f96845f03c40df807302f61de4434878703b1087616e8f1484370b74784408b8f4a1e8c42c88690ede1d640458130831f0b7473e417584b607fa045c55b015d018e2268f971fd23e72009c1710d621a9400989bf0c9d004e0b8828f0dfe1bc4045834d068a0304009817520fe06c415b86671b8a34c4031822f0269018e0b8808b051e0d3406086f1068a004c83f82b70cce34c46e2821d02e20a3c045834d039e45bc10d401380c6063c031813502e20a3c045801280c705c4045916f1aae022c37f8171046e45bc147834d039e03041a286fb0de2367c2ff8dc500c6199c2c682b70de610441198b34846f) (ReplayFast.packedGroup 6 0xab41278d0104a600dc5f78a2707f639d2680ce23007e416c72e478d81ae3794129819504a208e2226c15703ce06e403980d70502016c15681ad049e274401b803f1cbe38fc72e81d90f0a0f7c3f183fb134611343c649d1855a06e406b8e2304a62742127c24f13ba00f4711485783ce0a044eb8de502ae215a4ebc0d7032a180242bc0f103ce06e406b8281055a180467e8e228c03094c4eb4237846e3ae21b6cded047b00bc02f423783363bb210dcec104363c6a10ac063046e085478f8ec91e7e37f4777836d047a3daa23ec437077508f607080d1037201cc14281e700b601e4300805f0e7e1d0411a90b5211e1f8c84487af221e08f421382cb0d9e215c74f82f1039605343df80c51cfa205c14e80ef0326043c7b7872302f611f4219853d0a31215e03980f110ad1806070802d006a3d9c04b824d0f2e17247f4436d81a206e403c8d011d3e072c0a68e7d006203440dc8073050a180402f834f0e7e0db405a8cea9a0303c40398857006600c40c78f0e90af0a140f3805b19ca017a2fad0150029103e21b846c86db0354142805b00be1cfc68187e2842b08dc10a8f1b1d8e37e4140807301a60db473d814d1d3606fc0788eed081e016c0f18d290066215c39f87410e4e109c86890b506ce04c42fa821686db3b1c07780311dda064c1b64cf9816a02cc1a4436b81c206ac04a42518f4a33e460182e90f51085610a80e11a0208dc1b58250948744bc3dc436b842a34446808a4306d6012c0dc80e119cf08bc06b80e103ce016c13f807504722fbc3d291110cda44d48d88d0f084e0f14237436b86d60134070822f19cd08560318215016a02cc89f4d1f86220d3225bc4b707aa0d3c6878ceb0e7d34561b783a29a1b00a41d2486d818e02cc05a827f07ae19e4687873f10da1d1a10acd0103ce016c11b8d1101ae34546f68edd042a39ac025814d02b63a4476f81bb07aa3434687824d0e8a024c3c591c69a2b34446808a431a2a012c026836a9a2b34540a68d1d049a04740494d1d8372035c0f3805b04fe01d411c87971a1a1e9488885c91d6244d460191b101e2343c4238427078a346e25a83c09a2b06e406b81e700b634541178d0c9a2b1c847454d1183363ae2192d00f042109466f682151cd621d4192421583ce09fc01882f710ea1cfc3a08ebd216a423c844804d042a443c11c823d0d9e093412882cb01260cac0c887c9021a1f0407682f09a1b09fc03a823917de1e94888913523621134687436b90ea0dac0c98e74846f08dc685c04301ba1f92684c4b903b246240984d078502172c339901f042d341686887629a03086c760423781ba01e403182371e3e3b2479f8f6b00b60a140398d0302ae3bbc73e81b901b23402681c42b1a06073c7b64d03884e10b4062829d1edd08de06e807900c608dc78d8ec71ea2016c140807301b633fc0ab8eed1cf606e4680c193213533fe2158cff039e3d5267fc427085a031414e8f56846f33fc7608edd03ce08dc06d867917dd33fe13f80750086037403c80630436066c02d81e701ae055c6578cef83721e9c888878b19e246c25dac0430336035c10d81e700c62ed41178cee99eb125c0874cef83ce09fc600c2390f4a44e485d82149487018c10d819b1486055c06b81b903ce016c13f807519de300421381e7049e1e5c5f785c90cda191c70d829d0cd133be84290ad0472093c6004a89884e10ac2168e191512386a3e3c7c7039e3ea2521ca4301ba33ba521c0d703ce09fc67a8de705f2064c5218df1009a33e46574cfda11a076267dc131237205ea67cc1b90f4e1e2c67bd13d03ad33d603c81e704fe010c0a88caf01ae06e402d827f00ea1e943d39111180644e43c591b1221e109c2e48cf119e639940788131096a0f8c1e04cf1837233c4679c19303b133c62138e8b085610b47468e8f1513073c5444cef816602d41a682f985d20be41868dea8f1b02cc05a827f0f1a1e14436c735227633aa0cec36f0785066e10d81e704fe01d40ce80d310da35c471d8253005e08e43948bef215a1d4c0c580850c4e151c0cd887a99db017c0178e5099d7079c85a8ce9842a0ba41a1416d84a600bc0b64ce781a6079c13f879704722fbc3d285e1119d339639f87e321a242d4391842719c704c488783670be90c9e193884e90db06746718ef310ea21b2671c19d10ea3b94026821b03ce09fc0318e7301de0bdc018873f0e8242d48479089042a08e4174824d021a06448338092997744d40304cb7888a15d2657c22f047117d625a85c907850dae2fa824f06d639d22fac0d303ce09fc4fc82390bea39d2600c2dd1be11f1e2e58caf1f5506760ce80db013e031c10d8def1dfe30043e38ee49803079c13f8075049e08e43d28ef31806016c0ab81511ce63a4c077803d02621cac25a83671fc12f0621b83c290ef21dc7c6419d8436079c13f8075178235c471d825304721ca45f790ad0ea60674772879305ba3bca3c9ce3b055a3004739419d84721e943c989dd0072066c0ce82010c4a21ea658c7d90df132be14e8c63888a0312600c03701092f065e08def02ae3bca5e0c21b03ce018c6f780dd00862f041178bef84fe434c11c4bc18086037404b8e7314863b940f380dd00f2016c13f8075049a1e5c11c9111215a2f0402d8075036e073c8d88f0308561f1c77f4bc1978242140df8e9302a2))))) (q (q (q (ReplayFast.packedGroup 6 0x380c147828503ce0d641288de51bde065410a425186b20a3c14281e71bde1d4c10ac25104291d4e1ac8def00f206fc3ad828f050a079c03a805b19de064c12682711bce08e4025911123622a2470b836b0e0e1a2416242159a4e0af2045c28f0116020410a81cb02a21d4c0a581ad0f4e06e477947a7850a0db40f3807500b63c4c0238ef30f4e1e140eb834f057a09345f7823911424444062842723611e9e03a908f0fc608e4213824d018a0b0401088a1042218c410d475382a21d4a156d0d1212d085604081e7050a34b4156875306da08523c9c6310efb16742df42159a5a0a3c14281e700ea016c789876b0f4e34cc3c98e93039e3acc10a87e323621e14888877c8f4f22345da81ac8f2734b46748d331d251d4e0ca8ef2855b0204147835902ae0af4156824d04721e9c856878b0ea607643c9408b81161ea48db8e508f53072c147828503ce01d402d807902a203142138ef30372349484287b7032242b43c5877d83ae470c11c408b850a079c02d8d2d0efa38a4728828f00ea0d6415e824d04721e9460187a905d2055c156808b208239823becd2d0efa33c4751804300f20a3c14281e700ea016c69781cf1f16022c6574d2f850a01d402d80c5084e440c60187a905d234c47794cf18efa34b4147828503ce016c0c88cef1a4a09340e782390f4a300c6788ea299d30a1403a805b018a109c6978ce89a6734b4142807500b60c3477982e91a62073c7c5886b042b10ac10a4d31818a42a41a14d2f869e429a678c0f102623bcc7c584b903263e240ac8e808efb010c03c8d2d051e0a140f3807500b60d640ab82bd00da093411c85fb032233c2045c7a70efa03c4045817a9a5b06e40df8e9299e31e9c3c591112362109c06281cf19e207647494cf1a22246c43d3878b0efa03c40bd808b1e060f8c6784ce9850a079c03a805b220644e46744d27849a08e2692c07500f24524062824d084e1fa211dc0630476038c705423b84763b4a682c05b05d600f4076824e815f02bc74849cd82ae3b3a11dc06700c627346928e0b050a0db478a876b04763be46828e85006e0f8c1ef8f9d1f2e107442b4d25832a3be2688c291057927366888e0b1cae019c14281e71df2010c68289cd195d34760df8ea89a23382c72b81910bf534160dc8ef899df06448a480931bde012c0c98de68bf7010c04a406780c63b040338df50bf6390c77481b919de03240178d0501ce3ccc1eb870900c134160318ec100ce37d42fd8e431e5e3ba468281b919de0a3c064802f057a09344df4d0586b23c92681c6890d0e1c1a680c2bd19ff030c2364cef832a3ba2673c04d13b917ee03180df00ce37d47608ee919ce17ec016803313ba3c222fdc0d1037217ea673c0df0322064c73c8a0780960252033cec100c6019c7748f251c86032c0ca81b901c63cbc1ac828f057a09340ab815d02a239e479a8e9901de00dc68480851e6e073c503406780c63b0478d8ee91e4a019c7974bef84de185c35a82e0976b047444643f5851e073c1fa4a278086038c4eec26d012d21c60e7844a8403079411c88710401275e334866713a3168c30b421d8caa0312033c35901c60a3c15e824d00f2010c8c1815702ba05440368f0903ca019c06c821c80cf3a6402c8e79032603bc79a828f0372038c0398d091e6e073c1fa844b1e720a1c677823880c7019c0318f5a8f3f1f443cf487781e6052243ac055074505de0e5817690df0a143cb910f049a421c0498747005a0192436c5c90779215e0ec8087223a1e1a031c06700c63d0a394c5430df1191e18182fd0d7112de14085cb0ce61942225c29d200d08be22184d50781086e2ce861683371d9c3a7406380ce3b3c10d81e70502018c12982390f4e1e2c066819b0372063e0ca81d880c7019c76780671ca2066c10d806700c6063c70181b9089608bc06b82811d46072c32380b501c23e1c25b88568c8f072c02580d7012e079c03a828100b6093411c872917de1e5c3d29111069e44e48d887af0c8e0ba443b4857829e3e22390c3d50e12343a117c22f01c221b47c3422f8896012c0dc8ce7025a08bc68e460188860eea225c7211d0108561f18f86831f03745da406780c608540338f1f1d923cfc72582851dde0654065836d1e1e112c6fe8237031d156e06587410e8a44743c5808703ae14fc7ed444b9c963c7c1428ec91dde0654065836d1e1e0b747258ec91dde06540658e7d006e3c7c14281b901de01cc02d8a1521a208d43f1817b089604c40a88e9e8897143c21384b50ab63db40e7857a86db095c4ee424f9a0a043211bc19901de00bc064879a80cf0854031821b050208dc06b824f1d8e38cc0f3825304721e9489a836d05023b1c71981e700ce035c0cf80370c01093e127844b1c8e00bc0ca81b901ae17ee384805e88970a040f3844b005e275a225c7211c4621d42fd424f849e37e4437824f1c8e37e4225803702ae39ea226c41d010d112e078824f1c8e06546fc81b900e6035c140805b02ae05740d68f53111a34247aa81cf089a3c343c683fb134602d40728a071ea2021c225909a8f1b06e4039806b07c63d4467f909a889b07f412d82731335093e0f38281049e1e342268de51bd600dc0a68de6889b055c4e8803708991e3612781e70502275c6f2844d82a238a2127c1e701ae0a0442b878d089a055c07281e70502) (ReplayFast.packedGroup 6 0x34d61cc84b29a671c6c23185909a631ed4420860886e71acc2e085bf00aa0dcc1d14d2f890212b2696c2cf05c534a636e81410611181e32086069a4f1c6c3834d258b3a184268ec71f06c1346e2cf85be8fdb20ec3f64d058dba050427684d899ef0e648154cf1900e218c3724cef9006126a676c6c30dc933ae2d0859f005533a641d87b899cb120c298417d856205f2437c53d10dd338e8bf8356995f04a41724c01863a0d925f7c2b70d292ed60ad81ae95131e0c37c4a278b3a1702122c1ed0489289642f86e493f310e423480c493bb165c30449cd8e3e1c1a198c2cb066121be23d851c8f8f0a548b047af86de0f741dd47a9809e02523d3c1c31d391e8e0cf80848ccb00d406983d100c119362d186108c03033420a803b0111163e2a981b48b130a44342843b0cc9156e0e280fb030d104628383e98b1e1c0c2c4436b8202061a0b6c0d3050a079c0b6435b8912152c2b28530861b084416882e085f30dbc26a860084e3033c01d841d0111086e319821a83ff061c85081030a61078e0e7857882f316ac208409d8b9a174435c406780f206ca031c5550e0d00ce1bd83790d7100b6016803300c637e40688eec80c700cc01680c71dda032c06c8e471ea2010c3f24033805a00cc0688eb9005a00cc06480d11c7600b401980d100ce018c04e81791de60d640a682711d250276016803300ce018c0bc80d501a2027404f80a1018e39cc77f8ef3006203bc147835903c606448db8e93061a0ba41a180c103fe1cfc3b18065021e0f141e884951dfa08060278d1483ff079c02d90d1216a338c39141e3851e0d640ff806503c61cfc74981cb19d507fe03c83d11dfa1e8c39241e383ce016c032886f0e7e1724868872319d604c41b380c1096a0f0a0e0c375074505e6016803301a23be201ec437077900ce0168063006637b40bc89cd1d72036476e8ed3144e3af4735803d1d9e289c75e828f0142031c1ac905b057a3b6c12685b5040105e671980cb1d7100ce016806700c605e401981c103fe055c0f1423b8aaa06c20e0c0330382380c1ac82f9068907060a580c702ae3bcc06c8f8702ae012c1b581c104763a8c138d0bb061908ee1ad8dbf0e0d07061388096806700cc0e041ff9bca032c6f741c18382078e72880cb1de5070614781e70142031c1ac82bd049a3002019c1c11bce00cc7018def051e0d648db91831bd637c485d8d04838301e414780c700860704779806d01b2078c0b181cb0e4a3bcc06c8f8683c70fa47c341c1808601e414780c706b205448c182bd02ba09c40f380a1051e031c15e824d04721e9460182c500da027404f805b0f2e17240e080d903c6118c342861515bd078e7588fa701e204c425c87c68383300c7398e9301de04c425a8e731dca3c0401e84b90e563c0c1b3821482f300b470581791cae032c77c4179818e010c0368ef901b21932019cde7032637ba016c06700c600b411d81c100663d0a02fc0b3068500ce7638da3053e1e9c73d814d1d3606fc07880331c8e00bc02f873f0e8208d488e81e3010a021c0bc817b066a18bc2ad8eec83c7065477640339cf6053474d81bf06b20a3c06f918300963c340f180331a521d043a287910f1607fc0ec8eec83ff06440ff47a78062017c3a090891d8e03bc08681931dd91e3606f8ce683ff024c12681fe847700b4763806700c637e40e08f43051e038c1ac815102ae08ec15e8e9b1cf6391c12681bf006e06644df8eec85130b3c16f423b82ae39ec0718eed0326054474d80f1037e016c03c804300da05747a9878d1a120a247aa88711ead07060168f46815f0b04045c71d06c100b60338063011602bc01681c11c6600bc02f873f1d9e079c142908f047209341478359213e33aa0e0c02d1d9e037c147828506b2460c75e8d2903821cfc0db8cea83830a3c142807500b627e4694824d0e7e0b0c3f18ceb0f4e073c770402d805a06e40db828f038238ec017805f0e7e42d451287ae842b110c1e141c1805a037c03c81c103720a3c6968f0308861e6a016c02d042908de21587e2842b085467687450f1639440c78ef2842b079c142823b047209341478359236e0af40598ceb06861cfc174805f061a00bc714402d850a00b439f81e7211e08e412687450f1642d43d782e9042a3bcc3d482371d011ea606f804b0126064467b479b8396031210ac02d0e7e0a140f3908f0472093406f828f06b20af2016cd2901be017c687802d000a00c410a89dd1e2508561e280df051e0a140f3807500b60d648c182bd1cea09340a682390f2e3a543d291110b92300c8d88131084e346a057ced30116019c03180af01be395c10a8ef88aeb00bc1e5841d06db0184128d19f010d08567bc8285032a0db410a8f1484770a1403a805b0f4a444489a91392362017c687910f084e00d401783c50b9215d472e40af80c6019c04580af1ef23be411b814d1d0908de077803103261e6a057cea91a3a3de407880af1e2a339c72b8215846e0b7474240af850a079c03a805b00663394694408b80ce018c11d808b1bda02bc12880e3051e0a140f3807500b6085415e82c5049a08e43d29111180646c43d38ee1039e273475c8e6b06860ba417547a7886610ac77186851db91d4e30b88a084a306ec75c421586b23b3a045c08b0166038c147834906b2380a045c08b042a37ac8db8e02842b)) (q (ReplayFast.packedGroup 6 0x39a43f5885d1c4539ae03f80790046005c03d8e2f1d9e10542098ecd1da2118c1d14e238a8a0cdc3638e6b0dca05cc26f8e2311d939c673488e69cbb238c18e807900f6247c4788e711ce6397405d80b900f605cc1a68eca9ceb18c430a4e73923e23c416586bb0aaa223c473833702e639a46fccdf90df139c62a0888f1cdb37d447a4e5d9cba223a735c6bb1c2f385c37c4e6980fe01f4315862111f2086c47f4e658a8e15044ab4e3380f201f431d8e329cc313ec2554e5f80f201f415b8e3e847701e403d823a9cbb04a40d94e578aa213a46974e5190564212725c08312b9390e46485db119938c66f2854b1309289651287b29c0702f405c807f00f6380c2bc85349c5302ec05c807f069a05c26f2ce291141376e03f807d0c4618b47184dd787e6146248fc07f00f6153448f46098b2e08cc1f98608923f120c29b4753923e02ec05c8def0ea60d3400f80b90292376c6f28dd7114d376e1918ddb114d247e3a98def115a007c05c814901760d0c48f8e431bb60c844534e439c86229c19b82cb00fe392c3e7832b02e625fc1ad89889c9701ec4428e4b12fe05cc7654e4b80fe01ec24485390ab2412a721c0bd017601fc03e84f91bda1c0438187170e2a380c4eb86151c8622740b989769c8701fc03e807b1d8a3b4c76c85ff1309247e00f80b90292224448f84f91bb637b438b89129bb705346ed4e3f8c7209da71dc62304660cbc3028e3990821f2a71ac0bb01620b12719c20b04f133a667486048ea737bc3a9888c9bbb44543864895866a372a3a9c8950ea602e405d834d1bb938c64ae821b12b538a60b9897a9c4701fc478835b11e9382e35a82e49bd737ac4ca862911fd37ae30e8623120137766ed870322e937562f288d8931f263c312861f1329263e4c6861d131d22566f780bb01720d0c44a8dd5112122563a9853b0e0a1aec6f788ad025a01e403e82cb0d8e377444a833305e21efc3e0918d0fd61f5c7db8355053e095413b888e9bbb02e405d83431bab01e46ed814d1ba924164828ddc8ea71d4c0aa814f09b637bc0968deb1c16386c4484e0b915a1d4c0a781551c52007c05c87530292136c70188ad025a38c448747538172007c0a48e031bde02ec705875311360d346ed4e1b8d8e388a6edc0791c3624166ed8e71033238e23a9c0b9003e05247058d2f1bde22b405d807900f624141a18753112205cc6ee4753825a1d4c0b98e1b80f201ec6ee47538d8e0b2c35d807f00fa226444a847b0a7a0ccc17887bf231a35fc3f58fb70b26186c2fc8752920b02e400f81491c1634bc6f788ad025a386c38f858b0ab2241436382cb20a61ce639c887e9bbb377475b4e178f9e4552482c6bb1122242c19b854102e611ec70b851b09c62074482884b1a66247431389089c631b1c1658e229c3737bc4568913025a386a70bc07900f6385c7364e2982e601e403d8eb51c5e067c7334e1b8d8e0b2c70d889c9c470bc437281f710c938863b583649c370cdc0b9832b0e721f2270bcebb033e38d2705c0b901760d347054df98f9e0caa48cc07f00fa188c3168df91231382e70b87011c15385e03f8171029a1c1c1b0861b024a02e400f81491c06385c0a686bb1bde22b470d889112160cdc2a0817308f6212c40e851b0ab2162c4894e1b8d7604b416586c71bae226444a853d06661ce43d94e198ab2445a70bc14d1bde375c44d4e0b829a37bc05e80bb00fe01f46eb889d0e36275c45186151f0219044504e0380fe01ec24485369bfb00bc030919f031537e610d89169be30ccc6f84df580f201ec2a981b09be31b1c16590469bdf01e403d811d035937b636a86ea9bd70b241704de7817602c41604cef99de1eca6a1cd430931379636a84f90e321baa6eece69033e38c26edc193032a38826ebc0791bab375472681951de1375603d8eca9ba70a4c0f982249ba30a346e34dcf809e025a6e6c6230c961fac43e8dbc9b97188c11987b9225e0ca20fcc1f903f61ae26e4c07504fe42126e3c1eb0449371603b842f0fc5370e09082e684d3037c13480969b7f071c0c34dbd8d921c326ddc445078136e614582671b6f07b41214c478bd217946234c438bbe178c2ed8c429b671b642d285d69b63433c42d4dad86720d5a2dcc5970b7136ae35d8fbd067245e26d4c339054e3f6a6d3d0cb0a35369620186189027139c40987489b4700bc20980869b4314541fb47d18fa21eaa6cfc5ff07f1367614782bc99eb00fc67a429580fa0a540624d9b8a9e06ca272c49709c91d961e7849700c21d940874d998202415a6cbc05921c9365602a802a9b2716946c8c6db0d71362e05b80b50ccd36260e280fb0291361622183c09aa710f46a942c781be025a15fc2c7016a0afa6c1c2330c823d3a6becfbd1f8a1c3a6bdc28f069935e61b28d7787ea16426bac509204135ce19083609ae30c8440f4d6f8e3235b618f86ee9ad715443834d698aa227326b3c5510955359624485329ac703d40c34d5f8c821c326aec6ab207d356e25586b30b7d356624184aa9aaf0ccc1964d558c621c1a6a9c3770779354638a87069a9b350c24f47ed8c6e1a521d5c7ed08450e861d0801d0755352e0278d4986e20e8a6a3c6b50b89350e403884a9a83153424184ac8a3f157428f46078c3a181a69fc20b05c934f618e82e69a77082c2e04d398dba0c2269bc481095d) (q (ReplayFast.packedGroup 6 0xc8c3044de183963782473c61d11cd289e31b8a26831703240c54f9d8e2e3ffa205c6f3031a009c37890a10182102c0e381709a4b18cc692452b839214aa084c7170211379608e897c9317010c6f2477985261de247ec443098a1eba47bc98b11ee18cc47e498b8c7618d44c54f9789d612aa088c4970221089e0f582269f1b167431985c09f171adc1854f8990ee05a27c3c0e101313dbe2238f6d839e15da4f8c53d13e13dae1c585b89ecf3d9c7b586270c4a31c27b5cf6719aa18ac63d4f678c3a188430f8c7293e315142a189f09ebf15442564f5b81ce0fa2799c5e71e653d5e36e86db077d3d562f385e10bd6334a7a8caa10bbe2a6a79cc0e305893cde36e84d506153cd654c8f338bd62baa797c5d90bce17946244c43988a310c61f452b820614aa225c0dd08953c7e06e85fa9e3707b41084f15890614ca789c1c91ac5068e2a081a29e1f1ae41ba8f0d8b4e00aa784c36f08f93c1638e86909e070da420683f69e03183c2024ea3887e3a8a77fc71506421ba277ec2bd0c720b1277cc5531de71c6c75b466383960d2a330c6610186198a778c28d04493bbe00e83ba9db3067c76c4eed8e163f143724ecd806e3b32774c52d03113b962bf85789dc706ec06b8d969dc312f424c4edf89261ae22c2c5850b061c1a76ec10702c93b6e6a083a29db3096c0424ed3833e3b4a393c07503ce1c9a769c0cb010d3b3e3b3877a9d9b067c42b419b806e032c0cd4ec980e20a0406687609d8f096c0444ec18ac620b43ba47378e6e115a75ec2331f6d3aee36286e490d3079c4344eb9850a443a75bc6390e0d3ace009875a9d63166c2e0486780e6219a0cdc19f03353aa6361870a9d4714b42bb4e9f89da0e8a399c5550e653a6e2a687068337021c0cd810e9d3318c42024e958c6e16fa749c03500c20e461c887dd0e813a4615b836486331b5c18c87829d1f18ec3834e8d88f21262745d12505553a168258e8186aa39f63ec88849cf7153c3834e798c76082c6a382de9ce718ec2e34e6b8a9e06d265dccbb0fed39a600e802300523eec2574e67885210341fb838f0fbe1f9a728d0130779393e22283bc9bc30a646f04e4b816e02d43354e3186e2100a714c283019a440a295c52b20ad38960fa82229bf30dfc35c46938a5a3fc2347c68f0e021a4a6f2c0dd00d9376e72886509b071ae4305c4410c160dfc202481b9082206a6a4c48117831b7435c49d797820faa4e8c4850749264e2a9858c92fb0c4c8284919867a24624bcc59b0b7d25762e085bf00aa352248cc62f010624363da87ef0849242e169811b05c9239e31f85990c05238e1ca839d0055233627e8d40918b013c04d48b380fe01f44e848919e323c942ff8f2c911300b472f88d911122244450c5df11992246444831d11be233438c85e111663ffc4624889805a397c18e80bb01722224369834d11b2237c05e80bb00fe01f42f288c90436234c33386411f0122260168e5f11b200b444485e51c662322444c31d0f06237a431c6d30f071c6437446098e32140c375402d805a22b22fac5c10a2f1ad416f423184b63912016c02d0462237a1f8c10709350bae310860884b3165435e884e84630c7438c895c834b1b4c374410b8d6e0b82084c4f11bd900b618e875300fe01ec4718def005a2244489825912161514084890f0a960d6c29a8537121a156423b86c509be218c40684be8213242c2a2891911120cd435d807900de01f403d81730df21ee43c1881510de242404183f11c5a38940d381a50462042c08485f505d5096648f890f02e601e403d88e71c5d00b6714831d11c637bc016891f0a2e228412c8d6912ed096635d807900fa01ec2a0817305960cd47618e2f04b237e2450c8e31bde00b428b82cb066a1aec30d88a10a8205cc6fc48a1805a247c4bb87050e020c7405d80b106ca13f42c886870581145e48f889b063a01fc03e88970a2e227c10d8e731141145e6c183350d7614fc3dc883b1f861b1c2f286090bb6264c450402d91c637bc01685170d7625e44be8e6712ab151c4aa497d8596151435d889492f3238c18e8def005a145c4bc895912c601fc03e89850436260403c8023002e020c72749798e3e0c744aec0bb01720d341b045179c52275c44c889705961aec2a18e6900fe01f410d889f0e0e18c42f288a2805b238c01682cb0d7614ec44a402d91c60c746f78e310a9614ec38282cb0d8e0cd435d8517005a25e44ae8de51cd525e618e807f002e01f4010821b0c2e1ad410882de8a2f01fc03e8d831132226c450847b0c2e164c427402d85960cd403c807b1c961b1c35d80bb00fe01e403e802100f6086c30b85930b4608ac0168ddb0c5e020c4278e2f0a2e25f42f289789bb7376c4aa884f08f6255a718c31d113a2564041896300fe01e4011801700fa01ec7228e2f046638c410d89811c9f0ea41c58e4e9ce708cc1f98f428e5f1cbc40384989cdf150c5124e6d8c6e1c1a734c8951141360e03f807d0c4618b4450821b113d275e05e80bb017201fc03e87010e3a0d344eb88a30c2a360c4504e6785962252725cde51c9638ba72ec62f1bb5264e03f807d132618c430b85a31199264e03f807d1326168c30c8e238c7a1c32473c0831211218e19a86bb10c6212c7de891891c7238c72e8e6d11ce223a70fce6f1cce065470f48e791d60cdc2a286bb11ce) (ReplayFast.packedGroup 6 0x8923e1c7c302e1479e3618fc6a3c715c42a78537030215e422384390d1d3bb63618eeca3b7476c1cb903b077d47861cb811f23b9477e8df8bb6a3bb242c17282d10055476e027863723af0e8c2cf85c0a3ab04a417351d3830206ba8e8c17f035947362aa8fbb005604642564d278aa6349a8e5c20b04f5415636e9054a38f047417351bf86663ecc1964bf997f22f8c2718bcc976f46fc5db51c581ee03e435c51898d8646228e1caa11586137456651c1a0ae06b28dfc70b176146f67a88a9ea377153c2984d3b8b3a18d469d51b9892214ca737c6bb09be39ba8dbc20b0b8946d62a989cca3672f1c2708bdea35f1b642eb51a79b1205828d2cd89035d468e35484aaa34319d439b405f816a017a8cec36f077d46662ee8cdea32b176c2f490f31535464e2f485e5153d388e361887d1c4545d61c59174a323141c6994815902a1ee21f8c4bd07e1463e320918b854e3a028c4c6cb0d9a2e0a8c2ce7d0e19460600487f49b4f1b4c38b85050dcd1c2e365855d08fe369c385517f816e15ea8bed1151b7945de8bb853d0a7e31728bbcc870a86319a8bac389182945ce23d847f19093f262aa84ac9037206c7e4516f8e3a45b68168364a2cf136c7de50f98a7e43e28b2c6d90d723c362d28f0c9003439c01544c190021302787c6d91e1d1a86350851a9b631b0c6d84a158e4628528b1c48b1b254586316861f169d457e8c38452a2bb1f6c3a551598bb62b72638c6bd18e120d641a8f628f6f1edc4148562a2a71b2c23f855d1b4e1c3a8a8c53f208d45362ac91189b5b1c5418ac6d7062932c619c8cb11b5913d627a86eca29746c40048f029697192c5a55149887e15ca8a3c81b0c054266014849298e331c43d94b43a1322d0a8a2c4d92287110c2bb5141816e15e289fc11d05c93f1e7e386e4a27b0304236513b89163f62899c2a7150144c618e881ea25b122c35c4815902a146a894c127041e0b92892c50b1add448e47185bea2430e742e1511f854a0a843db511b887e1012813c385204d444e0b581aea223166c2e14fff8d8a3ffa6c8c6371d61316631b85c6965f31643178621165d316662c8623163d31ae00d802907452cf62cd8d9096472cf4310862316452cf6635862f1679443e55e85e3152144365bb84e316cd442e23c8d4299033204886910a9903320464784e11835443626f84e31849442e61e84dd1949442621f90f6a20b166431f8604944b1aec512510181be0b02033c07b00cd43fe0da80dd02c143f606180b7058143ee087908b03b143e63dc88151f9143de1b884049033206431086230c3a2ca2593cb270c4618745a850f58aaa047c28084b29d033a0438650f38bae43c622283baa1db1b2c386469b8c82180c34d870c99ab142c8004b4d86fe16fa593cce10c522d3a40cc81918f618bc5a648198c4e18a4593480b897e202c40c4c4199aa17942f58c4099ab33542f48c4a943f18f434649c3943e18b44e150eb851a1a32874ccb30a7e31ba873c6db0b4e1ae2872c55d1949438e2f48a78a1c3138464e50df8a9a120c2558d4106e2014c1d250dd8c6e25e286cc6d90d71270630f86231381435650e854718dd434e28084aca1970d5c73e904a98d3151c4d54a1998d2151c50c4f058c723c12851c68b1dfb3bf43475083a146420c86550cf8c5a1faa64dc479193516c62d8884ea19b18ac1c58d42a197192c364870aa18f11ec6a150c588821a2a861c46308211bbe28586eea183006c8bd4fab8a860ce47d550bf8a861ed2855c63d215542f68d78694a17746d434a50b98db60c2a176c4f905d9350e35f8d42a16f138c7de50b5809a026a858c44921570a7c3474fab8716188435f884b0f663eac3f8882f0846095c7b14df986fa37e2854c7b51082428a853c16b0a65429626f8c9ca133187c84c50a38b32192c3014e239c461a2a84ec4630d1531c64178f6296872d0c316862b164d2d0e5a1862f18e1426631186211649425e7e582629403020c42587f1084527ce4f98a010a8e314a4f9c5430a8a27ca846c04d0129421e505854718b9421614f8274a10310d42c35077886a11043485075886a1012839c377087a1012834c4410cd541862f18ae4a09f05cc4f550478d96157488c434b81820d2a820c5e50bce3132815d031065d407e145824aa03b0394036501b82d606c24eec61f13b94046366870c906b201c41a500d86fe0dc42df41fb83f607b42e0500b89c630e261dc4e31875401e0e280fb03113ffe26f8a249ff7201c24e4cc78c82192c6634ff7891a1ae27f6c61f17e53f9e38d858c9fcb3e240b34db19b621b92671cce31f7936f63228dbc9e0b0adc7824fdf80aa09ea7ead18d1f6d3f4e35e8faa9fa307cc149824a9f7f45547d9d18f0e193eae30f85971a613ea63618a249233151c48c4d7d8d9a35f24dfc0cb137d34260de8d088e4303543904111807e0442780c4411e013b6606b8ed89d9b032c7664e6786d2399a714c0711c5138ee19a8e3a9ed703440ec4859825a21627b1c61f1ed5112e03c844a83470cdc0d14ec780723b1a764c05b1d911c9e02d8726988f176c623444d819e11323d1c0370f45147e23f851e8f4f1e9c7b14cb98e3632e22bac0cf0ae9213606c884c909300bc4244e618aa23982781c4291e053a8e0e48ea29f4f07247744ed3806e3b4a304c71d1d2116e630f85b88647)))) (q (q (ReplayFast.packedGroup 6 0x3bc0c980d102f648e40305277838612e40d5527587b60be2939c0ef037205ea1b6c3cf082a0db2938c1bd1ed51d960188764a4df125c1c7526d8b3a184a78ac54d1e29434e2aa811f21a549ae31e8eeca4d30e6474a526785960bba932c6390e3a0adc346526390ba12f474652618c6e497e1cc8978a4bb07e4125525b8ba647a276cc0371db113c636a84f09fef18c47fb49938e3e264a225c1cf08953b1e0668ec68f47032c3d1521d8a964872145c54f0515081631d82049ab315346ac4fc18dae3f02435c07310d549660dd81aaa4af0f2c01a8060a4ab011c82650cf8d7a433a81ec16b207913c627886e6a04f150c813525380a60e8a928c4fd1ebd493e27e858aa17742ec345500ba016322a926d24d19c2189c63e524d8c3a188463f42af84f609e4157824aa49702fc0608666a49305141855247a3da47fa922c6a90d560412921c0dd012d49062cf83970b7d475e8eb85c6a47f14f4863523d835a36240af523b8d6a1a9c1845239a1661d02918c47b093944362ac858a9a03306c2a18c0e971344345c4414d829a34041059230a3c30e7c8f052378906121c82b42058b4208142e052358ca6196c12550e585ae415a659d0e5196548ce8938170a46318dc13c85c103f61674916522f8b424812896c6dd225948b613c827b0562092a8f1c20f23c548ae0f59054a453437431b92279d62489602a8d14a44718dc75890dd244301541db83a2a43f0b3c6c9425f8466097a8d9d1b309be138c5e4521d8aca35926b0c7591ac21cc290dc11f119948662438fd8a42f0e5c90ac48509613fde32986129e171b647fb4a27841e289a647cc8f0a8631ba118cf3b04623c2a680c11d029a34040da507780fe41da909c11d03692f0637991ed17814846532854314cd483621c8578836704740d951b9a35e1dba145c1832371091e1458246978312245e051efa35e0eea8efc0c323bd470614582910c2544f66dc8612a0db25746924f1184660ca2680c6371a0244f4836820f0aa615543818f111a2a437289ed06d0aaa47ba836cd010aa61c0c31b8eb1144e3c42812c0b322793c461638e4b0d1939367ac8e4d04b63c42680c54f20da053484f8d01103e047416991c09a0341b484f920d0a9e155490485531a021c0c0a6863705ba06b482b902521ba3444345509f817e427a906c14d20da484415e80b3241948460a680bf241b04742a781ad1b320b92904d1ef144d367667c8d9c9a03039c6804d119c963442902c6370b81477e05b82bc9ac341fc6b082530ead113601d844ca0db1c740a68637175a477c383871d20d947960f68248a0db06c40da906d23c93f361198fcca3bf153c38e814d23bd47be31b859d12ba43a28efd131023a0c7416981ad06c241ee0e39056a0ef0dc40154d4b86e241dc2014bad863a471a100cb9f09c62eb20d5c0ed02610536100871d029a18dc2aa81290e0e1ac489482e50416025c50880df0d290536100814d041601340d54d1f8d6244c20d5c71d00f2025c05a80b3016e037c8b78d1f06c50536100814d035634f21a3c68d08c2476a0a6c6371d621c744c587070d5a06842e28d4b035e05340ad83469a97352c0b8902520f546de2ff82389bb337640b8437d86fa100a89dc555025212c43598485090e3f642e24c9b993647fc89d517f839a05828b9c0b322fd144e8c68d7f0a260caa7e3c14120aa34e45dbc299044908067e382010c6e2edc8b991b7009a081c03c8b8f0055476e14e866aa39b110c1de517384021e4a5dbd1cd009a45cc5db820121ba284404b80df1c961a3a8e6c2010c6e46de2e286b5227d45ce7e38bb7040218dc2ce85c5009a45cc87451a986660d5a8b9c097016e100a874c59d0c6e349430b81ed23f53f1e10086371a353c3e199915499370b3c5e04c87866a45525f8c23304c52ede5db86b5041644fa5f5c03d1c9e1a3a5c7c54f171d2ede31b8201236d2e3e24881830d821c2e88d85368d83153c8dd8533080a060c80944a1a2e6326c6434181830214ca163c69523de1a32100c637058e3ac4100871b041647cc8d44201858e18dc758804f00f208048e6824d23e60b1c2cd86371d62013c03c84db241215541cb84a70942373c05980b701be1a3c34a863d0ca61bec87b81af02d63c3c01591f503061ae459e86c10db23f1c8748b8f17d61c2c5f84b8f976e0cd438691df10fa08cc8c68b8ea39b0b1c31b8eb1009e01e48ed820184020e5c10391cca3c73f648fa9204a3b70b1c2cd8637009e01e426d9209072e128490691f31b9e037c34786950c7a1bec8fa86b90d823f1c5a04f0f804a07bc82b8f0f23c6476a906d20d058d483e36d91ed0d71483631b920b84163ac2904c2c70a1a1b642cd8d4b009e01e46f2834502e20dbc2619207a3ea1ae28d4c695217a46a2902c11705c12e3e8aa8b8ea4071afc6e6520186de47d28fec637049247ec69251db890646ea163c04f23b60b1c8fe51ff8dba3fda8fed1db23e601e431b868f0d2a1c0c8fe8d4b06e211043058e310b8204a47ec8183035d47f631b91db23e61a3c027807923f2081c2dd91fb1c96025a8fdc6170cae090a8fcc5c10d6a167c2d082e523ef045c01551f585a20b4c0154fa98d763ea28f6c2d523d947ce0278a10a3e307340b351e38ae2120c8f151ef887611b28f6c2d7005547ae21c846ca3b7082c8ed51e98536) (ReplayFast.packedGroup 6 0x3d8c4974231816202ec450889b12ca0af4118489b823a37d44b789768463228472e898900fe01ec44c889d11da23c411888b9113523c603f807b117223c2476c07b128224f449d921d1b3624fa118c89d113239744c4807f00f608c445cc54b1c3214d2118c957010608c23dac3131a5908c649483431132262435d87b506a61ee4897807900fa22e49818fb704c6243c0fe8230913b22740fe8343113239744c486bb11421ee4897807900fa22a44a18983125608cc7db891304630c4c118489d91ea0d0c44c8e5d13121aec3da8353113922e69788e46913b25644c1892b113a020c5f848a186860c7438e8365111237944b28899250607f498e81071cba262400b8021053e084445c8901114223c4475895b131e23b2480cde5124a24a44ad898f124d22e69788de512f625a44ad898f12e522864c486bb1f990d0e45f89890d7602ec05c80b111424bc471988b9058639141a18901117a22b445888a9046601f41538f3c920325ac4af8947126e24744ca89010a860ccc1658dca9c8b02c405d8e3305864bc403c807d06263794737895f11464be448080831c8939be189807d116222f499182a7115a08cc79d48bda5e2234a45cc8a11c664bc440c898911124c749418de5020e256c45e89651172263e35d847909be33bc2a2931892cb24844498335111d256e16786f309122cf491548a1802e00844b2895b11422606444930d25fd22862a18e6f130222844c789890d7601fc03d854b0a6a1b0c8a64e6fa6260ccc9874981930226226cdc6c51cdd261e3158621131925be03c807b1b35258e4b184df12dd26064c385e51301259e03e89691d6a259a992c47909be126a991ce3311514c8648092f91c5a257a4b2c98912d617944b248a19142262298fcfbd205e3eda98ed28711114c6e72f88b09a6308cc6984e4780fa3ad47214e2d80fe01e403e807b0106391c71683f302e624ca732c71b1ad5248619d833d066e248498688e492ab399444d853f112d226644c854512a9226644c93198a86225a4c2c8d325e223224c1c98900fa26149788eb51302176c4c1531789f634ca4c7c61b1166263a4adc98912be17944ad4f9787323e5a98ac55109f634d2738c4fb1ebd390e72189889cbb39747385313931225142f28946a61f262449785e5126d4c3672f8e331bab23246ea8989a61a4c3c4c4514789024a4228cc3f30c42451c28c530f817a008c00f801700424c3c72883c326230c8427a530f817a008c3699311077613e498753118a161b4c987c3210dd94c3605e802311be13c41dd8da707854c2e379854b0e0d43b67e190ec9e9f08cc7a745f1805e17c444088390e9136a63148da8a61301e403e8e3e927308cc49c530781764c1605c8348a60724a4119897aa603152c29b4f4f8c963d3a97fc21125054bf605d80b121454bee011801707490e9e25383a6a4f3234c93c823311594be64808995046624da97bc4890a714bd635582dea5e718842a387eaa5e301f403f821aa5df09e48d4c0df012946168c291a88b0f161c8cfc7050d15062e8cf818aa5db13bc2b28586a5d703b40e18130a5d3361c2eb52e7886a11ba972d11d1da5495e06a9256a5c718ac48652e188ce1a5296fc65b0d194b7636683371bb942161998fb706aa08b484252db86663f6a96cc4c50edd4b5e8e2802a84bf0cd412f4d0d8036343296ac04b01354b4e19c8354a41718ec90552d18c761702923d24700554b3e244837c9d371bcc74d44c18d96130438752cd89fa12ca87dc0ed037643ea921c04324854b2e6ec837102e134162408d04a573014c255511585960ca26ebc47f1bad3fde22392b89d6b168c7fb4e2fa22a3ad471752c981ea03e429952c78aaa12c27cbc4811f2d4b16329864ca22b067c7174e2b833e064c7154391806a0da420a8391110303240304699852e092a34bc61d0d2e2104301869b0d32445234bc8810f6a1a5c38652c3886e0f0239ec73d1f6d4b0635f85450fd538de23e801d00d938be71b81931c5d3ad60cc8eb4a57f4af45758af70bb22bc295ed2bd15d2177c57252bd8bb6179457748a19142236295dc2dd06c94ae614e8666a56f00bc04252b581e204c2959c0f102f54ac60fc8242a55f10fc2968e30a55b10fc71847a183f21e82396c40b0e594a8e09292a2a1bf437c29b4f0987b63c22955c02f00c14aa605980c108dd4a8e9518e570e3e154427e81690b1605842568317039a03fe07f8148a1ef10d487b52a78c722c740418c14a54b006401383a4a5471c7c2a884fd20b616423f0c7e10ea94a8631d85bea53f03640ec41f383e60a4c111529d81c60a34162529b887a0ddc1e152998a9249b6167831100a20b826a2c2911a8a3fca884c37f0a6e14cc88485c2a10318cc93642f380b2016c17945678ace420429852978282059a94ac42908a913c638b84f089eb1b5427a5293a3ea00ac08982e09cfb39f480846ef86421c54377522b86260b3c9158fc6a523049428084ae86ff1acc299853706fe446a947c11d21fd4a362d185d6a5170d041ae5289880214c2943c31120a14a1619b87eaa5070c441445281856e49fe38e8362a063015483b4fc786263f1a28dd0310a35498e26f926319d949f628a8ebe955f189c557527b8c3a188455847398d9a1ce48254d2181b63482020c3690082005293cc07d00f209cc45452398062)) (q (ReplayFast.packedGroup 6 0xe9e02983a6926f0c241858299126d3b9638a8ee49ec70a3c16080b31af53d5618f8f4785be1aac375481b87e6206c3014c9b859e326a79fd04505dd3cf608e8168925f18cc4974f3b859635fa797c1fd22d53bbe91592828fc300ec1c787e1010d3b9627c8dec92b325642eb4ec5839a15e2761d02d24fd3a462a191189cdf1c746aa49c99392484a6b9c1bb03b127262a785531edd19fe341867f0e0d26de38c8d728d43414c43e918d102e1a8419549b5939226dc19989b493930ce419a89c89cbf0cf419b8b069a9b1afc6a6418d830e06340e48530928f10c44a34e5d80660eea723c42f0ac539161e78e43a4e244dc48e4e39a53e422c67a4da1885e3682717c1b1009606ba70fc56b086e0fa270cc71b063a3a42302c6051c720ca2400d21f100137f631c8e9a951333ac95041a3866e2a240d14def841647726a3c0f50311260610587051302351c1724deb8922123c7ec4dd58e3635526e5d1f51bb21ae26e2c6171b3f11047184cd199a217642f08a9899a32a6c2f38ae4928b25147aa8d9f0bd2178c6684d9f9eaa33642d68f552331365e19b8a249b2b18c47f892c49aab1bc46aa4d318a161b5c3764bef8e3a18e45f7421d8cae0872696d1f505c933ee70585c298c7166c8904c57a4da4a0a171c2cf062604841714c478a8e1be25f8c14109e62f7c10f8c43076e2fc2621c31305112fc61898be100a2011c0b24be18056044c4be4bdf859e0c4c82a42f585ea087c86b92cb23fe22f25ebc2cf0b36326c6c84a01a50633e24f3c31106c1265615392d2932315144f3498f8ce63dca4c6c1c92291262635486b70611261e8f4861286bf0adc1af4869850a21a24c1c4ed1a5d26061cb839f0952477208bc2d3022e34fa4bdc33d0c5e28024bbc33d0c5e020c2a3909692e7187488249718c7617124b7c6a70d5233da4b5cf8d221125a617884b92095259e0788cfa92cb08cc16583350651126626f84790716150c24c495f822e06ba4adc20902560b924acc6b50d4e0c1a4abc703036908de06c823692ab0a348b892870579251e1b48d9e928b310c6238f2f189d250e05a8222928307ac45e493f8466298a49ec68f153d226601a83cb113124ee0f9917104f124de0fa822492670a4463149319fce1c6c8cf48e588820a44472492f8b3a1712495c1bd1b8924860738920925304040818926921f243c09849278b9e175435c48eb837a23aa492c6db043e175a491c42908a52486148914e923b03440304917850e46da489c9090b21243e8488d0e8e7b0ccc39e49098e0a1a52480c0c101660f94777806c91ff19b47f948fb8aa212c247cc445078523d60e5814891e310a4476c36907f123ae2158ff891cb038c06248d388763b9245fc3771fc122f61ba8d94917302dc03648b581b619e422c48b1a18201b23e8c28704721f4432848ad87be4172434c07510d11e7e39f8d0e842f1e7c10b48a9895a40e46b148a39c5e387a450c4cb09861ae244ec42b1b2d051e0a386dd09b106062a7818091372f845eb8dd717bd226606a8cbb111d225e0648dfc9127103444785ff0fea00241fc488f881a4a52446c0d507aa32ec22c483b8ca64a32291c1c90a464282417c6312382195c346452186760ccc4e5451186720cec4dc434392ba0e82118c521255906ce2a2854718ad019e4568231068626240d98067066a16b405d80b900fe01f403d89850c4608cc1a48f471d8a144428a911686874c8c0d94231868606cc978806713121aec72f802d263a37940928965046223fc44788e511d628d40b9847b0a27188487c42318686397c0d9802d1bca4c74092889912ca08c403389890d7620bc31185131262224c86e892307020fcc500482f8686397c0d9802d1bca4c74092889912ca041c11892f100ce262435d8967132211ec86e8e5d10960e047fd451384660d0c72f802d1bca0c5c033807f00fa01ec7a18ec307e605cc44b4231836626241a185131cbe08c445485ad130a019c45a83f30c42166444d86bb1a6222b2289c1b31162144c19c93228a2726240d985ad130a019c45a83f30c42226c35d90a8865b120486c42eb87b616fa0d9c1b3113a22c20d9c067068626240d9889b0bb6144c41786bb017602c400b807d00420d3c72188a904220af475a833911a61ee4897883b115a49e4175832d1bca05cc446489f8aa6464244dc50f113520be03e861f0c5a23fc75a88fa85d70bac1198fb71211144e28983430c72019c287807900fa09dc14f882f1137226c11d8954905f06cc4c4807d0686390c75a88d30c3e22b419985f98d763f6a289d31b068506ce1a180670a1e262435d807900fa01ec7218eb5131a22744a2882f122e1b1c289853b03662552289c92f05960ccc6e588f926120a7c7ed83550e7a3a142fc85130fa920be497850f06260b3c6f2889f12aa05cc417489d802e00844c0482f817602e41a48d2922a625c21a1cdd500ce4bc47198343264237bc451434380ce26249788e331bd622d429f86bb06861ee441d88bd017602c445682c1105e08cc454482f80ce0fcc03f807d1f9e19cc79f43439c6608c66f7896480cf019c48f88be80cf01e403e8343046238cc31c931b261209e445a8e43053e07f475a889b130e20bc49083331252224c2a78066913714ec44c8067823a019a417c07d1c863ad44c486bb0f6620bc96d89251266) (q (ReplayFast.packedGroup 6 0x455a7f3c227029625f27d6c6f31f593f167dd92909f5b1ae47c8c4911f213abe2a981ae9d073aac74e8ead1d063aba7c8c48f0055193e01b864e92530ebc6ec83af125200aa7b8ccb90e0a3f9a7b7c4df15893d4e18e835c9deb01d403b8f529dbb0cec43d4ed588224c042bd4ed1a0020c6c1134ea5a1923b52745caf7148e0a9c5464e838cea3232663c42d0cea1162651c59d19463dba646cc8d199908e60f38285047116ae31a85ab047e184a636ccc71991286e50d8c6c9cd712440824e53a00a46ba43cc07310f1370625c90c899fb071c1b540d381a63a2c3324b039f7a3f148084a159366176c4d74943a39a40123e3c4e316291d964a1806c8ec7011496b456f830a15bc6b247278a8e150c4f147238c621a321b3d0870a8a150c4fe42f7808e0c320ccd285067a2c0a047cfad0ce63dc200ace830f8e1d8c2ad8ed101de01cc82882e705c21d4c0f782d3002a3d748838db922e2394c7a28f27006e06640f3805b011e0bdc3918e050e4e0d9c01580551f0602bc0a484cd0eca3e3a057c0bf0166072c057909e8e4f03bc0398a148e473a0c3b187c70ab63b4403980ef20a20b9c1708753002a3d748838e5322e23c9c6dc8f4503ce016c04782d303de1aac35b8dc1008e1dac92a8153061a0d9c7c788e30e463e0a17bc0cb1de9023e01b824d041247d41b3872b0e9e1e8c77a401585c20b9c3b190510ea61f1c2ad8ed11d063dec67e820920ca47d47938367011e005406b8ef4811f1f1c74180371ca6448c846401580b6093407780730c9e394c1358f4503ce1c9c00a8741011e0bdc0868edd1c09193e07781990c9d33f617087631ef61aac35b82e71d061f1c2ad8ed101de370467e87a11ca63d1401b8199019a094c3274cfd8f8e013489180928ec73a0c7528ef50f8e33f472987631f1e438c0af4cfd837603b401b819f019633f2683ce6b03591f1e7bd82e105a60b9c67387c71709339e0d681b50a9e41ea5c2d05106891f1e8918ce71eba41448328f271dea0d9406b8703035e1f1c0e38f45069a079c14e8f91170a09346835123816a02cc828834d1ef5438e1f2898a9dbb064478f47639e3e136c0968edc8e4701cc01f81110ec61c8c87181e71e4d438e8328f7a9cd739ac3a150af8d720b8407c88bca12b01d413f91029fdb1c143808590841b18ec106820511c5148e2958f130a4612b27e8c6ab0d6a175a7dacfb518ea18bc5a34fb58c5a18ac5954f8ba2c22d1c3118cd69e7f18b43158a349d5311fc0b9881a9baf3cfc1ab4d7f87121cba3b9c43b08e50aae16586c70d761efc3ea82ef05e20d5c1aa925901ae0a043b987350556177c33b8a430bf9359e2208402828f15b40a3420d841a16fa665c22d1d6933068718a849947197c326420d99d608342e34989840a448a28dc54502e611ec28d91548d4305cc2a086a08533262414c8f8a847b032411e4c9d8902359a5f1c4e91015286e2a38a1a901b122440649d997c615144ec49559556189455848838bee08e242acfed17ed203629884891aca156c42a480b8aca162a404c6ab0d621adc92e45fda2aa0ca486490951d71147e07e88f483f31ad435586b10d6e07e47e886990bad06360c68536897f13b4280876f0776030c87886b50d561ac435b90af224e13f428084ed0a060eec05e81231016255426d8cc1059211fc36286bb0aba12fc404880d102e35fc4418ea90bfa3ed428f853b0a8205ac0d789aa92ab0eec05b80bd077e43c423e8c250bd232744aa85eb194533061dd83bf016e02f4878847d187217ac2f48cc912aa3302405cccb0ede0eec221885909b632946598c6f0d9611fc4058dd692ab1ad435590dd1b22053431b839f012a175c34791ed12762552893c4ed0a020eec3b7844309fa216456750af8c2218d4958861882470454091802a831f06e40c74fcf837248e2722c0351c89234e0e788d2826706ec099425f8c46097a6ebc53f1bad343e0698d0e8acf152c2b34d21885a34825c7c025171d23c620688f09bfb14047e74bff8e3e2ffa66fc71f19bd119623284109a631c746fe431b863634c2458c0e31161239603f88e49ac342bc6b04881805e220283cc19324e5339618b928a90b31534672477d8c661df23b4c63125891d0e0e290788d4b03843d440078d5a1a9437e86fb0d160f8c2eb90590de21bcc89381711bc2118c1da85710ed2001c8e491ab0eae17fc1f0875d10b21d0a68bc6f31a2e05c27ffc6bf1ffd1cbe35f872ea24318c48fd51098c7248b2638c62b18e11a6e30e869a971f00645c7510586660caa873c54f23a50b5616a90e6a0c317a483050f986de4852760cec103552636296898ca1b30144826418f8196063a864c1bf25694306217840d1e064604428509784a64ada848c1c705293e2e3548f8a9eab1c647aa508b86de4322822c1251305018e31c80629ff71f041774ff98e3a0aec31b92e09fc3120c8694fcf82460e6c2574cef8d7e33ba43bc0ff10ee12b26bcc71f0aa635e468e4fcd872612aa7e5c11f02d1205627e90388cf715040b9881488eb1c3423a867a99bf154c2c54bff8aa2493a5a5c44721750d7e38e835e96932d243208645054e2ffa5a4cb4b1691337666e8cdf0c96338266ec6410c8a3372586c61f0c5a2c327b9c313252604848284265867a020c2a38fcb04c93dbe30b8611052e19a23f4c0750fd1) (ReplayFast.packedGroup 6 0x16cc397469d9a861a74512503784022e927f7c6c714493f9e1f68768932314f44c84fd38ab219ea7c8c33305961b1c9338fff0bfa0bc2788c3351e211b8e2ed8a9a864f165c1f9847b0716150c1998d430a263f4c37183269ebb009484c492f866a0ccc584409b81362314026892e9e7304942584f35984645d46224f339f224a240154f0582f21ae277dc4db1a8246ca77ac1251a813bc609391f69daf1c6c84e4ed5841618ec2fa4ed1863a3472744c71f06c9387e70f82e4995f04a465786b7258d3a0e0948caf0d6e12b228dc3370cf5077e19b851a83b73a0c172409f83be027c0ed4e838d6e3d7a726c54b1ba938fe38d8e6c9c7b03c4287817a9c3f1adc2584e03825222e26ecd0390d6e32ba6e3c61b0b8116c62d88d42969306f40ec410b8252042c9634b3b8a8a498a373c125119912fe2a89316894b0cd419b89c486473fcc309430d86462d2481b82d30d6e1b9c0928d3d063a129425880550056485c18644a586462cec09290370d6a1b9c69e8705094a16fc108801d097d356e5508aeb0bba2bc2636c335066e266a191cb49167613b4280903705a61b9c0928d3d041200ac87c83230e060c748288d3d0a3e0d941afc76b02bd0c8e18e8125206e34f41058b3b0a021aac191835f04552d26092931c9677049418e90511112049469e90370d6e12bc02a831d05a61aac19186e7167600ac1cb8b490455310602a830c97d70cd419b89b8969301543048210967f298c2f48a6e967737f4494d29307263f12373c2d1206d13fe1cc84ff0dce1c043818d5a9173155425948b18d4e1aa427f8cf68947471425190d88f7716840f585c08ecb0114036476389e60fa22eac0bb0511174e33886791ee914a66208cd7208233821bec611055d09ae171806c845708ac8c98f3515d108ae57b8f331541089e21e92cf0edd088e3dd817083eb02ec02483df06de07d403680b702ae05741de8227077507d61b783df0092088c0fa822b043e01b40588139005508ae02483df06de088c0fa83a304560eec0a581530182052407e80ff095a1bfc493422b87be22c411181f5009202ec1dc826a83eb0f7c1b7919d077a135c26880c3029605041158c6b03ea1bfc4c1422387be0dbc05d822311620df48ce91cd077a2fac06180c1045631ac24084ed207613641a686d51c3e343478f82051c9a2cec5a085df167d0df61ef82231162012405d88b904d70dbc1d185d50ba60eec24084ed044e045413581f50533019c015426b8f764b2a113c3a31a5e1c1475883a4844701241ef806d06de0f7c7ab8049016202dc8f683bd07760c2410f85cf20be3a1a05dc04703d602ec0368765016a371c36d80b112fa0b3c189814b1e0a3dcc82f803282a314a421f837c817702ec0ab8763044e054409681eb044a0a645db923b022602fc08e818705b63f1c13583e32536030c76a91e91ba618644948ef11da22d247c082231eba19c4636422386ba088a5a4c20b257d24a605d81eb07be1d8c113815702a204b45db923b023a374c77880471c7d1d8e02380bb03d6044c327c0670c9d1a5e55d8ad1135a2b1c53789f102e6454a327c3af00550a4e320869684db45cc1f4426b82b202ea111cb49177d02ee7418763063a1d8c05d815d06420a4c57141118d7a1afc64940bb8ec6057405d41038852104c2299187011102ee05d8047020615241498111008e07ac3b182d921ae0ecc1d78dd9124e380c7f88929076a496c126815100b20f1432781ad04da09ac1898ef50ae2088c7d0827d1f463bec7b0867101ae23aa327cf1f1c7a3b5c72c864f1d1138f606780d91c79380e0338f9081771d8c86b804703d6044422484db12520ed492d829302061b8405d81af0e0a1c0c2aa868b191a258e2f28ada92530ecc03d892881771d8c0f583df05b2044422484db008e435c1d983af1bb2249c92d81030a923c7c4b184b31f761c14381807d01764bf479c827692c73c7c26d83b3076a07ac149876321ae011c4b189291fdd040e3b183df05b2435c4bc820b0dfa1c1492181b51fce12cc14983b5075e249c701849302063fbe48289aa9c07380c6f54fe782ba1d8a7d7c2a71335193631c8cb885270444224876303d60f7c16c804707d23fbc92d85d50b9e0ebc1d989270a56193438287030aa625e43458f1f0a924a74149464d87be044422483b3075e173c2ea81eb24b61d8c16c80471a6616440d7929d0e0225e42a48f1f052709dc03e829304963eb4201864c9f3313ec2a884b29d4b3eec258411187c604424c7c54307164b8a14dc62725b5044602381eb07be1d8c189822301763f140a883b50536030c8ec91710642057416c90d70d1e17542e789291f5a3e7c2bd8111082212e4646898f1f5d3a1e896924682233a943b690891d0e03b40888f988ec707ac02382e1059e088c05d8be082a307ac0238763029605447f382e101fa0b3c1118753252602fc1db81488ec707ac3b18bb721c6055c75050e38ec63a0e4be822697c30ebc8fa476383d60f7c8718f0522e2011c11180bb076a3f1406180bf0ba60f945f083e30baa173c1d791f51bb23eb43b1857b02c610441908e82a1c707ac02390d7075e421e033929297c30f8c5f04f058db6419271fcf1f1d2a38fc2a44be187be07ac023925b0d1e37448b8828d21ba17541d7854920ca2f847829304a0f7048c2575065859e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8061158197064e2da418689c716c215143618b551282271c5b08d7916aa1aec26f8b6316ca2d7c23d81730a26176c5b68d9516d5065e193822b0a420804155819704aa2e7c26d8c3513d20a042ac86a11de90a0616584db0d8e0a048aa87c90f9e46343e0888517a625a4612428182d605cc78a8c2e84ab14846768b9f10ba216c8c691c922aa27a40b98c2e832f0aac36385210d761c6c2a8828109b617dc0cb89d504aa15643508bcb17c6049477d41978596136c2a8871b0d8e1f4c39c83570b16156438785db10fa21fc8c687c1222a4554177819705e6433c30f87968e730b2c26d86c7104e162c2ac870f1d0a1ce42ed887d10fe035c430918d0f82076488a82ef10721e22413c2cb09b61b1c86591851be2375c2ed85590c7a04b425c821313da394c4f247d38aa21c6c4f5858b0ab2148c3508c310f8b120c86f45f78aa21c6c2908ba11396162c2ac85f717350a066d8855905010aae2908b69138e2d9c15584db0d861aec38d85510b162d7c2ac85f78c56151c88c42ab9b6215645b3828189fa095638d85510b15080619385210456095426d8a4b050208046408c3513d2306c2a28fab0d764a1488b855917a50a0626d85210bee0b2c3e982ab05022f1c8d985450f8a18ac5e247c58d76176c8c38bd08503136c1408c090c561c9c179428189b60d5c0ea81d30d8e19b426f854505e618ac316894b1292302c3e291550f921f3c8c687c1110a1f54933901120a60d54140843320e11f160b58173243a30321abc2cb0d8e0d5c86591851be21f146eb87d50bb610cc25c886102e646342b19115104e20e689c8eb885571f4c36384db0cda30745e784df0a8a309c43581d305e63044317888322aa1f243e687cf231a1f043c088850faa0aac933901120a60d540d385cb0bda10cc41c8ec8910705ac90e899090d70b2c36390cb230a37c46eb85cb0ab218f409682131ca630fa3e9c4db13c627ac4ea89e1208218ac17945f78a422e845ce8b931396151481e82f38e361aec3f58fdb222e21f414f85592022162c31e87050d190956193852116b21b1c2fb86e510ba216c432918d097a1ef43ec8db123ce10cc5cf82cb22aa445470d82f305de01cc0df80f103ce0a1412a87d319c621ac1aa8193032e3b8c9928c1a8fa71b1c372885d0d7627544ec8bc71b2e433c2d788830fa643222fbcb590d8e14846768db123ce217442d8865086646343de87d9209e0b2c8aa91151c360bcc17781bf03ce0a1412a85f719c621ac1aa81d5032e37246cb90cf215a220a2fbc16b0d7627545e381730a8a2f2c2d7921d1791095667688650fb236c48f3843310ba30744f58bcf2582338c1aa85f704aa07543f4504f8a422e845ce89cb258240f63158b9a96b32da45aa89c716c21b0c2a2894196b2365a0d8c5531d1234743048d7b039e071c4c981b11c5e2842193c22b064e250426d82f7823a0c7469e860905ee05a24a0c22b064e250453182cb1c3604b45e6c11d063a34f430482f702bd25064a08b6696070cd48674941864e292c531904f0596386c096811d063a34f41af8e88864f0c9c581912722ae2f3461a8941207940e6617855d1849250626d811f117240e424284870d6e1acc35786a92076155411d8e831282465281ec2cb0aaa3ef442e918d207a44128abc22b18522c0a893c22b160630a45cf4b0396062a5a7d5c62b181d2f4e16586c70f7e21f493382f10bb61c34109812d230230da581ca6304560d14193912717a63eaa435c2cb1f7a35f44358b0297a7154c38d86c70d76455c199892f0c723adc6aa86f302e22f4c5e58d2b0b2e11ec79d8e22a24f449c7d5c5530e3604740d7816b22aa1f243e7885f110a33b482984db22190c9e1158b6916ce2d541938c298e3643e2193c32716cd2d663158b5e864f2d845ac83330d761c6c2a98d5516da187c19386f31df22bf45af8fab0a860fb41ad8c28864f187c5b086bb16ca0c9c5af51d38dce30f28e4cfc3225e412c2ac9155238305ac78a49dd83fa277448583ed031946e60b985411c2d46de0f991b8a357308c79a923ea333150c60a4b6389b62e245b1854b0aca0d6c1bb880ca3271c9c604486985961b0c5818fbd19c6217442d88651afa06f48c687bd0fb210cc88a82ef232e035c434486b99c6217443284331c3646343ec9155222a0d5414380d710d5413e26d8df5863a337a6bccb55066e271a1f8c3f110f9337e6fa8d7919bd26468278c308cbf264432f89e2a30f1b343f591190f7e21f42ac82ef05e21c34109812d230318f472951618aa606bc3a18162a2af2e741998bc6a1c7438c4f1465f8a8a150460c465d8cba197c062451d84661472752d2a51d4940ae29f8c0e8a3b0fcc23f8173205614728a7c0551f754536189914c9deb3bd4617514d824a414284cc47f0a35387e2588e1f090e12141048ff48a43148484c8b92a29315540da512d84063eea7afc55502523a0c45c8f5f00aa2742893cba106662f3a891c2330e792c0604e8e4e925f24bc5c98339160143e62aa8815023e13f42c5852b035d438e4f784df13c92c266d48a328a2314444ea833d1611427629e854318194266199833713a941062a2854313c130a63d987b9100644bc6148bc517aa12645e44c29985208cc7db8b7116be12645b14c299826313424c8c288b6315144f445af8d8a11e416585b10b5e) (ReplayFast.packedGroup 6 0x1eae2bc857b0e36141c22e477f827a19f416a813d076a1dfc21282238db6019c11185d68cfb087c1d7867c8f4b117c23380c48eff430c35747398efe0c1a357cf6f1571148e00d85228d430a0c7b0452384120b940259108827b0b3c09e8125233504f6350813d0c7a1f448f342238b4e1e9209ec6a1027a148c37985710445148e16786db0a46087c019867d80ce3dca291c2cf0db6019c2eb80330b4e3dca111c6e10a1a1f4437987ef1bbd04f6350813d0d5e088c2ac863d05aa194c2a8871b00ce3bb426d8f5f0a461f148b9840710e216440b8867d0b011abe09e85590d421f449358223827a0b5438d82cf0d421b6c03387390442209c3b78e5d04461bf40b883f50d15175638d87050afa1a2a09ec2cf0db6019c09e8551024a13f492887b509661abc2438d0d117904f635087d1084a1a8409e831305aa1c6c16786db0e72160c11088270baa20723d2c5a51ee517563e48e5c827b0b5416786db00ce17dc3d286590cb60314189813d061617540b347a585aa1c6c35086db0e72088418987a50f5520e61b790f0906341740b048278e3602dc23090a2903b1c6c03380c508d216323f7d0390fa717a456d47d18b621f2a3e6cc2709be30723e5ca9309be2a423e4c90103411eae2fb81630eca059a3d2c067126204f4234846101891ce67e885d70d5a169472e847d018602dc8514727867626d2350c3b700ce2f7c10f8f728b071c6c38285830d15187e95c84ac8c0b1c6c1aa829f122517de38d8f5b08d224242c545b18bd2138c55d452189c6427228dc7050e061a32260d0d909610d262f490e085ab1b8495f82d50dc2146a16ac6e1257e0d242f285f70dc208ac56582d50e3e179403383170a0e1484260845d136229d45588ad7066e18ac2a3847f0b622b0426f90cc8b6329d429089b1066e1aec7e98bfe85ab1b841a485e515162b2c11585f70d76019c6f289b10c0a2b0416a812515ae29d42ae85b08c0b11e42f28de51362151426f833b219a2ac22fbc3490bca2b822d8c5011a822ac456b862b21310d2637092bf0dc20d2428dc3b504550d263708349257d099631782648693146c1a48adb062e2eec2608ca71bca2884370806704561c7c283845d196a157419b86a08b5f041c4be451ba57a2b1c1a48de515b61b8435d822b135a1c7c03383170a0e2aac31384c108ba2b4423f855d0a3629ba22ec54b0b22162c2b4845c89830cfc11085af06b90d2656386e10456379454289ad06922b442ae8a6f06761a821a4cadb00ce1bcc2a582d515760b3c1a4821f1ee6123c6c9434986260b3c23c84df0db60c1c185812d027a13042ac855b069214cc14e86b30bad0b563798507090623346ac82d50726048a2d7c6db051e0a444ac4521862e12ee2838cde8917060c73544258c7a479a0b2c13902c90d5e3178c72864f0b3c4be831310a60b7a155c61d15cd0a0619d92c084ab122c8b24239a082464a0d8c22b02de2dc40cb81b1187a31145d2823913de09546198d31163a18b424186f30aa20cdc4e68dd5254e313411991150f960d4c42089dd04c509562a0817304aa454c616425589d24a8c64e423993de308c12a8c330a961bcc2a283370e3a0b2c11c89cd1d6e37549539175182a2c7462682330b2e445430287cb0c7a0d4c3f782612162109212ac33705961af4366817308f645543e487cd106220742ca859704aa21ba0d8c16f036230f212acc491fce31320d8c19704560c740d8419782de30f40b78c4504561c6c11c8bd5174a0ccc35e8b710d9a065c26d828113de46e4619854b0402151412a42818e362e945ea833316e21b342a98201233243e46114201a21a44620cbc16f188a08e45ea8ba506661af45b8895112a6065c4f791b9040230cc12ad1d3184508e63158c148403151419986bd0d9a46e476e8fdb25ba1ecc88c81d303aa0a0c21988030f6e45d4746419784561c6c0b78bd5174a2dc42a98d55189a43e4622861f06660b2c35e8c23235630cc3798ef9163a30542a1889482df065c18682010456065c193816f0472298c12a8c3519020d5c16584db0d8e1aec14087bf10fa0bc417785db20961c340968213186e156431e9005077236cc8f742819f564a1212ac23914c6095414087270a8a3022140c2cb09b61b1c35d8281097630642a582ab0f7e21f44b482ef0bb6412c3868c170426307c2ac863d1b662032155c2ab250912ee19b86bb23720aae3158c0885030cdc35d84df09764a1414082aa8a271bcc2a589cc89770b2c36386bb0f7e21f417882ef0bb61c3431e85fd24ca1f3c79f86f885570cdc8c6928522aa18ac0b98c0c84ab0cdc35d8c1d0a8a137c613888322aa30443e786f90c5e386458b423989b61aec4f189eb1396438c4f482cb13c2410431585db13da461c70c8bea82df08043638197064e08ac3368ced10ba216c8c687bd04aa298c1658d7d066e479c70d82ef22aa44540b782ab186a08e41abc5b1183508e60f3843303861b1c35d8d971606187c11c87d10f4a16546018f3b097604c2155cced10ba463419b911522aa05cc0b582cb10b61ef436382ef1afa479c2198e1b0386156415583570a9635943b7853486af0cdc36386bb0cbe30646cb8b030b5e187c11c8563105a1eaa155c337183a264496082818de6152c30d89cc84ab33b442e89eb1396479c31e926513c62fac4dc9041219d)) (q (ReplayFast.packedGroup 6 0x81c1078fc489831304545477380ce170c67d859f110519f631d898889d302fc05982c08127024c0a3840a8983177c54344b195e6177c576446180ce3f62205cae10bbe2b721acc3590dc246f21acc5eb0bc62bba17ac3351461024e09e809305ea0e54033879518850bd609e859b0b86024c03383af0f29024e09e920b027a1b6c03380930dfa310c16780330f29024e09e859b0db6051c0338eb10b7e015417a80c3016e0b041fd82cf1bca1e541ba809306e235840b842f5827a3ac42cd85bf05ea379420542f580ce0edc02a91ed07462f0417a8f6d1a0906666c58772828f04f40338147033208340138326833304f431b814708c219f476b8cb90e36118c85e8199057a392c7c683590ef9118609e863712fa051a1acc39512d1066609e8637028e315c9439283040e044c4ee41478cfa04f431b8067033215449208221028e08140918dee8613048c92843058aa2111c2c641478cfa1c6c09e8637028e1a2c31e81990aa216342c8855909b63bb211cc5690b19088600c839f044225020a3c67d0dc204f40a684490c6e0664920855100ce051c11c83810b7e1acc2d08123096108e635d830f13462a3c48c8a328443490403385bf0d661ab435384c0828f118423486372482019c2cd8221018a0eec24084e9028d06ce11c85e3036509863f592f30c4628d20ccc199027a082c0cc813d0c6e08962e385c123ae1ad40298d3e833304f4904813d0612167c74a83810c6e2574370814d0cfa1c6c914802706b20dcc35d81990fda1a342248461061e19ac8ed80bf1da2061c3938260833304f4184859f1d2a0e04014863712ba19f438d86e1029a48a4112835906e61aec0cc8313060a3b448ef90bb0892156c393830f04c34c04130430f8d76178c52089af12322ab20ccc6e1027a0534484867d245218dc184830f0b3e3a541c083590e360a3c489871b027a18dc35d806706824a1c816810708c2388c25e89b9093e1bd40cc89a6861304f443a830924a616ec3da4309827a19f491488750612019c4808c5886b308e42f181b3135d0d1e23484610f350c3e3e585e309c22b22184c6370e361684112859d0d4e1ad4184830f06b20d1c3f643598e360d641478913857a477c23490ba9213050409e867d0e3618dc91189b50d2a1a2c65b86dd0c6e16fc3be8c59121221ac4898d1109b6252a4dac63708c20ef47f48d1a82330464963499189be317a33ec991027a26d433e49879ba6261a4eec06713b926d631b8067062627841078207136a3a541ca929293c30c4c2e082e3136927764718ceb0b7d27561cc90f49397195471847d18fa22ae24e3cb231f5126e625e87eb093e2cba112c22523d243aa4a4c3990a0225224dac067121204e46754991827a19f431b897d92f20e546c8896980ce1e52110c6db0cb608842eb495999da3ea442e8ee1165d21d631b8e9510ea170233ec67d12a71eec54b4277a11a09da4a8ca33134625dc54749138c6e1ad4489494b8e3a0d6450f91e69293490403385bf0d66168483d49098d6a24224a1c30d0a1909865478a9b153a098454a494180ce171c2e0839f19d524c60338ceb117a3a52489c5a1061e47a46e8868c92131a9c184490182723f623cac2071ee50c2618587950611220e2d0812290d7167c4a147bb8bc62b723cac7bb176d19f6370813d029a18dc86e8d9110d6102e02a859b0db6019c912924121e647b410f867d00563eec091840b0f2921ae36d813d0b360ee486e8d9100aa18dc033814110d6490424084ed1a0a2f048f69145039e0bd2435d22302790bd60a086db1a520bd418746e3918a490c1f5441f88f2433218bc54313ed0b561c2862f1a85098631083f32151091e0338260827b04f416a886b0446141c18b82470c7a227c20f86c308c629bc54283330e1a22143ec8604883f1b0c37086bb0bb628543718a71155a0cdc2a38ddc84c318e40be8694848f04f4111831705aa21ac2318ed70d1e186c3188639048e0a7c6ce826114de2b945738f4f147d098635d85db155a29c45438aed1482465c1998fdb04661f547a487ad083e0982435c13d067d1c9e4da8727066e0cf457f48618052007410846e38bb618ac55645d58a8e315218bc86106820c5c16a813d04460c4423191911106104422385d4867f456456d4317862e0cfc16a86e30682111444146979e2a10fc41d433f85aa21841a08067027a088c19f871d0d161a3c8169283250e1c1408e830d2456358c8ac86972536110c29a486185aa1b8e38e89e6844741843719061153104f611182d5027a0c5c033886108761a14672916e90c304f416a8317044621841a0886a919b058c0b38045203921ae033843722dd218616a813d24ca1b6c430422385aa04f418b886b0682220c32c8bef18ae4a0c2a4822291071c74033916c90d71b6c09e82d517de2186167831125064a64183483b890615340c680f50a6d209e15d8694903b1c74033902d25be03123bcceb50ca620ec93287788fdf14f42a18aa68fa3150c55447c9816645023d2c6310ca61a2a19fc341067e1e9209ed14d02791f164ad912c8eff1bcc24186b88b4b019c2eb86b30b4e1694091877e8f573acc6b0477f87c20f6c257467d9f76483a09ec13d05aa0ed43bf867d039e019c3d586590f891eae33e81cf0766019c3d58221044519f618982cf0db619f418347c58cb6) (q (ReplayFast.packedGroup 6 0xed435741b3861a2d0c0aa81b306b2188c19e830f01261aec2d88c7112ee08cc5ab45b1867a1aec425880703fa0c742d84623812629322d8c09305ce041c99283b514a10d8e489854512110d660498a2c86933e1c371430f8126293a0d9c09314b505560aa835902aa1b841b181550366268c1878a33067a2a3c2a38a9d0c460d2453e830f14661aec37c87cf14f23af4531434983662a740aa830f06921aec5198637063a17d40fe893f12a106ce0aa830f03661b841b1430f80ce088c105820525a2316435a859f1a7e014c089802a8367178c0aa81b3135e151c55641b38366178c0aa8093061e0c3418bca41155a2964543862f1b5506ce2f181550b6206cc18b8a048b63197c2f181550d76443c52089af155a0c3c2d883850c5e25ec91f8d4307da2b4c23c835b1591197e0aa87ba8b63290419e89ae8a23009c949430f87a60f34187448b827621aa1b1c14d044509de13b82748693088c0aac0930dc20d240aa920b036105561a4836301261b8403385b1036228843d885110aaa04a432c89e5242e136c8f182d91fb229f40aa848b0d8e13f44e6892f144914461a4880b069216c43d886bb1442144453e87b9225e29e432f8b091f6e2e8a548c5512089284e1038fba93cb019c8f09110939b40ac61746598aaa04a490b8e83243212b22d8c3630126196431b92410f6216c2311c6231626188458c46238c4618bc609480b9346151c547465986921386049816f8dc205ba1a4c349241619621a4c3490bd60d8c40584e1139a40ec56549cd869217ac509880b93ca273438f836321f20d242f5880b14270f4c1e686bb1562291448c89b09017273438f836321f20d2440c85eb1562202c4d885471f5127961a485eb0126297432f8a8b263e29d24e6c3490bd62b8232cc3490bd617a4574434986c60d2432c89cd01260d1431c8d171cc927361b185510c72019c698926517de27342348d2b02e221c45ff46598692482c3e9434986921ec41b186372482024c2d8c8bd077619648ef84370d1d0d261b189e5185227941b183490bd216c44a549e58f620d8c4f287d293db284c29f89f493cb17a42a886bb0dce41144d68aab158e2b4450a8b4322a121162a08c648f630c341b145b19f7a40bc4f24349a0760d22290c6c30e190d8e1b1920b0a422a4429089ed0bd62b02290c9ed06c6019c55e8aff162e14840fe85b10f62136c26f8845152a2a3c2a18b0e952b0edc61548458aa6081c7ec8ef1036a06bc4c580fb02c11ec653c8a21012628cc5258a8f0a8636aa2d8ca790126197c2d88a9b187516c64978a210d7634043f586f9144a21743d886c7162a211457e4521962e27b455e8aff14420d8c04991111d620e045828a950b62148458745b1925e1a742a18bc51626304c5af85b117352a561c08a211606136c08e8a94960b2884680892f160a2a6c34e4b1793da2af457f8a9f134615145874b1596de30ec7de4b0f8d762c2453c4aff957a27b457f8a97063a154c68e8e89051e0b0406f921295ff2af457f86bb03fa27b432f895095ff0c7457f8362960b2c6c5108c3b0d3a0cd45d14b039606150c63d8b2916e62f6c2d88ba896071a74581833306722c12581cb0f066a2e5a55ec5eb13da291453a8335157a150c5584abd93da024c2f5836314ba1b1c55e84e314492bfe888806705be0b9c0299200957b186c7dc8eb0901726c419e8a448a43150c29d84df09b63ac438085211016302a54dc6e11712402c5fc8b15054e448c81b4a959fda47cc2c74a219442312c3118b1a94fb024c5254a218c3a18a458c49fb8a8a150c4fd48bd9b22081c86e805500ce166c36c89e107720d1496586b9091a22f250ac33d067628c228ec2cb0a3927de784868a831b152c0c649eda4520d8a4f5c4e109c6320a4f2ca3f15ce259459f45b184664c7a1b1c36301261b842d848958e361a321b1c6e1045622542e4836313c927a637085e90361252e0498a5686c718e430482b70e3a252c1b149e39e1a175a2d8c5b102dd2256370809302de1aec2f489e315762b9c51f8a6f059622544f3c5431555279666080930dc205bc2d88b3f13c621a6199886893c7024c52585e914ad278603389b9876e47d2441c15b06c11f2e10f83068dfb013402881b486130ce41998a2e828f051c2ef927b15e5051e0a38cdb0c4231e20b2d1bb0ab5051e30e862718ed024e8a68092827b3eec1844093828e05941ac8093027a310c189850724561bf4319866112fa12c47c946fd82ca04f4621820f040e051c1ac806713ba009c7b9465f8cbe17ac519893f1539197e8778a4482cb04f416780670626310c103820f02ca1bf459e83792525059609e859b1886083c1038313012616fc32f850713ba0f7c08981648cbf04f42cd85bf07021b6c6218207059e019c1078fad1bca482c04989b9110617ac32f8a911466268c54a87cb0c520cf486349b998860c4c279814117be02ec0b34883827a166c2df83810db6310c10382cf00ce083c7d68de50626482c0a38a4513622b5c54f8ac10a8a0cf423d88831a863ee437890ae896312c43208bbe936b2af42ef8ac09313357c5df870c92fb25a42ef8abd09be2b224b4cac109be2b2a2b3c3611aee162a277c4ef06b6159c20249139546151c4d349098a862692480ca7b14fa366c53f48838bd6138c56048758c76472a3dac3990ee6) (ReplayFast.packedGroup 6 0x8241018fbb05b205fc37f809c8563019c18783af05ee47d2003c6390126019c003868f0d160ac4381822112b60c3c212c203062f3eec0bf430f824a0b9217bc39b0a0201a41f541f981a604640aa806703f2155409483db1c3d07e608c815508ce034c31c809303f20ac43428689076a001c1108523012a24ec2d289f70d524a42110c6b70d5638947e841f988ce18e413b81f303f2148c04a827b040648d42d286d90a36074435385a483a30f842eb8f09234505fe28084ad0a023f3409140d38442046431c815501a605fc5f78317067e193477c8ed7056241a43e1417f82aa118c0698119026f0c5c19f40d382aa0ecc1108155113e0554110811901a62fbc0bf8639026e0ac48c1830f023a255c212868a826f034c0aa85d50d1d034e08c920b0442055404982f702aa118c08c8221032209341e28093068a05fc06982b1076a460c1f186af07c239644248e0e81a704640aa8463049a04dc187846700ce031432d8093068a0f841da80d31ec104de110817f01260d1408c8203041208840aa8067026e0ebc31141378232080c104815508c6088416e90e70c9e1e7409b417f82320554033913f05a244241d7809123e904de0bf813703a10ae626f8b7c84430554110846702320ae432680b7016a1a3c33585d5861e1092110c11902aa088418bc0670f79088608c863902aa08841d980c108be019c18b84db067e1c6c80483e8862f04640aa82210766117c5f7881d0d861b9443287d9062e0a7c8cb892e862f193419f42218232055403387bd0baa1b0c08c815500ce1b8c110864d0a0e05f486185690ab20d8c0aa81190c723b5c31e864d053e118c386887d10fe221440b885f0fb233b43508a7f09be0c5a350c605232e209a110c33f0baa046437186af012604641268155068a08848f3863d01a70a7c336868f07c23c241f18fa31f361a840698e0e844326ac110833706762982413c33b133d1b8e18e860884431abc36186e510ca1f640aa822106aa215437145d58232055403385d50f7b083410589510cbf044c17245d582aa046431c83b5067e1446231871b21750d262338826862f226c5f34309859638ea0ffc1ff0ba90bae8528c8884430d544ec411982aa144443b82eb0c6e019c2aa926907320884359811919d50bae43b85110c6e0c240aa82eb08c61c6c76b8cb92176111c4c98d1085d721dc288863706121b0c0aa8067023a1f444a8912922620b9410389dd062e2c8c357848d02760bac541833314d90bae32f86af09b61aec3f591170f7e21f42ac899b10d60bac5fa43178a2221dc0aa806712a2024c18491310fa21b0c372885b1f861ef44ac8349062e266e386864b0b96499c53949598fa2271a4a8c6b505a20b4c49fc8e31d2924be53785db14e121de184851102aa227c19f4511861214440aa871b08c64644382841116963b5a2eac5d51405207654285db150d14462888155103a49a41cc86b32521144628883090e4e1b0c35d89f316461fac43e870d15ba192c56f486ba00a3fac74a451182aa207418e863700ce17d410782070a22277240ec309067d17de67e81c70b63358c170430982aa06cc44f8093036617dc81d85550612136c09491490b62490c059887702c116c645c8dcf22910c262fb81b302aa04a436185b10dca21943ec885b1f8621748c6870d103a18f41848355053e21aa489c12902160b84484c39b072647d22fbc1550366227c3e885f6917b0ed40aa481d8126298451e8b5b12ca2fda2fbc1b30bee227c0aa480b85be0b9c09391f48f773bc417246239de247d417045f78b62055459186e30612298419a8b0a85eb0c2417a8a608b6306cc0aa809300ce16c42fb8637076643746c8881d072a373c1038fd91de247422fbc09303660bdc0aa45b1816a02cc05b834d1d850bde38e9131063a2f3417b836109ee147a1a4c34906720ccc57c434996a60cd457d42eb8d761ee47e186c30bf242ac38641b38366055417584bf04c10bae1b181b284c331a455441ff8a8a150c4fa41b386921c9c0d9834905d6024c03388bd02aa0ecc93081ff0c7a196c2d880c50e36479c26d85f708ba15ea0ffc1b306920bac04988bd02aa0ecc86e8395080a0e0493086371dae27dc2bc870303fe14d4357826085d7024c45e81550c6e498484f8cb905d618f42d8c6af23cd0bae31b859b05d61a3a1a4c1b302aa364486e839d072a0c741a442618d763ea44ac8ced165e11ec23c885d193209845064349840e421a179c38b123106ce0d983490c4616c44d087bb1f52136c17989aa8f770ce44cd434982aa0d243dd8cb90e0a46423ddc349036628540aa880b024a2d0c3dd886b8a02146c34783db0965202e50a815516861b8e1878fa8869306cc39386e30366024c1a28727213e055440581250a0235041a490a11209202e14f8155076a1abc7d48ced10ca1f641aa8b0d17e51eee31e87b18d761b0c6ee46e382aa430c2ac8b43222d197e0498a5483670c740d946239382270a0d9c30d0e3a0d940d986e30cbe05540d985b11686188a32fc15503660c3c32f86e398da267a32fc1b30b622d0c7f745b1812626720d9c30d03660cf419b8a2e83672d0c0d981550d761fac42e85b10c4632e438291671a65188e23186bb0fd6217438e8067063a0ecc8168361039e459c1f443598d8e0d622d8c1b30d8e05541acca25061f)))) (q (q (ReplayFast.packedGroup 6 0xc744318cd0932738141e88f8293130d947b1836084db373c508826c930326f42a38b1e92fb2f9426f8be88e1726a429e89a68123047c048453789061c2c1b8853692f710ac446497180fa01e413c4963931637ca2d8c36b0b610836105820c92b7154c08e858f12b606ba260c125098125662a88125234a25624add243234d1f364f587cc8b4b082c7198e7905be0e541ce91f488cb119422e917289831694719820b098234fc90b839f23e925662a984fd117243fc41840918aa606d4048881509fa274445c470b89061c2c78a494b84160e6426049498de6152c779490180a23c6a085c10b120124ee1169114925347d416f432d8b360cb2085c10b04760e5c258492584f2407c13d4913872e47d2480d1d5025231040854809901209d245ec6611f250836719863b0b821ad489491f8822f38cc08b820c8983242c26089710d6a256a1b6c0c906d908e62a58238915313f47e542238446356a06dc0db198d226e064909688ff11fc42ac23b10a9224e11d89128cb308ec32c45a78b4e249243bc1c721411d8e2b6876290d7009c5c741118d76044228fc2fd0a3d206e6e286128f8f015c86d47c38852224a3d0c54712f50db601d836c8f3b188440d4697837a391a11bc1bd046d1a2691b88a88a3314fc28c45878e36161a2ead07f0f41010603b80408ba70b3c7e34485890a2d022d2ce33130113067198a888963478c40544858f8e2cb223fc23b23c1119e41d84050182358c34b435986ea0bd602983a8856339840aac39b0726048c7dd8e70828f12ac25984850245001e0a382f5000e01a618e8ed4800f05540a382f500d2001c158830598da267c19e8a2e85eb051c034800702aa0bd431d80672416082c26085c706760e7434485a485eb0bd4034408f8ba6023a0a3c0070dc24afc0aa8093028e0c1433d814700d2001c545833314e90c16034800713620cdc53a41478bca01a40aa8093028e19ec542833314dd051e2f289ad066e29ba093c127139e0cec5ca412786660cdc4ed4069812601a42ef812714b2024c0938155028e01a423383b5149e29346cd8a50828f051c2058154828f049c03485e51295049e093814712c601a20a3c147024e01a42f286bb0aa21b9c8228ae7158e2b4423f8aab0aba3f5a0a3c305028e049c03485e51576137c3e14305824e01a418285e513ce2aea182c1270d8e17520a3c305024f0d640aa814724be1c147cb8399222201a4233812700ce1a8442a82071f7612bc26d82610f390d6609387d102aa051c0348467024e0d62205c9490a0204943828d34828f001c2058127828e0554093813780ce0e6498a8e610ee6046c2428fd8824f1b1c03485df000e05540498067026e154c158812709622bb42608689231e2902344c205022e238c54444b18aa604740d7858f024e141c1da920b012e36249474137800e04dc2d289b5258221f425890108cf7047418e91311a7a1ef41da8047009a48f2158c11d063a44c469e8ed505a20b4c10789dd0e021c141b08365036a0a3c8804069800e2b840348a9100d2001c0aa86e10562193e1da92be8563001c15880690aa6055428383b5024e051c4da811d0b1e154c36180670d762ac42a191190402156438083e923f2082c50842b1800e1b0c3708137257e04dc0038147136a16942a286bb0c9e1ee47e18007131101a60aa8507000e024c03386e1056219ec08e85530b1e06bc6c4928f02c24afc03487bd227e1a2487a90d31f76080c6e746898562001c5658689158119ee1588155000e1b8495f8137024a1b9c7cc925108ee19ec2ac81550a0e3c241f4467b800e2ac432786bb1fae2b5a158c0930d8605542838067028e0ac408e85530cb206bc2c781271b1243fc33d920b012d19ee0038acb0cf626d2158c0070d76051c158813712fa16944da86e50a8a45e242ac129195e4b1c1078a129033073c6bd4689800e3d9c33dcd9b1561049e1ce86fd024e33ea158c00702aa0e643b98207041e019c7dd8e611436024c25784eb0562136c0a38a24895f0e642578cf70b3e048a0a3c007028e482c40c42ab88fe157433d41378b92001c0aa80930d761a2409b920b103221541da83630df21f3c48082ab149e2afc51b8ebd14cd0aae35d86f90f9e07dc7ff8a511f2229a209bc1370bca2aec4d682ab0a8a3ffc3e1c8bd158d04de0498155000e1a2442a81370f852156283831d1da221541da884490ab3b4418e8e89051e019c03487bd05c245ac03583af10a60b02422c16703f223d23e1c007084a172435d8a8b1ece1be40fb87cf15823e4453a468982aa0ed434447bd80ce2f82344c0070d121abc905881913e61e7635d87b30126217c75d8fbd14a11a861078c628d13258c0038ae08bab1754512464f800e2bca2eac0071ecd16964d885df135d16464f685471089148e38f859085730ae45bb45118a22269429f89a88a23151c2a08aa6826f27ec09b44678c3a2aba21dc337237110960498a5c860b001c95e42f79922137c65342d98d8a1b1c5bf42b18d8a1b1c5c041f982d203cc0b3413798b6151c50441198876199a069c5550252387c1cd8393084a4772003c00701a6046431c815503f204dc38d8ed7060a144209bc1550232001c09b41f982aa04640038463026d05fe1cc8c58800f055408c80d303f20ac4101820900ce24a408c81f900ce055406980070562) (ReplayFast.packedGroup 6 0xd0618e8f3c836706cc1e483d11c390c562aa83a086030474180408f861a023a17fc6530ed246dc75a42af88d609e2144c0070ffd095e8838364831b09e40d8408f831a023c38e831d04ad023e0c6808f063a0a24157831d008e0fec058822b0efa081c1b79292831b0bfc047831522d606347c686ab0ef2088a18ac2ff062a044c090831d011e18c430483410caa194c1e04341863201f478d817920d90bfe17f808f06823e34115434185fe0632191c6bf04c90c0e14b824285ff0c7419182ff011e1bc40b481f902ce0b6c1a08365100a0d74380830304564bc476a837303310d0617f808f1b720d04115432385fe023c2868e891b720c8c1a0c59d0c66257410d432385fe08aa18cc6130c2a01fc0bc42ff811e0c7c3c1886306321a9c38c831f136e0bfc4c489c71b7218d419142ff863e1c641b241b39f4a0f5c70a418d863e4bd43c1408f811e0c740c68289063a1c74710418d863a023c18a811305fe4a0c16f86ab05a23bfc35a92050d6e1c74304836507e245ec286876f031a088c5a18fd10c7a06cc5758acd13662bd453b8ab315b2165c75442ff811e0bfc18ac71d06030c741be836085ff0b6c0898051063a023c38e860925760d84159830110e6059c1f882ff062a32041a0858923b6111c1f4434190e632041a0871d233e148a1a0cc8100ce0d1a18ac30310e61d74111820712610bfe18182ff0b06175c35685a709350c0618083411b750c06047871d257614a418e860906c20c042b38341062a1a2c31b82228acf1a1c2c286f31a563aca1a0c08f063a182438e92bb06c214a418082db00a20d042b385838ede43c42e88eb30065159e2c1868b0b1a18dc221821100520eea1a0c6870b0a1dbc759430185760b6c02891711ba21524180834121ba070492990590046361a294c50d011e1c7418e88630632273c1b042579c420a220ccc051201e1ae486c859f042104667838e4104ae3c62047c199063a023c744876b01c61d94173408f83320abc08c89b50a1a0c7414482af0ed60fec00380b5016e03946708667011d0abe18e82b48333202408c831d055e14a40cc88bc8a530c7438f8e891da226f41478341058202c405b8f5b0ace152c2bd4199855e0c7440483f102322114294800719c206646264529a50e044c08c8845059e315c40489b50eba1b6c294820709350abe40481191ade2514294916b05a21aac358831d055e39e24a2c8091ade046410585289013046418e8809117b45ac35587831107001c57a48458232266a404c00710110aae19b82aa90670c7413c4809863a136c08c8809106628a46558c950a1a2c9c5a784791da20cf44e1837c90670c7438c88630f061aac81f888306ca0a3c4d248098232082c294820b063a0464284886318722674664430b863a4a1c1679299029e0c2a157c63b055e013c3d491a9038202d44044805863a3a247a9850d10890d3614792a906990466003811887e321141f8835c82330d3c08c47ff9ea2313a144c2890bef0b9c02285b980da02d405980e3069a3d4a24dc033202639721f8c167015e3f9215ac7191c420ad21bec2e10a3e057a1a9c05300aa0b9a15acf5502b20b9a13cc99307ae0f24700425f95660fcc56c41998bc22bc208cc199062a0ad408c8c2d13de313c61186cb0a8a187435f8d5f10fa4a145d241199da20c74744828f02320c5414f825f06a60df44ee84dd12ea283c32085f7022604848d48ceb18c2395413c808316650df618e8e891da2097c147811913b10d4e4cc89d109ba273212fced1063a3a241478119062a28ac6568c970bee11e426e85450d96041c0898121117a126c40287ff10660d4c89785b904be336208ccff702320fa215ac199062a3b4418e8e8909b60df415a8c2d13de308c32086cb08f217dc2a283f10e190ad60cc837d09b60c54768831d1d1225144e8859b1366136c18a8ed1063a3a2414f85f7020e04841b389dd0d7e09e44f28c6113822cca13cd1a9063a39e431d820b056a31ac34c827893cb11e430e8e5f19dd277630e8c8518ba1904365844f08e927464cc89d10bce288a4e8c5f70a8a041c4e885e7093632a43ff864121d9274623c89cd8bce32a24ccc5e71925251618e8e890e3e33743308ef7128a266482882e7041626224ccc12102b2053c8d48e071d4e395406881bb20d608f2389c23316610df626d83151da20c74744871f189e28ac4cc8cad192e17dc23c8545020e044c0908159093620143ff883306a63f0c89786cb139a16e466c825f0c7a492c4908ff70e2616342ae854b1979097e4cc8f0d063a3a2414f82b516a20df494181fd04be2f0a1becb51172225945e142b5863a39e431d820b056a0e8c1b887a918d60df22dcc38913a216e41648f2e939b313c66e86611c0e0f444e64315863a3a2438f8fc10a123d1c3b589bc83330c7418a8c3d199a143464086411f2606647d88f8e93b319047c949d18b2e35fa18ac31d062a400a4e6d19d1f090c5638c8315063a218c38c831d139a1aac1708883139f271c1e049cd8e320c7437449c7818644aa45eccdd1179270e083830d192a151467749c1889e0e1448c49b5936a30e24dec31d108a3b424dacc8b09ba32822fbc2e70bee441c451499ba06a1c6418e886320061e0c28486ab05c2220c1b2828f1992266c76a89a58582267e05b83c0933b179c2f08cce9337)) (q (ReplayFast.packedGroup 6 0x4c9451b45a9800e323c2e985a914ed060e2a7818312bd16a652f8ab315d62b345618af505960e2c2d44365812e373c3684361a262047418e8d3d05a60d941b0878d19cd1b460268cae8d431afc6d445f78bee1a8457446cf93560cdc53646af8666209a350c62712a91a1e566910b1585199e3338a170a7e27f2333c5470a82319a311c6a117c1107e2e9841e8c2b0adc31c801304163fe443a87a90b8d183e48492908bef18ac4aa45b9840e16e22ebc5d3144916c62d88a450c5e2ac2191ca47064626ca2eac70b0a82151455b451d8042147452345d38d5e2b8a20fcaeb159a2acc20f8ac28b7333ac49f451d95b226cc2a08ad915ea26cc5668a5f14ee147455945b78efa001a2c1c5831656189c5a845b18c52189c51a4389836a0e240d745858b0a277c19b8b988b531b4423c85970e5d0dd61ba85c4834715040d142b5856a3cd22d3c6bd166916262c4902719562e0c5998ebd1761119e2338df9107516365988c5d0106282a2c4cb7b192a2cc475e8bae8b0b0cec19989d28b0718bc3148c7e82470e5c091437586ea3b7a1c4c04f0711065e00386310dc217a40cb4567853e287a12cc2cb0d9a1af437c911904b21f3c2ac8477214e45520cbced7032d0c6608880071f16335c63a8c9319a62e345fe8b470c96150c36783391bb90a26144831916211436626864b18910c6614483188a07001c6028b5d06fa19043668fb286fb001c6028b5d162225945cc437386fa0dca265cdbb25861a2a1a6c0290699095e0958256894b0e7c489435f86be2eaa1c4c389036910862b28f328713025c059905686fb0cd419c8b988697030c1a54373960e0ccc588435f97ba2dd45958ebd18f90d5e64a8713175d0c2e3798e7a84df09bc1858cd8869b16a40d942c385220b0a1a3c60f04910d06366870d1ff621fa196c71b1bba446431e85590a36162a18cc33b13890c2e312862b18fd0aee9778274856b0ad46498385071231d215ac3870712317212ecf171cb23e6c12e84210b6e2c92159c93912050ac628184ad055f1c0c3754299a3123772146c5330a721c1483a90c508090a2619e833913bd09ce312917c84df189c3128c7484af3eec15841c18c620c620d9c6312242184208dc38b0f41023e04786290c4e1894592408f811e0d5c5a2408f8c5618b45944013863a004c047811b250602ee05d8bde8237004c08d80470b71046e2fb801380260c74047811d02360d020c6c80b040608243114015866a290c6434013863a023c00a810903661ac416f81c100260c740d98015011e04240c641c1841618241154013863a06cc35882df0de61bc400a871f04ae408c00941b38366005418e808f09e64a5a0d9c015063a3a240d982b7005a0aec15980150e3e0c74047836109e6059c1a3879b0ad60fa20d9c015063a3a2418e808f002a04240e081b304161c7c1378d6907420d840d8834d04f1070600a81b3063a0b7c0478109045639e4719835283670c7400a81998e3e262200ac31d034200520c6c6b105be1bc48f287570df6095c398872d0e9a06540498a29138a08cc4e940bd8de61bc4919401382e21d6c6b09171002502be459837280671c741b24021894a397c4e94015802a4a0c047922b011e00541678c57250e4a0c8b18bdf022607ac14c4015811e40d4010831d017a0054170888906a60abc8de4015802a02f4010830d08d6023c0c6805105b6354c08980331bce43f40578ceb11423fcc1be8d25051100ce18e808f0406394401984cb09ae059a0c6c31d05be222435a822b06a6170a05ec31d017a05a418e808f023713340af40bd802a008404780bd0b36046c02882db040e082c6f38254823702f4186808f22220edc92940bd861a06c41d0802108d620ca057d0fd10c20ef200ac02108d60c7405780bd002a46f205ec31d015e0b84173830d0042023c05e820f13c102f623583a1031902be010831d04563b540168021061a02bc09080bd04560b6c089846b011e33ac8de88a106f902f618e82df11121ad48fa822b06de170a057c30d004211ac18e808f0226048405782db017a01f4058802d04ee1c041b240bda2ca3f740d884c306f902be09082df05a202bc949807d00f209cc01640af876e023a00ac2b50029008604790350e3a0c740478567056e0aec0579283250e315c16786dd017a070401086dd25064a5c7778bd706150086010821121ba174a05ec6dd059e12046a4811b201e066410880bd0c6e0cb42ce846d217502be38e831d06c202bc0608d7b0acd02be2b382b7005a0aec159831d018a02bc0d9835f05cd06ce18e808b0ace0acc15d82b7005a0314186850d0e3a023c0e781c70b064bdc2ab8e6d0cfe06c41d081b30996130c0908113051a278c1114583a59e0ddc2c190170ba90d4e1a992008b0741cc75a8d528a1b159c15d831d011e4094286846d23d610d418685570b624bda2b3c71d180114a669f820b0d6a4b42291d25305c90a361468e248a1b340c23543f186de405a1becd15036706cc1ec83cd07a6384a1b9c6f10b460952180c6310d290956785825500550ad6570844f1551023e180831d056a0c74180808f06e63a243b591c686e7023c4a1811d063a0c0494382e705c21dac169835d11ea058a180c08f06e61c64180437386e6023c4a1871f06010dce1a0808e862b0c541d092fb1a1a04a46ec914f0959) (q (ReplayFast.packedGroup 6 0x5e404d82d90c36159c37284db0b8a16a417b812503b516a626d861b0dea39942d445c596fe2e2c26f8e6516f1159e30d885d10b621948c68fc30fb21c3c2e2908517761c6c2b345c596fe2e2c2ae8949170d159e30d86f510b621947e187d90e1a159c1aa45a98f9a118c76b86050c7a39f2123c033000e1bc40bc85890c4e186c5fd82471cca2fca123c03302f216243138bfb02de2fa44ed861b17ca25f459d91e7070a2fcc31e8ed7179d05be0038247188616240bc85a902de2a4450c45a982f216240ff816f806605e42c4812702dd091e12383298b1205e456d42479886186c37081790136091c327822a848f0ca438d8d950446118c76b87630caa091a04dc06701350ca619485a3076a0dd2194d2bf0652088a2d2c03302f216245424221844224922c6c38b0939162662185890d5e00cc2c489a1066e29822c4c0070b1217942ed85e915622ab454783591551162631585e50bb617a401980070a6e05e421285888a6f151c2c644258be610942c685a50632230446185368b4b235c46a853686331b1c51284db0d761fac3ea831906a916364d889af13460d644d54425884a292c52c835914a916260038587903a2a2c53c8359150514de35d8edd1fb6074c0ea87b1222e0a0c2198dda8a3b26042a18545137514362a6853688cf18cc23343298e360ca211cc71f047113fe45884fe83a346bc0e845039bca19ea179c6bf05e513be24484ee89bb1afc4c744a581b223aa249c3690f85122e2cd848a891f118c7b844678186328a019c03302f21b8418e83ff0c124afa232c0070c6a1aec1d98513084a17dc4d88a7508762b5a20fc31d1d110ffe0098d3d22d604843de43b3856e1932019d28300650df651f85e514890d7e51f85db14810cb614191a0858f03941634033805a1b8469e811d00650ca6231854b25d909b6136858e828b051449b4103819e040a110c04b04410bd624084ed20f50b962ce86330c2e272c84042c981861cea160cde708ca0b020c5c18b04790ad61b88d24849704ec36f42218576281c05a824a83ef0c742d241998d6a167c2d087ba832f1c6c985415b921633aa04dc6e10065023e9788006806700cc0bc808f00260c140ad82e502de176c0cb809b076a296204dc6bb0df21f3c0fb86c3013637720cbc3b5125d05be35d86f90f9e07dc3618a6f14ae26b404d92dc82b70c341b1408f811e14ec8228362811f1b0c39386bb05ca377437c863d03ee1f3c047809b14aa292452b8a2d032e36a452e409b896a0b2c17782f10b9617f2047ca6f125e17a41da816e806700cc04d808f02b600841b38199083d06ce2a5853282b70d9c0108fb5022246246ee863d22321564350846705ea0d9c0108fb5056a056a047c09b0066023c16486b70366199c37390d483673ed48c48021024a49440d986bd198906ce37c911917721f3c2ac8cb323820caa04dc08f05a60b4435a809b0026238c2e1409b806606cc1b3808f0d6a371c04d8951068a1ad41b3809b0c6e171446283291b22462401086f9109637743e7880704420d7c1be85890a19088635a86370b8a0b44164822086531afc2c68d188443008437c8ddd0f9e18f48408259045a39341948bb882b72b345618aa109ba1a1a04dc34500420afc745815b1b5e3f6c04d8503180d06ce04786b50d6e12942e287051e71066618e80131d123b440cc808b9032430a019c25d044234f4090808f05a21c2c00981790d6a1ef418e8013000e4afc38e81b31aaa10041ff80330aae022c8168463039e1042110c08f02f2097419686b505ca001c3938375075e0ecc1b180070d861aec16986b50d621adc88c8ddd0ab218f47e8822103e602fc3098da5030e1c14299437585fe08aa1acc6310ca63b5a196c2e5000e1c9c36192bd103a0cb429d8dd513e50cb695e86bb1f5217e426d833f06330a7c19642e59e7e28fc3178aaa84bb05e404786b7024a494412e87d30361097635b860e82f33e34003415b857e3a2c2c18daf1fb63924588817917b9023e32f808e8257070c760408f82560b94187808f22d609741b386a123123ed4088834506ce008414c91190c7a1564233815b05eb141c231858682b70e8415a8f7702b6055c1d081b1056a3e6c1ec8e0884bb0d141b380211b223e3415f8e8b0b0636bc37c87cf1fb60df2047c30f05ca04ac0908f0d06c645ac00381071f1a4b5404787690ca618c41a287270d860c646ca8ed705be10040ad82f504ba175a18cc00705fe023e35d8727011e1ecc40186c3144a1aec4b486d10bca36a45424259a102349412180c31c6105e604189de82571b7c1ba82e5025605e41ac916b16861c9c18c85a9000e152c1b3825886b30b9436f8375025605e40908493091e0d6212ccaf114ee096452f446786ce1c9c20f435985be1b7c379835902b6055c4eb822284bb174c12e4179a2d61b7c1ba82e5068a3e34003851d245e04843ab412b8de604ac3bf817908cd147615f86611d1633747b244938de23c121bac37505ca1b7c18792bf02421474378817909250dd617286df024a0dd428ec0070a390dd6378837489271ae42498f5d1bf206ca11fc23f10350dd6319859d06e91d5e6758fac8e9b18d4057437f8e060dfa398c63719711cbe2768d368e5b1ddc80384d88e2726cc5598083148d1a865238ac315ee1a84546470b8226048401546d19472) (ReplayFast.packedGroup 6 0x18943dc45258e620532291c71503491436049825487e705c43d590d703410b96172877c85270fcc149422584160892263cdaf25b512466aa92330e0d11563098404822f004c08b8614888324ec840437586ea0532204c1fd0ee5100e5748a6f0126295c2ef8ae510d2137c2718ac7076a2a621bfd13511010df61b484151b42457404341058d661ad408243298896272217dc67108a90b863c390b30f12300c07890c902f612d42878570809b013490242bd9a4605c4158c01306890a367f88d2482b704940ad82b0815f3e343be80550c66081c4dc80ae84cf1424190902084971b5427c86ec843b166c36990f320c6030c1dd41eb841605e20c2c6d31dfd05b62a98dd482b71adc81f412386fa2a12066c07f0c6e048c80680cd0812100c3be8f8d018602dc060844105ca0ca434782670e3a0af2066c637201a048c0ad868f0882182c20285c10ca607ac0b680cd0c6e4034091815b0d1e182c22084050ca601fc31b85c11d2a01543f687150e0637ac6e5853309a61b7a0b6c6370246056c347860b0b8201fc8068794819b048c0ad868f0c6e403430585c1019a01fc3ca40cd898e048c0ad87ed0e061c54066814d0d1e18dc8068441080a194c379860b0b823a5429782310dbe257475184ed10190336091815b0d1e18dc8068441080a194c3f687150de6182c2e08e950a5e08c436f84b5098e3a8c78085f30e0601fc33683c5049603ac14592c9030a03ec10e80c7041642d403584f7051a0bec0668e111e62396c0b68f4c819b033417042fb9d3a37ec3d3890e85c3378c71381c3121d03360668e631bd23aac01b897a819b01640e18131121e300c7068df708560332146ce591ec23ab47cf8f4b1f4201c413f81c31139092e31b8fd90b81056e31b900d02b636e4379824b0a4e19fc84084050e0e1c7410591de82b718dc03f92050b8e0a341cf815a851b048c31b92050c161a2c38e900d1f1a10142d086b50b8e092c29784c71d46148c7c680b70b8e0e7436087a9124a477a125c637051a1704125828d8c6e4034359859d22360dfc146424b824612443418637201a110420287a51d362574379867f0a4a3a5402a807f0a1a00946e5895104961c2c922424b81e60b8417d83210495143603f8fd8892318dc8068e951b72048c03f868b0b1e4204381871d018602dc21f850d0a662574248867d0579163e202859d2279131e09186370e361a2c220860b1d2a065c71841fb8c6e065a091c1230c6e16a40fd41238c6e07ec3be8371086a1bc42ce8f8d1c620d0c24181231e2a405c118c6b9201e040481841fba0ea43dc5a641238efa3e3402a843500fe0dc42ce858f03f648340a88123098e372a0fdc71b105e27e2091c4350efa38c431b859d0b520d0c6a0877d0c6e16742d483430de208c42c8877d00fe167431b861303f6048a2d4c3db0ef9163e3be82310de2163c2c8c6811cd9163e05f8f8d0b3a18dc309820b1b6d121e3c99072883703640ec845908a6077419d862708360a8c7ed43898aaa35047e488b9090e0e2210ccaf515e2097c841404d84323c6c026805112ae163a10cc2190b2201f40f691e50efa238c87481831fc508660f68db904321a3a2d2ce4f007a1a2a2c8c58f0e0616440a686fd1e35164638a858f83da090c6dc91e50cae1c8a233c6bf1d21086e10d84671b6d162635f90be8b0f0d140b84567823e163a29bc11f2599033606690948a0710a4206885089f700d4030925701a23baa255c0bf01660b12232ce4d08091096059836a873702d467f42b38566265a0a2d05100a2081c0a28c9a86fb28fc1538ae886472b0c5788a4724062bd2142d1c305090b56559832315850a165508ab315862b34523847905a9079e0f382850fd10dd61cc913a828b1acc356859f0dba47b40a2802a860b1b74182413d8aa213f409e8fbb072e12aa1afd09f23be15ea1a3c6f10c6646d210cc2190c1a0d1c8fe41eb83d6261a1acc013076a3bba19fc9b3066e29da136d21b04d90ca6318821d0d150c662858012860b0b5c92442ff906a163216cc99118a508fe31a90f51fc2434c1cd86b3047e3eea14cc0bf018219aa136c4fb21ea047c81d839b04d90986111825d8b460bfa12bd03b12b1095609382550e3a0d8212ac013024e1b842d68503257d076e38f836082df1f6c5d941278b5a049c55481270c5617942ed85e903b61b3c0b741db824e026c0ed820304120c343708013000e1bc42f2806704ae33b442e84bd0dc64afc56085a30f7a126412a8aca84af001c370833f0ba61ef43a641db860a004c186812704c218ac3708fa9067e0ed42e94127824e001c2f285db0bd22ac454783591559049e31581270bca176c2f4816f000e1b840ed85a306ea0d64545833b1361076e40e833b135d05be00385870a6e1092093c09b03fa004c2f284650bca176c09389b10d760df4132829f083d049e00380130e3e1aec23183b30f4a0c041af89af053e099204dc1790b122aac2c48179024e026c56d4127806605e42c481268137001c049858902f2026c0ff86e70b21026e0bc858902de026c2d286e106520b6451284db0d763ffc033831904562aec12e829903b618f42d5825686333ea4378866d063218c42e243298d761fac43e87d516fe0c641aa90110ce6329a04dcc430135091e1f6822d0c2d026e313816f048e0ca42c480070de2))))) (q (q (q (ReplayFast.packedGroup 6 0x10a40f441f9813a37cc0178175123a1d243fe8741223a038479380010166107422685031da607e211ec1871ced0276000817501c23c9c06380b301ba3904773809d1e46107411e8191033e065473b8ebf030e351c0b7cf250a1e10a40b78f02847b037472080e11e4e0274791841d1dce05d4063844d0ea21d543c587fd08a602ac94f409d81c63c74000817501c23c9c05b8d8f06de0f7c8e683bb099e027433c893c83af052c74b41519a8e3afa081cebf01d34abc79240a98cf23c9a001c4db000215640ba80e11e4e23f42628f230006390406e80df1be63c7433286790e8e226441b8f25253617246d885ee800702dc00088fd1e4613140ba80e11e4e031c20e80a91e3a038c6f9800302063cb4074929b1e4a23fc4474103885a0bea074cf2301c23c9c20e800102ea031c6c7809d02a2248c79240a98002038479380811b1e02dc2628175053e19e405483e501d102a66c28e5d153e174434740038fee05d41bf40019e5600040018f2506ee02a472080df020502a6795800100063c941bb80a91be6038c081cf1d050609fc7968f011e3102a60018f2501520384793842b02ea031c6c78ee702061cfc3a2874910461e2c3fe84591fe2143c2b184b50c924a6c796809d0a5e49c40ca8ebe820705d4440400381c23c9c215817500061fdc3fa9135001244740818f1d01be038c1548e40820705d40708f271b1e0a0c13f8f211e5a3c640818e4108263b1c78381ed047a3c8c02a88811be6075c2d08ee6847b3c0c226850f0a2a064443b8ebe83af02dc058836f07be00ac1de90170b9a4712081c17501ba343c6f9400382ea038479380c708a6104c72080df116a3c72000c0e11e4e3cac21580011c82037406f8f1d00d637cc77380e11e4e05d406380570fee1fcc89a823700060182035c17501c222d4793400181c23c9c795842b02ea031c05b807100023a5c02c81c30fc61d843f9882d08a610742098f231e4a3fc42878563001712d425c87af1e510006773807101c23c9c795842b02ea02d40eb84b5047a1f6c11b80570002002c6f980e31e3a01ac792841302060fe4126825b04a617cc78382451e3101ae02b8df300d61dba11ec17501c23c9c063873f0fe6114c20e84131e463c943b783df255637ca0ebcf2b037a01c40708f27085605d4063823d0fc61edc3f9850f08a6104c0eb423d82ea038402b8df300d625344a784cd07d105d60708f2702ea0f4c79441f99cee07a60c38f2482eb0f140708f27016e02c46c783d7079237cc79180e301ba01241b787af11fa3c747208ee7077a12d426684c31e5619e40de8e9700b207a41418f2d0b9a483c0ba41e981c23c9c2158071018e1cdc3db84130a1e075e7f88f2482eb419c79040f9833e0ab492c40e782a63a5a070c0e101ca39046f9823d03d23cb40728df31dce038472080c701ce0f1407c83d91e52164473b81750317129c1b7925282eb0f4479140f9837a06ec2648f2b1d2e3ca41e792751e45039e0f48f2d01c23b9c07381bd037206ec7958f211d7e3a5c4e4855a81cf1d0488e80e51be63b9c0708e4101ce3c7405a80f91cee067c76c87a3113616a478340f982ea03e20c3c191032a3afc07a8ee882eb05d41bb8741223a07a479680e51be63b9c0708e4101ce3c740598f011e32226c0c881951d7e07e40c340f98e8244740728df301c239040738f1d1e4a03e41ed8f23082a18041c88ec7049a094c2d68f0712023c6207cc1e91e5a363c0c5802701ee03e4580418b9e4a1d143c58741223a03946f98ee701c239040738f1d01662a5c234818f1ed6360454f8ebf03220a9c0c4860106b63c24791417582ea3c940c585c482eb031c0738f1d01c2390477380e51be607a479684c90b2239dc1f0814f1d2e1d043c8873f21a200bc05b80b11b1e0ddc3b78d53202e12d4261809d026203dc00790d902ea3c1a0c5cee703d23cb426480c701c239040728df30b2239dc1f087450f161d0488e873f00ae02cc495818b03ae06440ca8d631d7d062e0738f1d1cee136c0728df31dce0384720835105420a8c0c58601153e105c20c8f231a9a11a42538c1a8b231d143c5819f03b113260de81bb1e563c8474b84c911a507a60f48f290b221716795857f098a1f222c8cee7037a038472080e51be610cc0738f1d0b223c8c02b8e29226a1992154c8811be507a62c88f2301ce3c7414180e51be6015c0708e41005e01c477380c7079e247439f81e91e5610cc0de87e283d3031c07380e501c2390477385911e4637cc01783cf123a07a43a0911d1e3a02d41548ebf032a226c04285a99e3209346db42a98e82447439f85911e46039c78e828301ca37cc02b80e11c8200bc0388ee7018e0aa43f18f2103763a5c07d85a9082a3c9429687428b53021c0c88dbe855310c43498f2483d31d1c39a8741223a44d478e82831be6015c7838ed91d8e07a412d8e77082a06440ca82a91e4a3afc0e980f51c523e9c2198f2a8b433b4c73b459181ce3c7414180e51be60384720802f00e23b9c063859111fa3cac21981bd0f8d164678483db016e0dbc80b8fe901ce3c74141863d01ca37cc0708e41005e01c4773859105f23a5c2d084311e4a4a3487b45a18376031c3e3459181ca37cc77384b501ce3c74141805701c2390403880c701663cac21981bd21361edc0c881950a1e1cb475f458f8d7a) (ReplayFast.packedGroup 6 0x1e3c22981211ae505be773816f1d2e0734221817589aa15e20b7cf2701b2031c1e281e901f205d475f80f503923e9c0b7818882eb07a40ba818f03f339040f7c001140d05d679381e901f2031c0ba8df301b20f143c487870f1e300c88e87fd08a6116c21684290cda3cb479283770cf23c7447281c9095613a475f824d219209c425a8e4111f2441c1ff41e983763c9c0c8929f0f0e44742268e4103520b8475f4175825a02b407ec05d02cd02b679380c7078a13dc0ac814f1dce37cc74b83dd1e46495c39f87db02ea3cac07e80ad1d7d05d692b87490ffa1d143c580d9085635cc4288121832203e207ec443131a072479280fd0ae502b692b873f00ce06ec02b80d9000201cc05682370fc63cac2168120815b495c3a487fd0e8a1e2c0dd8d8d015a106a090cf2d10e23c8207cc001083a03de5038e40818f3b9c06381591be603dc791812101f20f4460740f981ee3c8c0008a071c82107407c8f268243031c0ac8df301ee3c8c0c881211e4e05d42ba8e4082eb06440d48ebf0372056406c8df30e12495a0a8c27d05460b1478e41218002103a080d13522b503e60008415204a0e6c59c8f24818f3ca407c80f71e46031c6f983cf020206c409280f91e522f7c6404101824a03dc07c80c71e463ca46f983cf0fa236340908113002639e45fc84851e4236a49838a9f19d63a5207cc0f71e460004080815101f23c9c3b285710a1e37cc92b873f0fb63c0c792843f23e215e20a8c1010dc23ca407b8f23000212d46f687151ffa3c9c1e380c71be6204c92b41018dc20004795810102a21d946f941519e5212d407b8f23006a0f3c773881312390406794800102021dc438a83bf07821bac00e80c10dae01b47f2410181ee3c8c000876f1e4a04046f983cf2072143c860840f1e4d040607b8f2302961e6474b8f2709720f1c54940f9a41a073446640f780a6049468a40e1a0ba059a06ec4b509720eec2218f2a818f00043b2409d829637ca035c3e31be500e620e87e08017104c229400180d6390406e8df300ae037c78e80391e563b9c0de80e11e4e002c215800102ea031c0598d4f0e7e1d143a4878b0ffa36640ee884d1d7e0a8c43c406b80723cac77381bd01c23c9c2158175018e01ac22987f90f16076404e8e771dce002c0598191032a0542035c0e11e4e10740358f22813b038479380391e563b9c2158175018e00dc0cf80e91e4601ac8af808680d7002c0708f27016e104c7188f248017143c005806b1d7e027472080e3832a3b9a04ec03900021adc287806b0a661c1429c8ebf001606440588ee7032639dc02592d505b647d41688401044101ae000800b03221092005cee700d639040708f2700723cac215800102ea031c0de8f2101c63a5c0748f23013a00e479580b7001503a620e915f089901ae0708f2700723cac2158001018e3b9c0358f2101c706f428f84b5013b158c416878f03b101ae77380dd018e3a5c6b98789226a03a201cc00102ea0384063806b1dce03dc01c8f2301f237cc27d87450f160764035917303d23904773809d1d7e064c73b804b000200e479180f902ea03846f984fb0e7e1f6c79380b10a1e3c0c792837723e9027601c8f2302ea038407c8df309f61cfc3ed80e300023c9c059810103123e9c04e41e980723c8c0ba80e101f237cc27d873f0fb6038c77380011e4e02cc0ca81e91d7e3c94080818901fb143c78140f981c63b9c00080b301ba390407c80391e46038479380dd1c82038c000806b1dce03dc226874b046a3c8428f8cfd22e63a5c71e8ebe81c700e4791817501c23c9c0c880e3032200e4791800100d63b9c07b817501c2031c6f9870909f5038e07180dd1e3a390420e844d0eaa1ff46908f2d06523c8201cc0fd1be6037472080011dce02cc01c819101f306541b58ebe807303f46f980f906de00e207ccee7000201ac07b80fd1be6037472080e31e3a03e44df40f783763c8428f8e968073037472080010d561adc0588d8f007200dc7838e7701ee495207ec05d01fa23f40b341e9833e08f2099cfcf1d7d03f6000806b016603f4167814881f3000405a824d04b6094c7838f1903de090a04ec50f026501ae0708f27013a3c8c07c8df324ae1cfc86884d51d2e01ac79041339e063c9207cc09d1e4612d400080c7016603747208ee709aa3a5c0dd80f91cee04cc3a7875118061e2c8648d731d7e06441b5413381c23c9c2268191032a3c4c75f40e99be605d46a7409d9e42027400080b100920dbc8f69066813b3c840008df3013a3a5c17e9066813b3b9c0ba806b202a1d146a7406b9dce06ec25a8175018e04cc42382e9000a0d141a78003a0d62472000c0e11e4e000403580031b1e10b42148f2d1e4a133c2698d82800703a472080031e5202746f980e11e4e037c78e81e90cf222320f4c00500d612d4773809d1be600040ba80c709aa3a5c0dd890e80d701ac791809d1be603a472080e11e4e037c78e800102ea0dbc10a85c90cf2343c3a388370bda17bc790809304aa017a035c003013a37cc0748e411dce038479380df1e3a00040ba838109f61d143a4878b0ffa140c792806b015636041a78f2100be3cdc1f5876e81d33b9c04e8df3005e00040ba80e11e4e24743a087450e9244743c587fd031e3afc0fc8f2303d2104c07441e982ea038479380c701663b4c04384531cee)) (q (ReplayFast.packedGroup 6 0xc73b8497007e0fa422181cd000a154c0d7802f8af6143c2968e671e4900167738f231e52000c73b849702d2269c0018e770002067c2fd8e40800700140018e97005e3c8c0258f29029637cc1e78050800b00040028a071c821d143c580031d2e3b9c0c7855b1d7d000e089812d00063afc0df80531be60114773802f1e460014000806d07c63c9c07c80d9140e390401d819510ad014e02580fc80a30014035400380a2012c096800300020fa40b380450fc9014603d812d00b200bc791804b000a000422181c91f4e351c0628f250a1e09f403b8ee702ce06ec022806d07c63c9c21480d9229500d601a891c805f00bc254870500a60dbc02883a908c217d2035c88103f100be01780ab1be500be0178f2707b610dc02980030002363c8458e3f08dd00be0418e41005e01441b7804b1e52000c1ea88810e921ff403584131e4a01fc21e8ff120e602b4446866d019219c479640c98892000445a8f1d05220314063c239095502b6000842b085a3cac79685650ad219741e1406b80963ca41ea88810e921ff43a2878b01920014229842b08523cac7928fa700d63afa055c05300020f7c0364051800a000402880f6810f41746f9405181e63a5c07a8ebf06de01441ef83db1be63c9c071808680a303cc74b80f51d7e06fc075804b1e5203740988c030f1201aa025c0510156000c0ac8df30106390401780c900963c9c2bf8ee71e5602b4792842f06d210540638ebf01c204043f340e19e4a00141fb850f038e351a063c19506f902b600180510159012e02881591be6012c21584291e564b6479240ad89e61dba055c18b1e45020e0008005140d014628380028097001407c925722d22142002c191000a39040d48ee71d7e06e40288f2300963c9c06c81d90f1244d492b8df30106056479440838006001472080511e46012c7938ee703523afc0dc819101b207643c4913524ae37cc3c787fd09b60f1c1f480ab01063fc4229840d1e4902ae0288f2300963c9c0028e411dce06a475f81b9032203640ec8789226a495c6f987872166143c95981d6810710b4796844b1e41012e0288f23000a390477381a91d7e06e40c8804b1be6034404181d880970014720804b000600046c7843707c6025c77c846e80a30014720804b00060004056805080cb416c6f94051800201444568df280a300147208ee703523afc0dc81911e4e03640ec8789226a353c1b78f27078a0f5479484a724a500160c880511e4601946f98ee701563afc03d80c71e4e00141e283d506de3ca425883a6800b032444080050e8a3cac3c58b48818f0144791805300060004056c3db1e1210dc084908b029a11ba055c0810006154c80d409d9e4e37cc1ea84cd1e51021e0df802f01920f5c005888108261cfc3a48f25046a1ff4959850f1c62367c2138f2d0ce21162032c06500060144791800102b20fa41ef82f901c101960288f23000205641f3814b01c1014602880cb1dcd01460288f2900ca3a5c0ac81911be63b9c6b9808382021e22032c0e900a3014474b8065013a3afc1e788810e8a1e2c035c18f1dcd0196773807b007606440008065010e1d2c3a887db0f16076405581bd1e563c842218693212221c4792889111d9019620e84151e4e01ac792405189b6019425a803b0322020c04380510ea1020e096841d082a3c9c79288bf02cd019601d819100ca1d4422680871e4e10547928ff10a1e01ac75f81bf12cd01ae8398ff1086e064400180010d263cac7738e4d1c8a01ac2374065832201463c58d731dcd002e44080c904a1000e08e8001140e031c001806b1c82000c032843500163c8c06383c5024a0004056805101e216b40418897049a218478d82111e3207c41298f1d08e210d474c868508a9020e03f838b134e020c51b837710a503c621a800108e2121c56d40ad878a39040008f070b6a11c404d866d0be10196056806501d3053c794406580163c8c056814b1be600d406383c500ca03a47208001015a052c6f987450f1603c40e68f2b1dce49c40c88a0681e303a47208001140e000c056814b001610dc6f98f2303223b9c72281751e5503a603380ad0296002c0638df31e463c941b48003078a0db444080c9082a1cfc44b8e930fb609342d685b51e0e014478d8ee71e32065412989471d7e3c7479681c5124102b607480ad1e5103a600183e1018d02b600180c707c6136c0b3406580ca37ca005c00307b6031a001c0e91e46031c1ef8f271dce03640018f2b01d23c8c05680c7078a37cc08e81ef1c82220400281670e9207343fe81871e4a10a4005400581b222043a08745223a1e2c6d1818f0205000e0568f291e4e000c0c880051d2e052c6f98ee7037a1c82002c00303223c9c0568f29018e0f140e184b9024237cc07890d102623b9c0028e42824303a479183df018d000e0018ee681e30f1406a879e800702b40748f23018e000c1ef8166800706f479380d901d23c8c06383c50002052c6f9805701e2213433687a91c8201c4017888100061cfc1a78151046d03c606c88cf0fed03a60568f291e4e031c1e2816f1e5610ac77380e91d2e052c6f992571c8a1d240c887fd01f22142074c1bd01b210ac25c81210ac6143c0748ebf01e23704684877503221ff407c845281d303d40748189038f071c79040e9832206a40748e4082430364414882d0ff2) (q (ReplayFast.packedGroup 6 0xe479285ff0c7a000c73b8f291e46125c1e6867307c62a7c28d84b31cea3082007c05900ca001479483d901a2000c73b80311e56073c000805908720a5448e8741223a003c720819f010a004408c400f8e82422439f908f000639dc01881cf000210e414a8f1900723c9403c91f30d4a21c412681911e5a245c007810c80b300147948f2b00723c940018e7700023c9c0058e4100f221c479680591be600c401783d5123a2234791873f0cea013c8478f1d012e09a43c6824d1e323c1c0f2891680b300147938f2b0016390403f80d9000201e44388f2d039e00e4792844300b2031414a827d051e3c6478e80db0cea1fec249882b1e4619441b783df10d901fe7948003078a0f1c791806b85f2058a002c0051e55016601c80010896073c14a8890808709a478c400b800639dc0cf800a800b00e4792800111fa3c8c0218f27000a0f940178df2800b00040018043098a23f422183bb06f2016447d800480b3131422183bb003a000c000806d1d8a057a021c4430afe0f8423640399dce00e472080031cee067c035800a8077016402b8e9702a637ca01cc0390076131401d8ee70072000c73b807f1fe21dbc349850f07ca3afc7e78df280773b9c0358f2701b2000c73b8f2b085606f404f81d90322064c78f8ebf1be63c9c0218f2324ae1cfc04381c70075027e0218f2300721e243c29135010e495c6f983e50edd027678f8ef92485021e01c90d1098a031c795407f878a1dba035c09f0071010e01c80ad013a390201cc0030192390401b804300d63c8c1ef803880d7038c0c88ee7000639dc794807f1d7e03bc67a876700d501fe06780e11e4e03247208f2907da000c73b803701ce3b9c0de837701b207643c48c0324ee3a5c0e280fb010e01fc00080c501aa1012071c0c901c63902073c0c901ce3902070c0c91c820384073c19101c503867f8852f019239043498f2b1e5203840c08f1f0d4a3b9c6f98e451e45038600080c91c822ce407080e39e3e00da070cff101923904349843500fe0a2c1bb8405006e03560219243005601442d540c981923b9a067c6931e55032601b80031cee00040cf800b07c60ddc21e8ff108de1194236409f887a00041f0876f09e611b2043c43d1e4901260018e77038a04cc7734037800605a2008c00b00ca002c44088490e821d14844878b00223c741268055006e422c2dd83db06de10dc8f78fe8806f000434282c3069e027c7734011849a01540018e77006e094c78c8f1b03da16f42dd810d0606092407590770c21002e0018e77001603b474b80ef1d7e0204683855a801700440018e77006e002c04380491be646b444040498092004201cc3711db63fc2005c0390022000c73b80371e4e3ca47928413001637cc024c0011159002e1ea800a80733c9c06780031cee00dc01c8df300923c9483e8da280930274008403980223b9c0a98e9703763c9c0018e770092032479284131d99004679380031cee00dc7918575089a37cc3a7876700220f1c01c40119e4e3c8c226874f0ece15d46f980031cee00dc00880399e5204340018e7701da039a008c44d0e9e1d9c067849719ea004401c4049800639dc01b83e5098a13347958e97018e03b43b6911d211211340878f23092a012468a409d813a03261ee876e818f000c73b84b5099a4bac74b40ad80021ea403f8371031a373a04ec3dd06e212d40018e77010e4b642668f2b1d2e070c0d590150e8a22046f980491d3d021e1e28001013a02b4043409d878a0004795809d20ba031a04ec3c506e210f480b8d530ede000c0008d8f1fe241cc113850f0a4e168c118809d1e4e4b9c2368d911cae0e8204ec4b5000639dc224842b013a04ac74b409d878a000c266809d1a5e01241d140c79be602b41e28d5306e210f43b784050b463fc478a8d6507421c144ae40ad878a1dbc00092d91e520f547938fe30a5a48748f540ab9d2e020c0dd80031cee02ac79184151d9902ae25a8f088107000c73b80ed033e00dc127925880d7000c73b80ef03721dec0bd850f1fe1014614e8f2080971fb43b59204800b000400288ad000a0dbc79380031cee37cc01880d500960eec060842707ae32ec028405388260e8c0278e4080973c9c6f980d5000639dc0188001078a0f7403090210e8a1d24033878b0ffa012c0288427085a06740628f2d0cba196c00382911e3a19e457b405180ce000422c88b50ce23c744998f2c80970fa40018e77039a072474b8ee71d7e064c6b940059e4e000c73b8f23000a012c0db80511be6495c06a87450f16014c2158f2b03923b9c6798ebe80a73c9c6f992570e921ff40178f2501aa0f2c22c88b50cda3c740638ff080a306dc7918f27000639dc1f2876f1e4a01dc214840d1dce054c06c8ecd1d2e390402c8f1f032235cc84d87870f1e00243fe88f108ae17cc321866d24963cb201dc0010796495c06a802f0e923c943fe807f2536116401d9072809700147918f271dce01440258df280a30f943b780e71e463c9c792840d085201dc06c80031cee000402c81bb1d9a390403c8f1f032235cc84d87870f1e09f400487fd018a23c422b84450c863cb2025c02f1e4a141c3b7402fa4ae45a42814005800639dc791803f1e4e3ca424b83c7000a3a5c0768ee707d206ec2218e3903263afc0e4802e807719c432e8f2c800b3c8c7938f29078e) (ReplayFast.packedGroup 6 0x237c6758fe915662bd431088df076242ec38180110d1e05f40a1856f200a156410c40118d06208413a400f82f24c44559800b02fe2b0c2a186bf240a3e3457a8d9115e2164c00788df067a06644d9400f8c962acc3108ce9046629da005c1791f1a4c44926800b15ea2bdc5598a47076a2bc400785c70e0a3e5c561801104be239c4208a77066a1622008c1792622003c2e387010b86167c7c684ef15c5003e98881791f1a2bd457b83b515e218fc2cc800b148e2acc0338381073a0e641ca8ac30d7e004400f89b30f420fb4007401f891205e47c68af510d6153c675896b178205ac52f830914ed0046559854307022bd457b863f0b322b6400f825f08f61e74040871311ce05ac41f8803093a041c0d6400ba62205e47c68e7325a218ec1c0839d0732166c578800b0022083415d401fa49a2bd457b8ab304be18fc1d5860280230204926822d15ea2bdc5598ac312e6150c42187f108460fb412f800f86b62b8a005c63b040a3e34492400580ce0014005800f073a0e540ab8d2c801f0014005815719f5002e00283df0a2e170a002d311000a023c46f4005800a0eb47ec4009863a0022002c3df000a011c004c027003e0094949400589ee04ec246800909b20f8c1d8877d004e00941da80472622002c31b8e9521761ad4381871d0e363e5c16e80070fa234fc002914503060a24191400b84160ed43be8661091a007c012931105ba12bc0038cdd063a0afc7458f751ed239fc24b8ac280131df498886a712de3a542df87050c760b7492181b5063a07f40038e8b05a9001605c81c9020a00aa001c0b505224ba2000cee7000a002479380d9001639040088f23000200bc3d48191001e156401c8f25000639dc1b78053092a155442c81af0e863a5c87d803112c500be004800b1c82003c017805712c500be00280091e4e036401c8f25085e06f403b802f21360644004800b1c82004479180010f5100be004800b1c820044791804f001e01e4000827d005e3a5c01a8f2d050600ec78e403586de32dc22290f10db217343cd84d11b9500be13e8009000a3c9c06c81bd000200bc78e80370cda00ec796803518061e248e781dc806b000c73b80111e46003c01a403b8012002c72080111e46013c1438042806f000c73b80ed00223c8c00480051e4e036401c8f25085e06f422b87f70ff2300c3c59259025e49dc0ee84b505d23ca41a787af06963c82017c0031cee0044791800f000a002479380d900723c9421781bd00ee0cb4796802f08ae1fdc6018035a4b212d441c402f801202a2008c00f0012002c7208f2700723c940178962801f00140048f2701b200e4792842f000639dc1e2800f1e4600fc1b4840d005e114c6f987f707ca1f7c9378f28801f0f14004800b1c8200140de80031cee00041ef8df300b20142004c00907c200dc0078f2300723c94002842f037a01dc01a8e41007600446f980570202440a01dc0d112c500d60048037001e3c8c01c8f25000a10bc0de8077000639dc0658415007600d2008c00900723c944c58e4102a602aa004c0391e4a003c7918005000639dc79480411d7e002428787430109002601c8f2500ee003c7918005085e06f401b8f29002237cc1f18f29000639dc01c8f25000a003c79180411d7e01dc21781bd006e00446f983690002363c042805d0d2e209400483f7086e1054024405d838a156401c8d8f096a362421b847d07820de46c9816521c90126207846f013a3902020c0ef0326145467a8ecf20f100de0008037096a01046f983e31c6d010613e800500ca01241e280031cee00041f084371e5249dc0338e9700820312024c00f1e460f4402e8037096a09f40018005000210dc23e8023018a057c020c0391e4a071493e8048806f02840078f2300d63a5c0208df300c200dc26683d1152501860018e77001e3c8c01f83c500c21d1440883e109ca3ca2020c3e300d63a5c03f8f1d04fa000c73b804101de3afc03d81c50e4901060358e9700fe3c743b58f07014e02840078f23000a06f401c8f25000639dc000807d1e320a1c0f28f211e5a01040bb878b00f601e471581d880fb01ac74b807f1e3a09f403e8f2103961c9203fc00104fe0a0c7908f191e5a01f40bb406b800639dc92c80651be6020c6858e4080cb40543a280a1001e456c791400f8006003c82d815e801f003c82d8df307b23ca42668f08801f003c00281bd000639dc03280518062247489b8f6a801f000c73b8191033e1a94720400580723c940018e771e560014794800f08523c9c03f806b1be600c448e873f21a2014479183db05f20dbc74b80dd24b10146795800500723c9400784311e5a01fc79480031cee01ac6f98031123a1d043ee84270002125c1b4838f082a0fbc7208fcf00f23afc0e48051018901ae795800500723c9400784291e4e01fc79480031cee0f8c0358f23092e02140e684d5045e11f480080271cd2308c0498148810b000c0b1407f9e52000c1e2806b079a3c8a007c00f1e4101660c887a8806b4b948d8401180ae0f3c068906f0069003e002800302d2000c73b80051e52003c79184971e5600e4792800100223cb422588711c8201ec20a819b01de3afa008c0031cee003c791803f1e56073c000805908720a5478c800500723c94143801107ea01ec03c8ebf035a228c7208887082a219a008cf1d1e32)))) (q (q (ReplayFast.packedGroup 6 0x31449680cf01262452038c0c510ba024c06281eb231a1eb40388935000629b2038c0c502f207f403880cf11c101c6039807100ea0cd41978263059618bc4834077915e032442e80c504aa463403b8915125a033e0398075066101de06281eb10ba20f403b80750c0e23440398135018a095406888f7019e23bc03b807310ba205c43788e91ad223ca068c0c504aa21743d6807100ea18a406881fd04c6231c19e888b068e230a068c0330189033e28988f28193024c06240c7800e0316461826711b902e603980751aad02b625b85cb042d02ae05585ad13d102ae06280ab017209540568bd8818b001c0628126815709540558a7f0173049c05c8007018b03140548126818b08ec11f40c19f6e1e5c93340b9815602e416c8aa51d76217425e87d10d76299419987eb0b663a3455140b98bca176c05c80ad815a2ae205ccab50c561f4400386e10d760e2c53483330df21a743e782b9191a3edc6658c9e815b1b1424c84df19e102ae1da9158815304a4280838881430b3c94183112532415203cc5e50069013e049812680570494276809f1a6e4a9481d8d41090245340158e57009e01e40c480a106960dbc1d280550136241450e40a1813e34dc240802b009e01e468692fb06de0e94050817d045501e6060813f07e21362027cd411a6e395c04f9019009e0734418404f9cae35048a1402b824a01e404f872f254a3434027836f0055029e04f8012814313b4240801d0c3e0bd43828fde813f12049489045013e0e4c2408dfd0e0a12a44b891dc813f13ac04f813b022a0f7c0b0409f80ce0e4c2408dfd1fe9018e38e8062813b068482f806c8133184c6b38616810f123416b83050342249a042c71f083e3b4414782c081070ccc43d4059946a0a9c53d40578d7a2ef2029c55102aa051a023c20304f5002e86e83dd001500d657088d9006a014c02b8a8b1362016457b86bb024e2ba40bc81eb03fa081c1078a45027a2b0402382651561016602c8a748103150c2c6407f86ca026203ecde504ad01ee29e923080d7155429b40658e063002030cde512b5017610785b880b3016456b8053136205cc2a083210212454c565405980a626c43738ac10a8a1afc01a8a8b00ae0cec1338af7024e2ba40bc820b148a011c2d88fda80af3f040498af680a7379402b85070aa6014c6ba8af711b2001c8e3811d103e06bc37e816322c20b4c16884211b11015e0298d7515ee016402b8acb09e63cf202bc0531aea2bdc01780571582379452e90b710ba12f48138ab080b3262c0178de514ba015c56090b710ba12f427185531562150c1c2849f020e06d202bc05300ae22a44c5856680af224c029cde514ba154c01a811d064206bc57b816b00ae148482980530f7e21746768059059629d202cc4db0ab218f4366902905e2084c09684b90b962b2c7298aee80a704740d7816b14ba014c54540579516297443e8053a31a3c3c53a4035806a141c00940359bea26c4186831d15823a2435f829f156200d457b809b03fa099452281eb15d209541c5835916762b2a01ac0130a0e236438f831d1d123b44147845d15ae0c3456089b1206a3f045658a5d0aba077c53a403189f23df2017c02f04ce2a5a017c0351542024c550802f03fa05e40d8402f954213845508a8f0d7607ac2ce86331466024c2db8a4b070201244d1814d002629e455081eb14660ce4319859d02f2298c01784db0cb200c201bc2610455002e31b90dd006e0e5c005401f803e0122028c63706e901264bb82470f41011e12685b1054e29741268e8b054a0a8455885430d8e235446b83390d76119c65887b11f5206f421984e3094a426c1798403003e2462021c2050a523e3411040418d7e3f6a01fc719063235b201dc321238d00e6190815a806f0874758403192ba086a00bc3990b6d00461818258800718dc0cb800309fa142401884f3002218dc00b800722ee053411282890509005e0088012800718dc001801d002e006c107870b1c161702001c0110c6e1c6c001858b0aa200dc68a85be806f004438d86370b3e166c2d24035800e2a82008d0c30007000c03386370e36004401a80310c6e1c6c06080370072482c85d40398062101c0e78171006a4a0401c4037806a00c431b871b0d1a482c14c4035800645cc01a835f00ce18dc38d868d0d2a111c438857d092100d601b800300ce45cc438871b0cdd00468b9875f2011000e31b871b0062101c03380030ad642ec31b80110d5a1602008c46900ce00d42788463029a026401884070c6e17041fd83f30b01000e2b5856d0c6e1c6c2cd86d9002227e432d80030d19004636c90dd0b3636442b686370e36402434a80df00220ed49108e572482128a01ac56b0ada18dc38d817d006a11a434a403589e215ac2b6817d0a4a18dc38d80c504ee00d414b857d0d2100e62be871b1d1e427a01bc0130c6e3b5a01ac491052a09da018ca27006218dc38d869508d216742df87311baa154c2a585510f52352c1d18875069900c6018859d0c6e16fc01a8ed703f6367a01ac0310c6e16742df86f10e3635ac1a140318b3a18dc30b8db91f1900be67691e710ba18f48c68440803f0e042db4011a1ba36442cd83f307be416c025400f8e2a37b2005d22712f100161da800b000a06840338144801713dc988817900163e3462c8d910c6e0e740078a47240a) (q (ReplayFast.packedGroup 6 0x2b482985590fa214ec43484db0b1502de339873c815b1b1c43e887f110a46343e087d9132a0302053c2cb0bbe1bdc363870d23160d0443e87971fa9026e37b807722aa46343ea8673232d021e3e78f1080871c740214025804a3a9202ac1291c0637647e48389062a24243e240438c720c2a00fc01d003d00ee1678c5725060c442a490b8807304ec26b904c803f001c00f802f0bd600e401a401f800e1b8401b4017802e007c54040178026005c01d801f0a0a35bc540403b803e2fb48928016803f005c00f8055159d007e1a78087002e007c1a283210076026c568800b018a082c0218f588137029c00b80350bb2179c569809b005d029e00f8017014e1aac6b840a79dfe005a026c5e1005d005e00b8ad9003e001c05680a7049a013456840a7816e02b40538ad0816f02b456c8007002e007c0268b36815b005c56c8087000e18c4378801f1a4e02aa00bcad9015a2a0401a80b70d7607ac51d8da9002e1fbc55b40b7806a2b642f28ad0815b02b456c808704a902b60568ad115b2029c2ce86330b6e05e40098395013200441208db6815b001c56c40a783d62b6204ac12909fa0e22026c59d0099021e6f2801e8083113c01740178bd6005c017401f812a007c8928095003e026c0208ad10d7a02b4053801f012a021c54085d515a628ec05b862d0e2a37347ed8ad5159e0a7c2318300815b006400f40a780822b4405380ad006a176456940b78d7a00d41398ad2815b007c04a80b7015a0c847ce40b7863e1822056c01f015a00642ab40ad8c7236b46a88ff10b0d029e00f80950137369c567401f803e2b6204ac01f15b20c8401780950bce00d429180ac812b01045684043814e2b5a020c0410c76082c0214041803e2b6404d8095224a00d454080a7013613fc05b808701762c8431480408177029c04d80870c4e010627f8041156d02de4f88c510a8e27fa04dc095013600d204ec3451b5d026e00980a7012a007401785b1154e294c22786cd08ea18f4320828d15a9025600f800b15b1007e28880870126049c00f8ad1135200d404e8094803f026c0fe80b70d76024c00381270c622b444d48a3b154e167400f40b7812607ac0938ad0812b07ac51d817903fa1aec1328aa6810f26a419b8a6a80cb0adc0324053816e0ba400381270dc202f419d8087053e014c6d880c9012a02ec1304095997e168c3298eb504ba1a3c28d81f3076a074404a405385d2001c09380b7010e0a7c06380530c621a3438d8ada80a70ba40038127016e021c05e833b02462b6c01a867300a6479a063c2e9000e049c05b80bd0ab2021c14f833b0dc218f48f380c70193048c56d80538dc208ac95f84db00ce0ba4093809b076a080c02982f703fe0272063c6530446123c65f408785d202f419d86c706aa3a14740863d0fae217c7de82e9017a049c3708087019218c406382231dae32fa063c2e9018e0972064c6e1257e08ac1da80c8810f1f6419d86bb010e2aaa064cacb19860bdc2ae86e71969031e17481270c623b5c56d40bd824e26b205bc5c90dc24afc17480b7000e18c42e482e9024e1b8411189ad1dae18f419d85e3005e172436386e11d020a7c95f80bb8c6232e205bc12715b501d603a801c814b0ce40098a8c813b19cc33b87b0812b0bac6624039803a097401c40878c4e311a026c04d05c901be102820b0a5217042cf870a8073000c4a9400b807e36b438a82ed00161bbc01c4047868a0334874400b80161dc200dc2770d32006c04a804680ab1c5c19081a4809718dc2e080030ed60b1c025400d801a447a01ec00d0ec100a6006872a804731f45958233175500760178013003a0dbc7ab8029004600f41899065260e1c2c0af403d80460074014836f1eae0b3c18981410272068424d805505c5008e00e802306de3d5c167801306260504849919d05921f2a014c36f1eae0b3c009806f03ea33e439c402386de008c1b78f5700260b248324023877a0eec10f8bde803b00f41bd801d059e008c0148377010e05c4743802706f220041e080b700de4b0c1898278810f00f41bd8379003a009c0118029059e004c189809d1d0e200416483c0807b0c4c05d80871eae00f423e80bd0342029416785cf1bc2228446640879eae00f423e80bd034202940099307010e0b3c85c84d1018e436416f40c780262e1205ec0e500dd02ee7ab827900de02dc1de83bb017a029405d8a00814b0b3c69c80a5060d02f605b905f017902160428012818b0afc71a8d450172031415a8e78818b082c31d91c705ce081411040b9817224a41019292817308246e140af8696078a042c507010900e61e092c31b76132c06180b71df9006601c81251ab9002600c8008815b177456940a7a26628ea052c4d1124d028e943906680ef1b347df4075929627543da891f1206229c978897f12c20acc71640738d7e1ca2015c0a7005501be1fd826a801b031404988ab001a01cc03a806f018a1b0c8df863d00ee1f540639197053e19cc48d89110c622252006c07300ea01bc06286c3237e01dc3df80c70be6003405280a324ce02b439e40779156463405c806e80e318743f5406f915e031428688c700de00d400188c280df22bc062807100ee024c37285df11960314003825500de004c46380af002e22ec26f88b680ef1b0c0624071915e217403b80710192143406240c9a31a) (ReplayFast.packedGroup 6 0xc74006c00d006a014c00a80c900ba0cec35f803d0be60054031800d00720a0437c87bf10fa1f3c021801d00c60cec7ed80b701de36f408783af064d010e6d4809300b236f436680c0807b023c0298093110600e400a86bf00c6040403880730b1221f43e78841007a19046af869b019a1c4434f86cb07da156419580bb14fd00f600a806311060404038887d0c82357c34d80cd0e221a7c36583ed0ab244140b5810301da01da00acde50126017402c8015003f023c2a18052802b0d14006812f0072005408e8039003e0834088401f8666444c70b401581de0afc263400d8126010c6f28043003a003401e81110c7200e403181010fd61f5400a809b232e0a7c65c80c6802b003401e8111002a010c080803900c60aac02580e51572007c070404b855605cc42588070f02007401e8007049a11ec2d781a300f602040d38cef01960e34044874f101e038a021c00d007a00540218101022200e4003824d0096031421d804e809711ec02c8063059610ec366809b01ce213c2cb80d68087003405e8ef9113e0af201ec6390085005600680bd01d21c6c07b8eb6801b00e402e805300c2023c35f833900e6150c3e7800d025e024c00a8de500b1005619c87eb10fa404400a8ebd222a18f40b58883045a257c71781c0801b014c35f803900ba018419c808f0a861fac43e80ad0cda0434064809301064b6c05e81d503a60a840018007071613743d08429001a00f441487fd174e00740848059096a412c21d8562807300e4047862f00c10126003862b011d00e601c808e808702dc03740398c5618840988006806f3e1c6da402b822e2b6a00cc4ed013e006401c8007011e010c8a680590d9a00dc441802b00c2029435e904901924bcc48c887d0e1e112402480bc8057006401580398096019c092872f0b760e5c1cf89830dfe00e404f80190902013408786d9240d012e09289830e0a13b404f85c10916250201cc1250e5e13b41cf86372482049472b809f1a5e1c0c07d81350b76012c09b86d9077200e48bf81148073027c0928637248234bc38181350dfe12048a684d90ea600e209bc1251a5e1c0c04f86372482169209ac6371b22169204fc40b076a00642759049013e04d418680fc826b04d40fe8067228e2424187413589d6412400c8007021e165404f80eb090204d41c09290826b018c2d341338d7e014a098cd3b110504be2a980bc825b004c08392870a0e107c768831d1af6072c0b1407981f601e2095c04701f612b2026c04d0069049e1e2845081c70f14071402f879600ba091c3d7005d04861e7802e82330f5401741178bce00ba08ac50f0aed044e2879056802f14d400b41038a72005a07dc54d002d03de2a5801681db122400b40e98de6005a069c4110025015632c8054819b14fc14940518476034a005c00b00a101962a182fe80c7040c07686e701d1010e1c3802e8037004c00d888300ca39ba00dd2650e3a18e415b85f300361a5422f91db2501006e08b80070b2e0ecc932863d0036018c02183b5002e03dc07d85190199006e38e86390692499415b85f30035035e16586cd06661fac3dc911925b6020c3df912f0ac2157c06b82ef03ce3eda003c00715d5029600380a480eb001c03a4023800e008a087c00715e1043600387128213001c1424105800e0cfa081c0070ccd0406003858481fb001c14440fb800e128207cc0070b0503de0038cb281eb001c13740f3800e0d5a078c00706e50086003802081df001c74540ed800e0d9a075c0071f6903a600390d481cf001c45240e5800e25b2071c00709cd03860038c8481bf001c5d840dd800e329206dc007180d03660038c5c81ab001c59540d1800e3182067c00717b903360038c6e8193001c4d940c7800e2872062c00716f502f60038ae2816f001c46f40ad800e236a053c0071755026e00389de8127001c53b408f800e2aca045c007166501de0038acc80c3001c523405d800e2a3202cc00714bd014e0038ac2809f001c50540498ab20fa2023c483002d009e013805d10c100ce38f831d1da2107c0458988803f310c5f8922a80230d848988bad0df61c0c35b86ab0dfa0c92003c04f0d76007c0498033000e17cc4c28011150a2b6c52b80530aa6227c08e81af006a05ac02380d315762aac5378543066601dc339829a808f013c54286bb147e09b46d48abb01361fba008c033008e007c0018035026e141c003863303d6004451885df015a0ed44bc80610a3a0e040534011803e000c01a81370b6e18a40bc81fd000e167431981eb003e1aec1c0801106c61c9c3f587d500b201244d08faf06a9016635d8a7b00b23f6a023c179012600cc0038207041e07ac02785f3130a007c35d8a83147a02dc6d48047006900ce00f8009006605e4103808f11c616da019c31d0126007c02786bb11922b6c52b871f09763b4420f8507135a00cc555828f053e07f422e8265002e28fc15b85f7087629ba05dc16b25ee005a05bc53b062e1f42031cd1f00c502663188e4d013102ae0fe928280f314c400b404f80f2013c6f2800702da02aa008c3950b3a4bc431982071fb2060c0088098808f011c7c640a78d7636a405683b5014e07ac9318a36815b07ac52040a78d7636a40f58a3881371f4400385f30bbe484404d816b015a414c2ac81b30d6617cc053863d016e08b430987010bbe))) (q (ReplayFast.packedGroup 5 0x3f40318005000e01d406d8fdb1b5e344c02f807e801b003400482bf01de002c002800708160104008840904c9004601b8d12801b004407c8381001203bc00680348023001c0028009057e03bc03a809c801b002c00480fd00c600347ed80ce801b002c031800901fa0014003840b00820434486400b800a001c2058009016e15540058659021611fc42a80ef057e01f40ae85bd0eb20ff2003c007003e004c003c049002a003400386bd0012001400c802100c60404008904701a212fc00d4021800a01440064015801a001428081250255003605e80150e3600142a88009003a0af475b800d00c603c407580192312001c35e84fd0401005600a80050042004200ac0f50012005400386bd001a03c407780631fb500862aa811f00d6205427e8eaf01221a240e2852b02c2416c208401f803e0036002810b00320254094823b0aaa01545da81b500fe02cc3e4808d246e009439981131a1a41dc006401f8152001200dc00500320374280812522a204aa008c009020203d4008401580120172009c0eb001203f4008c005003201dc03180070d7a00148238047024a494405e400d808e01e2004c30d000b002400680130622004400d80150cda001404280bc802300340049287020e4a0c1678c570622006c0088021002a007c3368039000e4a6410885d903e20d64087808500761b6c0a583070342191c23b80530ba633ba004c059002a024c00d80110042007c00480070b1e44bc02b887d004e043c3669011222a357c31e822d1106168c30c83ed0222001c008801b00c2014c064811b011d0026013810f001a006c009802d0c460c7400482df075e3f62013c0150c8a1b24049801f003600e40308053066a1afc6ee4023817e410a008c00d00360c740088bad023a0d841078957012e1e34051835c80370034009801b03ee001a00dc0150bb2043c00d80b7001a0c741db80b88037003403b801b000e008c09680bc8047014c23c808f003e04cc00680390102201c425810503b602f200dc0690019005605e800d002600d400d8003002a02840194015806a0034009801b0066003401a801b00064a0c4308c571e364a1c81981f10132220c00a92990002016c0f0801308c6034c0558027000e0ea4011808b01be0344119838b1e81008e44180350006001c006812d08f2019423c80350006001c4418597022200340098463002a006c1d4911b01aa008c0538f411e861b2c7a2838d070610a409387f700520b3404386a2804f003400984630006006c072803d018a4a0c9438c57004e3c6c81980d303e202640798f4501b20ea488d8f41081a3d0a01ec00d0036004c1748032802b) (q (ReplayFast.packedGroup 4 0xac40028dff000e3fa47bd8119006100062e4800f000a0ac46ff8001000f4674961800d1eed000600782b1000e17241148001002a000c2e484451dca19a2007c00309ea000c2e48007001e21cc00984450cd1004e001800f1ade001c2e482290002002400c80030b92003c94d8d6f000e004c6c486631d963de47bf85150206005c35482ae8027004c00780070b9208a400085cb1d4e3e5425c8f92803302bc00ac5cb1f01004e0048ac4801f142c00140078006001c15891250689001e00180c3016a002400380051bfe003c7be84f9002611cc7bd802f0f5e3dda009c003030a0f02007c003000a02fc26d801302ce003c7c440078006142c66a8f7d002a001c05f800900463dfc56284b91d42362407f929b0205005612580028027030c05a8009000a11cc6ff81191ef500360178f7a800f000c06180bf001204540068f7f0496001a008cdff02463dea006c345007e000a005c31b003900266ba8002800f15745624005800a000c6ba800700121aac35a8eff0dd21c0417383fb01620d4c2df802b0069002681f8002800f000c125804502b201b4800899e800b0c84001c005000e13040038009000602f2004c061011e002c08680f900120afc077800b01fa018c00280070816004c020800d00223f6c04d401381f2002415f80ef0016) (ReplayFast.packedGroup 1 0x183210006002c004800500022b72002c00319aa001c15880030a46002423580050021001e00182b1000a37fc003800d1eee0484018400d8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36256 : (runProg 6 (evenMask 217) (s36256,get4 s36256 0) p36256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h48 h52 h63 h64 h76 h80 h84 h90 h93 h94 h99 h102 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36256 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z887 u20 20),(R Z5014 u48 48),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1914,Z5644,Z1914,Z1914⟩,⟨Z2738,(R Z6840 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨(R u7 Z1135 7),(R (R Z5119 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),(R Z5754 u48 48),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2912,(R Z7131 u28 28),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z430 65),Z4244,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,(R Z5223 u93 93),Z1385,Z1385⟩,⟨(R u76 Z2283 76),Z6020,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3201 126),(R Z7475 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z629,(R Z4652 u48 48),Z629,Z629⟩,⟨Z1712,Z5478,Z1712,Z1712⟩,⟨Z2488,(R Z6364 u28 28),Z2488,Z2488⟩,⟨Z3456,(R (R Z7740 u28 28) u31 31),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3742,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,Z5044,Z961,Z961⟩,⟨Z1943,Z5668,Z1943,Z1943⟩,⟨(R u62 Z2780 62),(R Z6892 u31 31),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4108,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1184,(R (R Z5136 u20 20) u84 84),Z1184,Z1184⟩,⟨Z2164,(R Z5798 u48 48),Z2164,Z2164⟩,⟨(R u57 Z2947 57),(R (R Z7248 u28 28) u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4372 u93 93),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5260 u102 102),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2323,Z6092,Z2323,Z2323⟩,⟨(R Z3315 u127 127),(R (R Z7588 u28 28) u31 31),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z664,(R (R Z4908 u20 20) u84 84),Z664,Z664⟩,⟨(R Z1759 u102 102),(R Z5526 u93 93),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2542 121),(R Z6460 u31 31),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3517,(R Z7791 u31 31),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3806,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1062,(R (R Z5068 u20 20) u84 84),Z1062,Z1062⟩,⟨(R u71 Z2019 71),Z5694,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 Z2827 63),(R Z6961 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4161 u20 20) u48 48) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1231 u84 84),(R (R Z5154 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2212,(R Z5839 u48 48),Z2212,Z2212⟩,⟨Z3018,Z7326,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z529 76),Z4440,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1585,(R Z5296 u48 48),Z1585,Z1585⟩,⟨(R u62 Z2358 62),(R Z6196 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3352,(R Z7644 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z720 7),Z4931,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5581 u93 93),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6552 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3575⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3861,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1100,(R (R (R Z5102 u20 20) u84 84) u93 93),Z1100,Z1100⟩,⟨Z2064,(R Z5723 u102 102),Z2064,Z2064⟩,⟨(R Z2872 u127 127),Z7024,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4195,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z5175 u20 20) u48 48) u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2250,Z5869,Z2250,Z2250⟩,⟨Z3071,Z7385,Z3071,Z3071⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4548 u102 102),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5444,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u63 Z2417 63),Z6284,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3390,(R Z7701 u31 31),Z3390,Z3390⟩⟩,⟨⟨Z811,(R Z4991 u102 102),Z811,Z811⟩,⟨(R u99 Z1849 99),Z5609,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u52 Z2672 52),Z6708,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3718,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z907 90),Z5018,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1922 u102 102),(R Z5653 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2744 u61 61),(R Z6848 u31 31),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z270,Z3914,Z270,Z270⟩,⟨(R u7 Z1148 7),(R (R Z5123 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2121 121),(R Z5768 u48 48),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2924,(R Z7141 u31 31),Z2924,Z2924⟩⟩,⟨⟨Z447,(R Z4328 u102 102),Z447,Z447⟩,⟨Z1390,Z5235,Z1390,Z1390⟩,⟨(R u76 Z2287 76),Z6040,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3228 63),Z7495,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z647,(R Z4668 u48 48),Z647,Z647⟩,⟨Z1726,(R Z5492 u48 48),Z1726,Z1726⟩,⟨(R Z2502 u80 80),Z6404,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3471,(R Z7755 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z968 u67 67) u84 84),Z5052,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1981 7),Z5676,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2787 62),Z6911,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4124 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1203 u20 20),(R (R (R (R Z5141 u20 20) u48 48) u84 84) u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2180,Z5805,Z2180,Z2180⟩,⟨(R u121 Z2956 121),(R Z7259 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4392 u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5265 u102 102),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2332,(R Z6112 u80 80),Z2332,Z2332⟩,⟨Z3320,(R Z7593 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z683,(R (R Z4913 u20 20) u84 84),Z683,Z683⟩,⟨(R Z1763 u102 102),(R (R Z5539 u93 93) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2550 121),Z6484,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3524,Z7834,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1074 u93 93),(R (R Z5089 u20 20) u84 84),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2030,Z5700,Z2030,Z2030⟩,⟨(R u63 Z2834 63),(R Z6983 u31 31),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4168 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R (R Z5160 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2222,(R Z5847 u48 48),Z2222,Z2222⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7347,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z545 u67 67),(R Z4469 u102 102),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5303,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2370 u48 48),Z6224,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3359,(R Z7655 u31 31),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z746 71),(R Z4966 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u52 Z1830 52),Z5589,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2613,(R Z6580 u31 31),Z2613,Z2613⟩,Z3593⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3868,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1105,(R (R (R Z5106 u20 20) u84 84) u93 93),Z1105,Z1105⟩,⟨Z2076,(R (R Z5732 u48 48) u102 102),Z2076,Z2076⟩,⟨(R Z2876 u127 127),(R Z7059 u31 31),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z386 u80 80),Z4215,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1341,(R (R Z5180 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2269,Z5964,Z2269,Z2269⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7417 u80 80),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4576,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u1 Z1666 1),Z5448,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2431,(R Z6304 u80 80),Z2431,Z2431⟩,⟨Z3417,Z7711,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z825 1),(R Z4995 u48 48),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1862,Z5619,Z1862,Z1862⟩,⟨(R u52 Z2680 52),(R Z6755 u31 31),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),(R Z5029 u48 48),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1927,(R Z5657 u102 102),Z1927,Z1927⟩,⟨Z2766,(R Z6853 u31 31),Z2766,Z2766⟩⟩,⟨⟨Z290,Z4064,Z290,Z290⟩,⟨(R u71 Z1165 71),(R (R Z5128 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z5776,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2928,Z7182,Z2928,Z2928⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4343 u48 48),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u90 Z1421 90),Z5245,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2304,Z6056,Z2304,Z2304⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7522 u28 28) u31 31),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z652,Z4696,Z652,Z652⟩,⟨Z1735,Z5506,Z1735,Z1735⟩,⟨(R Z2506 u80 80),(R Z6416 u31 31),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3489,(R Z7762 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1028,(R (R Z5060 u20 20) u84 84),Z1028,Z1028⟩,⟨(R u7 Z1993 7),Z5681,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2800 126),(R Z6923 u31 31),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4140 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1212,(R (R (R Z5145 u20 20) u84 84) u102 102),Z1212,Z1212⟩,⟨(R Z2187 u122 122),(R Z5820 u48 48),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2960 121),Z7278,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4404 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5275,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2342,Z6148,Z2342,Z2342⟩,⟨Z3324,(R Z7602 u31 31),Z3324,Z3324⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4918 u20 20) u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u99 Z1796 99),(R Z5557 u93 93),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u52 Z2563 52),(R Z6500 u31 31),(R u52 Z2563 52),(R u52 Z2563 52)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1078,(R (R Z5093 u20 20) u84 84),Z1078,Z1078⟩,⟨(R Z2051 u48 48),(R Z5709 u102 102),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z2848,(R Z6995 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4175 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5166 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u99 Z2230 99),Z5854,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u57 Z3034 57),(R Z7357 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z580 76),Z4505,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1620,Z5310,Z1620,Z1620⟩,⟨(R u126 Z2386 126),Z6244,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3376,Z7673,Z3376,Z3376⟩⟩,⟨⟨(R Z754 u80 80),(R Z4975 u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u52 Z1834 52),Z5593,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u99 Z2656 99),(R Z6600 u31 31),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3876,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R (R (R Z5110 u20 20) u84 84) u93 93),Z1118,Z1118⟩,⟨(R Z2080 u102 102),(R Z5739 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u52 Z2884 52),(R (R Z7073 u31 31) u80 80),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u1 Z398 1),Z4224,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5185 u20 20) u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2274,Z5980,Z2274,Z2274⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R (R Z7444 u28 28) u31 31) u80 80),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z606,Z4600,Z606,Z606⟩,⟨(R u65 Z1692 65),Z5452,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2448 u127 127),(R Z6325 u80 80),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3427,Z7723,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z847 65),(R Z5004 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1876,Z5630,Z1876,Z1876⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6800,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z941 u20 20),(R Z5036 u48 48),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1934,Z5664,Z1934,Z1934⟩,⟨Z2771,Z6871,Z2771,Z2771⟩⟩,⟨⟨(R Z297 u102 102),Z4084,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1172 71),(R (R Z5132 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2157,Z5792,Z2157,Z2157⟩,⟨(R u57 Z2935 57),Z7221,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z473,Z4356,Z473,Z473⟩,⟨Z1427,Z5254,Z1427,Z1427⟩,⟨(R Z2316 u61 61),(R Z6065 u31 31),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3303 126),(R Z7568 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z657,Z4724,Z657,Z657⟩,⟨Z1752,(R Z5519 u93 93),Z1752,Z1752⟩,⟨(R u57 Z2518 57),Z6436,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,(R Z7771 u31 31),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R (R Z5064 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u71 Z2012 71),(R Z5689 u48 48),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2813 126),(R (R Z6937 u31 31) u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4152 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1224,(R (R (R Z5150 u20 20) u48 48) u84 84),Z1224,Z1224⟩,⟨Z2196,Z5829,Z2196,Z2196⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7301 u80 80),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4416 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 Z1515 62),Z5288,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2347,Z6180,Z2347,Z2347⟩,⟨Z3333,Z7622,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z707 7),Z4925,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 Z1808 99),(R (R Z5570 u48 48) u93 93),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2585,Z6524,Z2585,Z2585⟩,Z3548⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1086,(R (R Z5097 u20 20) u84 84),Z1086,Z1086⟩,⟨(R Z2055 u48 48),(R Z5713 u102 102),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2857,(R Z7005 u31 31),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4180 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1316 90),(R (R Z5170 u20 20) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2238,Z5860,Z2238,Z2238⟩,⟨(R u121 Z3058 121),(R Z7369 u31 31),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4528 u48 48) u102 102),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1637,Z5431,Z1637,Z1637⟩,⟨Z2401,(R Z6260 u31 31),Z2401,Z2401⟩,⟨Z3384,(R (R Z7688 u28 28) u31 31),Z3384,Z3384⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z4984 u48 48),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u52 Z1838 52),(R (R Z5601 u48 48) u102 102),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2667 52),Z6672,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5115 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2086 57),(R Z5744 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u52 Z2897 52),Z7101,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u65 Z422 65),Z4232,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,(R Z5208 u93 93),Z1373,Z1373⟩,⟨(R u76 Z2278 76),(R Z5996 u31 31),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7455 u31 31) u80 80),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z620,Z4628,Z620,Z620⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5467,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2452 u127 127),(R Z6348 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3443,(R (R Z7735 u28 28) u31 31),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z854 65),(R Z5008 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1894,(R Z5636 u48 48),Z1894,Z1894⟩,⟨Z2726,Z6823,Z2726,Z2726⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z895 90),Z5015,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1919 u102 102),Z5647,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2740 u61 61),(R Z6842 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z267,Z3885,Z267,Z267⟩,⟨(R u7 Z1139 7),(R (R (R Z5120 u20 20) u48 48) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),Z5755,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2913,(R Z7132 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R u65 Z431 65),Z4248,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,(R Z5225 u93 93),Z1386,Z1386⟩,⟨(R u76 Z2284 76),Z6028,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3202 126),(R Z7476 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z632,(R Z4656 u48 48),Z632,Z632⟩,⟨Z1720,Z5479,Z1720,Z1720⟩,⟨Z2491,(R Z6368 u31 31),Z2491,Z2491⟩,⟨Z3458,(R Z7743 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3750,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z964 u67 67) u84 84),Z5045,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1949,Z5670,Z1949,Z1949⟩,⟨(R u62 Z2781 62),Z6895,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4112,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1191,(R (R (R Z5138 u20 20) u84 84) u102 102),Z1191,Z1191⟩,⟨Z2171,(R Z5799 u48 48),Z2171,Z2171⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7251 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4380 u93 93) u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1439 76),(R (R Z5261 u48 48) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2325,Z6100,Z2325,Z2325⟩,⟨Z3317,(R Z7589 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z675,(R (R Z4909 u20 20) u84 84),Z675,Z675⟩,⟨(R Z1760 u102 102),(R Z5529 u93 93),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2544 121),Z6469,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3519,(R Z7793 u31 31),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3808,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1070 u93 93),(R (R Z5069 u20 20) u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5695,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2829,Z6965,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4163 u20 20) u48 48) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1232,(R (R Z5155 u20 20) u84 84),Z1232,Z1232⟩,⟨(R u99 Z2217 99),(R Z5840 u48 48),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7333 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z532,(R Z4444 u48 48),Z532,Z532⟩,⟨(R Z1600 u93 93),Z5299,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 Z2365 62),(R Z6200 u31 31),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3353,(R Z7646 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),Z4933,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5584 u93 93),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6560 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3579⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3863,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1101,(R (R (R Z5103 u20 20) u84 84) u93 93),Z1101,Z1101⟩,⟨Z2073,(R (R Z5725 u48 48) u102 102),Z2073,Z2073⟩,⟨(R Z2873 u127 127),(R Z7044 u31 31),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4196,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R (R Z5176 u20 20) u48 48) u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2256,Z5886,Z2256,Z2256⟩,⟨(R u52 Z3079 52),Z7387,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4564 u48 48),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5445,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2423 u48 48),Z6292,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3412,(R Z7702 u31 31),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z814 1),Z4992,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1851 99),(R Z5610 u48 48),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u52 Z2674 52),(R Z6722 u31 31),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3719,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u90 Z908 90),Z5019,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1923,(R Z5654 u102 102),Z1923,Z1923⟩,⟨Z2757,(R Z6850 u31 31),Z2757,Z2757⟩⟩,⟨⟨Z271,(R (R Z4051 u20 20) u84 84),Z271,Z271⟩,⟨(R u71 Z1158 71),(R (R Z5124 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),(R Z5770 u48 48),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2925 u116 116),Z7158,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z458,Z4332,Z458,Z458⟩,⟨Z1391,(R Z5240 u48 48),Z1391,Z1391⟩,⟨(R u76 Z2288 76),(R Z6044 u80 80),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7502 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z649 u93 93),Z4679,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1729,Z5496,Z1729,Z1729⟩,⟨(R Z2503 u80 80),Z6408,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3472,(R Z7756 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3756,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z969 u67 67),Z5054,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1986 7),Z5677,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2789 62),Z6919,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4135 u20 20) u84 84) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1205 u20 20),(R (R (R Z5142 u20 20) u84 84) u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2183 u122 122),Z5812,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2957 121),(R Z7260 u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4396 u48 48) u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5266 u102 102),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2334,Z6120,Z2334,Z2334⟩,⟨Z3321,(R Z7594 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z696,(R (R (R Z4914 u20 20) u48 48) u84 84),Z696,Z696⟩,⟨(R Z1764 u102 102),(R (R Z5540 u93 93) u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z2551 121),Z6492,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3525,Z7836,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u93 93),(R (R Z5090 u20 20) u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2031,Z5702,Z2031,Z2031⟩,⟨(R u63 Z2836 63),Z6986,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4171 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R (R Z5162 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u99 Z2223 99),(R Z5848 u48 48),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7353 u28 28) u31 31),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4471 u102 102),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1604 u127 127),Z5304,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2377 126),Z6232,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3372,(R Z7656 u31 31),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z748 71),(R Z4967 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,Z5590,Z1831,Z1831⟩,⟨(R u52 Z2620 52),(R Z6584 u31 31),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3594⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3873,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1108,(R (R (R Z5107 u20 20) u84 84) u93 93),Z1108,Z1108⟩,⟨(R Z2077 u102 102),(R (R Z5734 u48 48) u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R Z2877 u127 127),Z7062,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z387,Z4216,Z387,Z387⟩,⟨Z1355,(R (R Z5181 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2270,Z5968,Z2270,Z2270⟩,⟨(R Z3120 u122 122),(R Z7418 u80 80),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z599,Z4580,Z599,Z599⟩,⟨(R u1 Z1677 1),Z5449,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2432,(R Z6308 u80 80),Z2432,Z2432⟩,⟨Z3422,Z7718,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z840 65),Z4996,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1870 u116 116),Z5623,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 Z2683 52),Z6758,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3732,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,Z5030,Z917,Z917⟩,⟨Z1928,(R Z5659 u102 102),Z1928,Z1928⟩,⟨Z2767,Z6858,Z2767,Z2767⟩⟩,⟨⟨Z294,(R Z4068 u93 93),Z294,Z294⟩,⟨(R u71 Z1167 71),(R (R Z5129 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2131,Z5777,Z2131,Z2131⟩,⟨(R Z2929 u116 116),(R Z7196 u80 80),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4344 u48 48),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5247 u102 102),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2308,Z6057,Z2308,Z2308⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R Z7525 u28 28),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩,⟨⟨Z653,Z4700,Z653,Z653⟩,⟨Z1740,(R Z5509 u93 93),Z1740,Z1740⟩,⟨Z2507,Z6420,Z2507,Z2507⟩,⟨Z3491,(R Z7765 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R (R Z5061 u20 20) u84 84),Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z5685,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2803 126),Z6926,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4144 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1217,(R (R (R Z5146 u20 20) u84 84) u102 102),Z1217,Z1217⟩,⟨(R Z2188 u122 122),(R Z5821 u48 48),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2961 121),Z7280,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4408 u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 Z1504 62),Z5283,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2344,Z6160,Z2344,Z2344⟩,⟨Z3325,Z7618,Z3325,Z3325⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4919 u20 20) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u99 Z1797 99),(R (R Z5559 u48 48) u93 93),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u52 Z2572 52),Z6512,(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,(R (R Z5094 u20 20) u84 84),Z1079,Z1079⟩,⟨(R Z2052 u48 48),(R (R Z5710 u48 48) u102 102),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2852,(R Z6996 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4176 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5167 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u99 Z2232 99),Z5855,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u121 Z3046 121),(R Z7364 u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4507,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1627 u28 28) u31 31),(R Z5418 u93 93),(R (R Z1627 u28 28) u31 31),(R (R Z1627 u28 28) u31 31)⟩,⟨(R u126 Z2390 126),Z6248,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3378,Z7674,Z3378,Z3378⟩⟩,⟨⟨Z761,(R Z4977 u93 93),Z761,Z761⟩,⟨(R u52 Z1835 52),Z5594,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u99 Z2658 99),Z6628,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3877,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z5111 u20 20) u84 84) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2081,(R Z5740 u102 102),Z2081,Z2081⟩,⟨(R u52 Z2885 52),(R Z7076 u80 80),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4227 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),(R (R Z5187 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2275 76),Z5984,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7447 u28 28) u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z609,Z4608,Z609,Z609⟩,⟨(R u65 Z1694 65),(R Z5461 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2449,(R Z6328 u80 80),Z2449,Z2449⟩,⟨Z3428,Z7724,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5005 u48 48) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,(R Z5632 u48 48),Z1879,Z1879⟩,⟨Z2719,(R Z6808 u28 28),Z2719,Z2719⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z942 u20 20),(R Z5039 u48 48),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1935,(R Z5665 u48 48),Z1935,Z1935⟩,⟨Z2772,Z6873,Z2772,Z2772⟩⟩,⟨⟨(R Z298 u102 102),Z4092,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1174 71),(R (R Z5133 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2159,Z5794,Z2159,Z2159⟩,⟨(R u57 Z2939 57),Z7232,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u90 Z476 90),Z4359,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u76 Z1430 76),Z5255,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2318 u61 61),(R Z6068 u31 31),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3304 126),Z7572,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z660,(R (R Z4904 u20 20) u84 84),Z660,Z660⟩,⟨Z1753,(R (R Z5521 u93 93) u102 102),Z1753,Z1753⟩,⟨(R u121 Z2535 121),Z6440,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3503,(R Z7772 u31 31),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3801,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1047,(R (R Z5065 u20 20) u84 84),Z1047,Z1047⟩,⟨(R u71 Z2013 71),(R Z5690 u48 48),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2816 126),(R Z6940 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4155 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1228,(R (R Z5151 u20 20) u84 84),Z1228,Z1228⟩,⟨Z2202,Z5832,Z2202,Z2202⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7303 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4428 u102 102),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u62 Z1516 62),(R Z5293 u48 48),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2348,Z6184,Z2348,Z2348⟩,⟨Z3339,(R Z7633 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z710 7),(R Z4926 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5574 u93 93),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2596,Z6532,Z2596,Z2596⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R Z5098 u20 20) u84 84),Z1088,Z1088⟩,⟨(R Z2056 u48 48),(R Z5714 u102 102),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2858,(R Z7006 u31 31),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4181 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1322 90),(R (R (R Z5172 u20 20) u48 48) u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2242,Z5863,Z2242,Z2242⟩,⟨(R u121 Z3059 121),Z7371,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4532 u102 102),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1641,(R Z5436 u48 48),Z1641,Z1641⟩,⟨Z2412,Z6264,Z2412,Z2412⟩,⟨Z3385,(R Z7691 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R Z781 u12 12) u48 48),Z4985,(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨(R u99 Z1845 99),(R Z5605 u102 102),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u52 Z2668 52),Z6680,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u94 94),(R (R (R Z5116 u20 20) u84 84) u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5747 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2902 u64 64),Z7112,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4236,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1377,Z5209,Z1377,Z1377⟩,⟨Z2279,Z6008,Z2279,Z2279⟩,⟨(R u126 Z3195 126),(R (R Z7457 u31 31) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z621,Z4636,Z621,Z621⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5471,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2453 u127 127),Z6352,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3445,(R (R Z7736 u28 28) u31 31),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z856 65),(R Z5009 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1895,Z5640,Z1895,Z1895⟩,⟨Z2729,(R Z6830 u31 31),Z2729,Z2729⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,Z5016,Z897,Z897⟩,⟨(R Z1920 u102 102),Z5648,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2741 u61 61),(R Z6843 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z268,Z3886,Z268,Z268⟩,⟨(R u7 Z1141 7),(R (R Z5121 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z5759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2914,(R Z7139 u31 31),Z2914,Z2914⟩⟩,⟨⟨Z436,Z4324,Z436,Z436⟩,⟨Z1388,(R Z5232 u93 93),Z1388,Z1388⟩,⟨Z2285,Z6032,Z2285,Z2285⟩,⟨(R u126 Z3207 126),(R Z7478 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z638,(R Z4660 u48 48),Z638,Z638⟩,⟨Z1723,(R Z5481 u48 48),Z1723,Z1723⟩,⟨Z2497,Z6380,Z2497,Z2497⟩,⟨Z3469,(R Z7747 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3752,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z966 u67 67) u84 84),Z5047,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1950,(R Z5673 u48 48),Z1950,Z1950⟩,⟨(R u62 Z2783 62),Z6901,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z310 7),Z4113,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1196,(R (R (R Z5139 u20 20) u84 84) u102 102),Z1196,Z1196⟩,⟨Z2173,(R Z5800 u48 48),Z2173,Z2173⟩,⟨(R u121 Z2954 121),(R Z7252 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4384 u93 93),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1455,(R Z5262 u102 102),Z1455,Z1455⟩,⟨Z2326,Z6104,Z2326,Z2326⟩,⟨Z3318,(R Z7591 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z676,(R (R (R Z4910 u20 20) u84 84) u102 102),Z676,Z676⟩,⟨(R Z1761 u102 102),(R Z5530 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2547 121),Z6472,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3521,Z7808,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1072,(R (R Z5070 u20 20) u84 84),Z1072,Z1072⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5696,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u63 Z2830 63),(R Z6972 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z4164 u20 20) u48 48) u84 84),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1233 u84 84),(R (R (R Z5158 u20 20) u48 48) u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u99 Z2220 99),(R Z5841 u48 48),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u57 Z3021 57),(R Z7334 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z535,Z4448,Z535,Z535⟩,⟨(R (R Z1601 u93 93) u127 127),Z5300,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u62 Z2367 62),Z6212,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3355,(R Z7647 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z742 71),Z4935,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,(R Z5587 u102 102),Z1818,Z1818⟩,⟨(R Z2611 u122 122),(R Z6568 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3864,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1102,(R (R (R (R Z5104 u20 20) u84 84) u93 93) u102 102),Z1102,Z1102⟩,⟨Z2074,(R Z5726 u102 102),Z2074,Z2074⟩,⟨Z2874,Z7047,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z367 71),(R Z4200 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5178 u20 20) u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z5918 u31 31),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7405 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z596 76),Z4568,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5446,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2428,(R Z6296 u80 80),Z2428,Z2428⟩,⟨Z3413,(R Z7704 u31 31),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z817 1),Z4993,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1853 99),Z5611,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u52 Z2677 52),Z6725,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3722,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,Z5021,Z909,Z909⟩,⟨Z1925,(R Z5655 u102 102),Z1925,Z1925⟩,⟨Z2758,(R Z6851 u31 31),Z2758,Z2758⟩⟩,⟨⟨Z284,(R (R Z4052 u20 20) u84 84),Z284,Z284⟩,⟨(R u71 Z1161 71),(R (R Z5125 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),(R Z5771 u48 48),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2926 u116 116),Z7160,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4336,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1392,Z5243,Z1392,Z1392⟩,⟨Z2289,Z6048,Z2289,Z2289⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7506,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z650 u93 93),Z4680,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1732,Z5497,Z1732,Z1732⟩,⟨(R Z2504 u80 80),(R Z6409 u28 28),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3473,(R Z7758 u28 28),Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z35,Z3757,Z35,Z35⟩,⟨Z1023,(R (R Z5058 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z5678,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2790 62),Z6920,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4136 u20 20) u84 84) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1207 u20 20),(R (R (R Z5143 u20 20) u84 84) u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2185 u122 122),Z5814,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2958 121),(R Z7261 u31 31),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z493,(R Z4399 u93 93),Z493,Z493⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5270 u48 48),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2336,Z6124,Z2336,Z2336⟩,⟨Z3322,(R Z7596 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4915 u20 20) u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u99 Z1793 99),(R (R Z5544 u48 48) u93 93),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2560,(R Z6496 u28 28),Z2560,Z2560⟩,⟨Z3528,Z7845,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R (R (R Z5091 u20 20) u84 84) u102 102),Z1076,Z1076⟩,⟨Z2036,Z5703,Z2036,Z2036⟩,⟨Z2837,(R (R Z6992 u28 28) u31 31),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4172 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1254 57),(R (R Z5163 u20 20) u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u99 Z2224 99),(R Z5850 u48 48),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7354 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z575 76),Z4477,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5307,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2380 126),(R Z6236 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3373,(R Z7657 u31 31),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z749 71),(R Z4971 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u52 Z1832 52),(R Z5591 u48 48),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u99 Z2651 99),(R Z6588 u31 31),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3874,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1114,(R (R (R (R Z5108 u20 20) u48 48) u84 84) u93 93),Z1114,Z1114⟩,⟨(R Z2078 u102 102),(R (R Z5735 u48 48) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2878,Z7064,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z389 1),Z4220,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1361,(R (R Z5183 u20 20) u84 84),Z1361,Z1361⟩,⟨(R u76 Z2272 76),(R Z5972 u80 80),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7428 u80 80),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z603,Z4584,Z603,Z603⟩,⟨(R u1 Z1678 1),Z5450,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2434,(R (R Z6312 u28 28) u80 80),Z2434,Z2434⟩,⟨Z3424,Z7720,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z843 65),Z4997,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z5625 u48 48),Z1871,Z1871⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6773,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),Z5032,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1931,(R Z5661 u102 102),Z1931,Z1931⟩,⟨Z2769,Z6859,Z2769,Z2769⟩⟩,⟨⟨(R Z295 u102 102),Z4072,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1169 71),(R (R Z5130 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,Z5784,Z2136,Z2136⟩,⟨(R Z2930 u116 116),Z7209,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u76 Z470 76),Z4347,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u90 Z1424 90),(R Z5251 u48 48),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2310,Z6060,Z2310,Z2310⟩,⟨(R u126 Z3301 126),(R Z7533 u31 31),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z654,Z4712,Z654,Z654⟩,⟨Z1741,(R Z5515 u93 93),Z1741,Z1741⟩,⟨(R u57 Z2509 57),Z6428,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,(R Z7767 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,(R (R (R Z5062 u20 20) u84 84) u102 102),Z1038,Z1038⟩,⟨(R u71 Z2007 71),(R Z5687 u48 48),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2807 126),Z6928,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4148 u20 20) u84 84) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,(R (R Z5148 u20 20) u84 84),Z1222,Z1222⟩,⟨Z2189,Z5825,Z2189,Z2189⟩,⟨(R u121 Z2962 121),(R (R Z7297 u28 28) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z519,(R Z4411 u93 93),Z519,Z519⟩,⟨(R u62 Z1509 62),(R Z5285 u48 48),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2345,Z6172,Z2345,Z2345⟩,⟨Z3326,Z7619,Z3326,Z3326⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4923 u93 93),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u99 Z1799 99),(R Z5562 u93 93),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u52 Z2576 52),Z6513,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3840,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1080,(R (R (R Z5095 u20 20) u48 48) u84 84),Z1080,Z1080⟩,⟨Z2053,(R Z5711 u102 102),Z2053,Z2053⟩,⟨Z2854,(R Z7000 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4177 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R (R Z5168 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u99 Z2233 99),Z5857,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u121 Z3047 121),(R Z7365 u31 31),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4516 u102 102),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5419 u93 93),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u126 Z2393 126),Z6252,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3380,Z7675,Z3380,Z3380⟩⟩,⟨⟨Z772,Z4979,Z772,Z772⟩,⟨Z1836,Z5596,Z1836,Z1836⟩,⟨(R u99 Z2659 99),Z6656,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3878,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u94 94),(R (R (R Z5112 u20 20) u84 84) u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2082 u102 102),(R Z5741 u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2888,Z7089,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z418 65),(R Z4228 u48 48),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,(R (R Z5188 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2276,Z5988,Z2276,Z2276⟩,⟨(R u62 Z3192 62),(R (R Z7448 u28 28) u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z615,Z4616,Z615,Z615⟩,⟨(R u65 Z1695 65),(R Z5462 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2450 u127 127),(R Z6332 u80 80),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3430,Z7729,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z851 65),(R Z5006 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1885,(R Z5633 u48 48),Z1885,Z1885⟩,⟨Z2722,Z6812,Z2722,Z2722⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,(R Z5040 u48 48),Z943,Z943⟩,⟨Z1937,Z5666,Z1937,Z1937⟩,⟨(R u62 Z2774 62),Z6874,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4096 u48 48),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1175 71),(R (R Z5134 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2161,(R Z5796 u48 48),Z2161,Z2161⟩,⟨(R u57 Z2940 57),(R Z7239 u31 31),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4360,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5256,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2320 u61 61),Z6080,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3305 126),(R Z7578 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z661,(R (R Z4906 u20 20) u84 84),Z661,Z661⟩,⟨Z1754,(R Z5522 u93 93),Z1754,Z1754⟩,⟨(R u121 Z2538 121),Z6452,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3505,(R Z7782 u31 31),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3803,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1049,(R (R (R Z5066 u20 20) u48 48) u84 84),Z1049,Z1049⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5691 u48 48),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2825,(R Z6942 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4156 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),(R (R Z5152 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2208,Z5835,Z2208,Z2208⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7314,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z525 76),Z4432,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 Z1520 62),(R Z5294 u48 48),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2354 62),Z6188,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3341,(R Z7634 u31 31),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),Z4927,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5577 u93 93),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2605,(R (R Z6536 u28 28) u31 31),Z2605,Z2605⟩,Z3572⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨Z1095,(R (R Z5099 u20 20) u84 84),Z1095,Z1095⟩,⟨Z2061,(R Z5715 u102 102),Z2061,Z2061⟩,⟨Z2863,Z7010,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4183 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 Z1328 90),(R (R (R Z5173 u20 20) u48 48) u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2244,Z5864,Z2244,Z2244⟩,⟨(R u121 Z3060 121),Z7383,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4540 u102 102),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5441,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u63 Z2413 63),Z6272,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3386,(R Z7692 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z4987,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u99 Z1846 99),(R Z5606 u102 102),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u52 Z2669 52),Z6688,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R (R Z5117 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u57 Z2091 57),(R Z5748 u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2907,Z7122,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z427 65),Z4239,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,Z5210,Z1379,Z1379⟩,⟨(R u76 Z2281 76),Z6012,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3197 126),(R Z7462 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z625,Z4640,Z625,Z625⟩,⟨(R u65 Z1703 65),(R Z5474 u48 48),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2482,Z6356,Z2482,Z2482⟩,⟨Z3446,(R (R Z7737 u28 28) u31 31),Z3446,Z3446⟩⟩,⟨⟨Z864,(R Z5010 u102 102),Z864,Z864⟩,⟨Z1897,Z5641,Z1897,Z1897⟩,⟨Z2731,Z6833,Z2731,Z2731⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z899 90),Z5017,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1921 u102 102),Z5650,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2743 u61 61),(R Z6847 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z269,Z3898,Z269,Z269⟩,⟨(R u7 Z1145 7),(R (R Z5122 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z5766,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2920,(R Z7140 u31 31),Z2920,Z2920⟩⟩,⟨⟨Z440,(R Z4327 u102 102),Z440,Z440⟩,⟨Z1389,(R Z5233 u93 93),Z1389,Z1389⟩,⟨(R u76 Z2286 76),Z6036,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7491 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4664 u48 48),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1724,Z5482,Z1724,Z1724⟩,⟨Z2501,Z6400,Z2501,Z2501⟩,⟨Z3470,(R Z7754 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3753,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z5051,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1977,Z5674,Z1977,Z1977⟩,⟨(R u62 Z2786 62),(R Z6908 u31 31),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z312 7),Z4116,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1197,(R (R (R Z5140 u20 20) u84 84) u102 102),Z1197,Z1197⟩,⟨Z2177,Z5804,Z2177,Z2177⟩,⟨(R u121 Z2955 121),(R Z7256 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4388 u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1464,(R Z5264 u102 102),Z1464,Z1464⟩,⟨Z2330,Z6108,Z2330,Z2330⟩,⟨Z3319,(R Z7592 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z677,(R (R Z4911 u20 20) u84 84),Z677,Z677⟩,⟨Z1762,(R (R Z5538 u93 93) u102 102),Z1762,Z1762⟩,⟨(R u121 Z2548 121),Z6476,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3522,Z7833,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1073 u93 93),(R (R Z5071 u20 20) u84 84),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2023 71),Z5699,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2831,Z6976,Z2831,Z2831⟩⟩,⟨⟨Z334,(R (R Z4167 u20 20) u84 84),Z334,Z334⟩,⟨(R Z1234 u84 84),(R (R Z5159 u20 20) u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2221,(R Z5844 u48 48),Z2221,Z2221⟩,⟨(R u57 Z3022 57),Z7337,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z538,Z4460,Z538,Z538⟩,⟨(R (R Z1602 u93 93) u127 127),Z5301,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u62 Z2368 62),Z6216,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3357,(R Z7654 u31 31),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z745 71),Z4954,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1829,Z5588,Z1829,Z1829⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6572 u31 31),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3866,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1103,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1103,Z1103⟩,⟨Z2075,(R Z5730 u102 102),Z2075,Z2075⟩,⟨(R Z2875 u127 127),(R Z7058 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4212 u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5179 u20 20) u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R (R Z2267 u12 12) u48 48),Z5956,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z7413 u28 28) u80 80),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4572,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1659,(R Z5447 u48 48),Z1659,Z1659⟩,⟨Z2429,(R Z6300 u80 80),Z2429,Z2429⟩,⟨Z3415,Z7706,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z823 1),Z4994,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1857,Z5613,Z1857,Z1857⟩,⟨(R u52 Z2678 52),Z6742,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z910 90),Z5027,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1926,(R (R Z5656 u48 48) u102 102),Z1926,Z1926⟩,⟨Z2761,(R Z6852 u31 31),Z2761,Z2761⟩⟩,⟨⟨Z287,Z4056,Z287,Z287⟩,⟨(R u71 Z1163 71),(R (R (R Z5127 u20 20) u84 84) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),(R Z5772 u48 48),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2927 u116 116),Z7162,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R Z462 u12 12),Z4340,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1393,Z5244,Z1393,Z1393⟩,⟨Z2295,Z6052,Z2295,Z2295⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7516,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z651 u93 93),Z4684,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1734,Z5504,Z1734,Z1734⟩,⟨(R Z2505 u80 80),(R Z6412 u28 28),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3475,(R Z7759 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1027,(R (R (R Z5059 u20 20) u84 84) u93 93),Z1027,Z1027⟩,⟨(R u7 Z1992 7),(R Z5680 u48 48),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2792 62),(R Z6922 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4139 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1210,(R (R (R Z5144 u20 20) u84 84) u102 102),Z1210,Z1210⟩,⟨(R Z2186 u122 122),(R Z5819 u48 48),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2959 121),(R Z7264 u31 31),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4400 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1472 u61 61),Z5273,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2339,(R Z6136 u31 31),Z2339,Z2339⟩,⟨Z3323,(R Z7599 u31 31),Z3323,Z3323⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4916 u20 20) u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u99 Z1794 99),(R Z5549 u93 93),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u52 Z2561 52),(R Z6497 u31 31),(R u52 Z2561 52),(R u52 Z2561 52)⟩,⟨Z3531,Z7847,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R (R Z5092 u20 20) u84 84),Z1077,Z1077⟩,⟨Z2042,Z5705,Z2042,Z2042⟩,⟨(R u63 Z2839 63),(R Z6993 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4173 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5165 u20 20) u48 48) u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u99 Z2226 99),Z5853,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u57 Z3033 57),(R Z7356 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4485 u48 48),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1606,Z5308,Z1606,Z1606⟩,⟨(R u126 Z2384 126),Z6240,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3375,(R Z7659 u31 31),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z751 71),(R Z4973 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1833,Z5592,Z1833,Z1833⟩,⟨(R u99 Z2655 99),(R Z6592 u31 31),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3596⟩⟩,⟨⟨⟨Z194,Z3875,Z194,Z194⟩,⟨Z1115,(R (R (R Z5109 u20 20) u84 84) u93 93),Z1115,Z1115⟩,⟨(R Z2079 u102 102),(R (R Z5736 u48 48) u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2882,(R (R Z7072 u28 28) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z392 1),Z4223,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5184 u20 20) u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2273,Z5976,Z2273,Z2273⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7438 u80 80),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z605,(R Z4596 u48 48),Z605,Z605⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5451,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2440,(R (R Z6316 u31 31) u80 80),Z2440,Z2440⟩,⟨Z3425,Z7722,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z845 65),Z5000,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1873,Z5628,Z1873,Z1873⟩,⟨(R u52 (R Z2691 u20 20) 52),(R Z6787 u80 80),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z940 u20 20),Z5034,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1933,Z5663,Z1933,Z1933⟩,⟨Z2770,Z6869,Z2770,Z2770⟩⟩,⟨⟨(R Z296 u102 102),(R Z4080 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1171 71),(R (R (R Z5131 u20 20) u48 48) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,Z5786,Z2151,Z2151⟩,⟨(R u57 Z2933 57),(R Z7217 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u90 Z472 90),Z4348,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u76 Z1426 76),Z5252,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2313,(R Z6064 u28 28),Z2313,Z2313⟩,⟨(R u126 Z3302 126),(R Z7535 u31 31),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z656,Z4716,Z656,Z656⟩,⟨Z1746,(R Z5518 u93 93),Z1746,Z1746⟩,⟨(R u57 Z2512 57),Z6432,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3500,(R Z7770 u31 31),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3799,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,(R (R Z5063 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5688 u48 48),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u126 Z2809 126),(R (R Z6936 u28 28) u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4151 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1223,(R (R Z5149 u20 20) u84 84),Z1223,Z1223⟩,⟨Z2193,Z5828,Z2193,Z2193⟩,⟨(R u121 Z2963 121),(R (R Z7298 u31 31) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4412 u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u62 Z1510 62),Z5286,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2346,(R Z6176 u80 80),Z2346,Z2346⟩,⟨Z3328,Z7620,Z3328,Z3328⟩⟩,⟨⟨Z705,Z4924,Z705,Z705⟩,⟨(R u99 Z1805 99),(R Z5564 u93 93),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2579,Z6516,Z2579,Z2579⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3841,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R (R Z5096 u20 20) u84 84),Z1082,Z1082⟩,⟨(R Z2054 u48 48),(R Z5712 u102 102),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2855,(R Z7003 u31 31),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4179 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),(R (R Z5169 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u99 Z2235 99),Z5858,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u121 Z3048 121),(R Z7366 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4524 u102 102),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5425 u93 93),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R Z2396 u102 102),(R Z6256 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3382,Z7677,Z3382,Z3382⟩⟩,⟨⟨(R Z779 u12 12),Z4983,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u52 Z1837 52),(R Z5598 u102 102),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2661 u116 116),Z6664,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3879,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u94 94),(R (R (R Z5113 u20 20) u84 84) u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,(R Z5743 u102 102),Z2083,Z2083⟩,⟨(R u52 Z2891 52),(R Z7097 u28 28),(R u52 Z2891 52),(R u52 Z2891 52)⟩⟩,⟨⟨(R u65 Z421 65),Z4231,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,(R (R Z5190 u20 20) u84 84),Z1372,Z1372⟩,⟨(R u76 Z2277 76),(R Z5992 u28 28),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u62 Z3193 62),(R (R Z7452 u28 28) u80 80),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z618,(R Z4624 u48 48),Z618,Z618⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5466 u48 48),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2451 u127 127),(R Z6340 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3441,(R (R Z7733 u28 28) u31 31),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z853 65),(R Z5007 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,(R Z5634 u48 48),Z1893,Z1893⟩,⟨Z2723,(R Z6820 u31 31),Z2723,Z2723⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,Z5043,Z958,Z958⟩,⟨Z1939,Z5667,Z1939,Z1939⟩,⟨(R u62 Z2777 62),(R Z6891 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4100,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,(R (R Z5135 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2162,(R Z5797 u48 48),Z2162,Z2162⟩,⟨(R u57 Z2941 57),Z7242,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4364,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u90 Z1433 90),(R Z5258 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2321 u61 61),Z6084,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3306 126),Z7582,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z663,(R (R (R Z4907 u20 20) u84 84) u93 93),Z663,Z663⟩,⟨Z1758,(R (R Z5525 u48 48) u93 93),Z1758,Z1758⟩,⟨(R u121 Z2541 121),(R Z6456 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3506,(R Z7787 u31 31),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3805,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1056,(R (R Z5067 u20 20) u84 84),Z1056,Z1056⟩,⟨(R u71 Z2018 71),Z5693,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2826,Z6953,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4160 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1230 u84 84),(R (R Z5153 u20 20) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2210 u35 35),(R Z5838 u48 48),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7322 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z526 76),Z4436,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1584,(R Z5295 u48 48),Z1584,Z1584⟩,⟨(R u62 Z2356 62),Z6192,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3351,Z7637,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),Z4929,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5578 u93 93),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6548 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3574⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3860,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1098,(R (R Z5100 u20 20) u84 84),Z1098,Z1098⟩,⟨Z2062,(R (R Z5718 u48 48) u102 102),Z2062,Z2062⟩,⟨Z2864,Z7022,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4184 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R Z5174 u20 20) u48 48) u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2245,Z5866,Z2245,Z2245⟩,⟨(R Z3069 u127 127),Z7384,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4544 u102 102),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R Z1654 u94 94),(R Z5443 u102 102),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u63 Z2415 63),Z6276,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3388,(R Z7699 u31 31),Z3388,Z3388⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z4989,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u99 Z1848 99),Z5608,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u52 Z2671 52),Z6692,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5118 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),(R Z5750 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2908,Z7127,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z428 65),Z4240,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R Z5222 u93 93),Z1384,Z1384⟩,⟨Z2282,Z6016,Z2282,Z2282⟩,⟨(R u126 Z3198 126),(R Z7474 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z626,Z4644,Z626,Z626⟩,⟨(R u65 Z1704 65),Z5475,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2485,Z6360,Z2485,Z2485⟩,⟨Z3447,(R (R Z7738 u28 28) u31 31),Z3447,Z3447⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z5013,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1909,Z5643,Z1909,Z1909⟩,⟨Z2735,(R (R Z6839 u28 28) u31 31),Z2735,Z2735⟩,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36256 ok36256)
