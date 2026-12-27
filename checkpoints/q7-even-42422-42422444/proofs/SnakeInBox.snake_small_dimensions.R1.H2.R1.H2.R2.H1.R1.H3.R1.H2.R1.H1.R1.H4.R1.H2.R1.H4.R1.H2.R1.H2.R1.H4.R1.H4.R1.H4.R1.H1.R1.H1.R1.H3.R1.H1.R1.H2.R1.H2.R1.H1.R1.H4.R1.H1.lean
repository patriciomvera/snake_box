import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s32708 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539301) (lf 130854232637460) (lf 90117)) (node (lf 8265006124671624773776) (lf 9150404799263056248856) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9371810785588483047582) (lf 9371783757939645825076) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16712081609) (lf 131955086458956) (lf 16712081609) (lf 16712081609))) (node (node (lf 221195) (lf 83569594793995) (lf 882806692772347936) (lf 221195)) (node (lf 90068884478223274941366282) (lf 8043555121041219354652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4899528713) (lf 8486340043499488362550) (lf 4899528713) (lf 4899528713)) (node (lf 974899) (lf 136355146301546) (lf 974899) (lf 974899))) (node (node (lf 5570207763) (lf 12214255627) (lf 8191246189211708604484) (lf 5570207763)) (node (lf 132504104607919) (lf 9371900838335818137628) (lf 132504104607919) (lf 132504104607919)) (node (lf 16174932169) (lf 109963645616186) (lf 16174932169) (lf 16174932169)) (node (lf 3211529) (lf 5682272789415183171592) (lf 3211529) (lf 3211529))) (node (node (lf 120409073868947) (lf 16643981323) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622839) (lf 8265042159511796252716) (lf 16711622839) (lf 16711622839)) (node (lf 122060489179290) (lf 9150566950839874437184) (lf 122060489179290) (lf 122060489179290)) (node (lf 3424565) (lf 6493947545257412608012) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204359) (lf 3457393) (lf 6493992586751244533782) (lf 1204359)) (node (lf 55528894275619) (lf 7822320290746845429784) (lf 55528894275619) (lf 55528894275619)) (node (lf 1597507) (lf 9150485879449511854132) (lf 1597507) (lf 1597507)) (node (lf 130857656139946) (lf 123159530176596) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 112711552966797) (lf 10470088732) (lf 7231979450987862016036) (lf 112711552966797)) (node (lf 24741897609229) (lf 8855247889082935050268) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 8486403093894271664182) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023543) (lf 1053965465221365856) (lf 2023543) (lf 2023543))) (node (node (lf 30238650343447) (lf 102263910334522) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170915) (lf 1035913683048103964) (lf 12148170915) (lf 12148170915)) (node (lf 1080987069697294480) (lf 9150539925943575281722) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 3178773) (lf 828750301493461000) (lf 3178773) (lf 3178773))) (node (node (lf 88521223397517) (lf 136347495727115) (lf 88521223397517) (lf 88521223397517)) (node (lf 1414162721943142426) (lf 954857685714108460) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1144037465621479582) (lf 8486421118188385828936) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3309887) (lf 7305676342096147333132) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 6272613645666841002010) (lf 2483200005)) (node (lf 12282290339) (lf 9150539907251877609496) (lf 12282290339) (lf 12282290339)) (node (lf 55530505150531) (lf 9150539922645040398388) (lf 55530505150531) (lf 55530505150531)) (node (lf 132507192090855) (lf 1144030862041186388) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1302673) (lf 11543085067) (lf 7010555475006696325162) (lf 1302673)) (node (lf 4228259887) (lf 7084387479601361141788) (lf 4228259887) (lf 4228259887)) (node (lf 1679437) (lf 123157516910646) (lf 1679437) (lf 1679437)) (node (lf 16712130745) (lf 9150666050922397696102) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143619768341) (lf 954873077803057159) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499191) (lf 98967589650476) (lf 1499191) (lf 1499191)) (node (lf 12544308434414017740820) (lf 9150639005135377612858) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3440925) (lf 882806691161735176) (lf 3440925) (lf 3440925))) (node (node (lf 10805829787) (lf 702645111464624152) (lf 10805829787) (lf 10805829787)) (node (lf 1482909) (lf 8486484153190006341676) (lf 1482909) (lf 1482909)) (node (lf 15504007363) (lf 128656283091016) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 101165136265236) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1237127) (lf 702645114081869848) (lf 855785094605422618) (lf 1237127)) (node (lf 11879620745) (lf 1053925882802765848) (lf 11879620745) (lf 11879620745)) (node (lf 954875284410613892) (lf 8855446060660679245876) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8855513644349823500462) (lf 139652607492186) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3288473613) (lf 954862082686615559) (lf 7453376415266868084784) (lf 3288473613)) (node (lf 16040452263) (lf 900805694092541980) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 1080963973644058678) (lf 7449731143) (lf 7449731143)) (node (lf 140203706269886) (lf 6051162634893771505672) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 101165808427158) (lf 14228217940) (lf 101165808427158) (lf 101165808427158)) (node (lf 105015642841239) (lf 9371765739143089799212) (lf 105015642841239) (lf 105015642841239)) (node (lf 1549291054011318296) (lf 8043735284817523802176) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3195179) (lf 101164465160204) (lf 3195179) (lf 3195179))) (node (node (lf 87046200935750735069642768) (lf 8264952076524132401176) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691372719) (lf 6863008549512073887796) (lf 106115691372719) (lf 106115691372719)) (node (lf 16040911047) (lf 1144024264971419720) (lf 16040911047) (lf 16040911047)) (node (lf 3391835) (lf 891800691847462932) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3457383) (lf 999907975236206612) (lf 155659)) (node (lf 2617548835) (lf 102264782405656) (lf 2617548835) (lf 2617548835)) (node (lf 175926223028272) (lf 8265006135112823734324) (lf 175926223028272) (lf 175926223028272)) (node (lf 136355549855944) (lf 8486511192379956658252) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 1269899) (lf 1080947480969019403) (lf 7305793446681575456800) (lf 1269899)) (node (lf 129204227498147) (lf 8633850931400998748188) (lf 129204227498147) (lf 129204227498147)) (node (lf 110514274869385) (lf 105565330604086) (lf 110514274869385) (lf 110514274869385)) (node (lf 13651122103079349665842) (lf 139654620758136) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14161207443) (lf 1053942377691824182) (lf 14161207443) (lf 14161207443)) (node (lf 12953460881) (lf 126454307012636) (lf 12953460881) (lf 12953460881)) (node (lf 13758963857) (lf 8486403096093294919738) (lf 13758963857) (lf 13758963857)) (node (lf 3326217) (lf 6493929528659879837704) (lf 3326217) (lf 3326217))) (node (node (lf 8043618171440365453450) (lf 17046790270) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622837) (lf 9150485875051465343020) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 1116998268758032448) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408183) (lf 7305604284502109274124) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335435) (lf 3424627) (lf 6494019608349008805910) (lf 1335435)) (node (lf 10773348923200854310916) (lf 8486403077401597247512) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13356277955) (lf 918833286741590068) (lf 13356277955) (lf 13356277955)) (node (lf 1957999) (lf 131955623329876) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980976582794) (lf 85771235917852) (lf 828759099599880230) (lf 7527046286980976582794)) (node (lf 1351104630041640972) (lf 7084369465202851627036) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 120410416455883) (lf 7822338321638029361206) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523800679) (lf 9150666047623862812768) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256632915856673923078) (lf 1116994970222805003) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12282388627) (lf 1144000075715608604) (lf 12282388627) (lf 12282388627)) (node (lf 6107586627) (lf 12483067962) (lf 6107586627) (lf 6107586627)) (node (lf 3162391) (lf 6493992579054663139336) (lf 3162391) (lf 3162391))) (node (node (lf 87971467575436) (lf 1117019160754192486) (lf 87971467575436) (lf 87971467575436)) (node (lf 12550758555) (lf 9150539918246993887276) (lf 12550758555) (lf 12550758555)) (node (lf 1843297) (lf 116561655005256) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 999900281742016524) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074084997) (lf 3506557) (lf 7231844337501482516506) (lf 11074084997)) (node (lf 15503646887) (lf 10201366552) (lf 15503646887) (lf 15503646887)) (node (lf 55531042086981) (lf 12080414772) (lf 55531042086981) (lf 55531042086981)) (node (lf 140203907735783) (lf 9371981933915436531796) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1433739) (lf 94567328940076) (lf 7231979454286396899370) (lf 1433739)) (node (lf 7449468971) (lf 9371783744745506291740) (lf 7449468971) (lf 7449468971)) (node (lf 1495237412451287052) (lf 131953610063926) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438225983) (lf 9372063010803357253738) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214797335) (lf 13422362635) (lf 2214797335) (lf 2214797335)) (node (lf 34638307581975) (lf 8486313016404165951532) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295908548) (lf 7527172407557188288576) (lf 14295908548) (lf 14295908548)) (node (lf 3211553) (lf 7231979435594699227144) (lf 3211553) (lf 3211553))) (node (node (lf 10671579287) (lf 9150287705672744402968) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244535) (lf 8486511174787770613804) (lf 35738356244535) (lf 35738356244535)) (node (lf 1053968771877191842) (lf 981894676641169480) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3244363) (lf 747682203089190932) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9739988966106397196292) (lf 810731504870522904) (lf 7231979445490303877146) (lf 9739988966106397196292)) (node (lf 12416589961) (lf 8634112137980363456536) (lf 12416589961) (lf 12416589961)) (node (lf 12027628456416746422278) (lf 1116991671688265780) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1974385) (lf 131956428636256) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 12080021515) (lf 999903583229689918) (lf 9731940489)) (node (lf 35737416622125) (lf 9150485866255372320796) (lf 35737416622125) (lf 35737416622125)) (node (lf 1827023) (lf 9371981917422762115126) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 7305541231908302716936) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 1117009265149542484) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 8264979109117012951084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 119859653066816) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326251) (lf 909804095509004300) (lf 3326251) (lf 3326251))) (node (node (lf 123705863954585) (lf 8855247886883911794712) (lf 123705863954585) (lf 123705863954585)) (node (lf 140200686117023) (lf 100067638165556) (lf 140200686117023) (lf 140200686117023)) (node (lf 131407143526599) (lf 9371981927318366765128) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277151) (lf 855774093314916372) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3457387) (lf 7305604289999667413014) (lf 548883)) (node (lf 11476967587) (lf 105563317338136) (lf 11476967587) (lf 11476967587)) (node (lf 12953575601) (lf 7822320306140008218676) (lf 12953575601) (lf 12953575601)) (node (lf 1630363545429098538) (lf 1117004865827799116) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 42333143965709) (lf 774704906874748956) (lf 7010528450110397169700) (lf 42333143965709)) (node (lf 6862972516324592599178) (lf 7527082315773431414812) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490495625) (lf 9150449851752004452406) (lf 13490495625) (lf 13490495625)) (node (lf 1859795) (lf 9150593986731289870426) (lf 1859795) (lf 1859795))) (node (node (lf 29139004465171) (lf 1144014369366392843) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 139648446742556) (lf 1466419) (lf 1466419)) (node (lf 16175079625) (lf 9371846811632964010042) (lf 16175079625) (lf 16175079625)) (node (lf 3260685) (lf 7305586267904576503816) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 1117012563684425818) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622809) (lf 8043699245025388494892) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862875) (lf 9371981922920320254016) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391803) (lf 7010483400919983849484) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597603) (lf 3408249) (lf 891813891356016662) (lf 1597603)) (node (lf 12148056197) (lf 9150503878454858579992) (lf 12148056197) (lf 12148056197)) (node (lf 13624729795) (lf 9371864822732938641460) (lf 13624729795) (lf 13624729795)) (node (lf 62129856897103) (lf 8855419056655101018196) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 647185) (lf 1116978478823964700) (lf 891813892429758502) (lf 647185)) (node (lf 11611234445) (lf 100066027552796) (lf 11611234445) (lf 11611234445)) (node (lf 129207314784459) (lf 8265096208204882935862) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712130791) (lf 1144040757645852772) (lf 16712130791) (lf 16712130791))) (node (node (lf 100615985504407) (lf 954868683179196480) (lf 100615985504407) (lf 100615985504407)) (node (lf 1482805) (lf 9150638988642703196188) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 139650460008506) (lf 14295916691) (lf 14295916691)) (node (lf 3293463) (lf 7231871349203642138632) (lf 3293463) (lf 3293463))) (node (node (lf 4228128799) (lf 1144050654123114616) (lf 4228128799) (lf 4228128799)) (node (lf 1581243) (lf 11543543852) (lf 1581243) (lf 1581243)) (node (lf 15101313184) (lf 8634031099575349706824) (lf 15101313184) (lf 15101313184)) (node (lf 3178821) (lf 7305793435686459179020) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 828752501724708890) (lf 13221798021)) (node (lf 1368229) (lf 136349643374616) (lf 1368229) (lf 1368229)) (node (lf 117111747289283) (lf 136351522422836) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407411994831) (lf 9150666041026793046100) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695879) (lf 1116987273641295879) (lf 855785096081817648) (lf 1695879)) (node (lf 11879702699) (lf 864776897073512476) (lf 11879702699) (lf 11879702699)) (node (lf 112713566560397) (lf 981884781036519478) (lf 112713566560397) (lf 112713566560397)) (node (lf 1720444884026638398) (lf 891800695001890848) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1677893641) (lf 1053952273028038728) (lf 1677893641) (lf 1677893641)) (node (lf 11437512784544503578646) (lf 7527091331768779194412) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510256153) (lf 8265042170506912530496) (lf 6510256153) (lf 6510256153)) (node (lf 3227941) (lf 8781541966586139164680) (lf 3227941) (lf 3227941))) (node (node (lf 14966579351) (lf 7822194189957278826520) (lf 14966579351) (lf 14966579351)) (node (lf 69823350956079) (lf 1080958476085919788) (lf 69823350956079) (lf 69823350956079)) (node (lf 1603345245796859940) (lf 9150566955237920948296) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3490125) (lf 855768595756695572) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9740205143287027277830) (lf 837753102903230488) (lf 828753601639006240) (lf 9740205143287027277830)) (node (lf 828759099600830600) (lf 9150666008041444212760) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 927851487757353094) (lf 9150639001836842729524) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 24696987696) (lf 15704342628) (lf 24696987696) (lf 24696987696))) (node (node (lf 10805715081) (lf 1116991672695062580) (lf 1071964475802632260) (lf 10805715081)) (node (lf 62126769446929) (lf 9150503880653881835548) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040714443) (lf 7379562422871689527354) (lf 16040714443) (lf 16040714443)) (node (lf 3293443) (lf 738665108095533064) (lf 3293443) (lf 3293443))) (node (node (lf 50031738740763) (lf 15033524320) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653868811560468630) (lf 105564659515436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224209946) (lf 128655746220096) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522861) (lf 6051207673089068548108) (lf 3522861) (lf 3522861))) (node (node (lf 123705863938193) (lf 7084369463003828371480) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200551866543) (lf 9150404814656219037748) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805726941351) (lf 9150666034429723279432) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490145) (lf 792726996127137812) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3342703) (lf 7010483406417541988374) (lf 1138821)) (node (lf 8338730055520019054755) (lf 8486367048604578218008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691323553) (lf 900818888232075316) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407411962027) (lf 9150639015030982262860) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 81000833945388945089052676) (lf 837755301658050588) (lf 882806693040783396) (lf 81000833945388945089052676)) (node (lf 8633913991695749628042) (lf 8264952078723155656732) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033081294923) (lf 109963377180726) (lf 50033081294923) (lf 50033081294923)) (node (lf 991349) (lf 9150621008329054142554) (lf 991349) (lf 991349))) (node (node (lf 46732801187861) (lf 12482723851) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187603) (lf 8855419025868775440412) (lf 3557187603) (lf 3557187603)) (node (lf 1080987069697327304) (lf 116560715481146) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 3244303) (lf 828747002958528520) (lf 3244303) (lf 3244303))) (node (node (lf 1279039888305635348) (lf 128652189450340) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 32439015923739) (lf 9371864818334892130348) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202699612367) (lf 7822338331533634011208) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522875) (lf 7305649320498383061004) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 7305793441184017317910) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 954846690597830680) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15235375299) (lf 954862083760619572) (lf 15235375299) (lf 15235375299)) (node (lf 69826438291535) (lf 1035944469373681748) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647215) (lf 819749699509993516) (lf 7231979452087373643814) (lf 647215)) (node (lf 792728653582860428) (lf 8633895967397272535068) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8634004080183119200394) (lf 8855392018564662329398) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781943) (lf 1117024657037197412) (lf 16577781943) (lf 16577781943))) (node (node (lf 819738705199775878) (lf 1035933476472012864) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1387172460461588500) (lf 6715425585324827770924) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1744981) (lf 1116994970223149114) (lf 1744981) (lf 1744981)) (node (lf 3244315) (lf 7305676339897124077576) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 7379400274593406222360) (lf 6375596059) (lf 6375596059)) (node (lf 1581237) (lf 136350985551916) (lf 1581237) (lf 1581237)) (node (lf 6778806339) (lf 119860189937736) (lf 6778806339) (lf 6778806339)) (node (lf 3162439) (lf 720658405899026452) (lf 3162439) (lf 3162439)))) (node (node (node (lf 188423) (lf 3539327) (lf 6494019610548032061466) (lf 188423)) (node (lf 12416508041) (lf 1008889886126374936) (lf 12416508041) (lf 12416508041)) (node (lf 954875284611965122) (lf 8855419039062914973748) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 140203773452495) (lf 14630551642) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7600842271574581133446) (lf 1144008871808172043) (lf 1071957878195994672) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 7822320292945868685340) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 1008906378800791606) (lf 5302214727) (lf 5302214727)) (node (lf 140203773386943) (lf 630578715964833800) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 101715094462601) (lf 1008918476045942860) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091735) (lf 819749696892747820) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120967241) (lf 9150485886046581620800) (lf 8120967241) (lf 8120967241)) (node (lf 3260711) (lf 738667307118788620) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293661) (lf 7379508360984463310872) (lf 53330676293661) (lf 53330676293661)) (node (lf 96114251527134608588390430) (lf 9150620983040286703660) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 13208400242012121219110) (lf 1035937872303915080) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3227993) (lf 765699900402040852) (lf 3227993) (lf 3227993)))) (node (node (node (lf 10268844169) (lf 10201653272) (lf 7305703374689027883040) (lf 10268844169)) (node (lf 58827831877675) (lf 7379472334386467536924) (lf 58827831877675) (lf 58827831877675)) (node (lf 1035941177349128326) (lf 102266795671606) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974965) (lf 131956831289446) (lf 974965) (lf 974965))) (node (node (lf 1450129) (lf 864791193341919286) (lf 7305793463174249873470) (lf 1450129)) (node (lf 11879702701) (lf 8486457122796149047324) (lf 11879702701) (lf 11879702701)) (node (lf 13893214409) (lf 8486367067296275890234) (lf 13893214409) (lf 13893214409)) (node (lf 3482023) (lf 855758700151996424) (lf 3482023) (lf 3482023))) (node (node (lf 120407194837147) (lf 15704612970) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526455) (lf 7527172396562072010796) (lf 12953526455) (lf 12953526455)) (node (lf 122610245001371) (lf 8265123235300205346880) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260721) (lf 5903651734897633214476) (lf 3260721) (lf 3260721))) (node (node (lf 123708011454617) (lf 8264961083723387158552) (lf 123708011454617) (lf 123708011454617)) (node (lf 7084410014100092207262) (lf 7527109350565335220276) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16175128777) (lf 8634031101774372962380) (lf 16175128777) (lf 16175128777)) (node (lf 3391845) (lf 104465953177620) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 882809985133166612) (lf 155653)) (node (lf 8265006124671624741008) (lf 9371765728147973521432) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9371806279240076607646) (lf 7379562419573154644020) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2040049) (lf 136353133035596) (lf 2040049) (lf 2040049))) (node (node (lf 352267) (lf 83572212662296) (lf 891813892027105312) (lf 352267)) (node (lf 90068884532267570048622602) (lf 8264916049926136627228) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 4899512329) (lf 9150422830154240180278) (lf 4899512329) (lf 4899512329)) (node (lf 811091) (lf 139653681234026) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 12214951990) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 119857237147676) (lf 11879686289) (lf 11879686289)) (node (lf 16175079631) (lf 8043681238323460374586) (lf 16175079631) (lf 16175079631)) (node (lf 3227913) (lf 5903633718300100444168) (lf 3227913) (lf 3227913))) (node (node (lf 6862900449933387776138) (lf 16644137080) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136901614297241) (lf 900814490185564204) (lf 136901614297241) (lf 136901614297241)) (node (lf 120410617757850) (lf 9150593972437638709312) (lf 120410617757850) (lf 120410617757850)) (node (lf 3473717) (lf 828747003226963980) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335431) (lf 3482023) (lf 7305649325995941199894) (lf 1335431)) (node (lf 29140078338053) (lf 109961363914776) (lf 29140078338053) (lf 29140078338053)) (node (lf 4765294659) (lf 7822338320538517733428) (lf 4765294659) (lf 4765294659)) (node (lf 130857655943338) (lf 14227898452) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 6346382602072256233604) (lf 10469212171) (lf 7305766427282834440228) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 9150395794262824747036) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291179273090748661770) (lf 8855337975369133785142) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523817079) (lf 1117015860944076896) (lf 8523817079) (lf 8523817079))) (node (node (lf 84022336846697872777953286) (lf 1053944576715079738) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 1053928081826021404) (lf 12148170899) (lf 12148170899)) (node (lf 1080987069563076752) (lf 9371900854828492554298) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 3195157) (lf 7010483398720960593928) (lf 3195157) (lf 3195157))) (node (node (lf 10805813403) (lf 136348770959460) (lf 10805813403) (lf 10805813403)) (node (lf 12819325107) (lf 8486457131592242069548) (lf 12819325107) (lf 12819325107)) (node (lf 9371954918371161129118) (lf 8633995070778330677320) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3350935) (lf 7453250294686092181516) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 6493974574551758274586) (lf 4630683653)) (node (lf 15503515811) (lf 9371900836136794882072) (lf 15503515811) (lf 15503515811)) (node (lf 46734412161093) (lf 9371900851529957670964) (lf 46734412161093) (lf 46734412161093)) (node (lf 140203907735787) (lf 8634112170965712289876) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1433745) (lf 11543863340) (lf 7305703380186586021930) (lf 1433745)) (node (lf 7449485359) (lf 7379535384781250838556) (lf 7449485359) (lf 7449485359)) (node (lf 42336231399437) (lf 12214632502) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712122552) (lf 9372063008604333998182) (lf 16712122552) (lf 16712122552))) (node (node (lf 13745439023113) (lf 954873077803057163) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307680295) (lf 8043591158634331406380) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295908548) (lf 9150666026733141884986) (lf 14295908548) (lf 14295908548)) (node (lf 3490077) (lf 891813890416492552) (lf 3490077) (lf 3490077))) (node (node (lf 10805829783) (lf 8486204919017992585240) (lf 10805829783) (lf 10805829783)) (node (lf 1417373) (lf 8634058105779951190060) (lf 1417373) (lf 1417373)) (node (lf 15504007331) (lf 131954818023496) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 855766396733407252) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1368199) (lf 774702707851493400) (lf 882806692369694746) (lf 1368199)) (node (lf 1450149) (lf 1080947480969642008) (lf 1450149) (lf 1450149)) (node (lf 954875284611965060) (lf 9150593965840568942644) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 9372026984762365821102) (lf 15033204832) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 2214731785) (lf 954862086109429812) (lf 882809992917844030) (lf 2214731785)) (node (lf 16040583343) (lf 8486403079600620503068) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 1116992771199893558) (lf 7449862223) (lf 7449862223)) (node (lf 1148553160883421374) (lf 6272523563778688778248) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 101165338640520) (lf 1008922874092453972) (lf 101165338640520) (lf 101165338640520)) (node (lf 105015642742935) (lf 7379535393577343860780) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549304248956256280) (lf 8265096213702441074752) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 3244331) (lf 855760899175251980) (lf 3244331) (lf 3244331))) (node (node (lf 87046201075363972919787536) (lf 810731502521712664) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691372703) (lf 7084369478396991160372) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911015) (lf 8634112164368642523208) (lf 16040911015) (lf 16040911015)) (node (lf 3473755) (lf 747687700647411732) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286731) (lf 3359083) (lf 5903651740395191353366) (lf 286731)) (node (lf 2885984291) (lf 8486340027006813945880) (lf 2885984291) (lf 2885984291)) (node (lf 175926223028256) (lf 9150449850652492824628) (lf 175926223028256) (lf 175926223028256)) (node (lf 1925227) (lf 9150593979034708475980) (lf 1925227) (lf 1925227))) (node (node (lf 1400971) (lf 1116976279532273688) (lf 7453376406470775062560) (lf 1400971)) (node (lf 129205167038635) (lf 9150359765465805717532) (lf 129205167038635) (lf 129205167038635)) (node (lf 1646791) (lf 8043645207327418089526) (lf 1646791) (lf 1646791)) (node (lf 2023651) (lf 1008926170010091610) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 1080963973643681803) (lf 12013756563) (lf 12013756563)) (node (lf 16174817457) (lf 128653330300956) (lf 16174817457) (lf 16174817457)) (node (lf 16175079629) (lf 8633977048683239768122) (lf 16175079629) (lf 16175079629)) (node (lf 3178765) (lf 828744803935240200) (lf 3178765) (lf 3178765))) (node (node (lf 8043618172539877081226) (lf 1008926172627337306) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136901614280857) (lf 9371846803936382615596) (lf 136901614280857) (lf 136901614280857)) (node (lf 12913153249393756454942) (lf 1144019866924908608) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3424567) (lf 6051252709085342334988) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3473779) (lf 7305703369191469744150) (lf 1597579)) (node (lf 11611185315) (lf 8855337958876459368472) (lf 11611185315) (lf 11611185315)) (node (lf 13624713411) (lf 8486421107193269551156) (lf 13624713411) (lf 13624713411)) (node (lf 62129856929895) (lf 136353669906516) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7527046286980775231620) (lf 1053928084040663068) (lf 7305703377987562766374) (lf 7527046286980775231620)) (node (lf 1351106279510409228) (lf 7379517370382741323804) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129206509478091) (lf 9150503894947532996662) (lf 129206509478091) (lf 129206509478091)) (node (lf 8523800631) (lf 1053968763756265572) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256632915856606773254) (lf 1116994971498381370) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824099) (lf 8634112140179386712092) (lf 12550824099) (lf 12550824099)) (node (lf 6107586579) (lf 126456320278586) (lf 6107586579) (lf 6107586579)) (node (lf 3211543) (lf 7231862342004387381256) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 1117021359777448042) (lf 1302559) (lf 1302559)) (node (lf 105015911276699) (lf 9371900847131911159852) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338081) (lf 8043735289215570313288) (lf 6510338081) (lf 6510338081)) (node (lf 3473729) (lf 1071957875780075532) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 7305631313796454940698) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 126454038577176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926090784102505085681668) (lf 126455917625396) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140203907735759) (lf 8855491114249139077204) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1695883) (lf 1035922481624170540) (lf 7305766430581369323562) (lf 1695883)) (node (lf 4228243495) (lf 7379562406379015110684) (lf 4228243495) (lf 4228243495)) (node (lf 182524098150412) (lf 136351656640566) (lf 182524098150412) (lf 182524098150412)) (node (lf 1720444884563640414) (lf 9372063014101892137072) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1677910025) (lf 13422911560) (lf 1677910025) (lf 1677910025)) (node (lf 65425170161703) (lf 8633886968994110799916) (lf 65425170161703) (lf 65425170161703)) (node (lf 1745092) (lf 7822320312737077985344) (lf 1745092) (lf 1745092)) (node (lf 3244321) (lf 7305766411889671651336) (lf 3244321) (lf 3244321))) (node (node (lf 12819095707) (lf 9371648634557661675544) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244527) (lf 8634085127377715462188) (lf 35738356244527) (lf 35738356244527)) (node (lf 1603345245797105732) (lf 8486484168583169130568) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3342667) (lf 765696601867108372) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79791760533807327459983364) (lf 810731505138958360) (lf 7305793443383040573466) (lf 79791760533807327459983364)) (node (lf 1515697) (lf 9150620972045170425880) (lf 1515697) (lf 1515697)) (node (lf 98531217785703672605851654) (lf 1144013269855141940) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 24696987758) (lf 136354475212896) (lf 24696987758) (lf 24696987758))) (node (node (lf 10805715085) (lf 12080734260) (lf 1071961177267748926) (lf 10805715085)) (node (lf 35737416605713) (lf 7822338307344378200092) (lf 35737416605713) (lf 35737416605713)) (node (lf 1958095) (lf 9150639002936354357302) (lf 1958095) (lf 1958095)) (node (lf 3227907) (lf 675614712372822024) (lf 3227907) (lf 3227907))) (node (node (lf 32437673631771) (lf 14630838362) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361651925142) (lf 837764095402262572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 123158187999296) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391789) (lf 999876089398591500) (lf 3391789) (lf 3391789))) (node (node (lf 123708011454623) (lf 9150395792063801491480) (lf 123708011454623) (lf 123708011454623)) (node (lf 105015911309487) (lf 8043600170231632674868) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407143526567) (lf 8855491107652069310536) (lf 131407143526567) (lf 131407143526567)) (node (lf 3318163) (lf 891802890870751252) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3539307) (lf 6051252714582900473878) (lf 548899)) (node (lf 11476983971) (lf 8043645190834743672856) (lf 11476983971) (lf 11476983971)) (node (lf 12953575585) (lf 109963242962996) (lf 12953575585) (lf 12953575585)) (node (lf 1630363545428901930) (lf 1144026463994675276) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 42333143932933) (lf 810733703893778460) (lf 7305676355290286866468) (lf 42333143932933)) (node (lf 8633859947400709554314) (lf 7822230220953321111580) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490495625) (lf 9371810780636921724982) (lf 13490495625) (lf 13490495625)) (node (lf 1859763) (lf 1035947767908565082) (lf 1859763) (lf 1859763))) (node (node (lf 29139004497941) (lf 1144014370239397942) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 8265123215508996046876) (lf 3691421747) (lf 3691421747)) (node (lf 15101141137) (lf 7822338323837052616762) (lf 15101141137) (lf 15101141137)) (node (lf 3293453) (lf 7453160220494521352200) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 1144034161448697946) (lf 15944730714125) (lf 15944730714125)) (node (lf 9150449853405433594008) (lf 8265060173910305767468) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 123710025195679) (lf 9150639008433912496192) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440955) (lf 7231844329804901122060) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 999900282413105174) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 116558433779736) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14161600707) (lf 116560312827956) (lf 14161600707) (lf 14161600707)) (node (lf 62129856897071) (lf 9150566961834990714964) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 253963) (lf 1144000076588236828) (lf 909828290939273254) (lf 253963)) (node (lf 97318390243469) (lf 8043600157037493141532) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416439491) (lf 954863183272247350) (lf 120410416439491) (lf 120410416439491)) (node (lf 16712130743) (lf 1080992560946430052) (lf 16712130743) (lf 16712130743))) (node (node (lf 100615985488019) (lf 12886007872) (lf 100615985488019) (lf 100615985488019)) (node (lf 1387172460461703204) (lf 9150666010240467468316) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698569923) (lf 981886980059775034) (lf 14698569923) (lf 14698569923)) (node (lf 3326231) (lf 7305658325498614562824) (lf 3326231) (lf 3326231))) (node (node (lf 6375612447) (lf 6346382606463792283672) (lf 6375612447) (lf 6375612447)) (node (lf 1532085) (lf 126455380754476) (lf 1532085) (lf 1532085)) (node (lf 1859683) (lf 8855392028460266979400) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 7453376395475658784780) (lf 3195205) (lf 3195205)))) (node (node (node (lf 882795696314450053) (lf 3441023) (lf 7305649328194964455450) (lf 882795696314450053)) (node (lf 12416589991) (lf 139648178307096) (lf 12416589991) (lf 12416589991)) (node (lf 117111747322053) (lf 139650057355316) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407411994799) (lf 9372026969911710318676) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433759) (lf 1116987274648551468) (lf 882806693846089776) (lf 1433759)) (node (lf 11879702695) (lf 9150449837458353291292) (lf 11879702695) (lf 11879702695)) (node (lf 13758931085) (lf 8486484158687564480566) (lf 13758931085) (lf 13758931085)) (node (lf 140204310388959) (lf 891802894025146404) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2214797321) (lf 1080973870792310856) (lf 2214797321) (lf 2214797321)) (node (lf 105015777091763) (lf 7822239236948668891180) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120868937) (lf 900825485301841984) (lf 8120868937) (lf 8120868937)) (node (lf 3162407) (lf 675616911396077580) (lf 3162407) (lf 3162407))) (node (node (lf 14966841503) (lf 94568200896536) (lf 14966841503) (lf 14966841503)) (node (lf 69823216705591) (lf 1116987273641754668) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 8486511190180933402696) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 882790193923571732) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9731907717) (lf 900803497418096664) (lf 7305658338692754096160) (lf 9731907717)) (node (lf 1400875) (lf 9372026936926361485336) (lf 1400875) (lf 1400875)) (node (lf 8486430125394151096454) (lf 9372062981116543303732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974511) (lf 16107044964) (lf 1974511) (lf 1974511))) (node (node (lf 1187977) (lf 1116991671687872523) (lf 999907981276201030) (lf 1187977)) (node (lf 11215908654132681342992) (lf 116558702215196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972615) (lf 7822284280641524072506) (lf 14966972615) (lf 14966972615)) (node (lf 3318163) (lf 747672307484491784) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 1138788) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416639157) (lf 8043645201829859950636) (lf 12416639157) (lf 12416639157)) (node (lf 1558295504352788506) (lf 131954281152576) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178801) (lf 6272568601973985820684) (lf 3178801) (lf 3178801))) (node (node (lf 123708011454621) (lf 7379517368183718068248) (lf 123708011454621) (lf 123708011454621)) (node (lf 140200551866527) (lf 9371765743541136310324) (lf 140200551866527) (lf 140200551866527)) (node (lf 135805189808295) (lf 9372026963314640552008) (lf 135805189808295) (lf 135805189808295)) (node (lf 3514795) (lf 101166478606356) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 7231844335302459260950) (lf 1204357)) (node (lf 1351717) (lf 8855301930079440338968) (lf 1351717) (lf 1351717)) (node (lf 12953526433) (lf 8486403092794760036404) (lf 12953526433) (lf 12953526433)) (node (lf 131407411765419) (lf 9150666036628746534988) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81000834017446539126980612) (lf 900805696441352220) (lf 891813892295540772) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 810733701544968220) (lf 1417261) (lf 1417261)) (node (lf 58829174317131) (lf 8043681236124437119030) (lf 58829174317131) (lf 58829174317131)) (node (lf 958565) (lf 9150639022727563657306) (lf 958565) (lf 958565))) (node (node (lf 83417800140907063963435012) (lf 12483387450) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 9150566931048665137180) (lf 3959873587) (lf 3959873587)) (node (lf 1008919579920498832) (lf 8043735281518988918842) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3260687) (lf 7305604282303086018568) (lf 3260687) (lf 3260687))) (node (node (lf 1279039888305635340) (lf 131948912345099) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414164371814629418) (lf 116559775957036) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 140202699612319) (lf 112163608428616) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162431) (lf 828753600296828940) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 8191246163922941165590) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 8486457120597125791768) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8338874188302428700867) (lf 8486457135990288580660) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826438291503) (lf 1053958868151599188) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 81605370723245044590002182) (lf 900814492534374444) (lf 7305793449980110340134) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 8855256896282189807644) (lf 1433647) (lf 1433647)) (node (lf 8634058124478226456714) (lf 9150539923744552026166) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1144050661371723958) (lf 1144046255204073572) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 819742003801809030) (lf 1116998269764829248) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12416622771) (lf 7379508371979579588652) (lf 12416622771) (lf 12416622771)) (node (lf 5704933445) (lf 1144016568390025274) (lf 5704933445) (lf 5704933445)) (node (lf 3277083) (lf 7231916385199915925512) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 7822122132363240767512) (lf 4228112407) (lf 4228112407)) (node (lf 1581229) (lf 139649520484396) (lf 1581229) (lf 1581229)) (node (lf 7181492323) (lf 123158724870216) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 738672804676943892) (lf 3211591) (lf 3211591)))) (node (node (node (lf 319495) (lf 85771235328007) (lf 828755800259641370) (lf 319495)) (node (lf 1515687) (lf 8855446045267516456984) (lf 1515687) (lf 1515687)) (node (lf 7822338331541218279556) (lf 9150566944242804670516) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140203773452463) (lf 126458467762266) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187857) (lf 1144008872681259052) (lf 7231979457584931782704) (lf 1187857)) (node (lf 12819226795) (lf 109961632350236) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 8634085132875273601078) (lf 6375989323) (lf 6375989323)) (node (lf 140204243271902) (lf 5534653800828964536328) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 101715631349897) (lf 1117004865827602439) (lf 101715631349897) (lf 101715631349897)) (node (lf 101717107859607) (lf 8486322023603420708908) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510157849) (lf 9371846814931498893376) (lf 6510157849) (lf 6510157849)) (node (lf 3309863) (lf 747674506507747340) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293657) (lf 7822230218754297856024) (lf 53330676293657) (lf 53330676293657)) (node (lf 96114251522628260181950494) (lf 9150638997438796218412) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16040911075) (lf 1053952271081832520) (lf 16040911075) (lf 16040911075)) (node (lf 3277145) (lf 101165807435796) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13490135177) (lf 10201686040) (lf 7453277327278972731424) (lf 13490135177)) (node (lf 58827831894059) (lf 7527046286976412385308) (lf 58827831894059) (lf 58827831894059)) (node (lf 1646665) (lf 8043618185729653817398) (lf 1646665) (lf 1646665)) (node (lf 958563) (lf 136354877866086) (lf 958563) (lf 958563))) (node (node (lf 1204243) (lf 900819990092513334) (lf 8781532989073698357310) (lf 1204243)) (node (lf 132503030849709) (lf 8634031075386093895708) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101190349) (lf 9150449853951027707962) (lf 15101190349) (lf 15101190349)) (node (lf 3547567) (lf 882780298318872584) (lf 3547567) (lf 3547567))) (node (node (lf 102814874558611) (lf 16107233392) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288719513) (lf 7822320301741961707564) (lf 106115288719513) (lf 106115288719513)) (node (lf 120410684874907) (lf 981890278594658368) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309873) (lf 6051225687487578062860) (lf 3309873) (lf 3309873))) (node (node (lf 123708011454609) (lf 819738701776470040) (lf 123708011454609) (lf 123708011454609)) (node (lf 9371810785588751548590) (lf 102266661453876) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1974503) (lf 9150539935839179931724) (lf 1974503) (lf 1974503)) (node (lf 3424613) (lf 107764488110100) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 891817184522125332) (lf 286725)) (node (lf 8265006124671490523280) (lf 7084387477402337886232) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1581121) (lf 105565196386356) (lf 1581121) (lf 1581121)) (node (lf 1974473) (lf 9150566957436944203852) (lf 1974473) (lf 1974473))) (node (node (lf 614411) (lf 1035911486239457304) (lf 999900283084193824) (lf 614411)) (node (lf 90068884532267569981440010) (lf 774704904525938716) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490512069) (lf 7379562420672666271798) (lf 13490512069) (lf 13490512069)) (node (lf 811059) (lf 136355548954736) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 981884783653765174) (lf 10403111059) (lf 10403111059)) (node (lf 16174686381) (lf 123155772080156) (lf 16174686381) (lf 16174686381)) (node (lf 15101173961) (lf 8265042167208377647162) (lf 15101173961) (lf 15101173961)) (node (lf 3260681) (lf 6051207670890045292552) (lf 3260681) (lf 3260681))) (node (node (lf 8043492070650799079562) (lf 17046757502) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 8486403088396713525292) (lf 12953526453) (lf 12953526453)) (node (lf 999919527894007962) (lf 1035933474257403968) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3506485) (lf 7010456379322219577356) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597575) (lf 3539313) (lf 828753600967917590) (lf 1597575)) (node (lf 55528894341157) (lf 8043681219631762702360) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033730115) (lf 112162266251316) (lf 5033730115) (lf 5033730115)) (node (lf 129207784521898) (lf 126458065109076) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7526974222789667537028) (lf 10470121500) (lf 7305793448880598712356) (lf 7526974222789667537028)) (node (lf 1351106279510458404) (lf 9371756723147742019612) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99740291233317385855918090) (lf 9150485880549023481910) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121147495) (lf 8634112177562782056544) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256524826167014998022) (lf 1116994970222804999) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550856883) (lf 1080949679992897564) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 119859250413626) (lf 1728595) (lf 1728595)) (node (lf 3227925) (lf 7305631303900850290696) (lf 3227925) (lf 3227925))) (node (node (lf 10537361549) (lf 139646433263627) (lf 10537361549) (lf 10537361549)) (node (lf 12819325099) (lf 8634031084182186917932) (lf 12819325099) (lf 12819325099)) (node (lf 1144037465621381278) (lf 8855355999663247949896) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3375425) (lf 7010555458514021908492) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 828750302701420570) (lf 4630814725)) (node (lf 12282355879) (lf 119856968712216) (lf 12282355879) (lf 12282355879)) (node (lf 55530505183301) (lf 119858847760436) (lf 55530505183301) (lf 55530505183301)) (node (lf 132507192090831) (lf 8855473099850629562452) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695889) (lf 981879286095626284) (lf 855785095679164458) (lf 1695889)) (node (lf 3154468903) (lf 8486340029205837201436) (lf 3154468903) (lf 3154468903)) (node (lf 182524098199620) (lf 126456051843126) (lf 182524098199620) (lf 182524098199620)) (node (lf 3113076) (lf 9150666053121420951658) (lf 3113076) (lf 3113076))) (node (node (lf 1677910037) (lf 13422362631) (lf 1677910037) (lf 1677910037)) (node (lf 34638307680279) (lf 8264952087519248678956) (lf 34638307680279) (lf 34638307680279)) (node (lf 1745106) (lf 9372026955618059157562) (lf 1745106) (lf 1745106)) (node (lf 3522845) (lf 999900281473581064) (lf 3522845) (lf 3522845))) (node (node (lf 12819112095) (lf 8633778871607937433624) (lf 12819112095) (lf 12819112095)) (node (lf 864793395117523100) (lf 8855419034664868462636) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 15772442819) (lf 136352864600136) (lf 15772442819) (lf 15772442819)) (node (lf 3162443) (lf 891795194289242132) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1630343) (lf 774702701744422923) (lf 891813891624452122) (lf 1630343)) (node (lf 1515685) (lf 1116976278525476888) (lf 1515685) (lf 1515685)) (node (lf 56629748359235) (lf 1035926877187637300) (lf 56629748359235) (lf 56629748359235)) (node (lf 9372026984762097385646) (lf 126458870415456) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3288473609) (lf 954862086377865268) (lf 891817192172601406) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 8633977032190565351452) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695947) (lf 1144014369366769718) (lf 1695947) (lf 1695947)) (node (lf 3162371) (lf 6493884492663606050824) (lf 3162371) (lf 3162371))) (node (node (lf 828750302635278472) (lf 1080980467862077524) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 135802505322647) (lf 102266124582956) (lf 135802505322647) (lf 135802505322647)) (node (lf 1549304248150851608) (lf 9150539929242110165056) (lf 1549304248150851608) (lf 1549304248150851608)) (node (lf 3260715) (lf 882782497342128140) (lf 3260715) (lf 3260715))) (node (node (lf 123705863954589) (lf 8486313005409049673752) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200686117047) (lf 7379517383576880857140) (lf 140200686117047) (lf 140200686117047)) (node (lf 16577781959) (lf 8855473093253559795784) (lf 16577781959) (lf 16577781959)) (node (lf 3490139) (lf 765702099425329172) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548875) (lf 3391851) (lf 828747003898052630) (lf 548875)) (node (lf 3422855203) (lf 9150422813661565763608) (lf 3422855203) (lf 3422855203)) (node (lf 175926222913568) (lf 9371810779537410097204) (lf 175926222913568) (lf 175926222913568)) (node (lf 61030076604459) (lf 1035940071327170636) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1663115) (lf 1116976279800709144) (lf 828753601907441700) (lf 1663115)) (node (lf 129204361715875) (lf 9371720694350722990108) (lf 129204361715875) (lf 129204361715875)) (node (lf 13490512009) (lf 864791190724673590) (lf 13490512009) (lf 13490512009)) (node (lf 2023635) (lf 8486511200076538052698) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 1116992772206690358) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607889) (lf 131951865233436) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101173905) (lf 8855337977568157040698) (lf 15101173905) (lf 15101173905)) (node (lf 3195149) (lf 7010438362724686807048) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 119856096378970) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 7822338316140471222316) (lf 12953526425) (lf 12953526425)) (node (lf 12913288357382577569822) (lf 8634112159970596012096) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3522871) (lf 6272613637970259607564) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335443) (lf 3252619) (lf 855785094336987158) (lf 1335443)) (node (lf 12148056227) (lf 9150485864056349065240) (lf 12148056227) (lf 12148056227)) (node (lf 14161584323) (lf 8633995059783214399540) (lf 14161584323) (lf 14161584323)) (node (lf 69826572574827) (lf 139652204838996) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 253969) (lf 1080949681536499740) (lf 855785095410728998) (lf 253969)) (node (lf 97318390292621) (lf 7527091322972686172188) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410282221763) (lf 116560447045686) (lf 120410282221763) (lf 120410282221763)) (node (lf 7986798647) (lf 1080990361923141732) (lf 7986798647) (lf 7986798647))) (node (node (lf 87421443301523) (lf 1144016569262653498) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550824083) (lf 9150620974244193681436) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 131953878499386) (lf 14698586323) (lf 14698586323)) (node (lf 3227927) (lf 7305649318299359805448) (lf 3227927) (lf 3227927))) (node (node (lf 2214846491) (lf 1117024658043895920) (lf 2214846491) (lf 2214846491)) (node (lf 105015911211163) (lf 119858310889516) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556818464) (lf 954873078876897352) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522881) (lf 7231979437793722482700) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 6272631660065350516762) (lf 11074117765)) (node (lf 12416508069) (lf 128653061865496) (lf 12416508069) (lf 12416508069)) (node (lf 97926681115943859833552900) (lf 128654940913716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 140203907735727) (lf 9150639019429028773972) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1302663) (lf 1053936880133685292) (lf 8781505956480817807402) (lf 1302663)) (node (lf 7449468967) (lf 105563585773596) (lf 7449468967) (lf 7449468967)) (node (lf 13758980293) (lf 139650191573046) (lf 13758980293) (lf 13758980293)) (node (lf 1720444884563640382) (lf 76973665845260) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 18143619751945) (lf 109960223293512) (lf 18143619751945) (lf 18143619751945)) (node (lf 65424633159703) (lf 9150395803058917769260) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510256201) (lf 109964048269376) (lf 6510256201) (lf 6510256201)) (node (lf 3277089) (lf 8191210127429340741640) (lf 3277089) (lf 3277089))) (node (node (lf 14966579355) (lf 6641602569237720039448) (lf 14966579355) (lf 14966579355)) (node (lf 69823350956091) (lf 9150593961442522431532) (lf 69823350956091) (lf 69823350956091)) (node (lf 1603345245797105700) (lf 8634058121173113978952) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3440973) (lf 792718200033984532) (lf 3440973) (lf 3440973)))) (node (node (node (lf 9740205138888510980100) (lf 819738698689216523) (lf 7453376403172240179226) (lf 9740205138888510980100)) (node (lf 1450121) (lf 9371981900930087698456) (lf 1450121) (lf 1450121)) (node (lf 12027736542807803314182) (lf 8634112153373526245428) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 202317723713584) (lf 139653010145376) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 11879456909) (lf 981883684142137396) (lf 891820490707484740) (lf 11879456909)) (node (lf 62126769446957) (lf 918820092602056732) (lf 62126769446957) (lf 62126769446957)) (node (lf 13893198023) (lf 9150666024534118629430) (lf 13893198023) (lf 13893198023)) (node (lf 3252619) (lf 693629111150739464) (lf 3252619) (lf 3252619))) (node (node (lf 32437539397651) (lf 14630871130) (lf 32437539397651) (lf 32437539397651)) (node (lf 9076626847213796245654) (lf 9150422824656682041388) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275530) (lf 12885721152) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3440941) (lf 1071933684510261260) (lf 3440941) (lf 3440941))) (node (node (lf 106113677893785) (lf 9371756720948718764056) (lf 106113677893785) (lf 106113677893785)) (node (lf 105015911309471) (lf 8264961099116549947444) (lf 105015911309471) (lf 105015911309471)) (node (lf 127008828350631) (lf 9150639012831959007304) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342687) (lf 101166210138132) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 6493974572352735019030) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 8265006119719660945432) (lf 12013887651) (lf 12013887651)) (node (lf 106115691389105) (lf 8043681235024925491252) (lf 106115691389105) (lf 106115691389105)) (node (lf 1630361895557480490) (lf 8634112166567665778764) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 42334217805837) (lf 810733704162213916) (lf 7010555471708161441828) (lf 42334217805837)) (node (lf 8633913991695816810634) (lf 98966515908636) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1646729) (lf 7527172402059630149686) (lf 1646729) (lf 1646729)) (node (lf 1728691) (lf 1080983764853358682) (lf 1728691) (lf 1728691))) (node (node (lf 46731190542357) (lf 954865384644313146) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959857203) (lf 981870487385358364) (lf 3959857203) (lf 3959857203)) (node (lf 16174882961) (lf 8043699252721969889338) (lf 16174882961) (lf 16174882961)) (node (lf 3162383) (lf 8191029983444245594120) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 123154631262304) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 8486421102795223040044) (lf 1531963) (lf 1531963)) (node (lf 140202833862863) (lf 9150666030031676768320) (lf 140202833862863) (lf 140202833862863)) (node (lf 3473723) (lf 7305631306099873546252) (lf 3473723) (lf 3473723)))) (node (node (node (lf 872488965) (lf 3449251) (lf 1071957876451164182) (lf 872488965)) (node (lf 1368103) (lf 8043735262827291246616) (lf 1368103) (lf 1368103)) (node (lf 15235342531) (lf 8043735278220454035508) (lf 15235342531) (lf 15235342531)) (node (lf 69826438324327) (lf 1008922871475208276) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385031) (lf 810742494416699403) (lf 999900283486847014) (lf 385031)) (node (lf 11879686285) (lf 819740900799725596) (lf 11879686285) (lf 11879686285)) (node (lf 129207314768067) (lf 8486457137089800208438) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114783975) (lf 1117021358502264932) (lf 17114783975) (lf 17114783975))) (node (node (lf 6715326495144419672198) (lf 12885426187) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1387172460461703188) (lf 9372026939125384740892) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14698569875) (lf 9150566947541339553850) (lf 14698569875) (lf 14698569875)) (node (lf 3162395) (lf 6494019600652427411464) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 6715317487938654404632) (lf 2080595991) (lf 2080595991)) (node (lf 1532077) (lf 128654404042796) (lf 1532077) (lf 1532077)) (node (lf 6913040483) (lf 9150539933640156676168) (lf 6913040483) (lf 6913040483)) (node (lf 3227973) (lf 8191246158425383026700) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3473791) (lf 828753601236353050) (lf 1105927)) (node (lf 11879637129) (lf 981868288362102808) (lf 11879637129) (lf 11879637129)) (node (lf 117111478853765) (lf 981883681524891700) (lf 117111478853765) (lf 117111478853765)) (node (lf 140203773485263) (lf 9372062998708729348180) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1695903) (lf 1116987273641295883) (lf 891813893100847152) (lf 1695903)) (node (lf 12819243183) (lf 9371810766343270563868) (lf 12819243183) (lf 12819243183)) (node (lf 112713499443340) (lf 8855419040162426601526) (lf 112713499443340) (lf 112713499443340)) (node (lf 140204310388927) (lf 101166210785318) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 88520954929289) (lf 1117002667811340360) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107957911) (lf 100067101294636) (lf 101717107957911) (lf 101717107957911)) (node (lf 5704851481) (lf 8486403099391829803072) (lf 5704851481) (lf 5704851481)) (node (lf 3211559) (lf 693631310173995020) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 774702705502683160) (lf 1318945) (lf 1318945)) (node (lf 96111964126363120197550110) (lf 1144008871808630828) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 65428391780423) (lf 8634085142770878251080) (lf 65428391780423) (lf 65428391780423)) (node (lf 3490133) (lf 891797393312530452) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10268778629) (lf 954846692946640920) (lf 6494019613846566944800) (lf 10268778629)) (node (lf 25841543503907) (lf 6641602571436743295004) (lf 25841543503907) (lf 25841543503907)) (node (lf 1035937878814244998) (lf 7379535399074901999670) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175194289) (lf 16643981412) (lf 16175194289) (lf 16175194289))) (node (node (lf 11879587985) (lf 1116991672963498036) (lf 1071965575314260038) (lf 11879587985)) (node (lf 11216124826914795126800) (lf 8043735265026314502172) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714439) (lf 105565599039546) (lf 16040714439) (lf 16040714439)) (node (lf 3416479) (lf 792708304429285384) (lf 3416479) (lf 3416479))) (node (node (lf 85232590831888008332066826) (lf 15436144742) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101717107974297) (lf 864785693166534700) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245066955) (lf 136352327729216) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211569) (lf 6493929530858903093260) (lf 3211569) (lf 3211569))) (node (node (lf 106113677861009) (lf 100065759117336) (lf 106113677861009) (lf 106113677861009)) (node (lf 140200551833775) (lf 7084387492795500675124) (lf 140200551833775) (lf 140200551833775)) (node (lf 9076870067985174806694) (lf 116561923440716) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539297) (lf 101166881308692) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 7305631311597431685142) (lf 1335429)) (node (lf 29140078338083) (lf 9150449835259330035736) (lf 29140078338083) (lf 29140078338083)) (node (lf 12953460897) (lf 8633977045384704884788) (lf 12953460897) (lf 12953460897)) (node (lf 129207851638955) (lf 9372026965513663807564) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000834017453136196747268) (lf 954848891969896476) (lf 999900283352629284) (lf 81000834017453136196747268)) (node (lf 26941055131685) (lf 8486313007608072929308) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979623499) (lf 8265042165009354391606) (lf 58829979623499) (lf 58829979623499)) (node (lf 958549) (lf 9150666044325327929434) (lf 958549) (lf 958549))) (node (node (lf 83418980732527781374738436) (lf 981886982677020730) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282405043) (lf 8486511165991677591580) (lf 12282405043) (lf 12282405043)) (node (lf 1080977173958426768) (lf 8265096210403906191418) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 3293455) (lf 6051252706886319079432) (lf 3293455) (lf 3293455))) (node (node (lf 1279038238836817932) (lf 131950724382820) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1414164371814629402) (lf 8043735273822407524396) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1144037465621479630) (lf 8043699260418551283784) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244351) (lf 7305658327697637818380) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 6051252716781923729434) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 8634031073187070640152) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1613893) (lf 8634031088580233429044) (lf 1613893) (lf 1613893)) (node (lf 110620845065368920025317422) (lf 1080980466318475348) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187979) (lf 954857688062918700) (lf 7453376409769309945894) (lf 1187979)) (node (lf 3288719403) (lf 9150404801462079504412) (lf 3288719403) (lf 3288719403)) (node (lf 8634058123378647646346) (lf 9371900852629469298742) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2039929) (lf 1144050653250650212) (lf 2039929) (lf 2039929))) (node (node (lf 819742003734659206) (lf 1116998270033264704) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12148170917) (lf 7527082324569524437036) (lf 12148170917) (lf 12148170917)) (node (lf 5704933397) (lf 9150620990736868098106) (lf 5704933397) (lf 5704933397)) (node (lf 3293467) (lf 7305703361494888349704) (lf 3293467) (lf 3293467))) (node (node (lf 6375596055) (lf 85772107743256) (lf 6375596055) (lf 6375596055)) (node (lf 1581213) (lf 8265123224305089069100) (lf 1581213) (lf 1581213)) (node (lf 6913024067) (lf 13422592072) (lf 6913024067) (lf 6913024067)) (node (lf 3227975) (lf 747680004065902612) (lf 3227975) (lf 3227975)))) (node (node (node (lf 581639) (lf 112159246352395) (lf 7305676349792728727578) (lf 581639)) (node (lf 1368201) (lf 9371954879332323426328) (lf 1368201) (lf 1368201)) (node (lf 918844288368394372) (lf 1008905279289163828) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9372026984762366017742) (lf 131956025983066) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1140957193) (lf 819754091852234763) (lf 7305766433879904206896) (lf 1140957193)) (node (lf 16040452267) (lf 8043681221830785957916) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 9150593966940080570422) (lf 7449731147) (lf 7449731147)) (node (lf 140204243271870) (lf 5682227753418909384712) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 828750302635278472) (lf 1117004867103031372) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 135802102669463) (lf 8633895976193365557292) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120967193) (lf 9150503900445091135552) (lf 8120967193) (lf 8120967193)) (node (lf 3326247) (lf 765688905285664780) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293649) (lf 98966247473176) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691405495) (lf 9150666019036560490540) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504007367) (lf 1080973869248708680) (lf 15504007367) (lf 15504007367)) (node (lf 3342681) (lf 855771894291628052) (lf 3342681) (lf 3342681)))) (node (node (node (lf 7379382255801213173892) (lf 981868290979348504) (lf 8781442900588476366880) (lf 7379382255801213173892)) (node (lf 58827831861283) (lf 7822194192156302082076) (lf 58827831861283) (lf 58827831861283)) (node (lf 4899528773) (lf 8264979114614571089974) (lf 4899528773) (lf 4899528773)) (node (lf 974947) (lf 139653412798566) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 954863185621057590) (lf 8191246185913173721150) (lf 1543675923)) (node (lf 12953460911) (lf 8855392004271011168284) (lf 12953460911) (lf 12953460911)) (node (lf 16174932173) (lf 7527172404258653405242) (lf 16174932173) (lf 16174932173)) (node (lf 3383707) (lf 891787497707831304) (lf 3383707) (lf 3383707))) (node (node (lf 120407060603027) (lf 16107266160) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184567) (lf 109962706092076) (lf 136902151184567) (lf 136902151184567)) (node (lf 122060489244874) (lf 8486484164185122619456) (lf 122060489244874) (lf 122060489244874)) (node (lf 3375413) (lf 6125012663782550487052) (lf 3375413) (lf 3375413))) (node (node (lf 7084274890716363292816) (lf 8486322012608304431128) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9371810785588751548574) (lf 8043618184630142189620) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2040039) (lf 123158993305676) (lf 2040039) (lf 2040039)) (node (lf 3457381) (lf 108863999754260) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 1071961172301299732) (lf 548869)) (node (lf 1335331) (lf 7379535382582227583000) (lf 1335331) (lf 1335331)) (node (lf 35738356162593) (lf 8043645206227906461748) (lf 35738356162593) (lf 35738356162593)) (node (lf 2040009) (lf 1008918473428697164) (lf 2040009) (lf 2040009))) (node (node (lf 1155211) (lf 1080947482513244184) (lf 7305766425083811184672) (lf 1155211)) (node (lf 129204361732267) (lf 8486276978811053899804) (lf 129204361732267) (lf 129204361732267)) (node (lf 13490512069) (lf 7822284278442500816950) (lf 13490512069) (lf 13490512069)) (node (lf 679987) (lf 139654083887216) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 1035927978913873974) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833297) (lf 10469802012) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174915785) (lf 900822186766958650) (lf 16174915785) (lf 16174915785)) (node (lf 3293449) (lf 6124994647185017716744) (lf 3293449) (lf 3293449))) (node (node (lf 8043618172539944263818) (lf 17046683659) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622745) (lf 8855337969871575646252) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 1053947873035321408) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 7231817308207136849932) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204363) (lf 3359091) (lf 7305658333195195957270) (lf 1204363)) (node (lf 10773132750418740527108) (lf 900803495069286424) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5033746499) (lf 8265060178308352278580) (lf 5033746499) (lf 5033746499)) (node (lf 1071985919098699946) (lf 128657088397396) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7527046280383705464964) (lf 1008892087766876188) (lf 828755801064947750) (lf 7527046280383705464964)) (node (lf 1351106279510458380) (lf 6863008536317934354460) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 99740291233317385788735498) (lf 9371846809433940754486) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147447) (lf 9150639026026098540640) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632912558071889926) (lf 1116994971229945914) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12282388643) (lf 1116978477548732444) (lf 12282388643) (lf 12282388643)) (node (lf 6107603027) (lf 123157785346106) (lf 6107603027) (lf 6107603027)) (node (lf 3293461) (lf 6272631650169745866760) (lf 3293461) (lf 3293461))) (node (node (lf 10805813389) (lf 1117019160485757030) (lf 10805813389) (lf 10805813389)) (node (lf 12819325083) (lf 8855392013067104190508) (lf 12819325083) (lf 12819325083)) (node (lf 1144036915530023070) (lf 9150503904843137646664) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3408193) (lf 7305703363693911605260) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 3473789) (lf 7010483408616565243930) (lf 9463472261)) (node (lf 15503581351) (lf 123155503644696) (lf 15503581351) (lf 15503581351)) (node (lf 55531042054213) (lf 123157382692916) (lf 55531042054213) (lf 55531042054213)) (node (lf 132507192090799) (lf 9150621005030519259220) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302667) (lf 1008900883859898412) (lf 909828291207708714) (lf 1302667)) (node (lf 4228243499) (lf 9150422815860589019164) (lf 4228243499) (lf 4228243499)) (node (lf 182524098199564) (lf 128655075131446) (lf 182524098199564) (lf 182524098199564)) (node (lf 2089087) (lf 9372026982006338224234) (lf 2089087) (lf 2089087))) (node (node (lf 18143619768329) (lf 13422878792) (lf 18143619768329) (lf 18143619768329)) (node (lf 30239992635415) (lf 810742497637990444) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295908548) (lf 9372062984415078187066) (lf 14295908548) (lf 14295908548)) (node (lf 3178785) (lf 1071957875511640072) (lf 3178785) (lf 3178785))) (node (node (lf 14966595743) (lf 8855139800492854706200) (lf 14966595743) (lf 14966595743)) (node (lf 1564735) (lf 9150566939844758159404) (lf 1564735) (lf 1564735)) (node (lf 15772442787) (lf 139651399532616) (lf 15772442787) (lf 15772442787)) (node (lf 3195211) (lf 738675003700232212) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122313) (lf 774702708119928856) (lf 999900282681540634) (lf 1122313)) (node (lf 1351817) (lf 1143997876692353048) (lf 1351817) (lf 1351817)) (node (lf 56630151028807) (lf 1053941275965554740) (lf 56630151028807) (lf 56630151028807)) (node (lf 9372022478413690945710) (lf 128657893703776) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3288604689) (lf 12080701492) (lf 909831590682116158) (lf 3288604689)) (node (lf 1450033) (lf 8855337961075482624028) (lf 1450033) (lf 1450033)) (node (lf 1695943) (lf 9150620988537844842550) (lf 1695943) (lf 1695943)) (node (lf 3187075) (lf 7231754255613330292744) (lf 3187075) (lf 3187075))) (node (node (lf 101165808427144) (lf 1117009264881107028) (lf 101165808427144) (lf 101165808427144)) (node (lf 7010591510958326464662) (lf 8043618180232095678508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 9371900858127027437632) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 891789696731086860) (lf 3309867) (lf 3309867))) (node (node (lf 106113677910169) (lf 8633886957998994522136) (lf 106113677910169) (lf 106113677910169)) (node (lf 140200686117039) (lf 7822239241346715402292) (lf 140200686117039) (lf 140200686117039)) (node (lf 15503777959) (lf 9150620998433449492552) (lf 15503777959) (lf 15503777959)) (node (lf 3211615) (lf 792723697592205332) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 286739) (lf 3441003) (lf 7010456384819777716246) (lf 286739)) (node (lf 2886000675) (lf 9371783742546483036184) (lf 2886000675) (lf 2886000675)) (node (lf 12953575609) (lf 7527172400960118521908) (lf 12953575609) (lf 12953575609)) (node (lf 1630363545429098570) (lf 1053954470105088076) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1155085) (lf 1143997877564981272) (lf 7305658340891777351716) (lf 1155085)) (node (lf 129205167022243) (lf 7379508363183486566428) (lf 129205167022243) (lf 129205167022243)) (node (lf 1646789) (lf 8486367065097252634678) (lf 1646789) (lf 1646789)) (node (lf 2023603) (lf 8855446081551400173658) (lf 2023603) (lf 2023603))) (node (node (lf 945853788618670227) (lf 1116992772475125814) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8855301943827497320592) (lf 136349911810076) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16174915729) (lf 9150485882748046737466) (lf 16174915729) (lf 16174915729)) (node (lf 3244301) (lf 7231799291609604079624) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 1053962168901124186) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711688377) (lf 112161729380396) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195727) (lf 9150620994035402981440) (lf 123710025195727) (lf 123710025195727)) (node (lf 3359035) (lf 828750301761896460) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3375481) (lf 882806692101259286) (lf 1597587)) (node (lf 11611185285) (lf 7822338305145354944536) (lf 11611185285) (lf 11611185285)) (node (lf 15235326147) (lf 9150503893848021368884) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574823) (lf 981901273710936148) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385041) (lf 1116978478555529244) (lf 882806693175001126) (lf 385041)) (node (lf 11611234469) (lf 7822239228152575868956) (lf 11611234469) (lf 11611234469)) (node (lf 129206375243971) (lf 8043735279319965663286) (lf 129206375243971) (lf 129206375243971)) (node (lf 17114800375) (lf 1117019159478976612) (lf 17114800375) (lf 17114800375))) (node (node (lf 100615582834835) (lf 900825487650652224) (lf 100615582834835) (lf 100615582834835)) (node (lf 6863008549520194945170) (lf 9371981903129110954012) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916739) (lf 136351925076026) (lf 14295916739) (lf 14295916739)) (node (lf 3277079) (lf 828753600028393480) (lf 3277079) (lf 3277079))) (node (node (lf 2214846487) (lf 1117024658312331376) (lf 2214846487) (lf 2214846487)) (node (lf 855786745484361882) (lf 123156845821996) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321377) (lf 8486457146985404858440) (lf 15101321377) (lf 15101321377)) (node (lf 3547567) (lf 7305766414088694906892) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 6493992588950267789338) (lf 13221601413)) (node (lf 11208532105) (lf 131951596797976) (lf 11208532105) (lf 11208532105)) (node (lf 117111478853827) (lf 131953475846196) (lf 117111478853827) (lf 117111478853827)) (node (lf 140203773485287) (lf 9371999948313946046548) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1433735) (lf 1080958476085461003) (lf 7305793452179133595690) (lf 1433735)) (node (lf 7449600047) (lf 8043645193033766928412) (lf 7449600047) (lf 7449600047)) (node (lf 13758980237) (lf 8265123229802647207990) (lf 13758980237) (lf 13758980237)) (node (lf 1720444884563509310) (lf 765696606900404250) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214797333) (lf 1035937874518523976) (lf 2214797333) (lf 2214797333)) (node (lf 11437512784544503578662) (lf 7379517379178834346028) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120967253) (lf 8043681241621995257920) (lf 8120967253) (lf 8120967253)) (node (lf 3195173) (lf 7305793433487435923464) (lf 3195173) (lf 3195173))) (node (node (lf 12819095703) (lf 7379472332187444281368) (lf 12819095703) (lf 12819095703)) (node (lf 69823350956087) (lf 1035922479141126188) (lf 69823350956087) (lf 69823350956087)) (node (lf 13134604253569890156580) (lf 8855419050058031251528) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457357) (lf 101165404733460) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740205143286557491204) (lf 819738704393715736) (lf 7305649331493499338784) (lf 9740205143286557491204)) (node (lf 1515657) (lf 9150638986443679940632) (lf 1515657) (lf 1515657)) (node (lf 12027736546106338197510) (lf 9150620987438333214772) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 202317723713584) (lf 15435874404) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1187981) (lf 1080962874132037643) (lf 999906881764573252) (lf 1187981)) (node (lf 62125695672337) (lf 8633995046589074866204) (lf 62125695672337) (lf 62125695672337)) (node (lf 14966972619) (lf 9372062982216054931510) (lf 14966972619) (lf 14966972619)) (node (lf 3260675) (lf 720650709317615624) (lf 3260675) (lf 3260675))) (node (node (lf 50031738724379) (lf 15033491552) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651826838) (lf 7379562415175108132908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275482) (lf 126456722931776) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457325) (lf 5682272791614206427148) (lf 3457325) (lf 3457325))) (node (node (lf 123705863938201) (lf 6863008534118911098904) (lf 123705863938201) (lf 123705863938201)) (node (lf 140200551866551) (lf 8633895980591412068404) (lf 140200551866551) (lf 140200551866551)) (node (lf 135805726941383) (lf 9371999941716876279880) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408225) (lf 891803990382395412) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 828750302432985110) (lf 1106053)) (node (lf 15235113123) (lf 864774698050256920) (lf 15235113123) (lf 15235113123)) (node (lf 106115691389089) (lf 8265042163909842763828) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407411962059) (lf 9150621000632472748108) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 80999653353768227677749252) (lf 819740903416971292) (lf 7305703376888051138596) (lf 80999653353768227677749252)) (node (lf 8633913990596238000266) (lf 8043591149838238384156) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663051) (lf 7822320307239519846454) (lf 1663051) (lf 1663051)) (node (lf 135255098540210) (lf 1117012562409193562) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 46732801155093) (lf 12483354682) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187619) (lf 8486484144393913319452) (lf 3557187619) (lf 3557187619)) (node (lf 16175079569) (lf 9150503897146556252218) (lf 16175079569) (lf 16175079569)) (node (lf 3211535) (lf 5903651732698609958920) (lf 3211535) (lf 3211535))) (node (node (lf 10477894764999764770828) (lf 128651921014884) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 34638576050203) (lf 9150503889449974857772) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862815) (lf 9372062987713613070400) (lf 140202833862815) (lf 140202833862815)) (node (lf 3506491) (lf 7010501415318493364236) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 7305766419586253045782) (lf 1409359877)) (node (lf 56628540203047) (lf 8265096191712208519192) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161633475) (lf 8265096207105371308084) (lf 14161633475) (lf 14161633475)) (node (lf 61030076833839) (lf 8855446078252865290324) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 647199) (lf 819749693805658123) (lf 1071957877524906022) (lf 647199)) (node (lf 11611185293) (lf 8486322014807327686684) (lf 11611185293) (lf 11611185293)) (node (lf 8043708269824413548682) (lf 8634031089679745056822) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114783927) (lf 1144042956669141092) (lf 17114783927) (lf 17114783927))) (node (node (lf 711652314142883974) (lf 105559827677195) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11363716796102272647188) (lf 9372062967922403770396) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 981901281160872082) (lf 1080966172667314234) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3195163) (lf 7231889363602151653384) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 7084252369413516525592) (lf 4228112411) (lf 4228112411)) (node (lf 1532061) (lf 131952938975276) (lf 1532061) (lf 1532061)) (node (lf 7181475939) (lf 9371900862525073948744) (lf 7181475939) (lf 7181475939)) (node (lf 3293509) (lf 693636807732150292) (lf 3293509) (lf 3293509)))) (node (node (node (lf 73735) (lf 3506559) (lf 7305658335394219212826) (lf 73735)) (node (lf 1450151) (lf 8855419023669752184856) (lf 1450151) (lf 1450151)) (node (lf 117111747289221) (lf 8486484157588052852788) (lf 117111747289221) (lf 117111747289221)) (node (lf 140203773485231) (lf 123159932829786) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1695919) (lf 1116987274916986924) (lf 999900284157935664) (lf 1695919)) (node (lf 16040468655) (lf 7527172387765978988572) (lf 16040468655) (lf 16040468655)) (node (lf 1695823) (lf 9150566945342316298294) (lf 1695823) (lf 1695823)) (node (lf 140204310257855) (lf 855777395541000234) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 101715631349911) (lf 1144024265575612488) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091751) (lf 8043600165833586163756) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120868889) (lf 8855337980866691924032) (lf 8120868889) (lf 8120868889)) (node (lf 3227943) (lf 720652908340871180) (lf 3227943) (lf 3227943))) (node (node (lf 35736342732825) (lf 9150359763266782461976) (lf 35736342732825) (lf 35736342732825)) (node (lf 96114251527134608856825886) (lf 8634112148975479734316) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 61029808136231) (lf 8855446071655795523656) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178841) (lf 738678302235164692) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13490004101) (lf 954846693215076376) (lf 7305676353091263610912) (lf 13490004101)) (node (lf 58826892337187) (lf 6715389547731715719196) (lf 58826892337187) (lf 58826892337187)) (node (lf 1035941177416278150) (lf 7822257256844736544822) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1974449) (lf 17046683748) (lf 1974449) (lf 1974449))) (node (node (lf 1319057) (lf 1144013269854748683) (lf 1071978769453793374) (lf 1319057)) (node (lf 11216124835161333678096) (lf 954848889621086236) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040845519) (lf 864793389747929146) (lf 16040845519) (lf 16040845519)) (node (lf 3449251) (lf 101164196724744) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897410068490) (lf 15435874315) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136901614297269) (lf 9150449846254446313516) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245066907) (lf 139650862661696) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244337) (lf 7305586270103599759372) (lf 3244337) (lf 3244337))) (node (node (lf 123705863905425) (lf 8043600154838469885976) (lf 123705863905425) (lf 123705863905425)) (node (lf 140200551833759) (lf 7379535397975390371892) (lf 140200551833759) (lf 140200551833759)) (node (lf 16712081639) (lf 8486457149184428113996) (lf 16712081639) (lf 16712081639)) (node (lf 3375461) (lf 891809487940616212) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 6272631657866327261206) (lf 1597573)) (node (lf 55528357404707) (lf 9371810764144247308312) (lf 55528357404707) (lf 55528357404707)) (node (lf 869299194036617376) (lf 8855337974269622157364) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 130857656139978) (lf 119860995244116) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 112711552835717) (lf 954848892238331932) (lf 1071957877390688292) (lf 112711552835717)) (node (lf 26941055131661) (lf 8633886960198017777692) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979639883) (lf 900819987743703094) (lf 58829979639883) (lf 58829979639883)) (node (lf 958517) (lf 9372026973210245202010) (lf 958517) (lf 958517))) (node (node (lf 83418980840614172431630340) (lf 1008908580441292858) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550840499) (lf 9150593952646429409308) (lf 12550840499) (lf 12550840499)) (node (lf 1080987069697327248) (lf 954865382295502906) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3326223) (lf 6493974564656153624584) (lf 3326223) (lf 3326223))) (node (node (lf 1279039888305586188) (lf 136348502524004) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1414164371814563866) (lf 8265096202707324796972) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1008928926708908190) (lf 918844281857867848) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277119) (lf 7010528436916257636364) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 6125039693076896153626) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 8855392002071987912728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734143692867) (lf 8855392017465150701620) (lf 46734143692867) (lf 46734143692867)) (node (lf 110621361574202983892762670) (lf 1117009263874310228) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1187975) (lf 11543830572) (lf 8781541983078813581350) (lf 1187975)) (node (lf 3288719399) (lf 9371765730346996776988) (lf 3288719399) (lf 3288719399)) (node (lf 8634058124478159274122) (lf 119858981978166) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 206716307161204) (lf 9150639029324633423974) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1253401) (lf 1144019867797536832) (lf 1253401) (lf 1253401)) (node (lf 101167217918116) (lf 7822230229749414133804) (lf 101167217918116) (lf 101167217918116)) (node (lf 5704818709) (lf 9371981919621785370682) (lf 5704818709) (lf 5704818709)) (node (lf 3375389) (lf 855785093397463048) (lf 3375389) (lf 3375389))) (node (node (lf 6375858207) (lf 8043483061248158040088) (lf 6375858207) (lf 6375858207)) (node (lf 1482925) (lf 981879283478380588) (lf 1482925) (lf 1482925)) (node (lf 15772475619) (lf 126457259802696) (lf 15772475619) (lf 15772475619)) (node (lf 3260743) (lf 792716001010696212) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122439) (lf 702645113813434392) (lf 7305703371390492999706) (lf 1122439)) (node (lf 12416589989) (lf 1035911484024848408) (lf 12416589989) (lf 12416589989)) (node (lf 954873085387358340) (lf 8486511179185817124916) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9372026984762366017710) (lf 136354072559706) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2214731789) (lf 900818890580885556) (lf 7305793455477668479024) (lf 2214731789)) (node (lf 12819226791) (lf 8265042150715703230492) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 1035927976699265078) (lf 6375989319) (lf 6375989319)) (node (lf 140204243140798) (lf 5903588682303826657288) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 87971199107208) (lf 14228185172) (lf 87971199107208) (lf 87971199107208)) (node (lf 105015642841255) (lf 9150404810258172526636) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120770585) (lf 116561118134336) (lf 8120770585) (lf 8120770585)) (node (lf 3162411) (lf 792710503452540940) (lf 3162411) (lf 3162411))) (node (node (lf 87045020344130017658339344) (lf 8043591147639215128600) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 140200686117051) (lf 9372062976718496792620) (lf 140200686117051) (lf 140200686117051)) (node (lf 16577847527) (lf 1117002666804543560) (lf 16577847527) (lf 16577847527)) (node (lf 3359067) (lf 882793492458504212) (lf 3359067) (lf 3359067)))) (node (node (node (lf 106507) (lf 1008889888743620632) (lf 855785095008075808) (lf 106507)) (node (lf 90067113590792198824411146) (lf 94568469331996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 40136939708425) (lf 837769592960401462) (lf 40136939708425) (lf 40136939708425)) (node (lf 974931) (lf 131957099724906) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 12214919222) (lf 8781541996272953114686) (lf 1812111379)) (node (lf 16174686383) (lf 9150539909450900865052) (lf 16174686383) (lf 16174686383)) (node (lf 15101190345) (lf 7822320309438543102010) (lf 15101190345) (lf 15101190345)) (node (lf 3178761) (lf 999873890375335944) (lf 3178761) (lf 3178761))) (node (node (lf 120409073885339) (lf 16644104312) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639129) (lf 8043681230626878980140) (lf 12416639129) (lf 12416639129)) (node (lf 122060489244826) (lf 8855419045659984740416) (lf 122060489244826) (lf 122060489244826)) (node (lf 3391797) (lf 6272586616372495335436) (lf 3391797) (lf 3391797))) (node (node (lf 8265006124671624773784) (lf 8855256894083166552088) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9371810785588751483038) (lf 8264979113515059462196) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1892553) (lf 13691027532) (lf 1892553) (lf 1892553)) (node (lf 3506533) (lf 122058139484180) (lf 3506533) (lf 3506533)))))))
set_option maxRecDepth 524288 in
private def p32708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x481414251278116449a89cc04b227147662b591288477016c11d471b80be476205dc71b0175496607c925789d20362385c70b01352b0655383cf1581495617e80d8a4a7101c0ef52518106472a927c7b90dfd493641287af0f5a1032925c7370f7549261bf8368a48f109c91651c9a39202ea922c2c52339490e07c923ea4831eec3e3c83d0f8d48fe04582d101b112ee04684ba8e2b015c05d871510761bfc0368005234148f618380d88f7b1b242c6471981761c5438c883b105a1bfc3de806b000e11a291dc363080512fe04684bea473018c16980d8a46f13a42d35235869246d2919c349239548c601a809a8e3f1c7c05d522f8d920f6a916c60d094d48ae38a80baa343468411d522580ae4892914c39707a9489e381877680e3015c0385225807201a2911c14701c60afc8da51d3880e0bda8dac05723a61fac3ad8239001e00148da51d380ae1c1c39891d2a393472411e479f902a1e7a910c72d0e7146e600a80bb23721ba23b3c7eb0ecd487e03081d1026d1ed641687b48f871e8c3e1473d8fd61cf2385c70b01751c5e38b80baa3770e5c05d91bb02e5487690081dea4371c0c387521985aa0ffa13fc08304fd485e1e684088f23210c3c847138ece1fac38949e790661ea24e2c9c513ce30f408a8a9e938b2714089811715f5271651e8119138947f635f88418d8a20c44218840a30f1a7c8fe47e190861f823c7d1870f1d20ce41a88328e3b1c7405d5215862a0cd23d2c4090f4a1e3a909c31506671a7c19952118396100a907c6990d461afa906c5b52241482e18d83d307391c8e391883d0e01482634c8315073a1e3c427882f0d7d481e27580d88de703a437951fd862a47f2902c0bb23721d823afc83b0ebd480e4168756a4031d2c381c82d0e0547d602d91f4a3ff051c0ef51cb80b202ec8e5812aa3fb0ccc8c0839ca3f7213c3c751f98d3e0ccc8c786bea3ef1d843ba82f4a3eb00dc034470d907a1c328cdd19b05e944a634486c52252209a8f9c84d0d9d464634c9190a3e3445c3fb51ab8b9a1a248d587f6a3df454c2e651ed8106016c10791db05021d548f5c83d0ec147268e48756a3d3016c8ed51e7835a064405d80990e171c5441d870aa38f038415182f48de7021c02380a28dcf1d4c3ad86e70de61bfc3e091c6a3cb1c6405d51c7a38e01b28f1c0bb08d61c648f0c82d0f79477e0e791dd80c20d6409d51db841e08ea8ecc49500f9475e213846ea3ab03640138136a3a701a40018122a3a3025c179870d0eeb20f43ba51cf811a473627280d88e5b20b439651cb8e5a472641687188ef71bcc3bd51c7800e11aa394c83b0e51471602c803901c6051c8e1c069233302ec8cc86fe8e77205439d51b1a3621d4a8e0c1b5024546fe41d87528e6f20f439b51bd89de169a3dcc83b0f7146ee39b91b9907a1c5a8dbc74703c1061e04481868ddb02ec38c86ed0e5a0492397c72f102a1d628dac12300d246ce39491b190761bfa8d7c749235b20f439151ab909e209a8cfc08b233d4536046914ca3531bcc3ad51a78b6e469630786fd8dfa202a8d1c851101b210c40651a18eb602ec379871ca33f0b6c14a418b8112062a8cec20f0471062e082818aa33702ec3b9919990761c52410c66d0df31be44105197909a1b3288cc08903150ff6351911887f70ff406983fa8f1b192436e46fb8df61e328c0d1810f1d465603c8164a32321348c8519382de06628c8c6a30d9d44c641886f58dea2104898516fa2de1e3a8c7c8310eff210c3bf46f790661bdc3d48408a30b1b142d691851081213642686fd8dfa20fe41f86c486fb1acc1be86c2a31b45dc3f747a58dfa1e928c5c69f22f9462635586cea30f1bf43d2840a8fa71f4c37b8845908a1b128c2c8430fdd460e0ec840a8f031e0420586f70f514606427877ca2ff0cd48a8c6c522a21e028bec1d922f7102c8bcc7a722ef1bd442086c4a2eb0e3c361482990521a223efc7df109e1cfa8b9c6af0db945c642787dea2df213c417516d8e820c3641a878086030c3418080d8a2d700b401785c8a2d3085c16e8292a2cf0b6c14851658a4e14ac22580150f6220ec37251638d9619ac291c84d109e206a28cc519018a148a8b0c6ab079e0d3a8afc211055e0a4289ec4312279457604684ed086212fa8adc0c1018a167a3cdc83b0f3511c60328470a2b31efc2f2c8150e5d17762ee85e50d2d455e06580d10065455634d85d122a71b143fd9151906a21128a7c06509da11c28a6c4ef097d03c607881c302aa07f28a5c4f701b145260e3859ea28f16242d64205817e033410041ff840a03040ff51458d5e1b0a8a1c5af09d214828a0c0d3040144fe20e80f5061d44f604684ed096d44de046842b226d16860328485085211ca2cec5a101aa167289dc1c70b5e13a42d1513980be03cc248807ca26f133427284b6a26b139c2468470a2671b14204884110861e9a898c6990d8944be24e912d8ada44ae36287df2253213c41f512785ba0a52892c2130521448e24e8612a2431a6435f85cd10621fe642187f8a23f0a9488ec6c50ede208c423511b893a15ca27fc4ff0a26036288cc6bf0d9a20bc88bc84f109944561c186c2a22704340c251119cd2153c714510f8a5e14c4019510d85da19c2885c31b07920e6a884c21305b2092a883cd4d0ab235aa882cc990ab23302881c2ed0549) (ReplayFast.packedGroup 6 0xbb4153530d8232067239fd1fb0e7d4c2e1458620a6131d1436253078d3e20fc18a91fb07414c1618a83a0a607084414953019066203a97fc4e925fb145c06c52fb89e21982908c2db075a484297cc05b0f8247848d491e5001608ea97bc08509ba1f12404c5d910121a2297ac04f01494bce1cb83daa56f03dc95b406d88d6493c03652f1838e03dc92b52ef80b220a48ac812aa5db065404b52eb8b7e187a974d24f00d54b9e240848321bd4b9602380a4a5c707240828182a22715dc88952e186fe04f2091c1bb0692048a96fc54508c14b760c18187021a15f28fac29d041647d296dc1cf026d49de2e39276a5b3159c2cf45ef89d216922f4c5e90bde1a5a96bc2d5061d4b5635b86da886b10d42198696a377020c16391baa40b020c163839724094b4e1a480fd23b61cbc09152d1803604da967c64b0db54b361049225236208e2965c061039e0362101c5af04054b2690d8098a58f074409a52c582ae07f2961c6550db54b0620a83f8a36f1ca48db52bf8c86188a92ec06124b94af606e803500d14aee16491e4a573035c28d52b78b5e080295ac1d307f14ace1cb81b702e54ac616a81d324b14abe0e9914aa55b199433192ab8b7e1892954c42308d1191632280d88e6b073c0308734a54f04dc0178470a54b10bc22f526389ee498a1b0c36506c21a5a279c4f308f1452e171914aa54713cc23b52a1812e046c94fc7250e1d4a7621484f308e1498e36c9262a537499c0ba52998e5a0492389c0e7032a00f43895297862a0e6a943c4e7250d4a561a083f88e270a7c389529382ae04ea948c4e708e14a3e199877f0f4e1022946c1250bca1bba945c4e70a354a268fd883ea50f10a4238528580621172941d18702354a0609287290e4149e63e291b6a4c70b8c33252478a7e0472922c40307621002918c1d30b3d482690483f8a45b18942e38232a457083c8df875f04720a141a09223872a0fe290ec1cf0275485636c83fea4130b8c36d51f781ae0fe28fac2bd23ee0a028f6c6d905c610028f3d1530b9d475e8b8856ca3a70e5420283f8a3a31c0c03451c9835a063c01b91f4a38b03bc26980a68e27025c3898280885f10bc21686968ea3089c3a88762a2cb038401f82a322c9468607b851a86df1f44415436786ce1a3c1b7516580fe4742385c07f0e15213e02d91a09097016c8e448498d4e4822423c0df23cd210e29491648dcf0174373483d835e471241dc2c123a520d6042922c905b021492347bd89c61ef2414c4db23ad208e0d79262903306bc911481780fe48c240ac2c523d901b602b806c80d3015c034406f80ae01ba035c05700d5173e34d85ce82e702040b9423980b608e204dc07f0135027603f809c8503020c1404175810205d20bbc08102ed11b602e846c88d70174235409780fe025a251c085094511a602e846888df0174237423f80b608fa11ec05b047904ae02c812a824b0164092412780b2049a094c0590251048e02c81228943021425044a5810a129204cc07f01310cde34f8336866b1a7c19a43398d3e0ce22a0c69d0a810a160418284894f021425346bf8d321afa141c0830505174634d85d08b971a6c2e545cd8d361732403c83510511fee41a88068f1720d43c547f3906a1fea3b5c8430ed51bae41686ea8fb320b43ec4751905a1d42392c82d0e491f1641d922a8dcb20ec37247af90761f123d6c7af0f591e663d787988f0f1ebc3c347718f5e1dc23a2c7af0e891fc63f987f08fcb1fcc3f247d58fe61f523e8c7f30fa11d0e3f987429023208c4084809904620223e7c8230f9d1ff641187fc8de3213c378480b909e202a401c84f10051e8e3d188188fdb1e8c3f647dd8f461f723f5c7eb102d1fa640a87e88fb720543ed474d902a1d32374c83d0dd11ece41e87b28e9f20f43a746c590961b12415c8490d89209e42386c48d1320ac34446f1904e1a2200ac6f100291bbe37780148dd71bac00a46e98dd20052372c6e5002947d6071805724390f561cb81b7058e0f528edc05b248947060818059238146760d69278a2d31a7c90a5167811645a28afc08b22cd453e045915ea26b019489a514381ee450a25bc08d096d02ae04380aa814f021c05344b9811a12e225ec08d0979092e031824a8533022c14c429181160a42149c08b05250a560458294a24b022c892429781160a5a239c06508e504d60308134827b018409e407d80be01f2052c0870149028e04380a28153021c054413780c204da889c089222506160448184830702240c141898112062223ac06508e911de0328476a21310c48a7475380c6442239ac2e3240d16f607381ad041e020415f805b01fe05340c7803723ea1bfc41d86e50e6a1d4c00a927902ea476c8ce85bd0a520e6493fc6ad225149f60a981e0a4f701840e181570269487690e8068a4f3020407f818f02e549de2e280328273018409c527589a61472939c2a90f061dbe411876ea4e303948fa526f838604ee030813a8eeb0b04073840705e51d863ba8760a4db0eec0fe526b8d16189223cc06508f149a6396879ca453190c37047a181ee14723adc7eb0f411d5e165805b036e48a43ab919c8e7b1cf43ad47578eae20b43ce47cb8f461f2a933c83b0e69499603f80e1054600fc04b526381fa05040915261805e118292fc089039a496292ec1c301b1496e097810ea40b)) (q (ReplayFast.packedGroup 6 0x1fdc405860e86df0dbc26249938c5616ec307498f870e01ec0b149038036498246dc08d01164aaa466c69f1f2d232e79790af08fe42c245cd0a72166183485b481f8fe6207a459c5b70b9a22ae9958800912f1a9c8fe486b8b0e16b22c2c91b10d6225c2c288ab0d86264c466860b0196032406386b10d5e232c333840311b618d41e990ea915721ac1de80c9018e022c45c8f81115609e436186af080622cc1e990c4917321ac45c816f0d86264c481827912f1240e045808920b522e64358903117209e44c78f818d86264e046808b24d5263e0468089245a263a481c903011a02249164903a28a264a45cc0c9018e022c8629145080516162c283bd112e240c43588d7116222e47c08991112a3eda7c0c8d7077a22c418d816f207e3e044d5503f8a16023404586250a0a3b3e2df86089173021c044895d012a22e481f89909173268c4ae80c9018e021c0158019112a244c4b48461080626c422483d31f591616481858510d6225c18d88b91d9e22544c888d7208225740438089012a40fe0b78f829d9f22544c888d7019602f404680870032022c0148ecf1356188c4d184d508a614841de83b90cea22c447a823302de089481f4ecf91ae09e444a89911d9e05bc82048b99206161446b8897063625a434e88b9104e20449d889ab04f222949c589b1078e4ecc4d486b50dba18a430885b713454ece35685bb22514ec6046808b0c4a16cc2df91290d5a26a23c6c6b50f194ebe3508905878e1b7245cc08d0112149429385831321229634e831b07a64e2a2c2c3bd114a241443585850196031c044896d0b3e22e2482c08d0112161c2c0886b120a1b0a484c5b50d3644a2482c6af12da25c42c48988917305bc833458590d61b0c06580c7011a022434686af0b4a161244bc903121e21ac48283bd112e05bc48488b8920b21ac0468089120a48b62c190518d1a1b0a481d3ab1205242604680870032022c044905b1f0609e4150890920a20ee491653ad83f205829d5c6a7262d4ea688b86cc9f6f0234043802b00323eda9d3c3d321994e9631486e0a74711242e553a1893a431a9cdc59f0dc1425631486cca09f4e3441850439fb63f3c0c88f6090d721ac1dd88c29f6f1354282845e91cb23947ee83971f6d3f262e68f918ffa1e0a7c2c31302260cd27bcc313066921ae48d83bd083621aa7b7c30d242521ae452838d00320e1414d9395010e00a404488e51f223e147e48f6f1ef20504435823311063f661128f7a9f2323940438397081e3e427e6cfd703223d627e4c29f05420654821825f20793e1604380891eaa0a7c1508fcd04be3f1a7becf6f1efa0d247c24fb7810e02247db8fdc9f4b0a8414e8fa49f2f45449094f8d9f2e0a7c84a4f8184f23b3a489c08d011216442c048e58116244c472819103263f62472c913010e022c7ae818f1f19227e043808b011205bc04a903f1f020a747bf4895811a02247e44877912a227c435811910ed227e08a811311c922564308895022e227a826c5b704f2127430a5041877a22c281fc087011602247bd904d053e413a7e4c52d0b053ede7e483491f6e402c0ca8f6e8bb7176c34b4fc9810e022481f8fc9032a3df27e5c8270df219aa767c08b01120e847679288927f209c3fe85ca9227021c04580891efe41040ca8fca91f324fc48983cd11f124fe1e483d3127d264e4c983d312091bf637e861086a30d449cd86be90432084413539f811a022c95f53918b6e17327eec08701123f467e88f91a7223f740c98f909fa33f44823539d8a4e44ae895856ea7271e1c9c9539b8df620e29ccc31522fd486e01a806b2436205a9cbc3c922f54e5601380c702794e4e41c86be9fa33f440ca8f84a723063c0c88f62923b162448e538f809e029a9c6c69f22ed4e2e13c9389907e47ec1cd5387842a085c34b532fa65e4e161e180a4a4831364213846f2482129a372c05b04121b929c1c4dd084e175c2375381810a136c3e2537f8412089a9bec0ed055a029a9bdc1cb075a060a9bcc6a90d994dde07a9375838a03629b9c0f526e3071c06c536f89ea11da9b6c21105214dae0e282d508320fe29b4c5b70b9d4d9e1769132906f1be441b52e9a5d211a29b2c14b1ea547d630691f4a6c718342515361a3a21c3a923c043248d4d7e04582db01b14d7629f85608e47120c29f872300d54d6e07e81031ea91c8e391811ca6b3042c88c46ed80b21bb2910c0fd032605ce0da8173244204929abc29f041e09fa9aac05100654d4e10582a104fd4d462e086b90d2d4d3e212842321c11d8615e82f30ec209fa9a6c2bd04160a74140534b8392041409e533789da4cda9a4c1cb075a0b6c1fc5347875a457a9a2c6b306ee1b0a42bc7e510ae1f8c408862d0c1e19f4365534381da029a3d4c30d0f51433613c862d21994d062da85cca35716d48d5533f8fe2215a99ec4530a954cee34f883ea6731b143cc839ea66f10c423947d38fa6150299ac5cb26671fcc40744638d3e209a22cc459003e118a998c8270df219c2997c0ef014d4cb6189932b8f0e0cca994c52d0a894c9e1b784c8a64b14b42a4532380f6059a990c313079e0d4298fc8271022185298ec31d067d4c6e3c9830d22d14c6635193178d3247f298ac4b10af94c4e21e8542a47b19f42e542fb85f648f2988c64d01b14c3e4f3840a83e307c40f280d8854f) (ReplayFast.packedGroup 6 0x3c4407e80631e66034406780cd0042106ca0b81250e561cc48f5875b2352488478d818303460e541d48f4b1e720b2c1a483db041e0a1411f86c70c6a182c2e986671ea1488602f806500c23c4407e81250e5646b43868025002e116c260922109a63ba2910c0fd007a48840c9809d02360e5414d83310789245e23d825f0a72019402f853f1e9e15340308f11028a245c940805f00ca3ba479280df253d4a0643c81ef27ed245e23d8025002e134c22d425f80be01940308f11028a0334010942304be3ba448b8f1b030a0684387491780be01940308f11028a508c12f8ee9017e005c94080a3114225ac0b783b5122d4a0602f806500c23c440a2825f1dd2069c387c15f10f1097e02f806500c23c4407e825f1e3606d4940942084bf00f402f806500c23c4407e80631e66033401081852232063408e87210e4a1ca43878123024a3d2c05683ad012e097c79c5423a652257aa10c03d03260472a0fc7250e71068e06680210345505e02f806500c23c440668021037606d47a58f1b0347068c1d38182a53f017c03280611e2206bc07e80631e66033c0668055253e07843a587490e5a1cdc411812306823d2c20783f9072a0e9c8ce8f1aa53f019402f81951dd2033405f806500be008400b818d031e505c0514f3d807a037c94f425f853e0a8479e825f1e5950761a48818a8371bfc03453bb8546026a7fbc3b707f13fbe1a0884a9e830f0c0fe4eff834607f2779c27922151c2e31783cf26f10d361a68f43090643b21a6c48108fa3d021a3c70b090201940318fef00ca01847e2941b00ca3fdc385814b057e1c2c0728eff037a3bcc8da834d068e21e41c8838712fe239c77dc6bf231e0cd2001c0e5057e1f1437686ff000601a2779c70b00ca12047fe470ba8363bfc2c3847b01a202fc032806300c2017c02a8ef51dfa3bdc7758ef309be06f415f847d1df64fd449993e9277614744bd84c109a60bc41768ed90e16099401f8ef0a777009400b93baa7d311ec06880bf0a4225bc334855927d225fa9fac06100be50749fa841b02bd507620d85b0a837017ca0d826b1ded506e240806504d63ff2a0cc20f109d4d86112833923d33e442e84965858a47a2498c93105da2592847c9ad05da24ea40bc0e500ca018c8478f9d00720a8c9b08816a82f501c78d4f3b9e7611f479e53f1804a005c22e50098d020cd277fc05f00ca3bfc77e900900c23f149f885af02be052c43c541589a64cba9f8d3f112dd3bfe2408efea8270edc0c24eff80be3bfc23d941327ea017c0308eeb0b5e3bbc0a48878a827017c77f93f128223bbc2d7896ea823017c03081d502bd4fc62d493f0908f0204423540f859648d2a06d1511ef1502e01a91c2a8134d8404c5407876a060a94fc195253d5016a02904b03263e52a02c195031e3e22a01c06500c240740a18fe0a80312c430f53f1a7e215644bf53e784124f9a9ffc42709413bb60668021030a0edc88c4edf9dba3bbc76c81911dd93b7676e8edf03263c5a76ec195031e3b729fec2250ba14a7e04c929f023901b6009800500d94ece18993b2a7f716d42e553ef80c2017c9f753e98c0625ea11bd2250dfe08dc3e243778d660ddc9f4528f86264a3a9fbc96f0a9a251a9f8d3f107224fda9fcc8ab26814fde30393f49f7b018c030805f27ee3c1c0a88fbca7ef018c02f814b028a3bca9fac87912de156c4a353f180be4fc47a293f127e9458e354862f22c54fd603290f309024fce3038946a7e3034406686c30d5e16929f7d01727de3bdc030805f02823c2a9f7c061202e017c7905017a02e051c0a68fc0a02f3f6c0a19016a7db08fc397812aa7d7051c84250f7a1e6175c87b489388121eb442c4875912621d29f4c06300c20c741b653e7857e213a373c6e704754f96348869504314f8e14c83b505254f86211847d08d14f7e166823aa7bb011c074807ca7b7007c012802b0062151e8878546a7b3455c23953d789ea11ca91dc2df24754f5626893d3885612da9e8c6b70db94f3e16180e123c915de2bb9118a79b0edc05153cb8ad205da917c1bf059e48ba9e4c1b5020604aa9e3c4390d2d4f16162823ea787042409e53c189e2185c21c84b89c031a9435386a1199239e47008e5d0b221b7c36d83c707de18a43278d2d1cfe1a64340867d0d8a20fc3cc880b073a183c0b484970b0138063528e790d4e3324340867f0d324f0c1e383f507ee0fbc6968e010b0e165436c93c10b7e1b1441f879922e20e6c2b68273092e189a9e0c97d12f64f02700c97d12f61a8436d86290cb2193c06c8e7f1c0219f424e91a48fbf204430747978fbe1e5a9e1c67f0d421a9473c897d12f61a6436f86dd0b0e165c2ca865b0c9e4f069e080d88fc720443f153c19cfe44bc700c50d1c014efe0b4839ca77b4ef49df89c1022e2bda9dfc113023228e29dec9e31536045461c53bb8a16117244ec06100be07e40af487590be21d408c886891274eec449811711394eee08a811311c5475603091d4a77320c43fc85ca8fbf1f942b7419b8fbe066a9dbc649276b1ad436d53b18d660e043615335888e4cae2db85caa4d71adc1f286dea4c311142e54f97838a4d7a42bc58910ae1a0c33f860f23461b2a42bc58910ae3e5a916c4b109a943162da85cb098a416e3e887fea083209c3e784caa07f16dc99a860e9f2f16242b64f818b6e))) (q (q (ReplayFast.packedGroup 6 0x7bc2d850bd80724dfa855c2d526ed05ce0818172a14700f49765097829a472241dc0e7107520d626e8834905b136441647bd837e1ef2414c05d10510ff634c83fc90bf073442f4985839a26121edc03d07b5424e0e7923aa1170f3c8c4508983a647b2843c0ef265d41e60e392b68aef07342bb495f85b6257a83bc1cd222541ce30c9166a0df0b64892506da23a0aa2835c04d0465417e25d84b90a5a41762158548a0af175c036417f82fe1602829c08101064c1281dc4f705ba036281cc225055140ae2249326a0471dc434f86c4a02f0c941b44ff787ca4f4238cc719000200349744fb58d2a0db27d9d1b300d511b6211846c9f5f059c09d4fa781de02a27d0c29d0ee91b9e27882dd0c361982036c06d0dcd3e7627b81d30db2168a7ccc20f27893e562249368937326ec4dc855313913e2680b8f0b202e05247904f519e9e37a43158dee9e9f18bc3168de29c2f391c2248e169e83207c3364577821a15da78dc05f01d2452a094c72f02513c5610482cb04713c4e07492e49ddb14b42bf4edb8b8600ca45fc5e127ad1c6e079871a90c70ffc96a83f890bf13bc2bc85a28cbf1714257861e8cbb197406b865e9047013c05148178096124c03e43478d4a0d1a387c31322510d1e2da93b90d7d026e2eb93de80ab0d1c02a809b0e1e1204030805f08f6033405f847d1e1e205c411826b1e263b6c78493e910be4fd478a886312fe16c41328f05054622fc1c88f4090c7018402f80cd0042154c2af942310f225ac0af856903de0614780485f80c2017c2d7815f1e0609940a781951e0a217c15183c310c51b960ca86e49da3068405249858af206124afc3a5229d21760d7885c92670d049a4489d8a6e1a5a387c347028a026c03180610e1e075443c8ed10b5e2274499839112fe154c4af85450d1a1a54769840b078e0dc436f88ff079e2612769c69922f13b464b78559122f0e444bf470f828a018402f870e90bb039c376409b868e026c0a2805500c2017c2408f0a8b7b0eec11982708137017c030809a856f06bc12fc0fd0249068e0de812480ab097c1a3806100ca0154818814300be026e0b1887880ab097c1a3847b004a005c13581a300aa054422e806510463e9c06e80370982026c38080688137037403280612056018c855803700421c3404c809b04ca06340c9909720be0a842de90c3259a4dec1a490dc80ab068c15b834704be208c02a4817804a005c21fc4cd226e033e994845a80ab217423d8025002e117426684c101fa050c072803700ca033c06680690dfe1c04394870d04ca205c15f8123087e3ebc7cc8055082e4b3495b83411fed10fe03280230132026c0c993bb05360a7c21f9053268e424a02ac06500aa3ed47d981bd27012176072803700ca11ec030815100d21c0438688231eee4fc4260809b054609948114823817e005ca0a46e58546025a21fc06500c2408c85180fd0245068e12f834703460ada102c2ed0819068e20d826b00ca4b9c072803700ca11ec06880bf00c601840a88483207242ec07e92710dfe1c04394870d0346146c10284c1031a02640d38fb083470194030903900c642ec09190f90b5e068c880906b0372049215bc065056e420c21f826b20f110fe1a3806500c20adc80e80fd00c641cc841825f280603340109271057e1bfc3af87290246421c21f818d0dca3e54a02937b030641dc1ca93568dcb0d1c12f82b700ca420c21f818d00c2407407e940300c641cc93886ff0e52048c383877b057e039405f801701460a6c179840b0f5a019476886c4887f0194030901d01fa500c031907324e21bfc38091ad0e1a039401b847b023a14e44119089088610fc04c8f9504ca41bc372808510ba133c845482380ca009400b845b0982134c04c8f948b7b019401082bf05960b1486e937b21850ade12f834708f6034406780cd017e0194031806100420adc0d781ad036206cc8189027202240dc81d8eed081e0e9c1ff81830b22069428d8521098216f215bc47b01a202fc78d851b0982148412f8347029a019403182b70cee16f485890ab04ca205a2dec6770cd205340718037019e0334032806100aa01a437f87010e0e1ca4933870d0ef60f6c7bb8fa7104620ec15f82f706823ebc20283f9074e0e548ce8f88856f034405f847b1e36148428d825f068e05340718037002e008c26984cf122e01a437f87050e0e1d343bd81df0b7a0adc05183c1046516f633b866901c600dc032806300aa19cc76985bd217a42fc16192f68b7b038c06780bf002e008c15f82f50536028c9e681a5052216f2769c06521c202147a745bd880a05340718065080e0afc17a8f5120a63b4c2de90929ea30afc06780cd00ca0a74966929521953d3e032806300c242ac81590df212e03f49a786e49e37097c1a3814d01c600dc78d91d10e953c6e2d4825f068e053407180cd00ca018c030802103c206340ca8f1b1f3a50147bb8183074e0ea47d792d31f413c6e0c680bf002e029426984cf122f02fc0c680170146063c0a680e3006e0334032806300c2015401082b1056e0ed40c1906d20a6417483590572022109491280fd122e1c0212fc05f00ca0d1c12f8f4287b706541ed49178106083c37443db81be026212fc05f00ca0184788847b028a097c29c853f1e9e245c1ed805f00ca018478881450e1d0f6e02f806500c2) (ReplayFast.packedGroup 6 0x1a748d388450fe62d742fc93350bee30825aecb5d0c6a31bc300933518352d763018c7296a3153c2858c46950b1a7424b8c6b104e2044a328c6528be1af42858a84961709249244a8598d2153c62e4a7b844a16ec54d47518d5e1b6a264c3b5150a1324a2693b70ea229ec577cba51c8632dc71d8aad844a16d454dcfc91f2929ee34f944d092e29ec54d869f234e2114314830d0db61abc65d902b17512a6e9db84971c7230ac71f4a7b8d3e4edc53d8845234e20cc31486db0d421afa53dce3919661ab498b4751950a1324a2693b7092e30f461c8c3b17ce1a6c2e78b0b1881173e356853d8d3647f2264c3b5150a0edca2693b709921d4429e8aef15122cac55c8b23089208942da83131156173a29ed44d076e4edc29e869d108a519c1868aad14f514f634e8b21156a16ec3568313108a1c3c186853d06691d4634e83b715222a7ca318a9a89932a14a2683b509921d445a581190d3a125c5a88e0f22a23de45ae80951c252d463018eb496975124a014751876a2a14264944d0ea11f7e3ef87828f9b3de45ac475182321a7436287871ef22d44a348cc289934edc24b8751185a2d2c6338c6d089202542da84c9288e1f323a8d3b7072a125c3a8869d276e30a4a33932798ca31a4615c5bb104e1abc40886db0c52183a614cc2f18522c2e35794430db51d4634e917710622c2c3a88afb18c92c2e6158afb8d4a1afa542c3b7076a2a145858a9314fa2bdc57d91b38d3e2e52585c3b5150a2c2c5d28df9012a393c61e84971c761a7c41587d1099211146d892ed0c023932585ca85076a2c2a618c04d01552c2e24b8b0b23661a7c618869f092e209c4089465264e2e5471f85f71c714c9e5d485f7174546ce6218c3918821a6c8d386350bee30ea585c69916164c64618cbab1c822e56112944096171a646118c43187216dc8d388450c6a1fcc61d92610bf23042542c3b7172a2a145854bb58d3a21143f985cf0b6a17dc5954a85876a0edc5ca8c31092e0edc5da8a8495db07e42d84aad95da2ab4815c2251f2b0c4c1994bb59f2a2ed45834f958d3a21143f986c50f0e2bb411294690a7e4da2542c3b714f6519c5424c3194ea125c54f8a9115362ed6224869d105621148d987d10fe613241508f94972b0ed45ca8c31092e2ed2709c69d2055383e3018e189c0f10dc9e34bb582321a745da8e07012a20ac3e884c9089239c2703ce0f044a4a02618c497264d2f565ef946517b12e5661883b51c0e2e5434e882b0fa2046424b946b0d3a209c40886c50f0e125c5ea946528d238442fb8e0c97ab1b143c38e12972b1a744138811092e2e54a338bd517a651942fb8bcea8cf1a74a314b95904e204424b8b99172e51942fb8b9496a31a745a84e07a8ce1a7441587d1092e381ca35c095098d381e34e86c50f0e046470383390aa608942888d9e9c27384ca34c2250671381e08c854f067208947035467a8d2519a5a8cb5928c62d42a34c69d25a5519e34e8bd528c62e62a32c5bb0c6a183aa31c44928a716dc49f54478fe6172a3a8c69d0ea246ca618c497288e0e546248c310ea3112434e882b108a469c3e887f3059213247ca80950126082c3a893529863312424b869d1862514c42287f30bf24cd4607532da65a1b12a30c4f101b1517e2fb8c68a8bb1ae480b506d812a41b2993c69d1696319c6168449012a4c9aa2dc05511f5516602680a4a8af138c8cd4781879e1e02a2ac82b22a20cd43ea86870a81514e6148c2b0c6a469aa28c4e50971513e10d9154a89b0fbca25c6b70dbd46ee8dd8540a893154c2888dc0a88f1a748d98c48a88b31a48e48c70a88718a48d354418b6e47baa1fc4cd09ca150c297852d097d50f635885f4a8771fcc9b4543989ca12faa1bc0d5080150d61bc8366a8671a6434d8c68a8631564733495780aa255aa17c05512a924be02a892ea85b1a6434f88f0a85705bc982542983960ffa284c54f1cc5034628480d8804b009406854278d560f3c36654258d4e1afa068c0d1097d508e08c9398a843460494b53998d3e4e628b7c3cd241e45bc94b518fa2d2463c90754178d6a17d2a0ac5531b81500e2a78e66a7ef154c6e14dd78a9e154c6eb53f5839204140c253f181ee14823c0c7811ef140268bb884510620c3480486bea7d3153c74053df8b6a24fa9e7c80d103a19aa9e6c5270b6a0c4c93f4e4b9c9618bc72153cb861a0ce29e2c62d0c6a3792722c62d0c6a39124e5c119022e272a8f6c55123d94eee2ac8da8a77304647bc87a908194e267d78164a6ff4c148c09212a6ef18ac7244d2d879a34b29abc3cd1a713d3e7a78deaa69f122c238532f862a4e22979d11725bd4bbe2a68dc0a5db1a7c96952e9900e203a972c6990d3a310296fc62f26f14b560e080d8a5a745dc418920ea56f1a7408c9280a53f1e44885529580aa237a940d151067149f62a6854f1bd9226e02a889aa4e31534609523b80f6057a109c21305b20a62910c6af0dbd48162a6854f1b8947b62a68a22a3a3070410051c98d3646ca8ddc687066946ce2db931ea2cf1a8c3538bf2a29f153c628514b8a9a153c610512580a24b7a889c1b723753e960db92048dcb039c3724f8d9f4a3e32880c07f279d431622290c4a1c3038c93e50df837a4bba86ec2c725e51c4e15e87129e37021c78d50cb807e4eea42bc62d10ad430e0dc93caa17f)) (q (ReplayFast.packedGroup 6 0x1b7a9e5c38d02cd4f1e293911aa7770bb437b5273a4e60cca9d9c6a70d4a32d266eccdd0a9a32926b1d3b31ac5452e8a58c2118c61534620514ba776452c2ac8c10a777305c2a98c36a76715646a54cb19962154c64e537985da4cc2902c0bd01961482439c05510e52ed65da9205277638aa999cbb5240a4ba47154bb59c422ed4735532d8d461a9c3528ce8a64f04dc1b3531f89de13c43a853098b7618ac30853018d4e2fa2976cc130ab62772974c55d0ab2288a969ca470abe36ea906c31318c90cb6195832d006547f63538c88a35f50e426a51a589aa03bc29051a385a20a4a8bfc0d70b3d448608e91af03c13f2641f917122353a9621584b89d4315646e346cb909a1b2a723c5250a912c2e35c8b0a9127224c3664e13a7961db2707c62d0c1e19f43664c6d98da067a6c2c6290cd9336e176866c99b345e42064cb785460ce2638c2250d4631c225ec42b097931ce1768225251d31c6615920e91571a044554c6d8d3e4c22635c5591b810bfe17f827098cf08945e04c658d3e45fa61ec69b28a51e0608981d70f0130b62dd8eae983b08942fc4bef8d722d762e1869695df20cc57d47df8d324b4c62940258fbe2bbc0124b5b8cfa4c5a5a5c6a31cc12d263528e7c804b12f421584370a86009259cc37f17452bbea1f80248fbf4ca401244c98a5a01442a440258c06132401283b5187a39349768e4f276e513457745f98d3e4cb2254c3cf22650e8e31a946523464de2012c6030bf21f7c26483a3076a4edc59c8497004a18a4254402589ca009259cc4bb259e1a8434f91fd1c551bde37b86be8fbf2ce426485f90fbe395434f8497234e18d42fd8e468fbf13243ef85f8967313242fc8e4125da38fa4cbc325075d1f7e2fd869f0f9a4bb472447cd8d4a47f22fccc330993180c1d18b5b074617e49db944d09921f3434e87df132e3afc67593cd1d35265e2fc84c90fbe51349db93e91d4a173c66d47df96963ad23e6cc6718e231b42e78bee89930e8c5ad85f9289a4edc24b84c90d5e0edc36d86290f9a1a748d3869d132e046441f86c510161e1c3078f790b76337a3e6c6af0db618a435e93b70d3a125c5a444c996720e8c2fc84c909ca51349db869d092e009431483b7234e265c08c8b5d0fbd0096012808d0dc20fc43e64b39876217e41da944d276e125c1db86051672481454c4c098d3a45da5e5c22522a92e9622484471b452e563c38b9496b713945ad4ba3849251725cac68106652d6e28584ba9697153c7504b4788921f4a595c095033d27b608a89ec95df2e9461e8e3b1c8632dc7268ab9844a1ab49064a9f844a4ada544c69d28a90e8e5ca8a89074651349db83b515de1a7c60e8629289a4edc24b8a9f24420e9c2bf852516560c4c5a58ab91c7216ec5a34b4b97422e8c2db8b478d5a30b2595c49716a62ae46594a9f892e12a62548a9e96471a3436f44a98d3e2ae42548e38957316dc112860f26664e4254fcba117522e8c2db8afb2602183a544c3a3172a307431493b7092e30f461d85bb0c1e203c41993b718762bec3018c4087472e541db944d276e0ed41d18b47153e2a245918b2b155a2ae25a3cc1d0c520edc24b869d276e469c4cbc69d164212a62dd91a487472e5426483b5168e125c1d883a3289a12a404689970c062d2a5acc5b50d4a44825a5c119276e2d641128b4b1d7e33ac7bc87830ffa4d025accbdb0a162f2a4cbcc1d0c9a2d6c4cb8eb524421f361f9850f01b10e8e34e8c1d0c5251349db8c0924420e8c1d3857f0a4a1f345ac4c2da5d2183a5acd1a71b0a4ecc64647cda89a4edc08c869d234e31943e68bcf16b21df42dd83130d5a1bc23efceaf19c616ec3ef8f7898131a748d38c08983b1b8436d868d074e15fa604c1190d3a30b4a068ce2968f4edc5a38c6718da180c6388347088e181460e4b478d3a4edc24b8b470d7a1abc36d86291693469c9934b47876251349db84970a162ce659c8c0b0a9e302259ccb390d3a21143f9917710621e9c5a38c6318d231bca2281d926820a742064b478d7e1a942a78c5e96732d345a38b490b9e2ce2615c8310efe0ccc3429120972b180c1da85f918562e546194c5d9f220ce25cace270d3e2e6c9768b951c7d30ae6218e4f175646cc7204bd58d720db25dac5531b752a1e06981fc8c031fcc99a45f997aa17e41da8a8718560edc54f8a89166208945da84470c022b92615c3b716452a1e5ea85f9076a30ac1db849718ba2a1c112869d28812a1e34e8a8b151a469c31a85f7150d317634e8aa3154a469c31a85f7153930ae1db8603164d2f562fc84c90a160edc2a78b048bf313242fc8bd50c063a025e5c54f17952f562a7850b1ccd2d6e2a985071bb52a16047819e8bf30ed42648a8502321a7424b8c2b17aa31744228827061a1fcc4089469023217e47bc8b6128ca17dc5ad4c5d97aa046434e8497108a209c18688111ef2338c67294650bee337a5eac1190d3a125c62e8845061a0ec45ea94690c062dda5eac69d104e204442287f3064a319430185f997aa17e499a8b8898bb31741d886031b113176192849718ba319634e86c50e8a2114186811906720cd4342931f04e60a8414e930d226605a41e383ae98bb180c5e94c2d8a162d72615c4c9150a30a608c869d20112d7608c869d0a9e503466c4a85950a31325a8c2e722652a1624b8a8516a2) (q (ReplayFast.packedGroup 6 0x207e335881f0b95563ea3f88309e8318bc7a09340ab1b148425584d4ab17079cac4c3e3083d47c696f91f12681561e1119212a79f4f3c307558580a22fd28e6c1c1011203dc8e655838382060aac0c425008a1bbaabfc03701fe063c07181752a3a01aaabec1bd04bd55ee26f93e0aaf303cc02f81d324ad55de04582d901b155d626c842708d155ce242929caae303fc0d68174842f0a5414882170c3d55be2d581b321c155b608289848e4700dc391556b837a04aaab4c0ef09ca133c052801f096d3efe0a681471f7d559e3218620a79b0f1c9e649078bfe241a985c5bf26154fce02a93f2a77f15fc18d93bea7d740cc9f58f44aacb43ac2eb90e4aac7125c30f556180aa251aaafc06100be0e340b1555d844a4d02aadc1191ef1556618a839caaaf0ec41de8182aaab04646325553871a059241bc8370d7d55460a0840a8de30c543784f439e5e175c7a1434f86360f241a746e5807a1b9286ec1b721b90ade0a082b68143028426a4f1b83a63c6a865c0e12195428e06f90a2a8671a7ca1951158d664452387c69f0e1d08de02d8236a533051494c522b858a48aaaa7c7590e0a01a4002823a996f45dc42287a7061a32dc206554d8d5e1b6c1719220aa971abc8ba5549822645a2aa3c6b50cb61b72aa2c11922d1550e07b9206aa83464ca9fd16d22d154f6176948927f954ee0fd9536a6234c3c35f464b8c964c42a9cc2d726e554de1f483e701b154d617e841e8f531ea4a7c51898b124622a99c62120de17d2a98c087011a1352a97c089011a160aa96c36b049a0dc2a95c12f06d954a61b59527848a50a2a92c68d0d1e043a074c0e9014d3c260a681411e11548ea148366aa431a4c345836aaa3f090410c494b8abe252aa8ec7370e0152d635194b48be317c434b551b8a4e1502a8cc5870b6127be1e689ee99bb074c1ff4c9d993a3372a8bc52d0a624462a8ac1c1223133be6778d96aa2707bc2d881a90aee1512a88c31d26a10a9613c82a4aa03357c2a98d4c874712741d150f1853a1022860c6410c414246909829d252d3e7e87190ef0d9243c27c6cf8d21823e7c151909097eb0234a804bf387922fca0bec17d17e9543e1688294aa1b0b4416b8620aa170b44148550984f20e6aa83c1c9026d54161088296aa0707240828134aa0310ac01954f38856347627284b69a0b53cc68285531a3953ce2a794f2a9ff035c14854fd85b60a6296dc60d050110de21b84b699630db496d8368993b32c42ac8c9ca9570304a5552e58d3e4b92a7dc2e30ccd4c86355932099df351c1e48ceea9f30f3420554f7a93e397a0bcc1790afd327664b8c9d0a9e3292a6dc6b929be1a5aa6bd4d729b553d61e68c74a5d30c549c552d3a5d24b4aa79c55919fd53c66b283cd1a4153be1b694ed82121a5aa75c0c301820ffaa74c6250c8e0a42a73c321064600caa6fc32729bd471602791c4a9cb2e245e6854d1751538e0e88164a9c3030c0628666a9bf0ca401954dd89d2146a001c05b0005536e67d83d3192153660978366a99353246ba5271a4e230ca6c1c69506d1358e1e683cf18f1337666e8cba9aa335446ac8d650a9a360a6a8cd630aa6153c6a8547d879a0e6aa1fc3c9141d47b6a3e8a4699e747b4a1f471980ba1c62643ccf307a6321aa6bc3cf079a320aa6ac32906d1534e0e283fe98fb0c541898c7c9f4b083c7d254d1879a4b7a5fac5350afd2f8e5f183d317e9533e3af8746a99b38b46e3855514a5532e6af8d4d0aaa2842a64cd5f0aae2842a63c533097153167138557149937066e08e26a98738ac52885551b895306a6085530aae273aa60cb7b0abe2742a5fc5530abe28caa5ecb7d0abe274aa5dcb9b0aae274aa5ccb9b0aa62df2a0ad4151c4d387e70f85531b71370652685551b8152de189822523d347a419954b58d5239ea200c0c301821002a59c42908e952c62db860ea95f1a8c74354ad8a4e35a2a52c4492949224e1768892a95703142d354a9879e213496f54a7879e4d9aa52c4471b4d528e22484471b39528634d822523dd527e2938e2aa93b18aca20549b8a1a13ec06c47e38fc6446a76dc55d149122ae45585cc8b83170476d4bef97de00ca228c4510a915266343856ea92f153c70f54958a9e2e6aa49c43d0a9549ce1899272a9230f1c8bd548f845a08c4019476b8ed61e9aa46c6a7198551eea3d9102a8831a6c8bb883f28822074405866d053a384aa45c557148d51160ed917aa75351143be51d7a3ae1fda40dd3a91035522640087f90f5a207420494550cd9521e34d9366a90b161c8f95483878e4d9aa40d1770f4e0812939c22524e551fe34d9176a5031a6c940547d8b122912709c5b70c210aa61128e13055151ee9c88771100122ce11288b2a8f31a7c1129477908a0c343f9947586661a142e6547385da49369268670a8cb0bb4886946508111ea63d48334a8e313bc2cf44f9a2a64da2068c4f901a151be0188536a8db127426246018c022112a35c43508f151a634d9440a8cf1be4886543fa87e36a2a21d4431b75519637c87aa982f155460b54638c52161c3a8545d85da5172a2fc6b50db95176a23913328ab18a41e39172a89346b43dd544785da2082a22d1710add510e2aa8a46a87f156c51954398b0e0f1c910540d8d5236fa175c58724410ba617582e90175500e08b8c64a7d313bc25c53cd8b0e) (ReplayFast.packedGroup 6 0x248f291cb2406003c11f40098012002c9f653c985760b4c16a8f5b1ec6083c1a4823f0e5e4f22b20d64103c553b608394ecac8b3da4ad38f66ac8710548445641827e051c8e9c1351ea509fe15e829d23ae474c13f563f88f6036c07b80f31eae3b640a98070a5834b047b052439ec209347ac47c18f7e1f042f291a9024a003c11d51b183620b043e24f759eea055c7b042c5857e0b147af92431eb93dd609781311eea03cc7d14f758262018409f83411eea3b640b3835b06ba0d547ad91b11ece10d4b1ec48b252146c605880b909ae120426c84e11ed23db404680d905ba3d741078239236201c289ac43122694d567b0835b1eb510be2179354ac770a747ae562f89be58bc7b55639801e08e2b1bc35b1ec158d6098836aa8370d5c7b0541980b61c7c42787cb0026129a11ec0832831000611e884b237e0004a0d56338bae13848f0920308d6004c04d4ea5899a3a92b18c29d102958be26c8f69011a55e291acf5326ca48d2a6bc24d1ec150fe7ad935784b63d8298dc1cf252704ec8ffcf61208705642408ed8a04306ac81092931ead40860d6934b1ea93fd604d8f669f7309bc7b04f7582b23d827b8c5d7084613842374d3fa63655622efc3a50786457a2edc5df0bb5121e24388be8b7316e48214d3ba6ae3622647cc8f1a7e0f246744c8d99ca362c1e48d3a98ff31fc64683d319ed31fe1e783cd18fd320664783cf079a320250fc9ed287e287a4f6c9ed140533bea6b8cee967f052c0a881531f7129f607191fe94eb29d4150829d1ee929d67b8829f2041290e6b28ad30232302a4e8c9cb148527364e689d114fa045c53a49d18226045459f49cd93a226cc08c89cc9fb73f447fa85b91fb53fd620385b91fe958b60e181369c2f385c757561f8b2a4b3a90dc0dd24352be60e5810e954b10dc25b832f0d2d27c60f485b093df270c57c8117153927b64f789f09397272c4f68aa4a9eb0894603543d8b7e50f2a02c10b0305359e1e794f49a4732f469183c91acd34c66988ccd079235da99fc3a729d54b86a47833ea34f0074018845ea28f4cfc8a351338f5a485a7d1c16725c2057a1bac37526393dfe18d83c927151e9613c82ed0f49248e13c808d010e022c04480951f463dfc24e816f124540f634886249faf0a8414f8fe69fab1a6c8d34fcd812a132a7c5d07f028e40b20a1c1431ff11ea618a87a89e533f347e34cd99f1640f40c98fd682db076466c416b82d605b48dc4ee58d3e44ca771d4051fa93b867718f291dc20a747724f29853e0a8479445858192031c2c283f8932f022c04483ef132d492e046808b0c493cd61d8961e9e4f20a492590c29dc73b8c79382a31e690cbe018802f065d2d7635a8b5cac5700bc2998fbf8b063efc2be56298632044419a48218d322082b13c5ff221158961718620ac474d042ec821b046a09c2b10c4ab0c3d587e1dd8584824f03f409353938d4e4e4c7ca561d8996416c2e8561b8d0a0ccab0cc7b90fad01be0379617a49e55d2b0ac4cf01de139428e56138aae2772b08c5ff1c49583e11293f8ac1b0824b05c2bf0475582626992f4ac0f092c13856058376097ab01c11915d158060e985b0abff18145da55fd8d4e4c42afdc15f04de0582afccaff022e2a8aafbc557149147b68f68a52abeb1ae41b855f3862a09e41d055f18b7e1882af7c62b0cd557b62df864f0c4157ae13c947aabd30fdc09b55e786d20db40e794ef026d579634d9152920b18a448255e3844a30aa942c01d250957860729224a30f05bc8c355df8c9e3fdaa9cc4f72a71577623d92d2abb7193c3a8554389ee13bc975522780ae489a18bc3170669489e02c805d1e21459620382c122c9475e9139224a243562c1f293d1083e07d432550c181fa06bc89040e9808e03a282bc5270b6e11242e5849d23ad41161e9831b07353e0e34e869f13b5360e2df90c08b73360c8228f8284530a8c00980070eaa1c343a790cb045216e4220893e8c8319049754d9181160b74aa14d83832a3e0a67cc68d1b05323e6c88cf907a6323a707c4e120ad213632e866109ee1b7a33dc2dd053119e633c88110c1e383c33d884c8cf3215441386790d99576627384768f4b442c1e487a4abaf54dc36f504981ee16c2696cd731a5a3a1a7c9d0490326063c7c950499f0e06548244fd59faa3d9aaeacfd303223f7a7eacfe103223f527c1cf8f031e3e0a822c1932089574e41b8670aba3268c46b822511e9573e3a687789e0b054c0a48f04ab9b00ac22e4035806a025a081c1030249572e9c38290ab93072c1d692dcab8f13bc9e955c583a2570e2a28531026d57062b38184ab7f4e1c8af5227a44e0bca807c1b1201d12162429286ab7b00d40354f0182a6052478055bb8b661892adcc6a7193156de06080d50a3956d60b385b102be15141bd81d127853a962728ea4ab67060cad6c01b2b5956c618d839c9f7f07340c14f0983a204ea77acfbf1e123bd21b1c36306b6107aad7c7370e911d86105829d0ec156b6017845cab5705047b055a98c0e4f72a83c1052a0d569e276843108f1569697c846b001b0034ad1c013109d568621593e8ab3f138c31f559d8962160aacdc5910afd163e2c784e50af945b68b69192985730ac455c67d115530ae61586beab330144119559784e6188aacac4ef096d564ea5d8bb8ab23162c0ba87370fcd))))) (q (q (q (ReplayFast.packedGroup 6 0x3e921abc6170fd10d0e1ac8f60859b1b541b29244847f0b3411f8f5d09ae03140038f6304b23d6c0828f5504a6009c273873509d23d9c7b68f6b0bae06e411e42cd9f723b640729646847f001c7b1823f1ec20d64810423f89ca04147aa808104a6135c12c8f5b00b602ec39d80071ec603ec0168f69047e0a641ca90c3059908fe7b484d70102094c02d871f0f964794381860b047e15a4166423f89ae00bc00d84a7094a109c21284c11ece3d9422e847b09123b641ab8070800f09647ad805b020a3d54040825301f600b40db80070bda18fc39d823f09ae13d427b84f10e3e3d9c7b58f690f9615a48618427072e17cc253423f8c7e1cec00385ed020a3d540db82591eb60204084810704a600b4001823f0ba617a47b3834b1eba4f8c1a1860b0c363dac7b484df0ad250621a5c1b704a603ec017820f072e08f44b2817709b21d542b38f6923d612fc305828486874f8c30c861b0d2e160c7d9423f804e008400180d90c7e1cec00385ed020a3d540db82591eb6042408380fb005e00b43ac87eb06863da43de93e3229a3d742b3823e868700bc00387eb2c9e3d9c2f681051eaa020412981b704b23d6c02d81070212009c010800301b21d6438f87cb0c7e1e7c39d80fb005a3b34213877927c6199c7ae86c70da60e5c86e869702ee0d2c1a185b323b11de602d80030c16129c2b38fb30d2e18643bc4fb38da6169a3f5c0070bda04147aa808104a606dc12c8f5b00b600bc0838109004e008400180d90eb21c7c3e5863f0e7603ec0168f6b0fd63da42b490c3072e3d749f1860b1f4b129c21387648fd73d543de87e98afe12fa3dec05b0c16186c3bccfa51eb91d663ac8f6b09be1d96b278f668eb3000cb278f670eb213647b447598f7a143c28b93e90c86169231fc02f020e04240038705020a3d540db808104a609647ad805b0bda02ec01380210006135c06c87651ed61de43ac802d01ee49647ab8f5f080e0bdc334863f1ece13647b487bd0ba625947ae861b27c51ef633086650c2e1b4c34b476589be3d9c31fc5e92c7e4f5a2f6c021004e000c06d9206800f04147aa82591eb6008401380031eda001c06d80d909ce13a42728f671ed63da42b485ec8be7182c9f18f5c8bdb4e0c3f487bc800f3db42f68006858b568c2374007820a3d540408253036e09647ad805b0be61c743f5802f000e3dac16285d709e758f47b342c58d92094cacf860b0589001e2f9802f09e63d9c7b082591eb6175c02d81051eaa020412981b723ca1c0c8f0863f1e1204fc0ac9043000e3b6231fc2591eb6175c0828f550102094c0db8fee8be7138426e96448bdb3db412c8f5b00b604140178021004e000c2e985ed0d6a1ae409d82c50be6135c27184e11ed63d9c2d284ff252117ce30585d31eda3d540db808104a61c7405d87eb0e761d3431f86c91ed6550c09f81b701f60084013800301b2169c2d285670b5207dc0bb8f57079a078a162c1051eaa06dc12c8f5b00b6094c01682c48bdb174c7b681051eaa06dc12c8f5b00b604240838253005a1a5c2df82c5a7c63d741078397058a0a143068f69047a00bc01080270006135c27084b91ece034494842c58102094c07d876523d61cec38b817709c213742b38f6722ba3da212cd6370212041c016824b04b23d9c2f685f30d2d09660848107005a092c0828f5504a63ecc12c8ed92c920b140dc82cd89d23daa162c2cd04b23b647b684e100ba020416291c09f67595401380210006036406d8109020e00b412582cd1eda138402e81051eaa020412982c51f664706b2691c29f67009c010800301b217c60d680f71ead0b16001813f0275094e15d85f11eda00b416282530bc6092a129c2c504a63d7c160941a8be3594c16245eba1863da2166c5eb0be10b160108f5b059a3db400184eb05891e7636a86190d2d0f6636d868b0c3d0d5e09f800326ca47747b0424d8d8e3d5c0d7834101b602f47af8003028e3d841ab8f632c96101c1ec879d0e060934b284f1585ae481a45fc0e302a601aa235c2c925b506ae8d48f98800f01ac003846a800759749ab8f5b00b606ac78a8f63038a073c0e581d32cc23d5c7a98f5526b63dac07180811f66000c7b388bf1ec209ac9438f5f1eca0afc01d91c2917f138c26d8f6d117e3da2001cf151ec6072c7aa8081038a3d5c07181d31ed6073c7a9935b2cc24d5c7ad81ab09be068c00185e51ebe1c1491296649f6711ec2478f6500763ecc0d14f159e2a591a45fc431117d3c56b2d8f151ea6070c7ab80e303a23dac0d58407238216ac0f151c1acb63c547a981c31eae038c0e48f55010207447b593571eb60b2c02d81ab0e8e1d343e2954f09be174cad38f6690773f2c41d4f15acb64d5c7ad834905963c548e08f5701c650749669662accb098c7ac4f158e6246a49ab8f5b069206aca078f1501ca598e7ac82631ebd59860e281cf1eae051c7a955a789b6569c7b4565f81ca59728e0c1c303823d4c8e08f54a837506c7b1446d88da3d92b2ecfb91db11fa63f487beacb74d940a981c31ead596612d8f5aacaf10cc2a4565584b23b62b24c0e52c91594e1619648aca348947ac425384a63d82b27c4f508f1593601c9242ac970b041678f5f1eda03e42759238ac93095c7af425584aa107a12cc2591ec1591e7af93ed84d63d8211fc39702ed00260dd80590692) (ReplayFast.packedGroup 6 0x106407a83f902f607f20bbc0131eaa00bc0168083010a3d740bb8f6884d3055c7af82d70bda001c7a981bd04a603ec37681472b5606061348ed882af5974b2f80071ea606f41668f6700263d54129802f005a00342eb8f6d02ae020c0428f5d1ed20b740bbc4f10c360a640c084be82af001c7a98253037a026e07d93650dd9003697c800d08dd004e1668f67000e3d4c02c8253010206d49ab8f5b081e3d7c1a5965f0ba6004c7b584df0e3e1f0c162401382ae3d8c013840f1ebe026c010800306ae03640098f6d26ae3d6c00382cd1ece3d4c36c81772c5e03dc76c8f5710320d04922417780263db40ab8f630db2009c2078f5f01360084001965f06ae03640038f53036a020402c825301f61c5c39b84a70682100c1ca81770ace52aa253c08126ae3d6c0038f53036a103c7af965f0696174c129884a82af103c7af93571eb6001c7a9834902ad103e0098f6d0042009c00182d706ae03e406c4357802613ac7b6434b80263db42758f5f2cbe001c7a981b504a6020402c83570e3e1fb438b91eb26ae3d6c1a58f6106923d8c1a0809b00263db400184a71ed613cc7ae924526ae3d6c10780071ea606d4129802f00061b1c2c685670ad23da425f860b050a0e5420783f889e7001c7a9800300263db47af809b06960d049ab8f5b06923d8c7b084a71ed6009c01080d92cbe06d4129808100b20d5c38f87ed0e2e1cdc07d802f09e61b1c2c685670ad23da430d84be89e7000ca7084030c360e542f544a7881e42221abc0071ea64d5c7ad834b06923d8c1a08f5f0136004c7b682cd1ece000c26f8f6b0db249121a5cf5f01364d5c7ad82cd1ece001c7a98021004e000c0ab8f630696135cb1780d901ee3b6440c8f5686973d7cb2f835682af026cb2f93571eb60d5c0038f530042009c00184d701b203cc07b8ed9283a3d5a04dd65f00263db49ab8f5b000e3d4c0da82cd1ece094c07d802f0006035c17182dd1ec63d741a4839702ae0d5c0bb84df09b2159c7b58f69097e195c2d34013a6ae3d6c0038f53036a0b347b382530bae1384009809b1ebe597c279834906963d8a04dc013059a3d9c9ab8f5b0bae001c7a982d127923d72009c2cd1ece4d5c7ad85d7000e3d4c07d8021004e000c253801301b6597c23c80d91ebe0d2427484e51ec63d847b58f69082a488c7934013859a3d9c27093571eb6175c0038f53036a020402c82530e3a1c7c8d487c30136004c23744f3859a3d9c27080071ea606d4129808126ae3d6c2eb884a894f0b347b384e126ae3d6c2eb80071ea606d404082530682212c23cc2cd1ece001c7a980fb0042009c00180db01b213a42728f6b21be3da21abc0071ea602040da80fb04a6472a1a5c2d505b63d7c7ae965f04790c067b1935f1eb90bde0038f530042009c00192b101f23d8c91c83491eb50b36273802f269d09663978f9882af1ce4901820f020f0d2411c4007805e0b347b681070eca001c1668f6d05ae3d7c1708f5b00b604147aa82e31ec60b747ae8397041e597c12c808104a603ec7b0826f1db20c0409f904302ae01c47ab86ff0e0a1c1c203875f0f36499c3e2874d0ef60bdc1eb81e3050a05dc26c88568603001c1668f6d05c23d6c18082dd1eba476c1a0800302750c0600382cd1eda0b847ad805b020a3d541718f6305ba3d741cb820f05ae3d7cb2f825901ae020412980fb005e1d5490191eb0e6e4794142817709b2182c1804107800e0b347b682e11eb60b747ae820f05ae3d7cb2f82e31ec6035c0828f550212041c12985d30bd23d9c1a5873d04750b3600382cd1ebe0b441698f5d1eb60d5c3aa84790ba6259223cc3570eaa001c1668f5f05a63d6c1688f5d041e3fd400380d7005e11e21abc1051eaa001c1668f5f05aa3d8c1688f5d072e0b4c7ad820f04b2035c12980fb005e47ac39b828502ee182c30683018ace12fc7b442cd86023d9c1668f5b000e035c017824708f10c061668f5b1f723b6402b81051eaa001c16f8f6305b23d741cb965f018603ec00184e1222606341808405080e3d5c9628f608603597c3b09242859b00bc16684e109e50b36b2f965d04b2016c0828f550102094c8f2800701ae00bc00182cd1ece175cb19884b06824a4a166c47908e2174c23d871484b3001c06b80c3020a3d54084810704a600bc0108027015a06e40db8f6b1ec64abc7dc82df1eda3b647ad82591ece08fe2408e0e800f0424083802f047e001c7b382598bba11e2003c2cd1eda009c0108003047e036406d80071ec609647ad81051eaa094c2eb84e106ad0b360138021000608fc06c80db000e3d8c12c8f5b00b604147aa80810212041c129802f060217c430585f31ed213d416687590d2e18649228f5d0682083c8ed8755240647ac3e391e5050a05c425342cd8006001c1668f6289eb000c0838109000e3d8c2f885f31ed2174c2f484f51ecd17ce30b82cd0d2d17c6180823f000e3d8c08481070bb653ea27ac0270042000c11f80d901b6001c7b182591eb604147aa825309b20d5e2f88081109656941a0931a8603009c0108003047e036406d80071ec609647ad805b020a3d540408109020e094c07d802f005a1b5436c86971ed606e41ab8f6909b64e042b480bb0e3a1c7c3b9873b23521f2c8618395094e0a647ae823d23b6174c1a0866107f219a4202830105ee3d7a253c60b0b7e)) (q (ReplayFast.packedGroup 6 0x20c040800b1eba3d54499823880e300047a9800501b63ee476c8083010202cc7ae8f55126646d2036c0011ec6001406d8fb91db24d5c0388f5a8003001c001813d26aa00047b3817b01723d7c15f8fb91db200047b38007000604f409b8f75000a036c8ff806c8173001c001813d01720d0c7b140b9800a001c001813d026e04fc1a080db1f723b6405c8f5b05964b34b3240b9800e000cb1b813c8003001c001813d026e3dd409f8341000a036c0628fb91db203dc07c8f5702ce3d7c1ad835906ba0d547ad8f6328d60afc0d885d3000100862a78d5e802711ec88440058042094c0bb8f67021a09347b48f6d02ee3d9c273800300ca094c002825926be3d7430693571eb6083c0099647057e001c4b287550eba47ac3e387a3050a18f41ca86690a3a1304252856702e202e2002c24d1ed202140bb8f6709ce004c032964726ae3d6c15f965f000609a411e8005060109a60bb8f6704a604362e995d8800b004cb2393571eb60afc7dc8ed92cbe015c0038003109e212c00283410692470c0868f5284b33d8c2738003037e06c47b58f572546450c2d7878d0b49094e0bb848b1ecd09360bb823f83023d9a009c1771ece004c7b684dd1ed206062459108802708fc7b5964726ae3d6c15f965f1f723b640c080711ec605dc7b3806500264aba11fd64726ae3d6c15f965f1f723b640c080711ec605dc7b380650006138c26d8f6d1ed20b8c8e741ab8bc24dba0c0c007000604dc7ba813c82430d040038003027e04848e9417b8bae05ea0bbc17702f700847b641779f723b64b2393571eb60afcb2f823e82af123c095c4cd0a39043609f813481370dfc20f40719ea606ec91a40219ec259649f68f5f1ec200847ab965f0ce618a40018ecd00b60afc13782651db23d641048153259a48941a086ff0e0e1d7c8df877b047601c441d85d31ec6498c13f8f6b1eba026c3738f6882174dec7aa40718c523b34171883b1ec5008607b965f0ce613ac08680211eba1bfc3af812b1eb60b8408540219f723b6427580070006055c010807082af120c2408f651ece17842d0412b800e000c8df896523b6174c1a0927b1ea60d247b182e3082e1984305922a821b3ee476c80f70ce613ac001808b05ba364492e806500aa3d9c9b28071249e55d47b486e70c36174c752846c8217000c03185e32aee09443308f5d1eb2182c9a640fb8852121a05cd1191ea9026e0d99380804304fc09b9364801b03e478a40099eae3b640a380b1016e02e40048063001a3d6c7af8f6100423d8cb2183412369008605880b700c6503c7ad40098026000c00482d724b1004e0038029003200ac0468f6909b23d9c2f0848b27b100360a380b1016e001c00180631eb62064a0e805506823d8c03890890e0a10143a696410b520032004cf571db23d7c00484d7000603640098f5b0042026c12680fb25fe178c33240fb89ae000c2d2409b9ec6101c76c8147016202e4a6b8f590bc6475c3a9963a80433d5c76c80131eb6135c00180090db2169400192ff0bc6498a009c009028e02c405b80b9000e000c40c941d06823d8c8448405001a16a497f964124c61d342e9954e801b1b6426b85a480130b841718f5b283a3d8a003c003004e008401780071ea60b347b380131eaa042c086800909ae138426f84d91eda3dac7b48579097e12dc30b86970da644ec42f8f5729360b8416b82e31eb63d7c7b18fb9283a3b62004c0131eaa001c7a9825301f60084013800302ae3dac004800d1eda05dc27b80d901ee497c0798f571ebe3b640a3885c801b0b347b3809b1eb6175c0ab8f6b001205ec0038f5304a60084013800d035e4bc47ab400981363d6c1668f67000e3d4c1298181025609647b685d700123d8c16d8f5d12ca1d743e193831ee23da489b8f648257035c04d8f5b02ae3dac1668f67000e3d4c07d80ad2cbe3d7c17b82d705a204ac7b68f5d0e62175c0d5425981363d6c0038f5304a603ec17182dd1ec63d740dd834924a1060604d8f5b02ae3dac0098f55000e3d4c12980fb0af23da4042818104b23db41718f63037648ca12cc18100263d540ab8f6b0af23da42b3809b1eb60b347b380071ea6094c2eb800924823d8c30682db1eb9060606b81571ed6001c7a980fb015a597c7af82f705ae0b440958f6d1eba1cac3e380131eaa0b347b385670af220b47b4409b9f723b640c082d31ebe597c0038f5305be3d8c0dd82d91eba020c129809a8303055c7b5817b000e3d4c010802700064bc42748f5701b206bc0798ed9028e055c7b580131eaa0b347b380071ea6094c07d86ed0e32021423f8f691eca15e489b417b8042009c00180db24ad055ea1f817b1eae055c7af82cd1ece09a47b685d7000e3d4c1298f6104b2038c0c04259837a00320bdc1571ebe0b347b382691eda175c12c80071ea6000c0bd82c508f20d041a492c11ec509660038f5301f60b4416a8f5d1ec60d2412c956a82f709a47b681571ebe004c7aa80071ea603ec1ca817b06960b547b18349245e49a4ab5434b82ae3d7c07a82cd1ece09a47b685d7000e3d4c0de80131eaa094c0108003058a11e41a491cd1ec63d847b48415105207f409f87c0858b0b347b382691eda175c0038f53037a094c006426982ae3d7c0038f53037a004c7aa825301f6000c16b85ed02ee1bb48e58269027e0d041a48f571ec6) (ReplayFast.packedGroup 6 0x2b0c0898a069ee31ca415b4f5d82de3d727b6d17929f13dae0e284be9ed30f24afe4f679df2052c7e14eeb82923baa7acc08705713d4e17183fe93cf102c4f3920e93a33f7445849cb93962744580811318852f860eb8b3f1ddd2b560b781191ea52b0632992ea955305bc9d491688f2f05bc29387972b612a9e5f08aa7023231da51ac9df158108be115822f00650bce07382f32b9e078a4efcf5915aa0f4c554427f84fe28d408c89de9ecb41240fe85b09ec70754a8c4f61a2d2075c8b649eb83ae4c3a4e4c9c92bf204540898c40939329044e4811913d530061e783cd17c12fce5f98c009eab044c7aa4f5f821e17027aed28924153d6e1e495b09eb30f341e48abe9eaf0c54a014f5583ae1ea27a9d53f0331323608c8c8c9e4f072c25f4f1585320ae2109c25704260ae276cd5ad1f7d0b1e16582c7214d3a9e93e8ea69da3063ca7c4c8d83b21ea263fcc7f19193b361e69558999b1a9c3518ccc909703dc42545f3835a17ca20ac38d082911e601d8478820f0b2c083415789ca055a761c4ad2c55080e0e382029ab707e4ada4cf389b24ffa162c5a90589002607c800898bb0374ade4bef828a55f25c5c18f2ae12d2e1bd958a831707240c54b4981de582259ac0fd25312a8619494ee950f1a748a84a7d8d462d223f4c7e9298510a6214965694eb1a6434f8c5a81d703ac768423f8af208fa081c1b50205079e0f3841e82471cb49019639024500d614f8034825713940954a3783964d7a50fc2dd0c364c0a502c68d1f6927be2cc92ce93db0e448a249e5826e445409e496da78615124b5c245049219824b2c16f225524ce124943490bf18bc35487ec90af1b24335484f8396061a425c4eb00d90b3634d82cc907b1a6c2da915324c10d3e3cc834f102a442a41dd0490a39066608c81988eab17347c8833686333a7c0b78b34845308a476086351d8908a6316862f1d7d089e7618ecb0c563b22088cf8b1e7d016e03f805701ba502a01fc20900b60a8c01f807f0eaa08a4386874f0dd2499411383190222319241bc095223a0aaa416c6b706d257a41b648298d361a746d6481f8b7e170c14c481b9c5a155c52948198c4a187c16e86648fdb206c33547eb8c5e083a3f4d4bf1446155c6d447e199e6510c71045dd8bba29d47b947d9851e086219bc315066d1f0662e93408f7b0e0c8a247a3a14e0e5c856479f85be092a39fc16f03ae0f248c9873f2b611de697987f68ecb05bcad8475d82264832397c75d0a9e1cbc3b28bb88ec316d43b047598c521d623b2c5fd0eca181c5c247658aa21d9434e8607072245145c587738c5e3f2a3b2c607139d1d8642888530ff21fecb11475d8e5e2dec303949517511d6643586e28e7b1a9441b866a8e5f15345cd47238c0e2df238fc69f28ed1c6611287f90efe51d238ac5b30cfa4254310466787224142322c1a9076e545a31fc1af03c118f60a792468be70534abf45f1862a47a22f6c6b50b2a196436d45eb8d4a47e22f4c8510f221f84a4c839c800f137400345dd811e29d480f82a32051169621a84708b430b7c95a458d81862a1a2c5c9ef0b16045408c89e48b1728ec0898c3a816315843eb87d90f721d2c23480b70162078227ac4df0b5611a4b0c856089e71ad436f44bfa4121b7a253c3c907a6356a252c48b2515121e26d85ab0b1511e6241956f240222fa236c0ff0e45105e05e80c70401095612a9434882b07d48ca440f870e151434a852f0a624b821aec31d2a222fba1adcd6319110d660188291052e0b7432f435789624afa1aac3ad0aed0d2e32186dc86870f24180c1d72bf90bde323864485b3115c2a442d3858a395a166c1d722f50b163528e5b058a29142af82d8858b2d2c16286a7197e1a8436e86db0b2e25b44b5859507ea03640fb807906fe059a162c6a31cc20b3432482d305890b662ff8db885a718a434c8fca859b1a9472d42c59c023a3a142c285022a045c550428595fa044c61f427f84fe2bd40898c3484ff045408b8a9684a7094c2ab855d1c4109a6046806305c2518212cc08d09de4dc2129ce6b0aa238aa11cc23914a1093601784b6847f0734a38423d839a446211dc23b1f820544785423b8296051477b42398472522c51b42398a9e28ca11bc68d0d2a0daa107c5b5103d05eeb0f92fc82ef0c5411295f304f240e40c9833682e309e4822412189621892086c1d705da41ec83e860d20e9042e26a80b981de028a059c69d273901c6349868b06d101b61719374807327b450f83cf07a62812005c19522c9002616b8675061d001e2129362800b197433284f10c49000e268938e800350fc7b08001057e09ac7af4001800a03dc00180011ed2002411f400180023d4c7dc84dd09b6001a004c0011ea600147dc84e109be03dc003cf6d00123daa001d43f00da00047a9800501b6030c7dc8ed9000e000c0598f59041200e437f87050ebe46fc3a6823906823d8400593ed1ebe09fc7ae8071080a105c7ab81af14fa20f40c68081021501c67dc8ed9000602cc7ac8209000a036c061806d00721bfc8df82390682002c3af93ed1ebe09fc7ae823b00023d4c0389349046e06d47aa400b80023d4c0598f59041200e437f91bf04723d84036800501b63ee476c8057028e04847ab87c5082e002a01cc0b31eb23ee476c80390002001406d936500d102ce1328f608017))) (q (q (ReplayFast.packedGroup 6 0x238c6d548fb90521e7447188f199fe3dec60848e3889220fc90591fb1a124a5c60d479d9a0e3dec60c42158bbe0b6c139879d052208545ae86088f3b20a41e3879d077e3dd44718dc91b56372c473c4492415238e4148c1311c63dec67f48e38a4e04645a38dbc8f3b367467e816f2671177e16d85df0522085c10a879c8bbf0f1c139882905120efc2ef8ac3265e2a3a45ec44927bd048625881210c4616fc93148af903a336a445c4b1024257242c048879b6a52946ef46178b221a44345857d0c2e0e12442ca8f044a2b8243cc3ef167121d6357873c90d3005c93b473d802e1644489916d07091846b018db48b7b193c98543858b221b6a0afccdb28fe207202fc05f040902fe2e2959480cb193c9da4063871a107a030c5910b61017e3d586f919b5015635a84f30db60f1c314839b0d0a1842011d4ed026d005e9f980bf002e017c02a802310f1017e135801680ab10749f74023802e02fc030805f083a554a00bc0bf077a22f405f806500c2017c00b88af11e2008c445823b02260de402a942f1f7a24340af86051f0a269c4d687830df219ac2eb8efd02963f12011c0bf071a0e14a174017917a02fc031805f002e086c2de802310ea09c4ab0837911ce1cf4471855710d11cf602f821b00c609c405f83790d7e20c43bf8f79181223f200bc0170b7b558415fc48f0a95008eaaf80be802f22f405f806500c6018402f80172ac20e3413280550c0a17fc43a8ef11fce3f8c7f58fbb01ca0afc0a58e0f110e1cf44424017802e02fc031805f004616f2473c6a70d4a241a1c2c38511e202fc031805f04e217fc10d899f134e4d04400878724260ec449343858bfe267c4d380bf070a018c02f82710436234eaf29340917b0ee405f48bb9e3e052c80a48ad9dc2052c2ee48a18cc21b6a44cc567096d21ce2b3817482cb1a542a4415f8bfa17fc4aa40bf80aa02fc4ba85ff128d02fe7c8897f0c0e02fa066c3c91fa102fe7c8816500aa50bc4a6838907024a5447d831327f2089445d83c3252a057c439892f019a02fc030805f1131226e1e490f1221522660fe889b02262f8242ad0870351057e0b2837f02ca01540af893907222552206c5b50e1d057e42a88ff02be152c21e8165070e0e44a1685ff112e269c9ef899e82bf0754302815f11fe05941c889670d4e24bcafe86bf079220e448a87ad081a0ed449888bc91230f1c1bbc7590cd5057e1bb889100c2017c2a7896f03de057a448c165072222443028377211e0f0c46948918c0a224448b8164912323fc35395d312f50dde47f8377114224bc0b29411070e4ee4473437782ca0e1c47f83770c0a1a9c030805f02be075444886bf10621dfc7bc88e6912324bc4a788ad05da57f444883c9076a22624a7c11911cd0dde30288ff02ca0e441bb48df815a01aa1bbc165125e22bc1bb885503aa0e1c9dc88f090ab018402f815e86ef22bc0b2806100be423c469838711e204647bc877f0f4e057c49781d508160f241da892682cb215443c892f06ee1a64031806100be05940ea88df06ee24e6904931686ef0ddc4bf48dfa9220d9a42ac06100be08ea3b0c93921350dde497876106ee1acc030806306da0c4402a8367078e017c30385fd129a237c4a7869b27f2086c5a882708ec3180c9118607125e017c4ab86ab00aa254c4a68951284e215437c866d05ce17f43b0894e92a3019403186290c5e18b44a7943d12a1255e8a2860712ad488e303945aa13f1ac4361493b9e0611fc80e49398bae427a497c92f1272181c49d4939925e3e442ff8938a4171a6c9ef52098d4e23fa903c6950a8947fe6ed938b170547e630f862505ba572a8f4c43d289d478e21e9154a3bb0c6c18a8beca3b7515420451d787de0d2a794d495175d336666c8f289ef705bc9834ea981124b5266cccd9032a063c7bd4e379d52375c71b44038db6100a8e9d5011ae9472e2ba84ef086d470e06383b307fd19e6316867884a71a6c34e8e3e8473094c11c51c180ba13848f151bf830e043a4c2c02f130946d634b91a98a6a14cc019519599da36541e48d42a0fb038401e907c9ebf1a447af51938dba169a8bccac1103145b636f884b0b61459635986c2a2bb035425b50479716547483d500f8b8e0a24310500ba01606d40d781bb208d402e80581ad036e4062805d00f2015050e0a18f3ea29b504c1d7513ba0de467c1b4511d8a6a043a094c1bb069204a4083503b811640ea1d5c1cb07565012706cda11bee111c7064a358182035429049df946a277c5645113a9ca1cbc2a9854f1701437e11288cca1bb154c5cd50958b8a12d431349e9838a42524e3c285138e04644f45095882607f2844ccad13ea155c6654fd79fae000283ec0ff03264a8283dc03701c60534034507581f21482397cb9f0e5e2e9a114c2250bd5089e1148226a0974b4c5288dc50ab639aa821c69b0d8940a61e18b0ea0431a7c8a9501f8b6a4982804c2890b8e547a7fac6b70b221b7a7f7c07904e13f761fa95469f8716942fa46cf8d5216243674fc181c21bb27dac3c722f9305e0b7878e93c327847da8c17186d27864ec89e10a9a276a7dcc16f1eb53ed62ad855118213c5e82584811e2d3ece0e681869f4b3de48c08f5a8f1f0f243c78f5a9f331a648044f918d321f32688cd671a213e2e24b8f758c9e4baa7b9c0192b99279e1e689e6940f) (ReplayFast.packedGroup 6 0x1e1c7bc8c750c230e048a245df877e51745b143378bbe0cdc6d68db5077230441dd95e316f50cde2ef88291b7a340447f8dd10a4e0ee4610831507762e24112890d0c2224546528225078e0ef419b490d8d421ad48d58de68c23243436e433795d218440b78337230256c248ac3151fee243611288b327f237b43278de6920f16dca20938b225218a49d748ff9052177c6e188070f3b1a247fb4755a68234222efc5df1b5119063b787fd2206173413985b30c41177e41485df1b92373c6e88d4f11c6209c60a86f9077e44345bf45df9052177c6808dbd0c8237c46f68d590d8a1e6447f8ca50d12514c3ce8755184214fc63247558d6e149c3aa48ff86360f247ad938b02de40a45c446418c824c5c7008dd68c8334044148dbd100e238c34486b70a4e1902471c8270ffa241a403d3ab1931185629f8f988bbf177c70f8dd08bbf149c41480551b7a340430a86b70d8a1e6440385df1bce16fc7ba864f0c42125c139912d0b0e1b8c1e3879d0735177e41488e311fe209c3fe85df2296241e7cc93170a7e48f22efc54f1ba60f042ef816f15bd23fe00b8fb727a20fd41fb949a91c7193c6df48078f9a37123cec6b70a4e0c5461087558db60f042c3896515d11a263148fca8c831b6c60985870782259456d46158a4e185436287990c821a24a808d588d13442c13993ab2bda379a320cca11eea193c24b912d0b0e4ed230ac5270b6a326418d927e8adb005c97f421585b6085c47e95be80ab08543018054817f4afc05f9566842b08546cd43998d5a201a10acdb91a0201544148dbd042a0e646d88db5093a20ac3f287cd1b5e4edc2c3856d0cfe4c5a1ccc399276e161c82b94151bd90e66414852708921d5424e85b720ae4cac32085870fee1ff431486db22e2202c35093c70c2a0e643444755a7be378a320c49d207d08566808055105208546da86c50f321f346d793b70c821e346c18587092e0f1c139912d0d0e0e6a10ac0550bf636f44148449108a1fcc9fd8dbe816723f434b40558166085402a8da3105217f46d28da1080718ac7e54055816620a402a87551b56528c201475580aa08543aa879c8fa717f46d747558eaa36a23cec055016608546d88ba5241617f46f14055816608543ce88291b5a376c6e4849d0a4e377441f8fc9225e47ec405816f0b0e264c57080551bb11e766858d0719fe340c3aac449093a415ca31903e842b366c10a8da88807514c6e64215905202cc10a8d010eaa1124a298ded104e1ff420147559bb63724293883f1f9244bc8fd880b02de161c02a8ae08873023c0d4405580aa09e41e18b82842b0854224920b28a6378a10acdc91bb637746ec849d0c5616ec9e740b3905208543e9879d0872238c6d28d991b3e36842da80b31a921d541dd8b78816736740b48827107e02cc37c91fb0b0e1d449108629078e336caac8b79077e303a471c7d3042a1e7447188ff1a9636b46d78829120e24e45bd48ff91c608543e9879d1b6620a4483945d16f5238e3e9954b1b7a112421c82150fa61e740b4882911c64f7c6aa48e38892482c41f91fb1eb64ec46504439842a1f4c3ce843919f91e7635795db0b7e15dc0e6879c8fa70854304864f0b7e1ad436d86dd03a615dc3ced3590d2d177e059858700c9100e5ad93a2842b085447e8f75042a23f434884031b3a368467e88290bbe35241dd894716f1177e6d2883f23f6187c312862904e6511c5bc83bf0786303ca158ad68807100c21c821511fa20a448a879d1b5636cc6d6890716f651746a585df16f6195c9b68291077200741de8c110156249c56c479d8806085429288291b7a11243e9892e8bbf45cc8af802d28dd10e6683843919fd100e10a85df0c9e3dd4348868d086e44f48e580d701aa505c37182490805177e471879d0bbd23f6346843723964b0a3cecdbd0892482c6df4439889223fa10ac829042a125c47e86af263e17f421c8d9d19fa36946cc8d9f1b42149c2da879d16f2186c6a4875587720ef46078ad7044a04643aa461ba88e518c8964439a63e12dc21c801f0062186c4868dab19fe36cc4838b7b1b5a20a43108629288e352c1de83b915b202ac6088233124f02540b78fd8920f0efc1e18906921b20a44868dc91b96528c9ef490d905236f42248527124e1f4e1df83c30fa51e7625b8439077e4ec4552461ba63e12dc01882730c3645cc3a8915f0b0e1e7247ec215227a1824af685bf0c9e505c124906f0d6a4ed436e83bb0b41085610a88f111fa243448a8da516f236844988d49128f367c41488270ffa4d0411283b9181d24c64148930922b23c448688f1105224544978db316f624c46a58daf1273209c3fe9341044a0ee46084931a2ee207466d86290c4524be2248927922e209c90587fd170a4ff460d49178712451248acb830d5e188c31491751bba20a4a238d52921b0efc1e18d9b120f36e44148dbd1b52149c22487d3a416306c57181190fa523fe9058d0891fb085430488f18b7e193c31348e39b4e3e446d0421584e608547ba88fb0d5e45cc91093870cae161c148879d877e0f0c3ce8d9d19fa303c7bd8ad68f3b238c414879d15b623c4293844924162594684479d8f3a2b8247dcf750c11238e6e48dab1b96528c90545df9b6a3e446d7421584e60f1c2ef82150d5e56fc1df8f7511c6367467e8f7b181d238e41488fb1b92)) (q (ReplayFast.packedGroup 6 0x211418686c50f5a0e041da8a2513e6177c4ec4a2583ae08145124917922e2a3c38f8885076a29e23aecae1144e0e241c08c190eba327a512cb3b1f0a2d3a511c917129b370c1ce8a07144a50cc8bb8c130f4e288c4a68a2c944b0ccc56d4a0787660e766a6839d228a0e44199839d122e0154994914515b6300c34d8381140e211441f830d23f62f941e48f5b22f605bc0eb8a2497cb27ccaa48be4940f2fdc63a8a072419300e1c08d0715c2289c6e48c9f03ae305a5fad1e30a952f862a2854b0d2a10f4a27833e970f24e42a2439d9b8a36f4199839d15b6370c34d931722ee1a843f78dbb03b245f41e387591f952e0e7009316873b015499483331b7a2b6c34d85a9108a20cc6e2869b107e47ec57d93170cfe1a041698d011b7e05bc4b2839d0b0e0f1c2794a239f32044c511494d83ae25325c0c02306cd0c0e0e9917f07f10be617c830301b12dfe061914096f3031406a81fc86bf0d7c1384b6f9e0a2dbc0a5901296df3c1478e4b63862a22ca199c3bd06652b0e1f2858515852b962cb86de86670edc6a68dc3066636f41e093b10bfa304c680831507862df41768225121a4fe46504ad78d5e2b943a84333878250cc6de8ad7108a0c346098d0f062a0ccc1e1885495af0f0c60995e316f9215642a8c20924f1a4434a8fc290ab08945c4461b95ca1b6a027d5130a8a07bc2a585b1009e134c2bb8854833f0c2456b405580aa0ec44938603033e249c4148db50bf6186a076c0ed0151151e1d280be802f005c2a34b5d802e40ea5adc0171d512d4600b91b4968f005c8d44b39802e3d7a572c01722d908be00b822e9097005c4254a37802e28da207c017081d096600b82588b83005c2e0435d802e0d720bdc01702f50bde00b82f695bf005c8e7442f802e10ba56ec0172b09003600b800c80db005c0364ad9802e536a56bc01724a92b5600b91209597005c6c84ac3802e54da552c0172a7528a600b91cc8c97005c32549cf802e54e24d6c01717e9269e00b94e6933f005ca4d4993802e537a068c01701a125fe00b948e865b005c196497b802e3e5a4bac017247d25be00b937292cf005c9af4957802e42aa17dc01705f507c600b81f092ab005c9784953802e4aba4a8c0172561253e00b925881b3005c06c44ff802e13fa019c017006524e600b910e9263190c14580bf0db5249e0cf8dad1a96015441489391262249c4f68a20924f36cc56c81d722ee1e9c1028926926336d41d98c112bc6249e1da8b7a833f067c6a648e3924e46120cfc93911c601544148dbd12620ed44f688450fe620ac3a18adb033e27644e78225268217f4514419f83ae04540cf8c13196e2df21c5c38b228902ce0598624929b08144a3c3b51711238e02a88291b7a0ecc47149438b224c52471c8e31b8924e61db805491c7238c6094931876601523e6c5912b36531c2c0405580aa180c3e6875500a90d5e32184b106ae500410b868b10eb0b6c1a5480da21217d23dec64324521b6c346868b0d6e15fc9a495668f2f190c2c883850c2e48a434686b72ace4d24acd40559b5220348a2880d071e370c40691450f2e3404406882900aa2b2c36287872a8a0e24601405580aa3404406882910ea340441486c50f0e1e5c1df8adb2a8a304a0b6c2ed02d91e5e1e187971bba2e1c1e087bc8f2f0f0c6de893107821e5a498c8291a02203402a9145078621d643a83c91b7632642a88383144521d69b38b8122f6076c1c889ce80ab203443a8054925f4b742c049158b020ef496e480d9b8a370c5da80171b7a01543e685911226245428684fb125e575ca9b881d0d1a1b8440693150afa18a424b94b1282924be00b850d09f619aca9b93a4922b015468085910e7a16c435b81d52a023da464c483b8b221cf441d88438d1a163a3e6cbb500aa36f43e68055110e482c6f387d38d6a1cf23e6c807066f1adc39e405580aa180c19b47558a162ed233dc68f0d260c84320c34b22be559a30dc7cd1b5d015602a8bb485330a6433d82db0db90e662df953280ab01542858337866e451419b838f0731177e81589ce87330cdc02a84c110520e646d58cff1b6636b42ef8c11062a186c56c83c316f608949fc87d28c370c544a0894302de211441f87f323f60e741e392210bfa161c6d7896524164d0402282211085177e41483bf16f651746a54399866e20a42ef83990eaa186c6e48dcf1a9e30543208b7e921b0f249474641844a511c41391b30c5219046e6461b8c3637745c387bda8f2307a391d1092a65186e293861b0e461e5e5b7947918051c8ea2e87228c37354c5c18c190c36511c18a883f092e18a48fd9173078e47fcacb92968eab20a41cc83c30eaa3054a118adc8eab0f0c41483990f2e355c60f8ae702321d540b78fa514561ef4651479790521e5c293892e8f2f0f0c56d475583ae2b521ccc3bf0732373c6a78b7f268a326c1e493668733149c48687551aae2e1c9a28ca306360f247bf8deb07822b9c0b787971eb6161c3c995db1bca16d41cc4755922a149c41f91fb0eaa245429383c1107e47ec18d8a791596511c30d8907221618a424b959715c924562938915125f2594493c5870d121d4248ad34507822aaa486cddd1aa651745c148ff879245f23aac16f12ca50e4ad845df9a0e343467888270ffa177c5fb88ff02322b0c1e18b630bfa08943aa48ff8d8a) (q (ReplayFast.packedGroup 6 0x292278ecde10abe299a782cae50d6e3b442c88385125e13c425c87cd1dfb00bc0c14ed187de3fd2758c6b7070938de5728fdd133d2b669a885c115b1362e7668ed122d133c66788d8a9b4f4cb498b4cf785c21b72678ccf11d624c5a678d3ab074233c46d3931699e333dc9d58e37074233c26d3c68115624c04aaa8cac99e3369c98b8cf10d3256e43008cac9de34eac6cc4edb9a1e4c5a758c3751a1d1d661e387589d53333435f4e37a7560e846cc4e1fa6921b82709cc130aa630ca681cd031b792f3e8868bce9c1f52b46af4df98af207348de4da783de48ec9a581a90a0a16c40e89087003604f26c5d3ab198d342e21e8c3c99ef4eac35e90890743524c6d3416b82d60e820b8cad119ee342c0b8831b07360e846c583c702d205bc6bd959b0b222c8a385ceb31d561c2c75b4a3f91364d024e3ce431bf2407c6d84285938e0a1451f4db7866636da700cbb11de634a26fec6bd0c1137c6b2b847495ab0dec56a46f18d3e1bc2561c3df158500d606e803487571a3c1d5420381ee080a6f0c3331bc1094e34c825288a314bc228416b810205aa65bc69f196d37b60dc9590890f06cc243446d82a211b212ac37904a9379e07391b097cb2f9473d4de5810a5602579cb050a9e2bca6efc55f1421375668c8557141137362d38f64949b157c5264243848608621bac3bf06e936ae6d5880687571a541d5959a9b73111c2228a2e95d3035457443758bf60dd26acc6950a6214bc4bf833e9a274eac8824be198f2150a483d3ab2111173622384451a250dd61dc89070b9a35641ba8be10bfe39cc34c8333282a18047144c218d7a30826dad46928292f861c3840f17c226722e6cd59063a1ae41b98249120e579c2d9931d04361a6441387fd0b9a39ca6acc9071ab24c5a483cdb5120e36e41dc837586ea281c1b986b904920ca418e83691b9e17041b681cf12fe10d41d98dcc9b9f03248e14dcd9ea617d26ddcdbb1b8d36e64838db50bfe0ee41d9831d0d720dcc124836906da073c1ff80d705c6249c35e8db89b930dcc98e4dbb8aa638b26dac5ff0d6a241c1248db50bda36ec18e837306d20f9419986992a024de486e4dbb84921a642a28689124d36e62a287e89b6b241c18e86b506e609241b483ef07ca17fc19991070ab250c45d78d271cc609e498e821b28f5241e1d9890685b31a5422882d89b5b14b42c8959b1e4e1b7a6d5c55f275627d216cc2d9134d36a67b586de98f311545c349078d324c5c33f86810d4e33345aa8cc71986241c63c4da78d32211498b87f30cfa1a9c2e58cc29b4b3b6c7314da3870e4c8a159c2b32685367e09c85310a89367601784b89b3738a42ab8a4e9b3333042a78cac9b2330946028b4105da20da6c1cd911b0630da6c8c54f18652fb65f6854f17cd360e2a78c469acf07e49e54d598d4e33226abc62d1d61285e53389fb079e285a6aac4eb0cc5113e019844f002d353e34886930d16043c0e881cf0dbd352e2a78e269a9338b42a78e6c9a8b41848738f3f21d241fc7fc8d378ad2411a647c0250b0132066408c8e8a1314247114d0f8d4a343a688ce5b0b123992687c6a71989341e04a8d069a1b1e443d6889a96eb0c6c13c816f07410eae2c883aa86330c646a243ab87561b7a0b8cb751b0e05c467b4d0b96ea361c13c8cf69a0f04540004d038aa6388a67ec0c329b933c664f85531965329e4528d36994b157c2a98a389947034c8bf417b98d61adc572817a99331a946254c8580e2008a63ac3f72c690dc635b8371048a177a635c3f50c9a4f42610c5591c6d307e0f4815c9833145c28192ca982b153c6fe4c1186f60f8c0988366804300846b54c098a1e13f406c4201818a03541004ae58d6e0fdc5724c03876e013a5fbd5f71c452f967128557149515762ae8a4a97130fdc2804b4f842e188a59dcc6b1ba92ba699295b31dd9207e1fb83f50a01145629686968a03140428a80d882b30da40ac83708a6b0b6c40f43ed87ea03621f5c3eb07da0362299c5330a6a12e4ac1858095cf151449c84570a952b86348854495b7157c6e34a8fac2630ca53cc99306d1169627385a4945b074c06c4a2b9fba196a511ce01295d07c62f68fdd03e2288a513d26b09ee3fda512c1fb06f20c2420f45938b62164c27f435d8d7209241bf8329140e0d72194c3292a55288e2d8859709fd196e42a84fe8cb3196c32c80d8940f08c41ba49f3828243022f4c3d3231216240b785e893b3201c6e2406383f2018a4a6c2ed2265251e133815c894f251c6428947094e33c24a3cd110792359c653480d901a4baa48bc69b127d21e6ad6801686074edc181878c86670ccc301805580aa371242ac59713e115ce09791be8337066c2b947e38fc641321cec2791c2508561a586db042a02fa199c39d2a960cca426c16f18e91c8e1f28ff706f6003420f4333873a0ee46de869b104e1ff436287870ee220fc8fd833300aa2ba461083b10776343c5c4885502ee4d046f68de70c9e16fc7ba86b50e45015602a8dbd0ebb1a6c41387fd262e19f4a4985ca8bbf213436e439d9a9a177c4f68a07286636f42ef839d0eba2114419887918421c7c1da885490f32bec43c8dbe8ebb21141868807194a308481589468bbf0ccc4a691450bbe37745158ae70d361b143c38389183e3e141c08ca28bbf25341ce914506661d7448b8a230d36) (ReplayFast.packedGroup 6 0x21be04685fd114a094c1dc83b3063e33c467783bf07820cfc188961500a6269c5e884ad895a18066a08db10c0221ba5e8c253190e3802452d207067d05960b2833e902b35642a4431f8bfa0ecc1df85bf13b2229418f823115822bdc1ac845f17a20ee41d985fd1a462052123c247049e0364096c12d183d2f4618f826707720ecc1fd85fd13b2229418f83bf158244246918b25890611f47a54af789ca14743d080f30bc7059c3f4431f914a0ecc2fe85bf11b60efc1e0833f0d2a1a3c8fc85e3063e12c43f48075226e391240ac3fb21c5178e1d983bf0b7e0cfc3478321114a0ee42fe89d90c16174c1fd83c108b2348c2f18af7217220547e1880c95ef276457b84428bc716fc83785e30c412bde6818445088e37d240ad0a121922054b1880ed21b52056150881521912b8e2218ca50abe36e2560c5bf15824db431248a591b61c2e6ac85448bd32c9c75c8bd31b1229940eb947280e70ee41d983bf00e6086c1168231240a17a414b88a50bfa2e1c7908ce507f62e8432e8bd122ee21448758d5719861c2c6c3487d8cba21f2452c3bf00e617a41d9822d052e0ee4678821b07f627646778ae31742229441391550ffa4e446f74ae39c9e01ca568cd3904f22f4a27cc4f91c0117a628c8073067a08c411683bf07820ecc1dc8ea71dae17a49528ab588be1a2c1ac45e984362ad44148c9f104e1ff42f480b9245917a69a08ae31a1232846e58de90bd2374a55ac21b1c9628d405c958d245a030c07b80f3030e40547e985b321822bdc5908b29156a2b44592869d29513c862538c7f18ee111c86e4ed780e63b2611682311d7f223c2a24ea78bfa2ed4727d205046208b45c34e4ba15617147644ddd88ba56b44d685c51bb901ce039833f0622146490282d91c961a3c36186089c970ecc1dc8cf1077e17f44ec8253114a33bc422886f0fe64cd47534073867e0c843498519240a0efc1e083b307720c7c0398e4b05c30b8480a86212a1a40fa725c519240a0cfc16c85fd176901ce379804b00e65632722c4b12ad2014a721c33f0d1e1b0a30cc8690c32022c7de4ae9897a5684574905e9c33386468b4e358886438a2d1cf210b46420249dc93b2035089e67883fb044d0a8686490a105423eb2170cdd905c126c65f28d9b103618bc4d842e19aa6415c170827093630ff440d46638cc626c2717c0d7286d26c604583fb1356235c49589b1135e33bc8664e199aba32ac5cb8ef31c31347e2238d1e9b6730f475f4d1f9c9a3d3c6904b7b96f636ca653cd1f1c8a392a5bdcca716f537be2238e4c9bc3086c86048a59a723af46718bd3114a38fa1acc359095d377640c80d72029376606180c50cc9186632e88690c3203246f74da1a2ee45544288ce09ac717148474d5385ae0c3a698c51b234201e40b34ba18d362e821adcd3106b60f4c6b18cf49a3f394c9bb8e4e970b36845c2906d15c5327e6ec8ddd1bc2327ca548d5295ef347c71a8af71c8238bc2f48cb29c7739443168e54888742242218e3e9c0333c4677902699ff2114a1d8e8082e345dc36288510f32330c0b88e010e153396a349155218233fc22385b51c852e965d28ce19a723ae46c48ebd29a23aba5d2cba519bf4eac6724ba5a756337c96f8ce0938f1a6c422946922aa1fcc5d289c69a4733bc2a98c76990f27646789089187a3a0263bcd23190e0f341e78c7697431a7476b8ba11c75441e345908ea04f34e46718eb50636409a882d08921e34d049b48ebea1cf18947e1861e8887110c2238e10a11311142238dfa914b229475a50279a724e2c5e9486f90de2ea24e8c41713a13c1e52893191035320667794c921120f3c40d492d98fe33bc5ac8c80923b034c060905691f324e45f0488f8d22492c49c487f8b9e29b2088c3fb112a044243ecc2121d521c681384811e0d21be726938b1a41218632e8cf1044f33bc11390ea8b4711fc8414111a72a032c06381ff0b46218408893eb11f2247c48e892c90c321bc43f888f10e221842f4887ca1bb455463f502d9a2e32ac702873f1ab90c7e18f89a706b240b2860c69b23dd42ae23993d7266e035c5a7508fa9d2187a830c02f0969415e1879606a07f41bc1384ec988ee53fc764503ba7224d0475f502d8d2612bc4d3501585220012809c62f232d12d625a8fbe9fd706f48334c2da96230b43074def8b8a3ef48ab86649bd7094499344af895e18926edc25106cd355e3158d569b6f4d045324db19fd63af267fcddb1bc637ac8f88dee994f325c6db8db1274e33fa0a1c14320592f465e88ce11d7638f46538eb29fd72c9c74b8d391eba338a2f3c5e704e135066a08cea9fcf13a428e4fe19dbe3f7e2408ee29fa73b8c76f847f1f2600047ef81911fa53f7e7ef847f1fc13dee3558f7a9fc753045d4855513ad3f66017845e9f8b125c8624f338bc609c2764d1091f8935067648eb5166235047998e9a9ea3014422e4f338d363d72610cf5118413cc6799847d1e613f169b78626800b00143104fc385ba0a427dec6210c4602344344fbba11a3e6c15090a69f4b55e42d84f818d7249227a9cf8127213d467a88f529f2f13a42d84f7b8c5a1fb201fc209007e582a7b5d2a326de1d427b4d21d1ebf3c2436f4ba19a3e09e45d04f53a78a37ca7a7c2791751375e71392ef1ccd30867a78dee9297375c6108db290f7252c43d4f1f8abe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d3e0eb840b0f4e51fc73a46ab9a720b34563434380e60e1c1c483010766194c1138a0d140229944eb85fb0bd229aa180c3bf044e0f0432983b300e60e1c2fd93190602280c6748abf13d62bea180c3010d561d3c1a18a8d165e2bec5ac88311a1a20e23a7c6051e391aae43f8a668603283c1808ac88ca70f0432983b900e60e245698d89076633ec6cb8c91044e17ec6c7869b1eba360418d86ab0d361b148f989090f32161c29293be8ca70ee498c93ab192517a62da869b22ee1b143d38799113643021d1ceb51c223abc75e83a31d2d0e6e34d94a8844f089c1dc807307120ecc3a783bf0735148e2918cda873717a475c8ecb0d360e6a2f4ccef0ca63af42f48bde8ca70e6c34d8ce11a722f4c6c4894d10b10e6e677839b0ca645dc42286c50f4e21443f9879925be2f746ca8ced147e350a3a7c2271b4d194e6c78ec119ce529c5ec42278bfe089a328c1d715151806300815302923c32300cf23029640622f4d4871b2d089e03983890c1201cc13783c1044d0e6e5e9839b1b12338c1e78ebc87373ae49b38d88852f1a44346892709ce17d214ac5bf1019089e039825b04ca0ee41c48387076627643f485452652152c19d83bf0d1a1a4421e8227250a0a546788d41187a17a214ac80d0ca6194414893d32559089e2a285310a5e1a4434683bf1b3e152c1d98457044e0a5c0198219052a449c06b8926844f0fec40688db0c5200cc10c8273044e33bc5dc8a511ece3a146ba814f00bd0a864568bb8852f0efc3004227999a1afc41887910abe294c4fa9045141104465748ed880e701cc30280731052142c1dc83b300e60a5c301881513b20fec22c839b052e1164113826d04ce04441df83c10de601cc30183b90766205409f83fb066219cc19f869306420c8c310829101a604f40c195fb03aa21844ec844323a6154cafe8cac844f01cc414850b044e0ee41d983c1077e01cc08882970c06205412989d9027e0fec19884591f4e21bc67884431c023eb47a492bd0e021c343a782a121b636cc4e3883d21950a8613182572a1e428485c82a1217921be1d983b907f60efc03982970c0620544ec822708b21aec18f48619f5a428486d906920060a8c83e482980e6180c14b8bb4902b348c4ec46bba66e42ac0188d62852f01cc14b86030a160a5c1dc83b307821aec40a8267067d20561fd869305b2492c6788cef13a11aee1dc811107821c2c331d395082e05722edd53110290a5e2a58f730e150446039860500e6180c3f480730bb6142c14b85db08ae1144088881704ce02f44d3833e82230ee41d983c10221176e03986050bb50446088870a8bb70a5c7b9870b08b112b6217833e852f01cc30280730c06152c113807307720ecc1df83c12666142c4ec8297095a1bcc4ec83fb04ce09b42ed8fad2142436c1518fe28bb72b8c4ec44ad93b20a5c1fd831f266e139c23980311ac60e6e6788e34852f33bc2af8038844f17ec0394109809601f2039c073091e04220b8c16702c6050e0e1896c82174e54385410980e6181c08581090cba0ee41d982268213042c1dc807307660fec1df814304360b84496810900f60984256410987720ecc1df810b0286086c170892d04a60cf4116810902c645dc42886bb073616cc8608ba482130ee41d980730216050c10d82e1125a0a5c4d881088287042c039849502e1042667783fb02860424a818f090276070c6a244adab2653247fc90e321a214fc1768d9b1ca10426640810902870fec0a18f068213540c09c8f09027600bc084857f01aa141425b429787720ecc1fd810b10c201cc170829705c20ee403983c10472368c0b18417094f08045bf80f724b90e6e80a869701a64f0a0b8c3bf07660ee40b842e182ca15241168231111d0a5e03d8238825b171c30c410b8bfe01ce1dc83b307f6042c03984a7052e04b443e83bf07661b0c346868f0a8a0cfc1188662852f0ee41d98073094e042c1fd83bf025a12b410d854b0d861a2c35082970cba54146108b7b21f614fc80342978a96129c14b86290c4209cc41484a7193e1b1486087990d0a16d41cd8d08852f20a47e591971be505c619f869306420b82039c10b00e60ee41d983fb077e0f04256821b045a176c437829706b62e84672817090df176c256833d046208b408583b907660fec1df8e4b0cc60d6c133831e8cc74a9455a84588bb7042c30484f9a0a21512256ce4302590c7e59290f909023d22123d4e3271104b6304810b8bfa27641dc831f19e217f41df83c1076612b410d823110de094c123810b087a117c76184f91a81042e1dc83b307820efc2fe831f095a086c4378247046204b4085424784a633c422191551c0104b62568267095a08b41dc83b3077e01cc2fe831f0c0208c41e0821b10de125c3318b4707f61394a82833d17a22bdc761850d12fe091c13185db05ca04b44cf466384a633c46a08db10cc6347c8e44bd18bfa1fa4437c3b9076617f418f83bf0c021c2a331ccf119de455475a8eb90cf23af2300ccf10192032c33144ad8bfa0ecc18f8cf10782229412984ad087a3a9419f869506463efc6a08c3d1b6112b62fe88a504a60ee41d9831f19e233bc1df83c1095a0cfc34a831106463efc30044ad8bfa229412983b907660c7c6788cef077e0f04046886f067e0c4427280f30a3a2f4403a84ad134d2f462fe88a50fd1) (ReplayFast.packedGroup 6 0x21bc925489d825e0ca4a91952490fb44dc847862322be01c217bc5cd0a02085c18c8021052e0ecc118822d0772094417b486f9b9e01c217bc5070fda04bc194952506ce1a2c99f81cb268e0bdc31045cd863208c41168ebf0b99218e22e95ad135a358a2e6c0210ce6173241bc3c1046208b41dc8641168e1b34a6c84b488c3240c2308add1ac5173610b8297063208c412885cd1f7a188434583288b9b008418c83b30c0a0f041dc850104361a641398d032a0236ec41f90c122aa47ec34285b528fa17345c248158c0a1172283c02b2a62141c22f47ed90d20d6401946cda85233742bf464190de492a280c021042e0c7414b83b30d6e31ac321939f06961b6c1fb8319045a08c449385010ada0ccc12883292bb90c6614b931d042f0ecc6788021044e1904118822d06324e7c10b86cd127213f428a905d1ac51b3601083190bd1085e113835707721e5c33d864304624e7c1e087bd096a3c2488e8579257e085c3028cfc8c8300841138cf1052e0ecc33d833e8bd31af41bac6050fd10c66010822719e24e7c14b870b0042089c1dc8cf10c861af41d985e90632007401680310b8e3ef430f828d06ea164e302875486330a5c0108cf10b260ecc1138319067d17a611383b90f2e57fa2c9c02119e20a5c1d9855d844e08b41dc83c10aba13f410a868b2ace4db48af80d32452099c83c938889fb190c28584fd0b26559c345834b24621b6a2c9d36d22be034c2cf92288abb0f041ab83b90f2e1ef42cc90791b4634c228ac2151a3a441a1bad595096e1b8406a886286331a3c349864080430a5c2f4831d004214541ba83190bd20a5c1dc88c90aba009c0638dcf1bd515764648231045a2e1c01045239e3e36f2249c4930a85144e2ae8e6486eb0c642f4829700421adc18e88c9045a08c45c3802704a232c218cc5e9052e00841e0831d0d32281c1d9833f043608b42a58545087a10b434885311ab2455c4d6808b0c4a0c648aa8999133a355c7e5431981921514348808b0c4a1984994868d0a4a1a6436d858717ea24844548965131900862f4829700420ee41ba82490d7216fc550831d06d20f1c35e83191b9e4c744bf85ff086a36ec25985f50d4618a43f643198b7e092435c864f282e17fc21a84710bda2ed2010c3b910fa00841d9852280430ecc01042e5a63239da010c3b9106e21f41e08021063220541728dfc89674fdc71442e58a0a0b9218cc699113a35b2172c3190d320b942db85b517ae4de46c6431994fa1a648bb883f10a245c473c83191cfe18d469686cc86333b1c74f8e5306324f1c70e42e58d320b944228fcb0fe6329c316862f27463852172c69917764de46bb40218bd20f0443e8297077223240108027011a373c7df825119f1008641b88c92a0a08b410d887d0bd20f041dc8a070cba0c745a3894312fe3b0c0108fbf1c0e12cc4a5851304a2098c2c9898f06ca0b924a1c21b025e263c456cdb51a0522767398e7722ee207442888ad179d164e06c81e90b2521f61d9887d0bd220dc18e829707720cfc10d86bd1baa53145fb94c92b2657ac6cd487d87660a5c2f486b7115e0c7441b887d128600a401585c91139252e4e38d02928717a418e829707720fd435e894b125b196c30448af863a24b419f43f58d6e0fd4122836890fb17a41e083b9106e1a6443e8942906f0ecc45740218d323524284802115e6444479482ed1e8220dc60a8df68a471af440d8dd52992564c6cd8be529a218bc29148af915e253653e9316902b29f434c8d49102a1424010911128fe0f3442892df1a2247ca25ac22d168e12d44bf494b8d32250e010911126f23ca2457c6bd115e232410d8bf716b22f92464c5e9052e4c7239ec6b70e7a08e2457c3b9052e17a4503931d045a086c35b831d125a249c045808d1f7a189431485b30d3243048bb8d6d1ce622bc464492d825e0ca412781629007200c41f492790d200cc703861f0c4a195c14845158d720dd42df869711b63562256cd59002e1a5c8b584ac885f225428a932522d610ba483c6b71272005c217812f24b60dac1fb818691f31a9473748ada9a218bc66d8b6a911f19f48604121863a12c419f822d21ce1a44345959d262a4b8c0909520911716d42ec487f8bfe249a43ecff515ca164475883f525f624ba437c6912a5d0486adf81208bd30ecc2f44343844e0ee42c8834300c21cf482486530b1a2de43468b5b2b352186207808b011a40f42a245e98772089c67885e91053185c76d4653844e1cf441d868d2b364d2c4c746178d6a193c2df93b528be20a42cb85f507f217fc88482db11e117a630b83b90d7a0ecc2ff85e91a0a444c4a58c9d0ca63542414d06f2bd9185e1dc83b30bd2343c0108d9922223ca430b88159a32153c69345e999e20ecc11383010bd21af4406d33d0c1117a676d85ff0a3105c603d81708b43114c30442978bd20ee41b98227076633c476d864f276a517c2d085ff052e15123a7cd0f0a791aae47c860886031ad4327830125d5085632182148bd30dcc1c385e88ca71a9c30bc3c9277517a635e89068687164430b894311162c8a180d6270731076e0ed81d7163d089e1dc83010766089c039838919de0e1c01c86050abe2762180c3bf07820d0c329807307120c042f48ce3059a2af22f4c3430ca601cc1d98301044e0e242fd86ab0e9e2a2c59385e91659)) (q (ReplayFast.packedGroup 6 0x17c452414782ca0afc02f814707560b368a28238828f0afc190831d0d1e017c1df829702ca1a4c01083b90c420b3405591451cea23947158147161d0596994816485b74b5c8b94165857e0c84349868f0d2a017c1df8297067a47e431081650caa4f4a15fc05f228a0afc3f683b905b621f411c42db8fda0afc39e87ed05b60afa3f6c2bf0a5a418402f833f224a4c9215fc05f00420cfc10d82bf0fda4d14464c253108a1fcc73a934117c91fb602f82bf067e08c41168251105a009c5c342bf80be0efc19f82bf228a30c410d83b900420dd43d282531d0a21143f988c9161e075c3f642bf80be0efc15f86e3042a451430448e5946229ac4738a408aa315445324159a2f605648ca48c99b6e29aa3d2c7a514391b3605e80c9061e1b3245dcf932baa0002456cc8319c62d7c66b904d19d522a665d8e4d17523bcc690489d8d3633fa446d15321e11e7e125879f19ed21e649c8be110f121f63cb853380c216445bc85330f9a15f443dcd9d2b05066e3d281d7028e3a047198ba91bf63484a4f849d02de02540cd486f8d16559a0a3c1150002051c04a902c909f075c587481595162cc4596949d164d1fb612981588f4b2ddc5698d5d1a0e35922a8ce3f0aa23a8a39fc59707f119469058db2886f3b1461e8eb885432f6c61e8bd280bf0efc3288605070e0e243f483c104ca0ecc02f802107120e1c5288373044e09bc13586e3086e1b9c7d382a08dcf449c8cf86dc8dc71a342a246d5964e075c74b8b271a72305c6714651877e1942369ca0d14e2275c5008a1d0f4a29ba366c0c9019622c4446893d11ae26ac4d78661021919461c4851580420ee428a464ba65208e228ace850a2a1a6c73a405f877e017a2bad3670ca245ea28acd7522ee20748868bb8852f0a448af80d301ae195c14b4189a6ce06240ac43d98522457c83980d301ae0a5e8c986e2842f18a40af418983b61e3a0acc6c522f61eb41028b6d07922d7a0a3cb7716da275c5af8a8b0e7e2f1a02fc25b070e0e241b9802107720ecc1e0805f017a031c9ca8585116224ac48781fd11c9017e1e083b304de096c135826506e6089c1c3838900420ee40a3805f0c9605640a38373070e0ecc1dc8227078200841c4826504d6096c137805f03120e14304823908aa4c920c4c159028e006c1b9838707660ee411383c100420e24132826b04b609bc02f801d0676195c14881890d2218942ba84bf018202a40ab805283131a5c9e08fbe82b3051c132826f07820ecc00e868b077200841b98389070e089c135825b0036017c0ac86210522030c05480530d1a1b9c2c8821708aa08e20acc68d0c861b4c14b857f015203040c1405f803e007428a815900be1b6c36e959522be188a02fc1590cae0b347678437003a0a44314801b0312017c93183f9018202a402984550c3608e202fcfa700bd056600f868b02b20b341ec86210daa1b82166c01f003a195c32a8291096e18920a3c3b306e6089c1c38389028e0b3410a864b8c0a4ca43f442cd859a4ca41b9838707820e2416dc34304710b360a383b306e6089c1dc82cd0db61b740e983f901ae0b6c2eec6210c46171425b42cd86e6089c0a38387059a10de8ef8f5e859b0dcc11386550cae18a41d983c1028e072c055833b04de096c1358265070e0e2401083b9059a017c1fc85dd0d2e10dc31245dd9a9e21a202fcd750bba017a0e5c1870396073436f42cd86e6089c32b862907120ecc01083c104de096c1358387077209cc148802d031220541e383f9038a192c5bb8bd313ae0b34545464b9aea1b347424147878202ac1d9826f04b609ac1328373044e0e1c1c4802107721a3434582170c0a051c14b86210c961b9e70f857e8c9716442a28238852f1a34369857f0afa05a49a5864a828f1a2c0a386210c3e1b543708f09052d1b568af82db07f200c48ae42978d161884139861f0d1a1b84ae381590a9200c40178253052206242c687ed2b260a5c17682f70d8a283450087992215051e34586290caa1b544278625096e00bc09c81890c9635d402f814716da2a2c0b78bc6842f1a341c48545042d192e31486e71aea192c2eec651028f3b842ee8e85028e51943c7ca0d07922802325c64b16da1e3c5af484f84e618a432b86d5052200b409c8189102b017c0ea87ed102a2ddc328c65113ad205636682968fdb2ccc8ca8fd0852f0a5c6ae46cd85da336c17b881d141a4a7c500405f80be2ddc5b68b5f1516305c5e3405f8d9a386c02f8d5c8d9b0a5c325c05f1d090a5e5698c9119f6360404a829680430efc0104513a56a1b6a17bcef511750a5e0b78f7c849f3f5c7f24217870e1fa20acc6d32b2a187a010c0210bf6008417b8217052e1b34302850b07820c741dc92d3263a1514385868d0a62031c20b8fa3049e05646e783330ab225c2287d31d045a114450383c1063a0ee449c897f025e496c28791d1128d0c66572864a85ef008410b86cd0fda0bdc289851110f6148c18c822d046224e42a1843d0d324f7c61e8a4d1bc5144e01082170d9a1fb46d285130b6a378418c47ed940e151429788150a951b3617b83190436008430288ac8b9b1adc416916b2bcd14066e78b470d990bde18c822d04623afc17b410f940a043c427836685ef00842f48319046208b42808021042e0a5c1dc85cd05ee0ecc2ed932904a221f4323889d0fda) (ReplayFast.packedGroup 6 0x43a126c0b3044e0dcc00b85a10bb504ce0998af92a5902ce1df80b2819b1adc63a40b987ee3022059c0b3019a0c7435b8017057e4c74116823101720d5c761842f0b92141c5a840b9819a02cc98e8231045a0afc35b831d002e13f41268605254a02e48d78e0709a9093635b802113060932066c0cd06860d96aff82be819b005c05985db08ae0d0c01083b901721c2c0448585121e22c4495893d082e03321a1c2bf0a16005a15fc3bf0a29076e5998d43232a33b43b28e9c8313141430440b3877e02ca0acc6e710ea042a059c0b307720e1c1b98017004208e4285814784a63a146ba811182b215d4427878e8167005c1c380b30c0a142c82540b3901a005a039cbb9031235d200bc3c1002d017eaa68660802f0ecc088860700be02cc039931d057e0ee4010821b002e04440a3860503b50afe02f80b300e64c74128805f0166005c15f834325c601cc98e814704a60084118822d07720c741b283690afe0f1c2c38e89296a47ca1a1c073263a08c4116831d07720db41b582450a010afe02f80b300e64c7400b814704a600841df8c31046208b41dc868d0d161a84a9784b5057e376c971812f0afe1e94744858723e60f3469742bf8a02257cb124147912a1c2a088c05f016601cc9d8802100be02cc03980170222051c129832107724c7410d8375057e0d0a1b2cb471b9e33e21a1c88d1ce90afe039931d045a281c18e83b90c8212d45a3925b025e0afc34595212a4e0ca215fc0730c824c7450384b5025e0944039883706ce191c4af8620828f4ca400b41118fd2005c29680b3028e04442a4424d863a4c7411682310959005e02f80b300e64d14126805f016601cc98e83b900420d0c00b860504360afc190c443110d005e02f80b300e6093498e8021077e0454118822d04360ee400b843d057f0afc19083a28687093402f80b300e64c7410d83b900420d0c0edc25322ee209c42887fd03b633821a1c02100be02cc03983bf263a093408a8231045a1aaa126c38b0c0a0ee401080b300be01cc18e931d046209341a189830fd20d94348868b10d204bc194952924b50d961c5805f016601cc98e822d063a0efc84783651c0e34721b2c05f016601cc1df931d045a0e2c1dc802106860c74118824d08c2086c3f486bb04ce058c1b28dc508860c7c8aa832087170d0c02f80b300e60ee418e931d0462093410d802106e90936359825106da0da44af81cf07fe035c1718fbd049a188a1bac25322ee209c6d088510ffa385c9a08ce08687017c0598073067b3b2498e43238d36479a190cd3b1d790b8612082452029051e02f8073077e4c74116823105c2218c6ee410b8c86144c1a540ed9d3a2ccc70d8bdd1a8602540b78f868167017c01083bf016603b498e810b2652451410d83230c0a094c41f882710161ff40a381db83b643c20a3ceb51d723abc19093088217051c302810b01da1adc02f831d07ea051c01080b3077e181c08a865b0772368c10091491141051e08580b301da0c7435b8a0700be4c741168147043600848a283238666110c44e8e74828f017c1df80210716045425640ed80be45140a3860501d90b366c48eb51a72338c7bf8bd281db03b499482cd17690c865688eb4859b017c05980ed00424ca41998443077e0ee42c8891307560cfc10d822d04622d1c2be84971cea44143fb87ff23f61f442628e18828f017c08580b301da4ca41298021077e0ee4304807b0ca635d441f882723f61ff470c88a9028e086c166844921e10b361668ce2828f0ee433183bf067e1a3c19083230f3e2474138813d097e05742cc8b7f12dd03b619e8603028e57fc01083bf077202cc19e8603028e39d46ba81150216181422c833301da086c88287f723f6202c70c88ad1d022ee47798d2e81db181402f83bf067e1a54347869306420c8cb0f879f097611dc21d803300ea014c0768270867b02cc1dc805f077e00840a3914504a635d47428e2b102a20fc8fd880b1c3222b4166844927be34f47dc8e98859b3ad469c8ef317a50a5ea238bb8828f02cc1df810b00420e2c08a840e8167017c1df80b30d6e042c430931d045a281c18e8021222a22bc49389691352257447389a28167017c8a281470166017c08583b9176a01ec3318da3094e263a0edd3411c2d051e02f810b028e0d0c02f810b228a051c1df86091b46263c0f49395027a00b40178d1d03b61a2c1ec86230cae196a0edc61f0cae13fa0a3c3bf0cf6157419f40b3a652017c0858171077e02cc33d810b07161822059c3bf067e08b41188147052e02cc0cdc6910b8a11742a441478d1a1a2c2a495ad135a189430f865726d9042e02f91450216192c0858147077214ca0b2c6b706d6487c36f4115935622c449588d712ba248c4c8410b8216017c166810b022a180c3038518822b017c1df83b903fe00846ba8bb914a22c3c0ed8e03012a22946188f8e8217042c02f91448217042c18e805f028e0cf2085c3b90042042c0a383bf022a0dd474241159aea38ac5288253102a20ac0cd81d7022a1d0c542410b8216181402f814702ca0c7419ed31d04a217320b2c16500be45142a5805f04ce008452895ad027208ea15fc69b1119042e1df805f228a051c02f80210772042c18e931d0d6e2b9411682312a0a12b404682be82170084528805f0a96042c89c823a857f02f40fe86cc82cb))) (q (q (ReplayFast.packedGroup 6 0x8c418582f31696026c1f2817115da140c99485a682e30c2c302809b07ca05c2179c2310bd20bcc1bc830b07ca2b945138c6b083e07ec8ea8237846e1512179c60526320bca121c07b06d108c61d0836106e20d9412193190462337a121c36506c20dc41b683bb06e608c6121823086cb3b6c1b8836507760db41b993191c8230a45944373abc64c647cc8bab02322a321b2c38d07761ad42f6864f065e0fa41ef8ac306ca01e42f3839886e3005c1b88017151e578c00b8f99077627321b8d3bd1f3230e42ab89e286db005c1b5d301262d0da6079851c86cb0c2417e8f3501b10d8ea5d8bf72bc62a3a1b0c5fb077618146d3830b002e0ccc2af836306c2018a1b1c9dd13a627d45248ab914950d8628b850315850d762e387d882470d2409143598b8a12ba1a8c47b23a5084e128821284ff063413f41238596048a1a1cefd28a10cfe98c89ca867b19ac756433ba91a4c5a197c64f28bd0ca6630854f187d0c964479316863b0cbc70342dd8cd613143149562825f1adc19283ef27a20dc42ef812f05ba453215fd319057d0c0ea188b3a85e72b6c52942d9a62e1a946258b0918523892166c8fd0c3d094e1bd8252857f3a8473642b386f207e42d884e90a3a03cc20a836304e10a8657680f91fcd01c612b807085332bb4994923684a7094c1384297a9aa487c1b3428b86f21a2c34983e507ea177a04dc1f90135094e1bd841f02aa50d2126cc4502de2a52121c38d03f201ec42a9388846320ec11893ab1952154c64a42318d3208c49d58cc71936325c55585271f920ec442642318aa64eac656422d984e156460742279836156462f421983f257ea0edcc470ab2304a0e7c2c1080e0bca0b8d3191b75051e34b8219127104ce1fb83ec82430bb4ae94115851621bc49841118cae195406c410f809a0aca086d387053103b61f3954681671a9c18d8350815705bc58440739772025470140218c864afc30f868b02b1005e1d980170bfa03b499480b3002e0ee40398021044e0c7435c824917aa3e040988dcf07fe0d7406b82e310fd008600b80210156043a010c0730042281c1e0831d015602cc00b85ff263a17ec1169205120d008601080ed81560d92010c3c101660efc1dc801701560c0c01080ed0112021c05e80c90b0a22c449e8417026503b60598073015605c41dc8017060603b416c851881db02cc6ac80ab002e1ad41dc833f0d2e08c42e081cb1a9e12fc274859e80e702ac0598017077201cc113831d0d7209241b48dcf0e1608e2039c021015602cc00b86b501da01cc18e82492bce15442d98de1263903b600b80b300e60c74124882d004e1c2a039c0ab002e0ee418183c10772008403980ab8166005c1dc8111063a1ae41248369015604841e08a07065203b498e8dcf045a2d1c56c40ed92263ac471b864f1e0902ae1dc801702221ae418e80b304920da45ea81cf0242281c19480ab263a373c1ff897f0b820b8c21a85f48157005c07685fb015503b600b8111049202cc18e8bd50d720da41dc810d02420ca40a383f507820efc0108b7715a6362449e8cfb1b02364c707816f01da1f8c6ae40ab822202cc1df80170d720c741248bd506d20ee408681210652051c89d83f5140e0f040c58021015603b405e88b111ae24ac4d58991135e4b5c0b7827905da4162076c1cf133d02ae12982490d7204540558ad90b8214dc21684330bfe17d41908629052e03b20a3c5bf0c9e0d84a0b84330a6d0486086801702221ae418e80b304920084af3931d043639d42d9825323dd043608880b30042043420789a30a9647a498e410d804204441e083b9002e1ae418e80b304920da45ea81cf077e579c65886910b8616fc29a802700364c742a48879043610f4752812129d648641ff81fd05c6142c08641218d7209241b48bd5039e0fd44cf410d821a45546c4410da2aa0a8421b8b271d6a043453241118782005c11383bf00420ee408887d304a60c04362879902422ddc5698c9119f636045ba8d928243094c18086c50f3221143f982cd115234bc0a393350241051e6638b311f723a6a088c017044e0efc18083b90bf602cc0108111081e229446b892b127a268c4d789ab043657aa099c30f1fb5044600b82270d6a0efc1dc8dad004217ec73a869b1aea1b143cc811103b5019632795f100ca517c143873e824317fc19940b387820cec00b85fb0165043e2ff8bb481670ee4010837301660e1c039ce75077e3a1434d80728167005c2fd8265002e0dcc11387d300420dcc1df83b9070e051c1b98227002e1ad40e580b3077e0c0437383871ed200844c1854b002e115c2a28b39048624e2059c3b90042005c1b98387044e0efc2f686b50c2e02cc2c887cd1e4e13ca059c6d31aea3a1436a869b0221005e05993b1002d02ce00b8389228a089a00bc3b3078202cc0878593002d02ce090810f0166089c1b980170bb610f4099850b0166089c0108017021e0dcc2878651134504ce0598227026604841b98251002e08b422885c9063a1b8caf341338166372411341218166089c1b9833c821f043c1dc80b3044e0dcc010931d043609341298845107e1fcc88b903b19c1043e059822706e60efc00b8121049a0084059822706e64c74118822d04360c74464810f0d221a2c30c81330ae5043e1138373263a005c18e83bf24960b841ac897f025e) (ReplayFast.packedGroup 6 0x8e41d58379046e181c11c8379083e070cae143ab87560fb41f483f707c23e921d5c3ed07560fdc1f1837d08220de41dd86b905e609241de8271046641acacc801b026e555c7c48a050b7215244dc43ab87da0fa41be83e307c2182428b83aa87ef104c1f6c3e906fa0de41f6841f06160bf42d8894f03a224cc30443ed87d20de40f583f707d207ac512837907da01f400d813704ba0d9a1f6c3e903d60df41f68379077628942078367082f09c409b802d003608ca207c24501b2140c30443f78d720924642893287db0c2c30443e986fa412a1b5c36b27790f7e14289cb0c5e162a1ecc59d1f1247b47a2908520ce425c7ff43198d360c621d9c69f25d1017e02f8750825f2b94768812e8757140c06c43a38a9a388a1cfc62f1d6d0e6634e869f18710e5e5d48119151500060008fd705463fc21c5c0870032022c01480892ba2235c1198cd91fca3f1c7eb839708323fa2193d5210c4908ae193822a87130894af543878d221a54af343778ef24fea1bacc63229e31020b8ce0d089205c21b9c131183d0a2e00b828b04e108ae11590088517086c1454319987a45549ef8c4d044a2f5a145c69b104e1ff49a0928118dd067e7fb83e5144e2b94512831905160362031c3e5144e2b940cf806286e30894940436b93960a148f8858a80a701d4029436583d656221b1c0190056117ca98409f81ae0b8c23885f480a7027c22b805286af190c1a586db03a63022184c08b1eb10bce0168327048232c20edc31b0786076c00b82f283b70c6c1db833d19e2076c0ac802106ae44dc2a181db0a163bc20acc68d0d2205620edc31b0786005c0ed83090a0a201c2af94bd2bc62772184c1db0636300c0ed8505002e0cf4a8084b329720c2409041db802e076c1e1831a83b70d8c99e880703b61564af18bae86c70c2435f88310efe360c6cc902b1e510d866a58e6686bb035c25584eb169d0cf61de831a86570cac7f5900c865706d40dc90328653197c310828f006505660ac9566864b0444b10431b802e4eac1b595e306360c9419483b51852578c3ae8b52865333c453b85bd1f222ada192c32b06360dac1948cf10eba3e6408c8aa7195e05bc98b9307064a4eca195c31b00aa33c42588f750e9d0ca67cc81650a7e10f42a58aae864b09ccaf6431ba8fe20c4754430986124c02179c53d0d461a9c179916686131a9c5aa822511550bceaf18b6085b3086c19240ed80aa37fc00b80ed00aa0bcc16c8d6d18923b4c98c8e63160e39dc0ec91830d6e0f1c9c693170fde207447c878d06ee39ca179c05505b22c1c98c86991cee25cc62486b71f32046471193290a8a152c30d8e590a4a10f42c3912b03264102177c32b06b90b6602a833a859b1a4416642bf9f961fbc3ac42b38cb6030c57286b702221b6c9e8859507d90a562248540845b1adc32782490bfe0a5202ac75d002e015411642538d6e475a116c165045a30947cc81191be908b6548861515d507d635b8ae50c864e7c0fa4055802e094c0b284450eba1af4116805484a7059421e854b04a50a867da8b0a84a7059422493191c5908b62ff82d8843f17fc64c41f598d615b436d40658b7a01920b5c27328f9059634c853d0cfa24fa076c2b302ca03b40b585fb043e08b412483e51fee289c60882530c520b9c1848821133a03620b2c16502d60acc10f822d05420eec7fb86290762289c93583e50d3221148bb87fb103a0cf435281f505ce19b473941f58c520e34129841f046a0914837896b03ea176412c95ba85430c2c3028ad5066615644ca422d82d60cea10fc1651b4a05ae15981650d7a05ac10f824907ca49ac513943503a217fc5da8227a652167a10fc16b02ca17fc689416b87760acc113816b043e3fdc314822d044a118c37c866b176d08b6a3f881d0cd643042da8e78843f05acaf193ab16a905ae1598227002e05ac7fb86290d3245dc40e866b189d05ae00b8165056608b41138c250762005c5a0801717f6312c00b8699108a1fcc41f91fb28fe20742a793df268210f4150816b264a313c33586710c520a7436e83c7049a0e7a0b5c699108a1fcc9a0821f27be1104022883f23f651fc40e854f06520afc5f688e10cd619c418d86310c660a74177816a85431a342a18c32845b089c1598165045a0a845c982291c110a860b28227056608b41d886992bc62f245b486a5062a242445e93df0a4a4c4c5cf422d802e1a646308c5f184e1e7435280170d3208b41d88bfe845b477445e93df121230dc21e8e46845316d4a5042278566059418582a10c0a0ec419985590aa6089c56a88c7114e256448f889f131622544b14227844e0acc30283330ab20ec40b28c7d04522ebc112822d0bd63822116c44506c1089e1598605066615640b28017045a089c1798a98854305941504361844a0254b0e4229963a08a454142f3802e2d143028333088a407c3ff87d11f990afe2a78a92856725342ff8165057d0a8630292d2846316d431785d882e311146d7416582ca05c403dc07b1acd05c6118817102ca0a8415941658462059417983e50d6e49ac1b188f9262d0bce172816582e208c41bc82f306c20f9435b926b15ca0d8c6fe828b09fe009c903816485170f9435b926b06c63fdc1bc8657048a0a2c5c0436386f2092449994d5243d0d861dd83b90fbe4c64af18bba85e70ee41dd836282e3)) (q (ReplayFast.packedGroup 6 0x53c62e844f098244f4127856720aa06de7f6819301fe1bfc38092670e1a05d47f6819301f206e40db90b5215a13bc4bd895708b90f6e9fa814d876e062a05dc1af1fda03f402c819501be00f4042814f01f23b5415b814d0e561cb42f285a90e1a46b43a583db023a046c26084c30a7242bc025849108b6537421090b501761bba262d07b1fd912b67f6818f01fe053c25692471e5e12d621f90ae896703e456f84e51fda1ce48ce84b3215225d416a87a289673fb407f81ad0e7205d42b3814f01ce07842d484e50b56167c85a44af829e0b5c17190a9085e42b221fc42b0096124421f44ad9fda038cab7846d216a42bcab991372162159c24085f2892706b47f680ff204a124c79780e3166a11b439c90af02ea129e2b39136892707540b090251fda03fc0a79139215e491c7b8872088d344d4858442f81ce494a0f1d57b2892491a005c0f90116254c85a8fed029e212c2759071146e039c0d99055031e15a40f095af1715000e7f6814f01f2002c20381cf1f36078c14d8003085e1d1a01dc03b117d11865a48f9a88bb429c01a90a888ab42dc16190a8889f317406e92c886eb360c1ba44438cd219dc33990a9216e0b0c8e3412585760362008c7b90e5211a400881248883120c1fe443bac32159221bc4812c2e31720a8c47d07f9053e0a88495029e41c409f80f900fa3fb400d81452c5a409221ad2d100f9054679781511fd9053e0a78fec885f42cc0428de6829b06548db82b681f303bc0798f9b1e5e053407c92bc842311ec0d540fb8906120485780fb216103e607b9071085e1c143a687010e1a1bfc933814d01e63cbc07b907101de3e6c07c90a901b6030c7f681950dca428c0ef8035211a0a6c20390a726da08448568395268e467482a429fa436432c14d829f211a287c853414d81e63cbc07b9071029a3fb2219c3ad214d10be0d681af20aa409407980f702ce541a20ac6af0ea24ad436e42a5854a3dbc3b641ed83da01f216dcd5305b50fa61e683e8869b0d341fe44119a5e38aca118c5087c3259c5ae919287331b248c2438b83ae32dc6364379878e1b7c36e85870c524614203866e864f0fb4362430b8d3e1bf43428c6485fb133489b932908b10ba6071927885c333bc0ed8c7e84eb2af408c8cba849f15e4aca40bb8e22136c04280df214602ec0ef821d04ea0ba488f423389d228b209bc69b07310006000824e8197020c95d407984da3d1c2eb82571e5d01c62b3859c80c703fc2b48dec8033005c038807700e2005c1d88029003200ac1de83bb0466018c30186050a16492c22e80ed0d221524458892b10ee0e2a031c3b100c60f841f280cb011a022c9568b4e80e3018c1f083e5078e005c1d89115077601c4014801904660ef4065808d01162d3c956850b0c8203b449595d1116226448c388f480e30eec03183e307c20f941bc83b1026e01c45a784eb01b201e428b8dd915823cca09bc13700c60f8c1f08c1909ca267c1218d66826f018c1f183e1082a2b7a038c41100c70de41d88a25077604dc04d830b05fa01c403182e10262003456f8b4e80e3022c04680710c4904de1bc801700ee022c013808d018e04dc19342e186f20ec4a1a952112660b821cbc397169910b6076821b08331a643628b95262d103ea10916887fb10646de840f1b7e0ccc6e3940d085a3404217843307fa370a219c3cd0d3e404a1fec9451292103c6df83331b8e50342168d01085e0ff43018dc487fb0f344f3916f2bc60ff48c886f701ce06cc164862f28ad10be6a6842d1a020c542078dbf27f208941dd8b7c885b0ccc6e3842f1b8a31c4216442f8c060ccc6e383b11a9a103c6df8dc30c5e057c216c3b516f9106600b8c12882f0e045d1440f8bfa37141998dc7241e20c400b938d18250b7e1f786dc813f0b7c04f43f78bda2b947ee80d887db1eb43c387991b150ea65798b0e80931814024860307da01442a58bb48093180c10883ed0036012402683f703520ea4132829101a6446426485e287ef07bc1f680510c06152c3f443ed8422005c119416b8d0a05ac38a43e98d3e18b433c9177107e21448fd86d10ad23b321eec04d210d0f6606180c107f10eae0e281c724410e1e59f8387028a053c7814387967e3bac777436b94ba27e41e78a1486cb0fec1ad82f2867f456ca6e42f39ece05440a28f0c852f006c7ec428b81864ae2101c2030c3509167fe8ef708fe3fea11bc3ef0789067e275866480ef067c1d580770e35067e1228297046e0eac19f8411075608dc14b8245067e0f1c1bc83b1033e17fc1de8271043618141b582f3052e0de41d585ff0c0e08dc0cf8245067e0f1c1de860504e2086c1b5828b1ce90cfe1bc819f0c0e10141de83672a0e0d941c383d9067e27221ecc3411fda3fe47e787571fe50e1e1bc83bb06ce0ec4a85802d243e10742d8436586f20eec1b38365082d0bce6ea881b231e2a3a14bc379052e0eaa122c2370756095c1bc824506ca13fa14bc5450a961a34298845505e6113a11bc3ab0c0e08e41bc83ab046e0a5c1c38492852f097411bc23706f21adc1f2926b052e095c1bc86b707ca49ac14b824512aa107a11bc3ab0c0e08e411b837907b108de12b83ab0c0e08e41bc823707b315141c3c68d070d08de1d58607047208dc1f483dd21260f8c1de8379080a4ca40c383d887d3104c11bc3ab0c0e) (q (ReplayFast.packedGroup 6 0x109c8e092f700f21d1c21790a8815b015c05640a5801e42bc85a847b01623cbc24080a4816302a47cd8fed032a037c00790af000e42b416781b1216a004c8598085029e55cc858805d0e2e49e438685a904ce0c3c85140ada33222fa054c00f215e025e8e283c31691003e00390ad059e06c400990b3010a3fb421e853f006a3cbc007805d2162025c2a5848d1281025e21e8096814f130c79e400f802642cc0428007215a06c416780351e5e10f4007847d2162025e23d90ad216a0754136854b2152107c95184070bfa0d42007c0132166021400390ad03620b3c01a8f2f001e00ee073804c801f004c859808503620b3c01a8f2f084a3fb429f8043029e479438b92f70e4a1ed48f58747089613042618f9b008e3c4c074818d053610bc92390a9001e4df423590a6806b015c24180e3233200ea003d0b503aa004c8598fed01f2074c2748967214e00d485780430a7e10940038f2f02ce015c24180e300761bfc38087030f5e1ecc22584c31f36021c4a990b7019620d40d681af0ace4154812818b020a0fac96340079fda00d4857853f216a004c859814f01f2001c85b8f1b12a63e6c04484c31e7a03fc82a40079fda00d48578043216a074c07c84e912ce429c0ea801321660b2400389510112021c82a81a90b723e6c42d84c3108d001e00990b3214e18348578fed2152099c846820b269a1c4c3b48f9b0f96001c2608068806b42d401a8f2f0922074c07c84e912ce429c009826704da42348548097216e19cc17186d91aaa4aac931409781ce082c00990b31fda03e430691f50e2619a493a8f9a806b00d4240845c806b038c7f68037216a074c07c84e912ce429c45f87010e1a029c7cd8195012e00d47dd82632151029e38091ad0dfe1d7c38180e31fda00dc02b81d301f213a44b390a7078e004c859814f010e47145a489530466254414d818d216e22e415d90a908d6032c141934d001e06b494140a5a53a42c2034cf13078603a2028cf2f009b09b4854403383461ccc3e192a88027004c7cd8051008e01a401990af09a212240674033814a0634034843109da00cc82a804d216a06e47f680ff00263e6c0a792470e42499c0ba8567099e12da052c0131f36014402380f9014901a60098f9b00a2011c07c8069014b133c0524069809a42d485880511fda00cc82a80ff029e06340f184b480a3013485a80131f36125c797805101ca038c8549071099e060408790b10902069c7f6814f169203b4857853f087655ea026c0131f36133c2778fed0066415407f80131f36053c07c8069215e013405480a701d2063400f8f2f248e11b425b8721015a159c94d404d9fda01a4857804309de00cc82a80ff0102004c7cd80f9053602c400f8047009a12dc9f48f2f211a159c3058057090617cc838825905760a1c853820b05021d8c375842302ad02c60098f9b01f24e12034c0131f3603e49c783c325e900ce0098f9b092e133c03490b5006606347898fa71e5e014407282b5215100ce06e857b00263e6c03490b5099e00cc0bc81c11e262d248388f2f08f242ba019c0f900263e6c2678adf006602947d3801b280d00ce06e80131f3601a485a84cf09ca023424b81a102fa41c40d980b1097200cc79780e300a100ce30582bb008e03a4019829b050e081c80790a70502533c25740b18b563fb40a78421085610c485790b10a7e11f405840dd80263e6c03490b5099e13947f6814f2ad24f5489e84b7034242bc858842120e214fc23e84f480d315e40d2956880273fb401e801320e2037c0ca81bf216a01a482a8579226e42bc29f80dd204a27cc2d4823e81bb15e40a6956c80d3004c83881bf216a3fb40ca80ff035a124c0e880690e4a18f425690af0e9244dc39b887280d31d2c2594013811a3fb40a7841d1e5e037400990b1090231740349055032611b40db84a7215d01a620e849700d210d485a4013892e107403490b51e5e004c82a84358b5e08fa009c4311fda064c009845a883b44d425a90b1092a10d48128fed03aa053c76a847d053e107485a93e12286138433990b6886b03e40e181550869107629f87bf0fb646142b0429f97de4564abd41bf892e01a47f6814f01be06cc0ca85ab03c210fc3a590af23c255ec23440699e5e0374028d0b31fda3cbc01b814f01f2139402880690a3611ec03586ff0f72123c07c90af2af61294858406989ca3fb401b814f01f2130426784cd1f3642bc241806b089e1bfc380818d032a064c3cd87290e1a41c482a8bef16b6474481282bb080a107420992e3215242b41ca829f037e0f5c36490b680a33fb47978037029e01a437f87b900a242bcabd8157830242c2028c05101f2055a264cfed006e053c27284e7216642c4240805bac2e01aa028cf2f00a242340a780f90cd219dc2858673215242dc07282c32bc21c1c3bd91c705ea3e6c14d938e80a3123c028805b0a16132202dc051091e016c264c4591ee6132202dc0f902ae42cc2478fed029e130426984fb1f3613f40c68195032641c482a914316b6070496e83a7216a0aec85684db037e016a27ec0dd1fda00dc0a7940889934a145c3445d890a42c2187c2d108f6423415190a91fda00f40a7867704da146479784c101ba5022168d08d054642a40478fbb01f2123c33b82d105360c3c00b83bd1109033e21580cf2279116e0468fed007a) (ReplayFast.packedGroup 6 0x2140a78187053e42bc1368b4900ae42a47e08f9a801f42c400990b3084e13648128009001e11bc006872b0f8e128c2dd860b19e6159c398875b0e1a1cdc2e9800320e203e40e3801116ba429c019802b006a42b401d905507623eca01dc4050c52004c8598ed50ad60f543568345101100d627b86d929f500ce0019071038e03e45ae90a71fda03f40c6803520aa4acc01990ad03e63e7201ac18d000641c47f680890342273c7cd90a9007a038404c4033800641c40e380f916ba429c7f680fd029e05cc9598395215a0b8c90a4011a162004c859842709b24094004800f08de003439587c7094616ec67987310eb655d40058fed01fa01740428ed5216e22e431b85d50c6a099c84680410dd2083400891d920a900ae001907920e1004602e8013216602147f680fd084e01043748207000641c40e384d90f8e128c3058cf30ace11ec07c8011215a06ec01590791fda01048d6870d000641c40a7818d0342046c7cd821d013900ae20283d7072a54540c3801b03d900461d694fc801b004c85990b1204a002421384d900163fb407e805d000641c4042814f024e068c0819605068242d482a90ad04ce4234020800d09461f24375820b214e104c9a4400d81f202244a980130c160032007cfed01fa004c859842709b2053c07c87bb0f7e1f1c2f284a3024e068c08196050c160d0485a9055215a02244a9800d91720d5490883ad0dae0432005d0252162004c8598fed029e3cbc01b800b001a55d2005cf2f090242c2004cfed204a03f400990b3216213640019071029e03e42608009215e130c7cd80870016232c01990b509d216bc4aa851f07ba0bfa006c7bf0f86179438488df04bd002e7f680fd002642cc26c800320e2053c0238f1301d6063482a81b508fa491c00887208013409426090b1000641c407c80971f3600247978491001a42d40de800b01c20132006c5af29b9002e0048f2f09223fb407e80132166136402e8085029e03e412f86ed0e5a09b400690a90a3a440427590b68013004c859814f086d001e007811c8007002c00990b3000642bc00384db036602147f680351e5e00ac82a803b0ace012c1ed80088097004c8598085000642bc00384db0366002c01a8f2f1fda14fc212814f08f6123427a90b08077004c8598007000642bc04284db0366002c01a8f2f084a121c3f387c70942130426180691f3500ae07f818f0ad218f4007d41f1715002e0578fed000642bc02180132166053c0059025001e3cbc01d802b2162232c02d402b857603e4273929108ee00ac96590ad0bc20b3c85b403b9fda000c8578043000e053c23d806b0e0a1f6c2d5935c801f002c812804d01f20b0415e82c3215a429c85b808b0e69002e05a82bb002642cc00190af084a3fb4021800709b606cc042814f01fa0adc946872b0f8e003c79780bb1f3600ec00590a88077011c103801321660984846820b214e0ab49be82930982182c251400b800e004c85982c1057a0b0c85690a7216e16ac005400f8bca1c14262400d8cee19cc22a40039fda000c81282b70bca1c14006907b1e5d003600190251fda0adc396874b001a053c01d80af0c7e16a4007847b002642cc07c80bb1f36134c8e285190a360c1427584548077001c00190251fda03f400990b309b606cc042814f0dda21740718050800700340018f2f0076415404481c90095015e04480f90576036427590b7059e0b2421990ac8097038c02b80132166001c26d81b3010a053c07c85ab09920494174403b9e5e3fb400990b31a6e001a001c00d002642cc00384db1fda16ac001806320a9000e044845d000e16ac00680132166136c0d98085029e03e402e826704da423485480e7000649e485682c30e6a42da007c00d000e06cc7f6814f0b56003c797804b00760782025c7490e1a01e42698fed000e06cc00685ab001e3cbc025908680f33fb400381b3001a16ac0078f2f1f36099c7f690a3001a0b42007c037117e4804870400d9fda06340ca8460800f004c85990b5000e1364858800d2ae642ba006d0b5002642cc00384d92162137485b82111fda003c7978037117e1c143a687010f661bfc3af80b709ae03e429f842508961304261849b09323e6c2f9808720aa07345ae80d9001a429c25790a9031a4d34a2c908c801f004c859800709b242c426e90b7091a06aa004cfed0a7e075400990b3029e40940b080fd27ba029c7cd4007801e42dc00480fb1e5e00ec23d8007215a06c485a81d5002642cc04280f900f242bc89c816103a24a745ae90b1214e0b1c02e871d0ef6099c136908d1f4242a203cc00f216e002423d847d035642c2004c00f216e001c85681b1216a004c85980851fda03e403c8f2f006e038c45f80ad0e021c1416082c70e1a1d348548b5d001207347cd9055055a063c23691c5215d01e600390ad0076028c03c82c10099028e85a805d21623fb4ab9848d252242bc9ed853f128101e685a800f216e13dc00390ad0362004c85980851fda03e438b871d0f8a1c343bd874700123e6c043804700f206340c780a320aa0a6c0e680d905ae1dd485440798362004c85980850f8a1d1c0a7842f009900260d88fed029e0654851842f03be0a6c85484050011003e00390ad036242d400990b3010a3fb40a78629059e003c85780a91f3600f406f8195014a02b4ab990b100ba))))) (q (q (q (ReplayFast.packedGroup 6 0x7e4123826d03cd023602780af015a02e40fc837b011a0a64098837307c60952046c0b9009e02bc0fc809a809f013c05693191d0602d473b404f815e02e40568cf1002e013c601817b0a1610b4475404f802e02bc05c80ad19e2013c043808d180623ac4cb89791236233410d80ed09aa342c4b9404f817202b467886b70c36161c0128017015e1a6498b882b0cfe1a941628a230fca15bc02783f70a1a300c07680bb04360ed420c824d17f5013e0978d2b009e02aa056c0170159026e7fb83e515ca18a404d82e70e4619d4410897c815b02e40578cf1016e032c0568d0312e64c5c51588f8815b02b44758e13262e28ac64c40ad95ca4c5ca348c3d1f321a9410d853f015a2584712837f0bda0fdc12482f91fdd032e7388e27189a18540b240b7816e4c646298e771c5a185461e40bb81da086c34c84191b222a5205cc0b90a1202e41b080170d7a0dd45da8c3d262e3e64352853f2c2102e667880cb019e086c05c80ba819f005c0658419188d032e2ac83fd002e033c05cd33d01720edc07640b9802e02e4065855907fa4cf407680cf8436106462694691891032e05c8017188e10b499e80bb8a960c0c21e8c3d1cc502e6057837f0786152c99480b90eba39c205cc5450d1a1a5489d843d187a398c2ac8dbd176234a472c845304f212f49d08dfe815f02e405782e4817302bc6d280af0a46141405780b901da4c5ca4688f912e607c205cc0170436106462440b7a6323a0a05ad493187902be3ae80ae8163005c62740af8d7a1fa498b86a50bfe2f92056cc332bc62e6a054c15302923c3a053c7872c35029608b8a888147005c61d409da5ce3cea013c02d004e2b9c14b40998c0e0ff2031c063104d024e00b8392807b274c04983bb076a00f49d883fa807b17f41da83bb07fa0f0c8a2838107b20094357869f04d6099427d803d0b2e1b641f082b91692133c311854b148a02747e5920b0c56111c51e409393a6024c8a28098813b282c51d806d138502661dd83b50bfa459401c8a531422217c34f89fd12ee01e2049c9d3076a0e041dd809300720ff413785fd2bb20c7c21e80390d3e30f436291772416245c3cc885114162864536816b14d1025e2d881d522f62842049c69f0d1245ca048c35b010b0c7c1fe4079a2ee21443d388450f160f3c254840b05e201a2039c6b705bd01be2df812c80db0464293816f15524f3469f406b822e1ea2034c313284e422c2fc916109c606cc9f340638df21f3c3fe9261088a16cc16e40618d5a18bc1e7889280bb12740b795411a7e45a40d887830efa1e14408917123f61d0c88d8571260a067434185290a5609ec13e80930122183c27191b880b7408c11282ed05561a7c8a88339032a520202bc39d120a542201bc44502c900963e98024805f01cc587402580c20cdc02b802f0f2e164400b8037038a016c1c2868d0afa566c01283d907f2035c02e8efe80b700dc02d802e80bb009428581ef10f5016e0e2801700ae1e5c2c882e307f20e9c6474037805e164436f86e10d1a19342be8a292b3500be02b89130b22016c01792210dbe1b8434686290afa566c24b934b038203dc08882691d4a4c9401b8cf10c12125413881630476086c5378f5314c900de9108cf1038205a437084970c52005c0ea839303de18242828037076a01747628bdb1d6a057c6c9405d985a204c3a28e2b161e0664628402f8b224124489884b038a015c1c2868d2b364d2402e80d707e23bfc1c2868d2b3616442be868b0ea207bcac1802f0c42062425c405d870a1a34489858f01b1016e48980f500b64dac4ab82d500ba210c1c2405d838a015c489859109e205fc0fe89ed1259016e07a85910dbe1b8434682d70afa13c4489859116b601b4591959a80af015c2c8806103e60ec40f5892f12262a9437081fb01b2195c36f868d2b36560c01784b9244207e499485050fd1015e2c883b101aa139448a4051a7f217fc73d404d873a3a6a025c01713b9011e441936110cd010e265905b203d00f635785b1007716bc6d4403786864b7201acb4d17520e5c544403382322a22015c27517e1007e87284811e7d004e301860526521d52008c985049d003e63580b927a100361bc936680173d0c7a34009827e1f82001c00909160ff400590af0006120c797400b890a0022001c009090a002424684e7000641c4005902503860554953400b80163fb4857853f001212340098267211a00347cd8f130de6152c158929103560d6445c8e26801b3fb407e8059002642cc2128043000641c4042800f002a1ba43bd872b0019003e00990b3084a130c7f6853f0086004422680fd000641c40a78221023e1c84007872680233fb400190710f6e1ec4007c77b0e5200365f790b50886450a005c01300121234001907101f2002c0f7928b034e1352005c54b1fda42bc29f8009091a004c859814f01f201f49ee8a21003e3e6c1e084750986276c2fe8a2f148228e405095e31fc5002600190711fda053c004800b02aa44e4857854b0a7e28ca005d0b11e5e12047f68037002642cc858814f00dd002600580091fda409407e8013216642c421384d900ba000c8388085001a1cac3e3870d19e6128c2b3860b001e42d42b49055002206340d08f9b007a0264070809d0dd242a414d820704ee468c8534011800641c40e081bd1fda03f400990b309b2) (ReplayFast.packedGroup 6 0xf0c1da8af51a3609fc8b440fb82060414026844700ce03d400b80f9014a043c13f80fa821f01342238a88820b39844f6804d002e15544ee40f59cc2005c07a810516860bb47308017009a111ca4493fb0159041673080f5175a0134223953d1cc103d600b8c3501ea2e72081c067020601347308017012e35846038b73088e08949fe88010f0e18447ca8c8a82070eec6b440ff8bfa3a32033ce6113da019c52240fb878626fa07ac2ed0e32057c3d391da80cf019c07a40ad8bfa315a033ce61228a0e3c033804d0ab6395a033c381027e398407d80671cba0134357847b1b3e17f4132826b1ed635a407f83090c3612040a59143015903fe5d6815328e503ee1c0826f071e397412d8e61027e17f4357804d08f63da47b58e5b197e35a407d88711e22175c23e820e81f705240a28f790f061dfc3fe87a727f6102c21e8349015d03e64f68e60809b398402683330c0a3972039cc59178a578c74a404d809a396403980eb85a64c5a039c75d292d013673080eb1ba2013407a8073076a34d418a8c65132203ec144902901f2046463c8e3281f73a5caf68e7b20424fec21e80f9a05204642a58e3280e739840758dd11d36005c53a85ff080639ea028c3b51a690136730804d01f203ac5e38d8100a203d474b8073183a335a039c073042e2f1a07cce61009a0144075801701ea29d45d695e301f218a4a238d7a81f301ccaf18d7b19a21a9c090405181d603d40288bc71d2e34d46c08225062a0bb448682a527f2335c74d822d1cf5014607a8333175a578c028404d9cc203d407583331cc2013474b80518bfe3e44749404d809a0cf466b8313178e0894028404d9fee18a41d880f9178e34d4112831524264fe43c18e7b1022577c02640f9abc617fc7c88bc081eb005c62240eb8c0e0cca072c607012502565998b310c5a2cda041c5fb1cf502066178aa3012a2d3203fc07f010220c407586bf0d4a25dc041822d00fe020441880e481d70204418807f284a2402072d20f130d038e25584eb0c3d020e046807e81031bd403fc0e301f6020c03f8017116901fe04180fb00fe03d4467407f8106039407d8981010201fc075886503ae044c0cb8741061a3e149d888b681d7020c07d8981222a22dc4f685fd11b225dc074c3cf10bd020e4c080f901d203ac04180ff276221b207fc98101f203a4075808302062202041c07f01060a9c3b88825222a27b42fe897719b618bc4888103134903ae07f80eb020701fc041927281ff03fc301890a81ff180c88a888881d303e4072898100fe020c0eb811301d20aa407540f9802e03944c080f90c0603fc47781d701d103e600b80e51302237408189dd03ae03a407c4103802e27b42fe860311ee25dc03088ee81ff44544ee40fb8102020c1df80fb260e23a2072c0e5114503ee1da891881c7038c49a40f58c062602072c0f501c903a603f808301d103d61e180e3002e03d447440f98c0623ba07ac8c101ea0edc48c40f5810201fc041905326fe1e54112876f01d60a9c49b40eb8c06266a074c2a70ed60812071c09701c60eec46a807f01060ec449490530f2a1dbc81c89a081cb005c47980e5076e24a2072c08101064c1a071c01711e5037619e80dd0636033c06fc3c316e1037618d83b70636033c06e83c316c9037618d80cf01ba0f0c5aa40dd99e2182c06786990d4e51fc36285cf0f120d3a067d5e3002e311c06793170ab2087c19940cf802e1f7a065caf11aba076470540bba1aa43942039082817341dc2a240b78a5a48da058d26f1e1216c2056d01d02a63c4204bc38f012d02ae7ef8edc812f180c00b809706fa2fa404b914518a602b4055809710be0f4c1d88bfa815b02c404bc0ad012e10f4055837d0d3e4f7c6614027804e56b204bc0ad012e1b0c346837d0c0e330c1fe83bb0a862d54656844726c102be7988483090242ea056c097241902ae0558097213e39bc1dd8371176502ae84f809b802e312a04bc0970d861a3484f809b0a8a389204dc3b9213e025c6258119077a2c2204bc6030136025c361868d228a15147168e2910be0f4c1d88d188137026c0558119228a0ef458840ab81360ee48a28c5281370ee405586030c0e313c1fe809b189102ae08c86030c0e0ff41de8b07161a026e22387ea812f0df404b83bd01360464558409b813613e404b837d196608a41dd8b52813713e404b909f06fa32d408c83bd156d025e1be83b917d102462a1868d0d860e04048401f87760f0c5bc809b003e025c1d580f724d9025e1dd83c30a8a1a442a59329012e163489b861f0bfa19cc0cf409b885211c200fc09b003e19cc04b8ae10c3d007e04b809b11f60eec1e1858d076a534c5bc81ff0b5e4ca43d08dcd08a2031c0e1854b08ae44e4304801f049202b204dd329226e152a04bc097078615142978531077607fc2d78f65018e08ba04bc54b01360f0c1da83bb0b1a07fc2d78f650386071424780ab012e142c18292851e29025e1da848f07860eec7b280c7090a44e41df95b708a2115c056801f15ae0d941ad809713b9007e304809309e6007a056c367132657d41c0860881570ed4109401f93b20b8400f40978d3e025a04dc3c31692152a046c0ad017202bc0278aed09d207e41dd808d1e6a026c14c80ab271203cc561953501b102ae057838d009d026e04680b9009e02bc1c68aed03a6)) (q (ReplayFast.packedGroup 6 0x2942033c017034a01444ee8a13020227dc0af8a5101f6019a080c05102be4ec45284083888e0ff2033c1971cc10146028804d2632019c041805107fa141407540839d2e005c62d8051009a06946c08b1b0226075c3d48d3520861d140ae81b280a3019c080814f0226157c041939900a1020e033855f1d2e04040d28d8103ae053c0898bc7044a0ce43c1877f0ffa1e9c041415d96563812041c2051d3a4d04041414f802e019c2af8c5a8203019c2af8b1a80cf2c0c0a781012762180c72c80670f0232fa0a7c10101eb17f40d28d7d0d3e180c6bf877301e904069d88603002e2fac0d28c0701d331642fe8c5518ae03a403340ff8202053a075c0ff0c0603aa07fc1a5002e29d40ae8d8102ca03fa0aece5702be3a5c0ae8d350366057c00b947918b5057e04680fe819f39640678bac82bb005c0ae8a9718b607644f385590099057672f815d01ff4eac18d8cd081d739740d28d69002e31140af80eb160603fc0b68e61009a156472f855b228a0e4452a416d83b21a7c7b68d2481ff076434f80ff00ce05d48bd40ff83b21a7c07f81971eda31ec0468d3481ff0764730804d0ab234d49cb80ff0d6e335a07fc1d928fe0afc8bd40eb82be069400b8d79188e2c4c6938e8b01fe03ac74840ff9d1e019c0cc80fe82bf05b4745816d035e057c74781a51af2005c623819700cd05b60d3815f035e069400b81b5180e07640b6947f18a905b63d387ef02da102a0dac1a51ad21a7c0ec918b231a05b61e383cf1cc221ac910415f834e057c0d2801717d6322c6678cd50d3e05b20d7c1a702be06bc66a93ab1d3906be0d281af1b024eac64541af802e29d40d781b5079e4eac8be8e90836b005c53a8ccf02db05b41da8b56835f01340d78ccf0ab2335a0d7d3ab035d06ce1da8bc6835f06bc1da87ab28ce2f1a0d7ce9103b20ed41028bc6834f057c55981a727562c6a0d3c15f1632069c0338b14834f005c54b8ab3034a065c567415f834a02340d38e611cba06bc58d8acf03660ed45408417162e18bc0af8b1483670f1c00b81af152e1a7c0d28acf1cba0ed49b38a80835f39740d281af03660ed45b941b39cba06cc0d783b5177906ce0d9808d034e39740d781d90d3e39841da8bc7177e1acca3f917b100a0f1c1c08417202e2f0411a86a9046106ce00b8e5d035e0ed45a141af834a005c0d78c47180e0764a3941af834a1a7ca3c8d7b02da3a2a0d3ce5d011a069c74880fb1d15069e04681af002e06cc0da81d9034e0fbc07d92210b0e16b43fa87ad040a0ed45df41b5963603ec58a41b387de1e9c3f7881d076a06cc0ec8b1b150245cc1768d84836708142d682eb178d06be0d28d8101f635ea0d5cb43019e31520d3ca7522ed06960c080971cbd062e57385c7005a007442a850d064a04440c580d8834714fc9cc419d833a18d43158eba83433aac6ab8eac833b0e7c7594077802e01da0a7d1770d8a21440a941018d361b143c3917710a21e2435485b50e1e509c7bc83cf264245ec25481010c7618e40a0814e833353441f68858832f1a7ca548078832702340c98ef0832b1814145419383260f0c0cb81951705065e98b808d19e2060434c86a723fa343c5aa9483065d06560c98191011a587c012818119e2190c1a5850b0db617742cb83e1076e0f620c9c08d06360cea0c8c195032606420cac1930d5e063c01294f70d6a39ec35b86a11996103473a41938d5e1a8435f8833002e4b9442241918d5e005c628418f8d5e064c0c781911772005c35b8ccb25ca06546af8e21076a34bc1e4917d20510656357818f1cea1ad473d920b0d5e063c73a801706ea1adc66583130d6a39ec350853b1211064e357818f03220eec5dc41918d5e063c73a801706ea1adc66583130d6a583c73d418f8d6e3bc20c5c28d1f79062689b8542830f1b7c27b86dc8303023419e833a82ff451c367417d9eee0644808400f8ce6003a0bcc59b2895026e184800e80d339bc034809b02d639ea0bac3991f95026e9d8806981360c6c73d8b0900d239f400b8c4b198a0c4c632811313da292a04dc3c30135054ea13908b09c60f3c18987ad0f0e1bec204840b1f2a458407381b302a501a60ba8d6f198a0f3c00b8c4b0d36410ca3f8ee522f61bec42880e700d1026e04d8bb328f239ba0bace6f002e312c1dd94791765059e04d81671cf505ce06e816bab1e01fa0b3c69f02ba225c6624165908201fa0aed04f00fd055e339833f0db5034e06980d707ce19349cd408da26201fe03f808d045a055c47c86be82af055c35f808d00fe005c352822d1895055e0468157045a01fa0abc6bf0d4a1a0433e8c652042172c21e853f0a96389203fd20f00fe055c6dd407f802e01fa0abc6bf0d4a17fc73e407fa41e314c03f8bbb1cee262404683c31856086c076822b15cd01fe90795e31ced017603f805c80f301fc03c406980fe01a20aac07f2519054e03f93e6829f01fc42e414d80fe1bb20a4c07f23c9005603f8014828b01fc8cd41319f120574528412fa0ca418c23f8f18825b115c49c41279bb219740cf84eb025645e2092c59507c104865dc8e85023f0bb434f9330823b20f408dc60507f9043eaf88e7a820b319c62b4103844a2a6a07dc6c70c06019a07ace5900cf03d4730804d00ce38c42aa89ed14ad03d6081806701f6398400b89ed01ea1a6c422830d186a) (q (ReplayFast.packedGroup 6 0x165430385fd04d6096c06f80dd07fa03bc07b80af01b6274c5d880690bae01fc5c78445015103a62a58017026e3f2a06fc60701bd039607280e901d60a7424090a481d7120486740e98906039607480e5053a11f479c40e99e560a7479b40db813a036c0748f2b05463b9a074c0e5054611f477440e588fa3cb206dc483090242941518fb0815709bc8a24001800202661329144808f123c7a84001800209ac8a240018d5e0c2404c82b90002186c01dc0250b2e0492000c3c3228a09bc4f683810002181c1fe85fd0612026456b92a30a1a03dc12d80af1e121abc301809701b60304061829b004a001c00b85a9076a072c20a83f90c520c7c8058047141200ec055809c808f2dbc17b80e5008e1a7c7e5407f80fe24ea072c2090596489c58682f5028a1ddc901960d020e119c0be893a81bf17f47b540998786026206ec6070a39033e8a283810722000204cc9ed06122b5c2ca8597012e009435795a904062d24ab480ef07c2026423d83b50c0614742a585fd228a033c1c0813a819f11ec3018017070e27745048f83019e0c548bb8c65103a0a144e295ef0b1502ae0d881ce807724ec78b834902de26d2000c0970d5e000401d83b700020eac04b80f703f90156034920b176100f601e89d4808f01a4612883d1891000604b914501ca005c2fe94b304de096c132826b0d5e009489b805509a6143427d85b10b2e3c241f082b901ba0f141c389dd019e011c14b8fb7030a267c1f883af0622274c0008dc111664ef2023cf09070e0ff421e84570a8a02e43488695137a051c055804681bb025c8a280e500aa134c01285b1076e06a411e85770a8a0a5a067c6230c4a0444348854506c5011e02389dc80ab025c8a280e50bfa52cc137860308b256dc2d88f970a3a03bc02a86450a8901fe0a58f2480ab56b409c845907fa02e41c38fe1137900de02a8d730c0600da02ac05507fa01fc6b58d6d0d3600dc2ad8a1113da17f46bb877300d101fe01b8017180a35b406789ed222a17f46448069155a01fc1da8b70819f00dc00b8c051ada17f403480cf16e22ab49d88c88819f00dc9d88037076a33d42fe8069142201fc35780251ed20f0c00381cb159a044c0b79541228a09bc780407f9aee0d6c42f40639ada1a6c02a83fd088a30f40318d7080ab181c01bcd750d3201540b2803680ab35d402a8a111ada033c07480df106201fc60180dc81bf033c6b68017180a1c6406f40e981d235d2067cd75019e4cf4074c193263235da067cd751ada0c6c03f88310efe1fe400b8c0501da086ca3a40559ada015406f80552bc60f0460240b3804a001a02ac13f0d7a53246b680b3267a0152059c13f1bbe0ff2056cc5102262c3a01bc017006d01ce1db83fa806f02b419d83fd00e60c6c1e180370aa6064c5f38cbd18e22d4a01bc31b03b600dc35386bf10721eb4417911710621e443fc81930166111c1a385d1076e033c59e889b17f1033e38c8153173102ce6118719171902b619d80dd0636300c6d54093a42e0a74a3e407387fa06041d0810e809b190c36d404995da074410c4007834a35a4026801718aa005c026800701f639843018c59009218bc0564049809a001c056800701f6398434d86a9009208d4401888a809301340248beb000e180c62c838101f6398442f80070d6601341e383cd202e2ff2024c017009a012462c800701f639840748b43079e521a028c69f01fd013602694791cb101360748073009a2f040248bc500a2217c1e680f880e7001c73080fb1cb1013e34f9444809b17f400340498c06001e72f8699000e01240b28cd0809303d472f800700a2013c73083c3002e01240d58beb11da05ea024c04901ea013472f86a50d7e20c43fc901f000e01440278e610786578c4628b5700e62e4463586b706ad0126028804f1cbe0f0c00b80490bf62f04af18c568093001c028804f01ea398472f83c3002e03ac62a8d7b19a22efc749807f0f1a20c441c83c707de1dfc3c887ad081242446994007800e0124028804f1cbe0f0c00b85fb020a4e4c62b404980a203d4730804f1cbe064c075834119e20edc32183c3009a11ec2e986bb000e076c06e821518061a2c049956704e61d4c02480030ec202cc3c980cf068e442c2228d14819f01441e1801701d653d45b940b395de397a003c05101ea398472f819301d60edc35383c30a72005c0c68c551af62efc699831527260f240598efb04462124988814101fa001a039cbc31cbe33c403f88310ff22efc995843d0b6e20bc02881931c8e0edc5b386f1058a033a027c0731cbe03ac02740739cbe005c0ae80e900e5057672f93191cbe005c075815d180e03a45a181ab05da0b14ae9415d9cbe3964af180511cc20f0c1db8e5f01d63e445e08173045a185a087c5531abd03e61db8b6681eb4c6472f40eb8302397a053c323014e410a074c3c300a1019e314862f021d01460af8e5f00a203e40338051222a03ac07a8cd5156603a466885fd00b6334c5ab8199076a31ea07ac05101d203ac18980f5163255540808e30829f0f3c3be877f222e1e9c8458f6308150406333854481eb019c07a819701d103d607c805081d3005c028815f18b644545f580eb01d2019a075c15f01d6180c2fd8e7b1d2e18141fe883d0a163812033c1a5002e301c0af80f51b0101460288a5500a2019c52b815f0c06) (ReplayFast.packedGroup 6 0x152c2d891392b8a0e1a098c1550a8a1a4434680970a9604c40fd81eb03f2008c0e78817047504c62a285310a96025c2d884910262356c90f41558a8a14c42a58097083616c41c6921f039e12441c34133812e005c05681ce825f10047178520823b1804527411b811a151208ac31d113104462ff8166821b11941fe410b88fe0ff2069c48107f9032e2aa83fc815315341fe409b8ace169a04cc567097502062b39118800f15fc003407f8b02001a02fc583000d01662588006808f002c2ef40438016017a012c05902a900861d18dbc8027492c1944011a5ca511a005c6030016003e00b81848017002c0e9801b0bf6077c0b3400b87860044009800f00420094005811a804b180c03f4021802e180c0b9400b802e003c00880130042002c02186030101003e005800f0022004c30181d3004216d408e8175020605ea010c5fb0c06059a008c6030bf618141fe816703a6026400b9433008e0094007802107e20fcc1e38011107a30240654099801e002c2fd8017273e02a2026c44507f9011e02380250c860d2c345810b0c3d011e301800b002e05140e99469030a00ee0e9801b844a0372008c00f07620082007c6730016005c9e88ff7046d002e2fd8099273e034c1a5809b103e576400582af0132034c1a5939f0136207c026800f004a00ec33b86430022187c8e5869706a60d7a008c00b0132026c9cf800f004a034c026834b103e0cfc12986910c3a3efc00d819b004a180c5da400b8132026c9cf800f004a034c026834b103e0cfc2b383fd18d608cc07784e9234200ec33b82530c8617ec00b956705724afc84a86910436094402380110a923f4c5da800b158a2a7459081710be1002e22c83fd00160e0c3f0400b825e002c2d190470489026604c80d38d6e026a04cc09901370ed401040998c0a026c1da860303a60444a34821b022a026406981330a5a043407782b8826700945da4115860a0c2204dc673022a180c0e9811128d2086c182809a822b009430181d3022251a410d8c6b0ce619dc0ab86dd06122e22088c6030289015e00b817501fe015c0b940998d6e27bc635809881a70c1c35b89ef026605e417d40a982ce05140e98111036a29ec0d940218c0617ec0b380a9028a074c08a80210026034c34585c7069618148af83fd257e125c862816c81a7004c012956701a6065414840d3804a034c1a59329031d034eab3828d005a190c30f801301a61b5c8e595ca81a70094026818f1dda1ef41de937a8043045405481450c86008410a868b2ace187c06980311a39034e012829122be328c9144021822a02a40a2939f0c86009401080d3169e0d5c085d1370d1a150c0c74021822a02a40a28021226e0454054814502b200942a181910216328c02640a9802e061408a80dd0152074a02bc22524261e0c3be881123f60c5402b4189888e046a08ac01728660eec01280bf038503e618a831301f102fe01b819d032623fc0cc40a996c6307407c403b851655e2012c0250002142c0b64025804a001c00081d3007618a4324864302ce051424e94b1101e1fcc80f851107f900ee01284c10002074c054814500760eec1d88511042a17ec1fe868b02ce3f1430f40a9804a001c00085fb0c0a059c24e81d3218a0ff201dc4c10152130401281150322013405f85170075045632184c1004a045402686dd0a8e085208ac4c1004a190c166868b0312187a054c0250c860b34054868b0322187ca7985428153009408a81f50216587c05441df91a6074a0edce211abe45f405740cb819645ec0b54087a8f2074a03fc08700fd074e0438e7480cf021c03340ad810e02b2040c0870101048604381208263021c098402b810e00aa04ac0870129073e0438a508197021c065402f810e00ba01ac0870069073604383968397021c20841c9810e0c820e3c0871c75071604389c88387021c81441bf810e290a0dcc08729e106de043895c836b021c47a41b3810e243a0d8c08711a106be04389828357021c4b441a7810e158a0d2c0871c5506860438e84833b021c6654199810e34ba0c9c0871cd506160438c508303021c67d417d810e37ea0bdc087195505d60438b9682e7021c617416d810e380a0b5c0871ab905960438e0a82bf021c4ad415d810e2bc20a9c0871515052e0438c0a828f021c6204145810e3a020a0c087175104ee0438bcc8273021c5bb4125810e2f7a088c08711ad043e0438d46820f021c7444105810e395207fc0871a2d03ee0438b6c81f3021c64140f5810e3482076c087125503ae043892481d3021c56940e5810e2b1a06fc087166d03760438bb881b7021c5a640cf810e2c3a057c08715fd010e2228042815706740d0408d8a5a001a043c087011a0cea054c2870c8e177204cc13302f20362043c099010e0b641e180ec813b15f400340998132023419e4099813202341b64099abc61a640b28099262e1a8c3538b60813305cc04c808d105233c204cc3b702d60c6a043c08d03b501fe00b8c68807b0de4aac4001819e02ac04c9145000200f430383fd0c0609ac06f8bb701b603bc043403d81be000404b866900fe143416d850507fa27b435786111ed2021c01e88c3015627b404b86af04060e1a01ec001002e00f44ee40878156027404c86af01b60394043803b15ad01fe33489ed015602648a2800101d218a48b9875123be)))) (q (q (ReplayFast.packedGroup 6 0x3c34f9177103a006488681528033070c00ac00d001e00640d2811900664e64aaa831103a6016c04180dd076a03b407c837f019a0fd40684011802e06140d2802b004600ac0678011002e4b940a280370d8a1e1c7bc81cb033a0fbc1da801b288e0372008c037000e00ac0088035001e1a740a286c50f321e1c8bb8851009201143168014808b551408740158d3a1b143c381190672209c4088745009a0f341e880eb2aaa00ccb14831706161a14022860f084a379400a873b0ece4d4c340930d21861b2a026c69d232e1a04aaa4049828a037c0728095079a3b341f486790da205a424b8174806b00ac0678017076a074c0c2805b01b900460a28105000e071c01a83b51abe050400b8010806b03d400b8d5f005602bc9728327028d00ae0158007802e06140328017006a001c46692e5107e47ec9c687a7062a002c083809301b900d608f8049034a00cc0674007800e00d402683b51a4e1814054404d809a00d600583b5000e005c972810503720f0c0ed400780ca005c972800b000e04140a3803502820ed407a83c300ad00d60038017028e074c0248bca800f005c0c28a8703a601240058035000e00cc90980df044a0f0c092400780ca00d41ca85a90092005c9728669079a01b48bb933b10561b1405287a723f61f547668169000e0464031805c800f1504a8d85250cfe5214003406d83a616a4334818d22d2484c08b82250d8a017618a87ad0f3253e490b8ecd28fa039c0d682bd05ea573c0f0403583a6012401a83b70786017407d40358092005c01980a701ca08941da803480cb005c97286c50f0e074c0328181002e052c6af9545242603a411283c30271019600b814b00920ed409c805d9796074a024c05d0092357a02ec01700ba0edc02480f5028e0f0c0ac814080c7002c06f80e5005e0c54049405d8092017400b8141010e051a02ec01725ca002c1da81850092041407a8057864e02ba026c017030a4e6400b81850232070a024c18903a500f60c98199019e06940838c8d006d00be909813306710066017823900320ec405981910332069403680ce8033005c01781c5039e00641da80cf006e0e2c06e4019802e00bc0e282390166073c00c80f51abe3d84057402f839e06941db80199eae0662006c049002e06140b6869f1056118c422883f0fa21ff43b7830d23f60064067800d005e0374263849703a640e4aae817704e6059c4788144801b0eec0064019877a003600b81850032152c006401982da1a7c23187cf001a10f41b78497023651b40a281d324163dd40b3400d82da069400b92e5001a209c3e7803d0032051201ed46d0892074a00cc18f03a500360ca8063002e00642d492e510561fc441386f903220654006803d015e076c0ec8890807b003400c800f0092005c97285a9108a0c34aa283a8801b00640ca800f002e0124972883f23f6209c37c8191007a161c8c281d5001a0134098400d802e4b9400c88270df206440ca83c3001a050201ec019032a005c97286c50f5a209c37c87cf032200f40b4807f092e131c04781a903aa0de4205403d8092005c9728019001e20fc8fd88270df2064401e8194809b05a401e402b802e0f0c05b40198016068400c83bb003200ac0a28049002e01340e9943300ae02cc24e883f1faa45c4314862b02ce4ed42c3857102de070a02bc16b0786005c0b981b7016601240ae9043273205bc089879902f2073c7ad854502fa05ec34a837f07e9013600b8c4708c61be40b2802b028a074c61e95ef0222013200cc02b028a012400b801900ae01940e9405781ba003c0598145009209e434f8463271a4c1c1d986c50ede20443d383c70f0e006c891861302be05ac24f83cb054e0814ac38846803718a431581570db900660248395002e00ac0a281d300ca02cc00c801b077a17b435a80990dce015c24e807701b606c402e815280ef09e403b90c680cb311c5b1813a8057064c08a8187005608b4032402b802e06140b38187078602cc08a8049002e0c540e1816f03a600dc9cc920b26765554089843d23f6073c7ad854b005606ac15981c8830f061c08ac00f0326012400d801901660e5400b86b50c9e17b419785bf2bbe0f1c2078273022a189a0c3c017001602da08fc3b70331012600581a1030e03740078049023e00da0cac00b034105f62a2868d0c36165429888550016036432d817c831f1124473836f1f16059a0c3c3b5033105f60fb8f9706d23e8a038d2d9030e01c203bc38d00ed05e60be811902b905d62c3807e82e30704ae04159a1be074a0abc6b502cd04ce072811901e904c60d184392081048609085b0816f02dc01b41219f2e026a05bc1210309006e00b818503a6059c1dd801b00321f0203bc3b100ed01ee78580d3206101de00b809700f601dc00b80970032061407c8c6480f700640da83b1273203b2024c3b10331006604b8018804704640674019802e061402483bd002e00641dd81cd0046074c0418bca809300640d24023802e0ef400c860700f6071200cc0190016008c0248aec803300645768023812e073c1de8017015900660988159012e006402481cf016e07ec0f5854b0a8a04243468691004608ea05bc01902ae01262a28049016d00661de85950b2e056400c813312da4eb200cc1591fee0f9400c896b19f215120acc41b071a055e04b81cf02ab) (ReplayFast.packedGroup 6 0x3dc08780b1003611dc07583c3076a03e44f4801f005f1994017803181d608ec01c803c805f014c00d800f01d60424083802d805a43fc0a890fa805b005c1ef8ff8805328d42f7852109ca0272010c08f17e6027a00ec5450d1a0192002c00f0042010c147801d005200b4434802f00620cb4062801b0182030c00280bf00021a5c04692d9289a03ac132825b00b1010e007804300360314061866101b600841da802f002e03dc060802d00c6011409e854b070e10f401dc3190075010e017801b018a030403180e90002089c021402f801e00bc0628031003611cc8d380ef004203dc060802d076a0edc1d3806300ae04f4afd83871382012ca3c89b2805f00bc13280eb008d00be010801b018600bc023c02100620ed4061801b008e469c0628473010a005c07b80c1005a0edc031813d2bf60e1c088831901060242023c01d005200b4434828f000900be05f80eb008e096c177402180c603dc0078021005e046c0068518805f030407b800f00420114016813d018602bc062801b0a1a046c1c392d901ba00bc03b4045812a4e22015c0bf0056046a010c02d234e017402280210a3101760628031003611cc07780c1018602bc04280f7005a060c02b80ff01d6025409a8387141226d41e480aa80b3000405f80c50182046c2a2802b25b24f941d280dc808b007402c80cf00020edc05991a70062033423a8107010a017401680f300fa003c022824280bb03147cb81ef00f901661db8031003611d4032805d000202cc13791a7020e0212022c01b004214340188475076e03440318001234e00740598107010a01f413681ef21c6008c01a40218062006c23a8021234e28d429080c301e6018c1db80af010a011405f8106808b008429080f3234e00c400d8475146a030c03183b7015e021407793f100ca025409a8387035200e4040804700b20112010c4e709d613a406f80d5018a035c00e91a70042146485f806300fa49140428033876e041a010c4eb09d2037c27280d501ae00c4014801d09f60edc05a8021019e01741208a788043006c06f801d002e469c050806f006a01a40198dd7004249c40549469044a2e6a037c06f01c50136078808301e900ee026803a805701340154013809a004a003c04d025d00060008006822701341b540438086001a088c04d142d043e8b28006821701347174107809a0d6a082c04d040104060268b7881ff01344ef40fb93ca001a07cc04d0b1903d60268c7e8073013401c40f1809a31da076d5a9000d03ae8a2800681d3013420040e7809a532a072d489000d037e3a8800681bb488400340dba2e6001a06cc04d01e103463608006819f1acc00340cd8d62001a05fc6af000d02de0268d5e816b01341ff40b3809a0fea057c04d07f102b602681fe815701344db40a7809a286a04fc04d1819026673b85891cc5025e02d8afc812b0e44003409380b62aba048c05b1375023e0268c0117c5021e0268d5f079e2f9a039c04d00e501fe02d8a9280ef293c034916314a501c60558083194d01b6a598df0806f00dc629806d00a6001c00092ed188d01b6080800680cf17dc0034037800e180c003804d0bfa4ec401b8c4f00d231241cd8be880cb1b0c0034063a762001a02dce23002e016a02ec381000d016e02680071abe017471080011c5a30cc02d91151466044c0eb94790f522e6c1da8d1880b7001c0008e2d0c06016a02ec05d1c5a01340318d5f03b2001c34d88e280c70174714800b1c590176026800f1abe076434d8e2928fe1fbc40e917b10ae16b202dc04d1abe38a465681971865015e45d8ee302163b7a029c607000d013604b8006809352dc9b08113157501168d28518805f00bc529403d9e7e034c22090e52966438a01dca67142e27ec5318f7b14c100d60038097006d00ce7318cc11cda0e6c734402f8b12291a015c4bf00e247dc96c402382a202ea00dc5fd000d00666938c47160a3d547364011800e000404b83b5003e16c405c8011002a02440038001012e007c2d880b9002200541da8b4902aa004e00393b106b63f444de4011811a017c17e8542801f180c003400d800e0004adb8120800f003c1da800d002e06140e1819903a61a6c00386c507da041a006c011006d001e0058007001a4cf430480130016005c0e98011006e06140cc81a100320c0406e838902890066003800d033206bc0088017030a00dc34d83c3019e1c7c9cc821b015a11440e7801900a6064c05f8993054100660068007267a14342288019028a006c6859530803717b442a86b50cb22b8406c809f28bd006646d818a8027001c00c85310d22002c00681d30d36006c9258ae7003a004c3148fcb0341006e00381d3016a051200cc545000d00461dd800f83a6037400b94790309001e0078007076206640088315034a55540674015ac020482008c3bd000f001c0d08011002a04e4007802b01d2357c54f81d2802b003c198802b002206fc9cc83b503010046015800f0d3e006400883b50d8a1e1c0174011803200540d2800f0056004495b80de802300ac00c800f034a1a7c00886c5256e1dc40a9910304e6019ca234019801e00ec0e1800f076a069400c81190d3e20ac3ea86c50f0e5554aa2868701fe0a540e94019801e1a7c00a86c50f0e069408c882b0faa46ec00c81d30a0a020a00cc3b5005600f200ac02b002a)) (q (ReplayFast.packedGroup 6 0x2401a80510015002600f8005019629b2001c003001100460018a3a801f000c65a400d800638e2003c0031c91001600780530016001406580a9000e0034016801f14b20004533400780c6007c00589ff14b600040038a72800b000c0078063000a38f404b8cb90b6a040c1e18ba6800b000c05b8063001a388c2da800505da040caae80e519790016001800f00a6007c00880090e5e0f0c00240118006000400e83c31755003634f87728017000c029800d00360044009801f00c6003c4ee80cb187230fc043800b06ed004e001800d0d8e014c00f8063001e277401080cb10be30fa008c00300a6028c00f80cb13b9002e00180530106002a006c00300a6007c4ee800d188e00040658c42801b000c00f80530b522782005c3b700fd001e5318051014d0016048800380a6018c00280030002001a001c0c9018e022c0448003248a481c1d74007800a02f400183b700190016013811b0a96151400380c1018a0014096800b0002026c824400b801e1462003c003076e1514348854b087a006c036801f00c6003c0138017001a000400888230256002c08080f9033e187c01d806900aa001c0128049006d002e009801b00da009c00f81550015004e2a28531023602e40b885b0801b1514298811b001e003451a95c0801b007c0318d9f004e02b41c3854b003601b400183b51046002e4de8edf01a63b8a001c0530006018c0058001146a00aa001c0630006003408380130036075408d817f00d1004e0018017003e041c01a8a53009e314a006c05301660034083801f087a367c0079139023a0e1c00d8030801b008c05985430d2a009c08385a50109000e08380b300a60034009801b0a72050c03680f70b5e152c00182f3034e1f5c394801501a643f481b8bef200900567a68f0d17de3be2006c015016600342a54015802e00d46608e6d188e01447314013801e00d47368cc1002e311c6938e690026005400c83c31cc631cc5d740139cd239b4660803500d2534400f8029148d00362d885450aee046c247801f001e055400684d30352004a001c0030211005600f80670d3e174c00a40298626214442988590efe1e2c3d683352aa24c82001c15b0005009e137800280470344001401f812a000a00ec05b16010056527807913e9001e01a8bb11cee39cc0308cc28007014c031803501d6007c0078003000e16c400a8df92c2a02cc03983b5078e0074a3285b914fd005600780eb0006001c032868d0166007c00a83a700bd000e00f801b2bb200bc0118033000644e401440038006006caec801f005e008c014802702c2074407d4029a1c6434c2039080800700cc079800f003e16c429084eb0036576401780bb0046007407580650d1a097401480690006175c87b820f013100ce00f800f0066091c02289f1146900ce00f802f003a00cc6cf8f090b621f82019c01f0036576401180eb1f1200c652980690fd62922017c26d05ce003c12b802f20ea135c00f800f146a4e247d78f8900365764913801d01d600f403d8003022606ec09182cb02920774926402f8036576400e801f01d616c42c3824701623e2401e807b00060d24501916313f90076007801d01d6001c01a8cc901d6003c51a85ef005e0f3c743402f803e003c83f90e90b5639a200ec035001e03ac00b801d199238a47398c4f1d0e020ca5b8bb70786053caad8b0c805b020c905401f80c6007c06b801b001e03ac0cf802f087a007c016810501d6042c00e80530036003c273803100e20edc026815121fd00c628c84e501420edc1ae402f805a03ac00f810b003a014c007802f228613ac7cf8e6d015238b2017c02f003e035c00d8053003a469c125800301d6042c27584e72aca01a2017c0eb003e00b40198104805b03ac00f810b005a00bc00f801d00a6003c07594cd228613ac27d84591f3d00be01680eb003e042c00e8053001e0544a66914309d6139c87990f50d924392016c02d0062007c029815109ce00ba016c053003657640164031827e03ac00f810b02c6099c12e8003006240bc84c90e3041204a2018c01f003a014c27d8458804b01a421e82fd041e1fac40c862b1d05007e00f80530036003c9f887a108ee00b40b1802f00a600b4032868b0d1a07a40f7800f228604fc00d80eb002e099c136825d0a8a000c09b8025004e0bf42698363024e02744cf95c105760cac0188fa921ae43dc01f909c8063137c03485d72002436481a8fab01fa03840a6402582a23fec84c902f21de03f41048041037a00940868068805f014c01680650d1a16a40079143027e40c487981bd02c6099c03a825d213615147fe80030412010407e8bef004a1ccc21087dd08be069c29f90ec805b07a40f780d901f6009c1a6401f80ca1a342a280f7005e0edc4f48053021e00bc07583b7003e039ca6683cf0126032c4fa401f805e0edc029800f01ee043c00d847701d600bc018801f00ca1a3c00b80f9227e2d6c1d78753005a44e48d3959904e100b600d8053001e03ac0164031833e0edc07c402f803e003c02993f1021e02c400d847703aa03ac00b80b3005e0794018826701da09b412e8039020e2b2c7c6803513a62d945cd8b4100d62eea018c0eb0166006c0184039821e03ac059801b020e01a4ab28002805f014c00793f1021e03ac05980f70162006c23b80f9005d007e029800f27e2) (q (ReplayFast.packedGroup 1 0x1440074001800a0024000801f00060042004c009003e000406580a9148d0026031801f000a00240658a5e8013007c00580050106002405289fc8013) (ReplayFast.packedGroup 0 0x298017003600240008005000e003401a800b00c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32708 : (runProg 6 (evenMask 217) (s32708,get4 s32708 0) p32708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  intro h28 h30 h43 h44 h46 h54 h61 h64 h74 h84 h94 h104 h107 h108 h114 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s32708 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3783,(R (R Z7136 u28 28) u74 74),(R u1 Z4 1)⟩,⟨Z808,Z4811,Z808,Z808⟩,⟨Z1604,Z5339,Z1604,Z1604⟩,⟨(R u116 Z2709 116),(R (R Z5722 u43 43) u107 107),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4027 u114 114),(R Z7445 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,Z4929,Z1046,Z1046⟩,⟨(R u44 Z1827 44),Z5426,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u57 Z2941 57),(R (R Z5812 u43 43) u107 107),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4335 u43 43) u107 107),Z7800,(R u1 Z396 1)⟩,⟨Z1217,Z5020,Z1217,Z1217⟩,⟨(R u104 Z2062 104),(R (R Z5523 u43 43) u107 107),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3352,Z6748,Z3352,Z3352⟩⟩,⟨⟨Z644,(R (R Z4615 u43 43) u107 107),Z644,Z644⟩,⟨(R u84 Z1429 84),Z5251,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5630,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3566,Z6921,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3829,Z7204,(R u65 Z25 65)⟩,⟨Z873,Z4839,Z873,Z873⟩,⟨Z1659,Z5361,Z1659,Z1659⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z5754 u43 43) u107 107),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z293,(R (R Z4086 u43 43) u107 107),Z7531,Z293⟩,⟨Z1082,Z4949,Z1082,Z1082⟩,⟨Z1893,Z5449,Z1893,Z1893⟩,⟨Z3018,(R Z5839 u114 114),Z3018,Z3018⟩⟩,⟨⟨Z499,(R Z4400 u114 114),Z499,Z499⟩,⟨(R u121 Z1270 121),(R Z5042 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2081 104),Z5549,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3412,(R Z6783 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z680,(R Z4687 u114 114),Z680,Z680⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5271 u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2450 u107 107),Z5658,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3611,Z6975,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,Z7295,(R u1 Z43 1)⟩,⟨(R u84 Z945 84),Z4866,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1718,Z5380,Z1718,Z1718⟩,⟨Z2852,(R Z5778 u114 114),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4219 u43 43) u107 107),Z7634,(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),Z4966,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1924,(R (R Z5474 u43 43) u107 107),Z1924,Z1924⟩,⟨(R u116 Z3106 116),Z5866,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z547,Z4473,Z547,Z547⟩,⟨Z1341,(R (R Z5199 u43 43) u107 107),Z1341,Z1341⟩,⟨(R Z2161 u46 46),Z5582,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3454,(R Z6840 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z733 71),(R Z4745 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5287,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u121 Z2547 121),(R (R Z5676 u43 43) u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,(R (R Z7043 u28 28) u74 74),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3976,(R Z7353 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),(R Z4890 u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1763 u114 114),Z5400,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2874,(R (R Z5795 u43 43) u107 107),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z337 7),Z4273,Z7712,(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z4996 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),(R Z5496 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6717,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),(R (R Z4556 u43 43) u107 107),(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨Z1379,Z5221,Z1379,Z1379⟩,⟨(R u44 (R Z2264 u43 43) 44),Z5609,(R u44 (R Z2264 u43 43) 44),(R u44 (R Z2264 u43 43) 44)⟩,⟨Z3519,(R (R Z6891 u28 28) u74 74),Z3519,Z3519⟩⟩,⟨⟨Z780,Z4792,Z780,Z780⟩,⟨Z1584,Z5313,Z1584,Z1584⟩,⟨(R u116 Z2645 116),(R Z5697 u114 114),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3735,(R Z7075 u74 74),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R Z7155 u74 74),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R (R Z4817 u43 43) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5345,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R Z2713 u114 114) 116),Z5733,(R u116 (R Z2713 u114 114) 116),(R u116 (R Z2713 u114 114) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4039,Z7461,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,Z4933,Z1056,Z1056⟩,⟨Z1848,(R (R Z5434 u43 43) u107 107),Z1848,Z1848⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z5816 u43 43) u107 107),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4356,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1225 84),(R (R Z5024 u43 43) u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 Z2069 104),Z5527,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3359,Z6753,Z3359,Z3359⟩⟩,⟨⟨Z650,(R (R Z4620 u43 43) u107 107),Z650,Z650⟩,⟨(R u84 Z1435 84),Z5256,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2404,(R Z5641 u114 114),Z2404,Z2404⟩,⟨Z3574,Z6925,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,Z7227,(R u65 Z29 65)⟩,⟨(R Z887 u20 20),Z4844,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1689 65),(R Z5367 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2825,(R (R Z5758 u43 43) u107 107),Z2825,Z2825⟩⟩,⟨⟨Z297,(R Z4100 u114 114),(R Z7578 u28 28),Z297⟩,⟨(R (R Z1101 u30 30) u54 54),Z4953,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1899,Z5454,Z1899,Z1899⟩,⟨(R u57 Z3029 57),Z5850,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z518 u43 43),Z4415,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u121 Z1277 121),(R Z5046 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2100 57),(R (R (R Z5553 u43 43) u107 107) u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3422,Z6795,Z3422,Z3422⟩⟩,⟨⟨(R (R Z700 u74 74) u110 110),Z4704,(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨(R u94 Z1481 94),Z5275,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2454,(R (R Z5663 u43 43) u107 107),Z2454,Z2454⟩,⟨Z3616,(R Z6998 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,Z7299,(R u65 Z64 65)⟩,⟨(R u84 Z952 84),(R (R (R Z4870 u43 43) u107 107) u114 114),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1729,(R (R (R Z5384 u43 43) u107 107) u114 114),Z1729,Z1729⟩,⟨Z2856,Z5782,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z325 71),(R Z4232 u114 114),Z7652,(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z4978,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5478 u43 43) u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3231,Z5871,Z3231,Z3231⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4479 u43 43) u107 107),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1358,Z5203,Z1358,Z1358⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),Z5587,(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,⟨Z3470,Z6848,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z742 71),Z4749,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1554,Z5293,Z1554,Z1554⟩,⟨(R Z2556 u114 114),(R Z5681 u114 114),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3665,(R Z7055 u74 74),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3986,Z7362,(R Z162 u20 20)⟩,⟨(R u84 Z1013 84),Z4894,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1787 u43 43),(R Z5406 u114 114),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2878,(R (R Z5799 u43 43) u107 107),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4279 u43 43) u107 107),(R Z7738 u28 28),(R u71 Z361 71)⟩,⟨Z1184,Z5000,Z1184,Z1184⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5502,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3319,Z6724,Z3319,Z3319⟩⟩,⟨⟨Z599,Z4584,Z599,Z599⟩,⟨Z1389,Z5228,Z1389,Z1389⟩,⟨Z2310,(R (R Z5617 u43 43) u107 107),Z2310,Z2310⟩,⟨Z3525,(R Z6895 u74 74),Z3525,Z3525⟩⟩,⟨⟨Z791,Z4796,Z791,Z791⟩,⟨Z1589,(R (R Z5318 u43 43) u107 107),Z1589,Z1589⟩,⟨Z2651,Z5701,Z2651,Z2651⟩,⟨Z3754,(R Z7086 u74 74),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,Z7181,(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R (R Z4829 u43 43) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u94 Z1634 94),Z5353,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5741 u114 114),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z262,Z4054,Z7503,Z262⟩,⟨Z1070,Z4941,Z1070,Z1070⟩,⟨(R u104 Z1857 104),Z5441,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2961 121),Z5821,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z446,Z4367,Z446,Z446⟩,⟨Z1235,(R (R Z5028 u43 43) u107 107),Z1235,Z1235⟩,⟨(R u104 Z2073 104),Z5531,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3376,Z6757,Z3376,Z3376⟩⟩,⟨⟨Z654,Z4644,Z654,Z654⟩,⟨(R u84 Z1440 84),Z5260,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2430,Z5646,Z2430,Z2430⟩,⟨Z3591,Z6937,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R Z7250 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z904 84),Z4857,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1698 65),Z5372,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2831,Z5765,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z306 7),Z4116,(R Z7590 u28 28),(R u7 Z306 7)⟩,⟨(R u94 Z1110 94),(R (R Z4957 u43 43) u107 107),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1905,Z5466,Z1905,Z1905⟩,⟨(R u121 Z3046 121),(R Z5856 u114 114),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z525,Z4430,Z525,Z525⟩,⟨Z1288,Z5052,Z1288,Z1288⟩,⟨(R u121 Z2119 121),(R (R Z5558 u43 43) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3428,Z6810,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z713 7),Z4732,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R (R (R Z5279 u43 43) u107 107) u114 114),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z5668,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3632,Z7009,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R Z7310 u28 28),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z4874 u43 43) u107 107),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1743,(R (R Z5388 u43 43) u107 107),Z1743,Z1743⟩,⟨Z2863,Z5786,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z329 71),Z4245,(R Z7688 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R Z4985 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1957,(R Z5482 u114 114),Z1957,Z1957⟩,⟨(R (R Z3235 u61 61) u64 64),Z6321,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u44 Z561 44),Z4498,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R Z1364 u28 28),Z5211,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2255 44),Z5591,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3491,Z6868,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z749 71),Z4774,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1562,(R Z5300 u114 114),Z1562,Z1562⟩,⟨(R (R Z2586 u52 52) u54 54),Z5685,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3677,(R Z7059 u74 74),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3996,(R Z7413 u28 28),(R Z166 u20 20)⟩,⟨(R u84 Z1017 84),Z4901,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1813 u107 107),Z5413,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R Z5803 u43 43) u107 107) u114 114),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4306,(R Z7747 u28 28),(R u71 Z365 71)⟩,⟨Z1202,Z5010,Z1202,Z1202⟩,⟨(R u71 Z2019 71),Z5509,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3325,(R Z6734 u74 74),Z3325,Z3325⟩⟩,⟨⟨Z615,(R (R Z4596 u43 43) u107 107),Z615,Z615⟩,⟨Z1393,(R (R Z5238 u43 43) u107 107),Z1393,Z1393⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5621 u43 43) u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3534,Z6903,Z3534,Z3534⟩⟩,⟨⟨Z799,Z4800,Z799,Z799⟩,⟨Z1594,Z5325,Z1594,Z1594⟩,⟨Z2657,Z5705,Z2657,Z2657⟩,⟨Z3762,(R Z7107 u74 74),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3825,Z7193,(R u65 Z20 65)⟩,⟨Z859,Z4833,Z859,Z859⟩,⟨Z1640,(R Z5357 u114 114),Z1640,Z1640⟩,⟨Z2758,Z5748,Z2758,Z2758⟩⟩,⟨⟨Z269,Z4066,(R Z7523 u28 28),Z269⟩,⟨Z1075,Z4945,Z1075,Z1075⟩,⟨Z1873,(R (R Z5445 u43 43) u107 107),Z1873,Z1873⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5830,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z459,(R (R Z4387 u43 43) u107 107),Z459,Z459⟩,⟨(R u57 Z1245 57),Z5033,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u104 Z2077 104),(R (R Z5542 u43 43) u107 107),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3385,(R Z6769 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4680 u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1464,Z5267,Z1464,Z1464⟩,⟨Z2441,Z5653,Z2441,Z2441⟩,⟨Z3596,Z6952,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,Z7265,(R u1 Z38 1)⟩,⟨(R Z938 u20 20),(R Z4862 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1704 65),(R Z5376 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2842,(R Z5774 u114 114),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z316 7),Z4196,Z7597,(R u7 Z316 7)⟩,⟨(R Z1125 u118 118),Z4962,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1920,Z5470,Z1920,Z1920⟩,⟨(R u121 Z3059 121),(R Z5860 u114 114),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z543 u107 107),Z4450,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5193,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2136,(R Z5575 u114 114),Z2136,Z2136⟩,⟨Z3445,Z6822,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),Z4739,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R (R Z5283 u43 43) u107 107),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R u57 Z2515 57),(R (R Z5672 u43 43) u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3642,(R Z7038 u74 74),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3886,Z7332,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1004 84),(R Z4883 u114 114),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1759 u114 114),Z5394,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2868,(R (R (R Z5790 u43 43) u107 107) u114 114),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z333 71),Z4251,(R Z7696 u28 28),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),Z4992,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),(R Z5488 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3257,(R Z6713 u74 74),Z3257,Z3257⟩⟩,⟨⟨Z580,Z4528,Z580,Z580⟩,⟨Z1373,(R Z5216 u114 114),Z1373,Z1373⟩,⟨(R u44 Z2259 44),Z5596,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3503,(R Z6887 u74 74),Z3503,Z3503⟩⟩,⟨⟨Z774,Z4787,Z774,Z774⟩,⟨Z1578,Z5305,Z1578,Z1578⟩,⟨(R Z2635 u52 52),(R Z5693 u114 114),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3727,(R Z7070 u74 74),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4014 u43 43) u107 107),Z7437,(R u84 Z184 84)⟩,⟨Z1032,Z4925,Z1032,Z1032⟩,⟨(R Z1817 u107 107),(R (R Z5422 u43 43) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2933 57),(R (R Z5808 u43 43) u107 107),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4320,Z7769,(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1209 84),Z5016,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 Z2057 104),Z5516,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3335,(R Z6739 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z629,(R (R Z4608 u43 43) u107 107),Z629,Z629⟩,⟨(R u84 Z1425 84),Z5247,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2336,Z5625,Z2336,Z2336⟩,⟨Z3548,Z6917,Z3548,Z3548⟩⟩,⟨⟨Z803,Z4806,Z803,Z803⟩,⟨Z1600,Z5329,Z1600,Z1600⟩,⟨(R u116 Z2698 116),Z5713,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3776,(R (R Z7128 u28 28) u74 74),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R Z7137 u74 74),(R u1 Z5 1)⟩,⟨Z809,Z4812,Z809,Z809⟩,⟨Z1605,Z5340,Z1605,Z1605⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z5723 u43 43) u107 107),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4028 u114 114),(R Z7446 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1047,Z4930,Z1047,Z1047⟩,⟨(R u44 Z1833 44),Z5429,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u57 Z2945 57),(R (R Z5813 u43 43) u107 107),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4336 u43 43) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),(R (R Z5021 u43 43) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u104 Z2064 104),Z5524,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3353,Z6749,Z3353,Z3353⟩⟩,⟨⟨Z646,(R (R Z4616 u43 43) u107 107),Z646,Z646⟩,⟨Z1430,(R Z5252 u114 114),Z1430,Z1430⟩,⟨(R (R Z2346 u110 110) u125 125),Z5636,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3568,(R Z6922 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,Z7208,(R u65 Z26 65)⟩,⟨Z881,(R (R Z4840 u43 43) u107 107),Z881,Z881⟩,⟨(R u1 Z1663 1),Z5363,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R (R Z5755 u43 43) u107 107) u114 114),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z294,(R (R Z4087 u43 43) u107 107),Z7532,Z294⟩,⟨Z1088,Z4950,Z1088,Z1088⟩,⟨Z1894,Z5451,Z1894,Z1894⟩,⟨(R u57 Z3019 57),(R Z5841 u114 114),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z514,Z4408,Z514,Z514⟩,⟨(R u121 Z1271 121),(R Z5043 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2082 104),Z5550,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z3413,Z6784,Z3413,Z3413⟩⟩,⟨⟨(R u94 Z681 94),(R Z4688 u114 114),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u94 Z1474 94),Z5272,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2451,Z5659,Z2451,Z2451⟩,⟨Z3613,Z6976,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,Z7296,(R u1 Z44 1)⟩,⟨(R u84 Z947 84),Z4867,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1723,Z5381,Z1723,Z1723⟩,⟨Z2853,Z5779,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4220 u43 43) u107 107),Z7636,(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),Z4967,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1931,(R (R (R Z5475 u43 43) u107 107) u114 114),Z1931,Z1931⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z5868,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z548,Z4475,Z548,Z548⟩,⟨Z1352,Z5200,Z1352,Z1352⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5584,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3456,(R Z6841 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z736 71),Z4746,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5288,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u121 Z2548 121),(R (R Z5677 u43 43) u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,(R Z7044 u74 74),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3982,(R Z7354 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4891 u114 114),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1764 u114 114),Z5401,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2875,(R (R (R Z5796 u43 43) u107 107) u114 114),Z2875,Z2875⟩⟩,⟨⟨(R u7 Z339 7),Z4274,(R Z7733 u28 28),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),Z4997,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),(R Z5497 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3263 u125 125),Z6719,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4564,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨Z1384,Z5223,Z1384,Z1384⟩,⟨(R u44 (R Z2265 u43 43) 44),Z5610,(R u44 (R Z2265 u43 43) 44),(R u44 (R Z2265 u43 43) 44)⟩,⟨Z3521,(R Z6892 u74 74),Z3521,Z3521⟩⟩,⟨⟨Z783,(R Z4793 u114 114),Z783,Z783⟩,⟨Z1585,Z5314,Z1585,Z1585⟩,⟨(R u116 Z2646 116),Z5698,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3738,(R Z7082 u74 74),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3801,Z7173,(R u1 Z13 1)⟩,⟨(R u1 Z817 1),Z4821,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5350,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2719,Z5736,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4042,Z7468,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1058,Z4935,Z1058,Z1058⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5435,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u121 Z2955 121),(R Z5817 u114 114),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4359,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1226 84),(R (R Z5025 u43 43) u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u104 Z2070 104),Z5528,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3372,(R Z6754 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z651,Z4624,Z651,Z651⟩,⟨Z1436,Z5257,Z1436,Z1436⟩,⟨(R Z2423 u43 43),(R Z5642 u114 114),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3575,Z6932,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3839,Z7241,(R u65 Z30 65)⟩,⟨(R u84 Z891 84),Z4846,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1692 65),Z5368,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2826,(R (R Z5759 u43 43) u107 107),Z2826,Z2826⟩⟩,⟨⟨Z298,Z4108,Z7581,Z298⟩,⟨(R (R Z1102 u30 30) u54 54),Z4954,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1900,Z5462,Z1900,Z1900⟩,⟨(R u57 Z3031 57),(R Z5853 u114 114),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4416,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1279 121),Z5047,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2102 57),(R (R Z5554 u43 43) u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3424,Z6798,Z3424,Z3424⟩⟩,⟨⟨Z705,Z4716,Z705,Z705⟩,⟨Z1485,Z5276,Z1485,Z1485⟩,⟨(R u44 Z2461 44),Z5664,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3617,(R Z7000 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,Z7300,(R u65 Z65 65)⟩,⟨Z969,(R (R Z4871 u43 43) u107 107),Z969,Z969⟩,⟨Z1734,(R (R Z5385 u43 43) u107 107),Z1734,Z1734⟩,⟨Z2859,Z5783,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z326 71),Z4236,Z7653,(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),Z4979,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5479 u43 43) u107 107),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R Z3232 u61 61) u64 64),Z5872,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4480 u43 43) u107 107),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1359,Z5204,Z1359,Z1359⟩,⟨(R (R (R (R Z2188 u74 74) u108 108) u110 110) u122 122),Z5588,(R (R (R (R Z2188 u74 74) u108 108) u110 110) u122 122),(R (R (R (R Z2188 u74 74) u108 108) u110 110) u122 122)⟩,⟨Z3471,Z6849,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z745 71),Z4750,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1555,Z5294,Z1555,Z1555⟩,⟨(R (R Z2581 u52 52) u54 54),Z5682,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3670,(R Z7056 u74 74),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z163,Z3988,Z7370,Z163⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4896,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1788,(R Z5407 u114 114),Z1788,Z1788⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R Z5800 u43 43) u107 107),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4280 u43 43) u107 107),(R Z7740 u28 28),(R u71 Z362 71)⟩,⟨Z1196,Z5002,Z1196,Z1196⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5504,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3321,(R Z6731 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z602,(R (R Z4590 u43 43) u107 107),Z602,Z602⟩,⟨Z1390,(R Z5229 u114 114),Z1390,Z1390⟩,⟨Z2313,(R (R Z5618 u43 43) u107 107),Z2313,Z2313⟩,⟨Z3528,(R Z6898 u74 74),Z3528,Z3528⟩⟩,⟨⟨Z794,Z4797,Z794,Z794⟩,⟨Z1590,Z5319,Z1590,Z1590⟩,⟨Z2652,Z5702,Z2652,Z2652⟩,⟨Z3756,(R Z7088 u74 74),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3809,Z7188,(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z4830,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u94 Z1635 94),(R (R Z5354 u43 43) u107 107),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5742 u114 114),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z265,Z4058,Z7505,Z265⟩,⟨Z1072,Z4942,Z1072,Z1072⟩,⟨(R u116 Z1860 116),Z5442,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2962 121),(R Z5823 u114 114),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z452,Z4368,Z452,Z452⟩,⟨(R u57 Z1239 57),Z5029,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2074 104),Z5532,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3378,Z6758,Z3378,Z3378⟩⟩,⟨⟨Z657,Z4648,Z657,Z657⟩,⟨Z1443,Z5261,Z1443,Z1443⟩,⟨Z2431,Z5648,Z2431,Z2431⟩,⟨Z3593,Z6938,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R Z7254 u28 28),(R u65 Z34 65)⟩,⟨(R Z915 u114 114),(R (R Z4859 u43 43) u107 107),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u65 Z1700 65),(R (R Z5373 u43 43) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2832,Z5766,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z308 7),Z4120,(R Z7591 u28 28),(R u7 Z308 7)⟩,⟨Z1114,Z4958,Z1114,Z1114⟩,⟨Z1908,(R Z5467 u114 114),Z1908,Z1908⟩,⟨(R u121 Z3048 121),(R Z5857 u114 114),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z531,(R (R Z4434 u43 43) u107 107),Z531,Z531⟩,⟨(R (R Z1310 u28 28) u30 30),Z5054,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2126 121),(R Z5560 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3430,Z6811,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z714 7),Z4734,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5280 u43 43) u107 107),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2507,Z5669,Z2507,Z2507⟩,⟨Z3633,Z7016,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3883,Z7313,(R Z87 u74 74)⟩,⟨(R u84 Z1001 84),(R (R Z4875 u43 43) u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1749,(R (R Z5389 u43 43) u107 107),Z1749,Z1749⟩,⟨Z2864,Z5787,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z330 71),Z4246,(R Z7689 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z4989,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z1963 104),Z5483,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3254,Z6373,Z3254,Z3254⟩⟩,⟨⟨(R u44 Z564 44),Z4502,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1368,Z5212,Z1368,Z1368⟩,⟨(R u44 Z2256 44),(R Z5592 u114 114),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3498,(R Z6884 u74 74),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4775 u43 43) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1566,(R Z5301 u114 114),Z1566,Z1566⟩,⟨Z2613,Z5688,Z2613,Z2613⟩,⟨Z3710,(R Z7060 u74 74),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4002,Z7416,(R u84 Z179 84)⟩,⟨Z1023,Z4902,Z1023,Z1023⟩,⟨Z1814,Z5417,Z1814,Z1814⟩,⟨(R u116 (R u104 Z2910 104) 116),(R (R (R Z5804 u43 43) u107 107) u114 114),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4307,(R Z7751 u28 28),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1203 u20 20),(R (R Z5012 u43 43) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2021 71),Z5511,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3326,(R Z6735 u74 74),Z3326,Z3326⟩⟩,⟨⟨Z620,(R (R (R Z4600 u43 43) u107 107) u114 114),Z620,Z620⟩,⟨(R u84 Z1422 84),Z5239,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5622 u43 43) u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3545,Z6905,Z3545,Z3545⟩⟩,⟨⟨Z800,Z4801,Z800,Z800⟩,⟨Z1595,Z5326,Z1595,Z1595⟩,⟨Z2659,Z5706,Z2659,Z2659⟩,⟨Z3763,(R (R Z7108 u28 28) u74 74),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,Z7194,(R u65 Z21 65)⟩,⟨Z864,Z4835,Z864,Z864⟩,⟨(R u94 Z1644 94),Z5358,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2761,Z5750,Z2761,Z2761⟩⟩,⟨⟨Z270,Z4074,(R Z7524 u28 28),Z270⟩,⟨Z1076,(R Z4946 u114 114),Z1076,Z1076⟩,⟨Z1874,Z5446,Z1874,Z1874⟩,⟨(R u62 (R u57 Z2970 57) 62),Z5833,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z461,(R (R Z4388 u43 43) u107 107),Z461,Z461⟩,⟨(R u57 Z1248 57),Z5034,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2078 104),Z5543,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3386,Z6772,Z3386,Z3386⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4683 u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5268 u43 43) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2443,(R (R Z5654 u43 43) u107 107),Z2443,Z2443⟩,⟨Z3606,(R Z6961 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,Z7275,(R u1 Z39 1)⟩,⟨(R Z940 u20 20),Z4863,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1706,Z5377,Z1706,Z1706⟩,⟨Z2843,(R Z5775 u114 114),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z317 7),Z4206,Z7605,(R u7 Z317 7)⟩,⟨Z1129,Z4963,Z1129,Z1129⟩,⟨Z1921,Z5471,Z1921,Z1921⟩,⟨(R Z3069 u107 107),(R Z5861 u114 114),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R Z544 u107 107),Z4462,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u94 Z1315 94),Z5196,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u44 Z2138 44),(R Z5576 u114 114),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3446,Z6831,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),Z4741,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R (R Z5284 u43 43) u107 107),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R u57 Z2518 57),(R (R Z5673 u43 43) u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,(R Z7039 u74 74),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3898,(R Z7333 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4886,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1760,Z5395,Z1760,Z1760⟩,⟨Z2869,(R (R Z5791 u43 43) u107 107),Z2869,Z2869⟩⟩,⟨⟨Z334,Z4252,Z7697,Z334⟩,⟨(R u71 Z1169 71),(R (R Z4993 u43 43) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),Z5490,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6714,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z589,Z4545,Z589,Z589⟩,⟨Z1375,Z5217,Z1375,Z1375⟩,⟨(R u44 Z2260 44),Z5597,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3505,(R Z6888 u74 74),Z3505,Z3505⟩⟩,⟨⟨Z777,Z4789,Z777,Z777⟩,⟨Z1579,Z5308,Z1579,Z1579⟩,⟨(R u116 Z2640 116),(R Z5694 u114 114),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3729,(R (R Z7072 u28 28) u74 74),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4016 u43 43) u107 107),Z7438,(R u84 Z187 84)⟩,⟨Z1038,Z4926,Z1038,Z1038⟩,⟨Z1818,Z5423,Z1818,Z1818⟩,⟨(R u57 Z2935 57),(R (R Z5809 u43 43) u107 107),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z387,Z4322,Z7775,Z387⟩,⟨Z1212,Z5017,Z1212,Z1212⟩,⟨(R u104 Z2058 104),Z5519,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3339,(R Z6740 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z631,(R (R Z4610 u43 43) u107 107),Z631,Z631⟩,⟨Z1426,Z5248,Z1426,Z1426⟩,⟨Z2339,(R Z5626 u114 114),Z2339,Z2339⟩,⟨Z3550,Z6918,Z3550,Z3550⟩⟩,⟨⟨Z804,(R Z4807 u114 114),Z804,Z804⟩,⟨Z1601,(R (R Z5331 u43 43) u107 107),Z1601,Z1601⟩,⟨(R u116 (R u84 Z2699 84) 116),Z5715,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3778,(R (R Z7129 u28 28) u74 74),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R Z7138 u74 74),(R u1 Z6 1)⟩,⟨Z810,Z4813,Z810,Z810⟩,⟨Z1606,(R (R Z5343 u43 43) u107 107),Z1606,Z1606⟩,⟨(R u116 (R u84 Z2711 84) 116),Z5730,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4030,(R Z7450 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,(R Z4931 u114 114),Z1049,Z1049⟩,⟨(R u104 Z1845 104),Z5431,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2946 57),(R (R Z5814 u43 43) u107 107),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4340,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1221 84),(R (R Z5022 u43 43) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 Z2067 104),Z5525,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3355,Z6750,Z3355,Z3355⟩⟩,⟨⟨Z647,(R (R Z4618 u43 43) u107 107),Z647,Z647⟩,⟨(R u84 Z1431 84),Z5253,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2347 u125 125),(R Z5638 u114 114),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3569,Z6923,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3832,(R Z7217 u28 28),(R u65 Z27 65)⟩,⟨Z882,Z4841,Z882,Z882⟩,⟨(R u1 Z1666 1),(R (R Z5364 u43 43) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z5756 u43 43) u107 107),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z295,(R (R Z4088 u43 43) u107 107),Z7539,Z295⟩,⟨(R (R Z1098 u30 30) u54 54),Z4951,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1895,Z5452,Z1895,Z1895⟩,⟨(R u57 Z3020 57),Z5843,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z515 u43 43),Z4413,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 Z1274 121),(R Z5044 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,(R (R Z5551 u43 43) u107 107),Z2083,Z2083⟩,⟨Z3415,Z6786,Z3415,Z3415⟩⟩,⟨⟨(R u94 Z686 94),(R Z4691 u114 114),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u94 Z1475 94),Z5273,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2452 u107 107),Z5660,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3614,Z6983,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R Z7297 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R (R Z4868 u43 43) u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1724,(R (R Z5382 u43 43) u107 107),Z1724,Z1724⟩,⟨Z2854,Z5780,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z322 71),Z4224,(R Z7643 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),Z4974,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5476 u43 43) u107 107),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z5869,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4477 u43 43) u107 107),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1353,Z5201,Z1353,Z1353⟩,⟨(R (R (R (R Z2185 u74 74) u108 108) u110 110) u122 122),Z5585,(R (R (R (R Z2185 u74 74) u108 108) u110 110) u122 122),(R (R (R (R Z2185 u74 74) u108 108) u110 110) u122 122)⟩,⟨Z3458,(R Z6845 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z739 71),Z4747,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u94 Z1547 94),Z5289,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u121 Z2550 121),(R (R Z5678 u43 43) u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3661,(R Z7046 u74 74),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3983,(R Z7355 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4892 u114 114),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1768,(R Z5403 u114 114),Z1768,Z1768⟩,⟨Z2876,(R (R Z5797 u43 43) u107 107),Z2876,Z2876⟩⟩,⟨⟨(R u7 Z340 7),Z4276,(R Z7734 u28 28),(R u7 Z340 7)⟩,⟨Z1177,Z4998,Z1177,Z1177⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5498 u114 114),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3317,Z6720,Z3317,Z3317⟩⟩,⟨⟨(R Z597 u108 108),Z4578,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1386,(R (R Z5226 u43 43) u107 107),Z1386,Z1386⟩,⟨(R u44 (R Z2266 u43 43) 44),Z5615,(R u44 (R Z2266 u43 43) 44),(R u44 (R Z2266 u43 43) 44)⟩,⟨Z3522,(R Z6893 u74 74),Z3522,Z3522⟩⟩,⟨⟨Z788,Z4794,Z788,Z788⟩,⟨Z1586,Z5315,Z1586,Z1586⟩,⟨(R u116 Z2647 116),Z5699,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3739,(R Z7083 u74 74),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3803,(R Z7178 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z819 1),Z4824,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5351,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2735,(R Z5738 u114 114),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4044,(R Z7491 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1062,Z4936,Z1062,Z1062⟩,⟨(R u104 Z1851 104),(R Z5437 u114 114),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2956 121),Z5818,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4362,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1228,(R (R Z5026 u43 43) u107 107),Z1228,Z1228⟩,⟨(R u104 Z2071 104),Z5529,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3373,Z6755,Z3373,Z3373⟩⟩,⟨⟨Z652,(R Z4628 u114 114),Z652,Z652⟩,⟨(R u84 Z1437 84),Z5258,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2427 u43 43),Z5643,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3579,Z6934,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R Z7248 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z892 84),Z4847,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1694 65),Z5369,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2827,(R (R Z5760 u43 43) u107 107),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z304 7),Z4110,(R Z7588 u28 28),(R u7 Z304 7)⟩,⟨Z1105,Z4955,Z1105,Z1105⟩,⟨Z1902,(R (R Z5464 u43 43) u107 107),Z1902,Z1902⟩,⟨(R u57 Z3033 57),(R Z5854 u114 114),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z520,Z4420,Z520,Z520⟩,⟨(R u121 Z1280 121),Z5049,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),(R (R Z5556 u43 43) u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3425,Z6799,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z707 7),Z4722,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1487,(R (R Z5277 u43 43) u107 107),Z1487,Z1487⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z5666 u114 114),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3619,Z7001,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,Z7308,(R u65 Z67 65)⟩,⟨(R u84 Z998 84),(R (R Z4872 u43 43) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1737,(R (R Z5386 u43 43) u107 107),Z1737,Z1737⟩,⟨Z2860,Z5784,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z327 71),Z4240,Z7659,(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R (R Z4982 u43 43) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z1951 104),(R (R Z5480 u43 43) u107 107),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6029 u74 74),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z557,(R Z4490 u114 114),Z557,Z557⟩,⟨Z1361,Z5206,Z1361,Z1361⟩,⟨(R u44 Z2253 44),(R (R Z5589 u43 43) u107 107),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3472,Z6853,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z746 71),Z4768,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1557,Z5296,Z1557,Z1557⟩,⟨(R (R Z2582 u52 52) u54 54),Z5683,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3674,(R Z7057 u74 74),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3991,Z7377,(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4897,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1789 u43 43),Z5408,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5801 u43 43) u107 107),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4284,(R Z7741 u28 28),(R u71 Z363 71)⟩,⟨Z1197,(R Z5006 u114 114),Z1197,Z1197⟩,⟨(R u71 Z2016 71),Z5506,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3322,(R Z6732 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z605,(R (R Z4592 u43 43) u107 107),Z605,Z605⟩,⟨Z1391,Z5233,Z1391,Z1391⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z5619 u43 43) u107 107) u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3530,(R Z6900 u74 74),Z3530,Z3530⟩⟩,⟨⟨Z796,Z4798,Z796,Z796⟩,⟨Z1591,Z5320,Z1591,Z1591⟩,⟨Z2655,Z5703,Z2655,Z2655⟩,⟨Z3757,(R (R Z7097 u28 28) u74 74),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,Z7191,(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z4831,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1637,Z5355,Z1637,Z1637⟩,⟨(R (R Z2744 u54 54) u61 61),Z5743,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z267,Z4060,Z7513,Z267⟩,⟨Z1073,(R (R Z4943 u43 43) u107 107),Z1073,Z1073⟩,⟨(R u116 (R u104 Z1863 104) 116),Z5443,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u121 Z2963 121),(R Z5825 u114 114),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z453,Z4382,Z453,Z453⟩,⟨(R u57 Z1242 57),(R Z5030 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2075 104),Z5534,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3382,Z6761,Z3382,Z3382⟩⟩,⟨⟨Z663,(R Z4652 u114 114),Z663,Z663⟩,⟨Z1447,Z5263,Z1447,Z1447⟩,⟨Z2435,Z5650,Z2435,Z2435⟩,⟨Z3594,Z6939,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R Z7256 u28 28),(R u1 Z36 1)⟩,⟨Z917,Z4860,Z917,Z917⟩,⟨(R u65 Z1701 65),Z5374,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2836,(R Z5768 u114 114),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z312 7),Z4191,(R Z7594 u28 28),(R u7 Z312 7)⟩,⟨(R u94 Z1116 94),(R Z4960 u114 114),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1914,Z5468,Z1914,Z1914⟩,⟨(R u121 Z3055 121),(R Z5858 u114 114),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z540,(R (R Z4435 u43 43) u107 107),Z540,Z540⟩,⟨(R (R Z1311 u28 28) u30 30),Z5055,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2128 121),Z5564,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3441,Z6818,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),Z4736,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5281 u43 43) u107 107),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u57 Z2509 57),Z5670,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3635,Z7019,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3884,(R Z7322 u28 28),Z88⟩,⟨(R u84 Z1002 84),(R Z4877 u114 114),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1753,(R Z5391 u114 114),Z1753,Z1753⟩,⟨Z2865,Z5788,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z331 71),Z4247,(R Z7690 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),Z4990,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5485,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3255,(R Z6409 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z577,Z4506,Z577,Z577⟩,⟨Z1370,(R (R Z5213 u43 43) u107 107),Z1370,Z1370⟩,⟨(R u44 Z2257 44),Z5593,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3500,(R Z6885 u74 74),Z3500,Z3500⟩⟩,⟨⟨Z758,(R Z4778 u114 114),Z758,Z758⟩,⟨Z1574,(R Z5302 u114 114),Z1574,Z1574⟩,⟨Z2630,Z5689,Z2630,Z2630⟩,⟨Z3713,(R Z7061 u74 74),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4010,Z7423,(R u84 Z181 84)⟩,⟨Z1024,Z4921,Z1024,Z1024⟩,⟨(R Z1815 u107 107),Z5419,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u104 Z2914 104),(R (R (R Z5805 u43 43) u107 107) u114 114),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z368 71),Z4308,(R Z7753 u28 28),(R u71 Z368 71)⟩,⟨(R Z1205 u20 20),Z5013,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2022 71),(R (R Z5512 u43 43) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3331,(R Z6737 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z621,(R (R Z4602 u43 43) u107 107),Z621,Z621⟩,⟨Z1423,(R Z5241 u114 114),Z1423,Z1423⟩,⟨Z2332,(R (R Z5623 u43 43) u107 107),Z2332,Z2332⟩,⟨Z3546,Z6906,Z3546,Z3546⟩⟩,⟨⟨Z801,(R (R Z4804 u43 43) u107 107),Z801,Z801⟩,⟨Z1597,Z5327,Z1597,Z1597⟩,⟨Z2665,(R (R Z5708 u43 43) u107 107),Z2665,Z2665⟩,⟨Z3764,(R (R Z7118 u28 28) u74 74),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,Z7195,(R u65 Z22 65)⟩,⟨Z869,Z4836,Z869,Z869⟩,⟨(R u94 Z1646 94),Z5359,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2764,Z5751,Z2764,Z2764⟩⟩,⟨⟨Z272,Z4082,(R Z7528 u28 28),Z272⟩,⟨Z1077,Z4947,Z1077,Z1077⟩,⟨Z1879,Z5447,Z1879,Z1879⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5835,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z462,Z4392,Z462,Z462⟩,⟨(R u121 Z1265 121),Z5037,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 Z2079 104),Z5544,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3388,Z6779,Z3388,Z3388⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4684 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5269,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2448 u107 107),Z5655,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3609,Z6964,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,Z7293,(R u1 Z40 1)⟩,⟨(R Z942 u20 20),Z4864,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1712,Z5378,Z1712,Z1712⟩,⟨Z2848,(R Z5776 u114 114),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z318 71),Z4214,Z7612,(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),Z4964,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1922,Z5472,Z1922,Z1922⟩,⟨Z3071,(R Z5862 u114 114),Z3071,Z3071⟩⟩,⟨⟨(R Z545 u107 107),Z4464,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u94 Z1319 94),Z5197,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u44 Z2140 44),Z5579,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3447,Z6832,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4742 u43 43) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5285,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R u57 Z2521 57),(R (R (R Z5674 u43 43) u107 107) u114 114),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3645,(R Z7040 u74 74),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3931,Z7336,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4888,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1761 u114 114),(R Z5397 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2872,(R (R Z5793 u43 43) u107 107),Z2872,Z2872⟩⟩,⟨⟨(R u7 Z335 7),Z4255,Z7698,(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z4994,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),Z5492,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6715,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z593 u74 74),Z4548,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z1377,Z5218,Z1377,Z1377⟩,⟨(R u44 Z2261 44),Z5606,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3506,(R Z6889 u74 74),Z3506,Z3506⟩⟩,⟨⟨Z778,(R (R Z4790 u43 43) u107 107),Z778,Z778⟩,⟨Z1580,Z5310,Z1580,Z1580⟩,⟨(R u116 Z2642 116),(R Z5695 u114 114),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3732,(R Z7073 u74 74),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z189,Z4020,Z7443,Z189⟩,⟨Z1041,Z4927,Z1041,Z1041⟩,⟨(R u44 Z1820 44),Z5424,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u57 Z2939 57),(R (R Z5810 u43 43) u107 107),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4330,Z7779,(R u1 Z389 1)⟩,⟨(R u84 Z1213 84),Z5018,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u104 Z2059 104),Z5521,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3341,(R Z6741 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z632,(R (R Z4612 u43 43) u107 107),Z632,Z632⟩,⟨Z1427,(R (R Z5249 u43 43) u107 107),Z1427,Z1427⟩,⟨(R (R Z2342 u110 110) u125 125),Z5627,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3563,Z6919,Z3563,Z3563⟩⟩,⟨⟨Z805,Z4808,Z805,Z805⟩,⟨Z1602,Z5332,Z1602,Z1602⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z5718 u43 43) u107 107),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3780,(R (R Z7130 u28 28) u74 74),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,(R Z7144 u74 74),(R u1 Z7 1)⟩,⟨Z811,Z4814,Z811,Z811⟩,⟨Z1614,Z5344,Z1614,Z1614⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z5732 u114 114),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4038,Z7454,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1053,Z4932,Z1053,Z1053⟩,⟨(R u116 Z1847 116),Z5433,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2947 57),(R (R Z5815 u43 43) u107 107),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4350,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1224,(R (R (R Z5023 u43 43) u107 107) u114 114),Z1224,Z1224⟩,⟨(R u104 Z2068 104),(R Z5526 u114 114),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3357,Z6751,Z3357,Z3357⟩⟩,⟨⟨Z649,(R (R Z4619 u43 43) u107 107),Z649,Z649⟩,⟨(R u84 Z1434 84),Z5255,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2401,(R Z5639 u114 114),Z2401,Z2401⟩,⟨Z3570,Z6924,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,Z7220,(R u65 Z28 65)⟩,⟨(R Z885 u20 20),(R Z4843 u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1672 1),Z5366,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2771 u125 125),(R (R Z5757 u43 43) u107 107),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z296,Z4096,(R Z7568 u28 28),Z296⟩,⟨(R (R Z1100 u30 30) u54 54),Z4952,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1897,Z5453,Z1897,Z1897⟩,⟨(R u57 Z3022 57),Z5848,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z517 u43 43),Z4414,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u121 Z1276 121),(R Z5045 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2089 57),(R (R Z5552 u43 43) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3418,Z6794,Z3418,Z3418⟩⟩,⟨⟨(R u94 Z692 94),Z4702,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u94 Z1476 94),Z5274,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2453 u107 107),Z5661,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3615,Z6985,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,Z7298,(R u65 Z62 65)⟩,⟨(R u84 Z950 84),(R (R Z4869 u43 43) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1726,(R (R Z5383 u43 43) u107 107),Z1726,Z1726⟩,⟨Z2855,Z5781,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z324 71),Z4228,(R Z7646 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),Z4977,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5477 u43 43) u107 107),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z3211,Z5870,Z3211,Z3211⟩⟩,⟨⟨Z551,(R (R Z4478 u43 43) u107 107),Z551,Z551⟩,⟨Z1355,(R Z5202 u114 114),Z1355,Z1355⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),Z5586,(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,⟨Z3469,(R Z6847 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z740 71),Z4748,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1553,Z5290,Z1553,Z1553⟩,⟨(R u121 Z2551 121),(R (R Z5679 u43 43) u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3663,(R Z7054 u74 74),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z141,Z3984,(R Z7359 u28 28),Z141⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4893 u114 114),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1771,(R Z5404 u114 114),Z1771,Z1771⟩,⟨Z2877,(R (R Z5798 u43 43) u107 107),Z2877,Z2877⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4278 u43 43) u107 107),(R Z7735 u28 28),(R u7 Z342 7)⟩,⟨Z1182,Z4999,Z1182,Z1182⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5501,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3318,Z6723,Z3318,Z3318⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z4582,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨Z1388,Z5227,Z1388,Z1388⟩,⟨Z2295,Z5616,Z2295,Z2295⟩,⟨Z3524,(R Z6894 u74 74),Z3524,Z3524⟩⟩,⟨⟨Z790,Z4795,Z790,Z790⟩,⟨Z1588,Z5317,Z1588,Z1588⟩,⟨(R u116 Z2649 116),Z5700,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3752,(R Z7084 u74 74),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,Z7179,(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z4825,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u94 Z1633 94),Z5352,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5739 u114 114),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z247,Z4048,Z7494,Z247⟩,⟨Z1067,Z4940,Z1067,Z1067⟩,⟨(R u116 (R u104 Z1856 104) 116),Z5438,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u121 Z2957 121),Z5820,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z436 u74 74),Z4364,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1232,(R (R Z5027 u43 43) u107 107),Z1232,Z1232⟩,⟨(R u104 Z2072 104),Z5530,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3375,Z6756,Z3375,Z3375⟩⟩,⟨⟨Z653,Z4636,Z653,Z653⟩,⟨(R u84 Z1438 84),(R (R Z5259 u43 43) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2429,Z5645,Z2429,Z2429⟩,⟨Z3589,(R Z6936 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R Z7249 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),Z4849,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1695 65),Z5371,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2830,(R Z5762 u114 114),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z305 7),Z4114,(R Z7589 u28 28),(R u7 Z305 7)⟩,⟨(R u94 Z1107 94),Z4956,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1903,Z5465,Z1903,Z1903⟩,⟨(R u121 Z3045 121),(R Z5855 u114 114),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z522,Z4422,Z522,Z522⟩,⟨Z1282,Z5050,Z1282,Z1282⟩,⟨(R u121 Z2117 121),(R (R Z5557 u43 43) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3427,(R Z6808 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z710 7),Z4724,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1499 u125 125),(R (R Z5278 u43 43) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u104 Z2489 104),Z5667,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3620,Z7002,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,Z7309,(R u65 Z68 65)⟩,⟨(R u84 Z999 84),(R (R Z4873 u43 43) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1740,(R (R Z5387 u43 43) u107 107),Z1740,Z1740⟩,⟨Z2862,Z5785,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z328 71),Z4243,Z7660,(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),Z4983,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z1954 104),Z5481,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6245,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u44 Z559 44),Z4494,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R Z1363 u28 28),Z5210,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2254 44),Z5590,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3489,Z6856,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z748 71),Z4772,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1560,(R Z5298 u114 114),Z1560,Z1560⟩,⟨(R Z2585 u54 54),Z5684,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3675,(R (R Z7058 u28 28) u74 74),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3992,Z7404,(R Z165 u20 20)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4899,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1791 u43 43),Z5410,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z5802 u43 43) u107 107) u114 114),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4303,(R Z7745 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1198,Z5008,Z1198,Z1198⟩,⟨(R u71 Z2018 71),Z5508,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3323,(R Z6733 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z609,(R (R Z4594 u43 43) u107 107),Z609,Z609⟩,⟨Z1392,Z5235,Z1392,Z1392⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5620 u43 43) u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3531,Z6901,Z3531,Z3531⟩⟩,⟨⟨Z797,Z4799,Z797,Z797⟩,⟨Z1592,Z5323,Z1592,Z1592⟩,⟨Z2656,Z5704,Z2656,Z2656⟩,⟨Z3759,(R Z7100 u74 74),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R Z7192 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z4832 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1638,Z5356,Z1638,Z1638⟩,⟨Z2757,Z5745,Z2757,Z2757⟩⟩,⟨⟨Z268,Z4064,Z7515,Z268⟩,⟨Z1074,Z4944,Z1074,Z1074⟩,⟨Z1871,Z5444,Z1871,Z1871⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5826 u114 114),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z456,(R (R Z4386 u43 43) u107 107),Z456,Z456⟩,⟨(R u57 Z1244 57),Z5031,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u104 Z2076 104),Z5540,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3384,Z6764,Z3384,Z3384⟩⟩,⟨⟨(R Z673 u30 30),(R Z4678 u114 114),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1461,Z5266,Z1461,Z1461⟩,⟨Z2437,Z5652,Z2437,Z2437⟩,⟨Z3595,Z6950,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,Z7258,(R u1 Z37 1)⟩,⟨Z935,Z4861,Z935,Z935⟩,⟨(R u65 Z1703 65),Z5375,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2838,Z5771,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z315 7),Z4195,(R Z7596 u28 28),(R u7 Z315 7)⟩,⟨(R u94 Z1119 94),Z4961,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1919,Z5469,Z1919,Z1919⟩,⟨(R u121 Z3057 121),(R Z5859 u114 114),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4447 u114 114),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1312 u28 28),Z5056,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2131 u107 107),(R Z5574 u114 114),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3443,Z6821,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),Z4738,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5282 u43 43) u107 107),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u57 Z2512 57),Z5671,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3639,(R Z7037 u74 74),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,Z7325,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4880,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1756,Z5392,Z1756,Z1756⟩,⟨Z2866,(R (R Z5789 u43 43) u107 107),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z332 71),Z4248,(R Z7694 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z4991,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1977,Z5486,Z1977,Z1977⟩,⟨Z3256,Z6457,Z3256,Z3256⟩⟩,⟨⟨Z578,Z4510,Z578,Z578⟩,⟨Z1372,Z5214,Z1372,Z1372⟩,⟨(R u44 Z2258 44),Z5595,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3501,(R Z6886 u74 74),Z3501,Z3501⟩⟩,⟨⟨Z770,Z4782,Z770,Z770⟩,⟨Z1577,Z5303,Z1577,Z1577⟩,⟨Z2632,Z5690,Z2632,Z2632⟩,⟨Z3725,(R Z7068 u74 74),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4012,Z7427,(R u84 Z183 84)⟩,⟨Z1030,Z4922,Z1030,Z1030⟩,⟨(R Z1816 u107 107),Z5421,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u116 (R u104 Z2923 104) 116),(R (R (R Z5806 u43 43) u107 107) u114 114),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4311,(R Z7767 u28 28),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1207 u20 20),(R Z5015 u114 114),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2023 71),(R Z5515 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3333,(R (R Z6738 u28 28) u74 74),Z3333,Z3333⟩⟩,⟨⟨Z625,(R (R Z4603 u43 43) u107 107),Z625,Z625⟩,⟨Z1424,Z5245,Z1424,Z1424⟩,⟨Z2334,(R (R Z5624 u43 43) u107 107),Z2334,Z2334⟩,⟨Z3547,Z6910,Z3547,Z3547⟩⟩,⟨⟨Z802,Z4805,Z802,Z802⟩,⟨Z1598,Z5328,Z1598,Z1598⟩,⟨(R u116 Z2697 116),Z5712,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3775,(R Z7121 u74 74),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,Z7203,(R u65 Z23 65)⟩,⟨Z871,Z4837,Z871,Z871⟩,⟨(R Z1657 u128 128),Z5360,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z5753 u43 43) u107 107),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z292,Z4084,(R Z7530 u28 28),Z292⟩,⟨Z1079,Z4948,Z1079,Z1079⟩,⟨Z1885,(R Z5448 u114 114),Z1885,Z1885⟩,⟨(R u62 (R u57 Z2972 57) 62),Z5836,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z464,Z4396,Z464,Z464⟩,⟨(R u121 Z1268 121),Z5040,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u104 Z2080 104),(R Z5545 u114 114),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3390,Z6782,Z3390,Z3390⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4686 u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5270,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2449 u107 107),(R Z5657 u114 114),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3610,Z6973,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,Z7294,(R u1 Z41 1)⟩,⟨Z943,Z4865,Z943,Z943⟩,⟨Z1714,Z5379,Z1714,Z1714⟩,⟨Z2851,(R Z5777 u114 114),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4218 u43 43) u107 107),Z7617,(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),Z4965,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1923,(R (R Z5473 u43 43) u107 107),Z1923,Z1923⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z5864,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z546,Z4468,Z546,Z546⟩,⟨(R (R Z1338 u74 74) u122 122),Z5198,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u44 Z2151 44),Z5580,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3451,(R Z6839 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z725 7),Z4743,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5286 u114 114),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u121 Z2544 121),(R (R Z5675 u43 43) u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3647,(R Z7042 u74 74),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3974,Z7346,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1007 84),(R Z4889 u114 114),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1762 u114 114),Z5398,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2873,(R (R Z5794 u43 43) u107 107),Z2873,Z2873⟩⟩,⟨⟨(R u7 Z336 7),Z4266,Z7705,(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),Z4995,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),(R Z5494 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6716,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R (R Z4554 u43 43) u107 107),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨Z1378,Z5220,Z1378,Z1378⟩,⟨(R u44 Z2262 44),(R (R Z5608 u43 43) u107 107),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3517,(R Z6890 u74 74),Z3517,Z3517⟩⟩,⟨⟨Z779,Z4791,Z779,Z779⟩,⟨Z1583,Z5312,Z1583,Z1583⟩,⟨(R u116 Z2644 116),(R Z5696 u114 114),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3733,(R Z7074 u74 74),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4024,(R Z7444 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R (R Z4928 u43 43) u107 107),Z1044,Z1044⟩,⟨Z1822,(R Z5425 u114 114),Z1822,Z1822⟩,⟨(R u57 Z2940 57),(R (R Z5811 u43 43) u107 107),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4334 u43 43) u107 107),Z7781,(R u1 Z392 1)⟩,⟨(R u84 Z1215 84),Z5019,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 Z2061 104),Z5522,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3351,(R Z6745 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z635,(R (R Z4614 u43 43) u107 107),Z635,Z635⟩,⟨(R u84 Z1428 84),Z5250,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5629,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3564,Z6920,Z3564,Z3564⟩⟩,⟨⟨Z807,Z4810,Z807,Z807⟩,⟨Z1603,Z5333,Z1603,Z1603⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R (R Z5719 u43 43) u107 107) u114 114),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3782,(R (R Z7134 u28 28) u74 74),Z3782,Z3782⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32708 ok32708)
