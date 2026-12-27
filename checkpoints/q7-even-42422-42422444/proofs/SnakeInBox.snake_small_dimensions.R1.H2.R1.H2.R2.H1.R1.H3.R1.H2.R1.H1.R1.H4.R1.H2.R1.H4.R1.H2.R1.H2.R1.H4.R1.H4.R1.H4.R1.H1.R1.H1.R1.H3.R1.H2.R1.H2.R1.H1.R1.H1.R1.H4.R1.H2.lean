import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s24062 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864791188308672536) (lf 90117) (lf 90117)) (node (lf 12148121765) (lf 9150539929242110165056) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874309) (lf 1044912086343319560) (lf 57729796874309) (lf 57729796874309)) (lf 3211529)) (node (node (lf 1400971) (lf 864776894657544220) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 136354877866086) (lf 3288719399) (lf 3288719399)) (node (lf 47834326425623) (lf 93463857414152) (lf 47834326425623) (lf 47834326425623)) (lf 3424567)) (node (node (lf 10403111059) (lf 1117019162968784998) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 138001058545686) (lf 105015777091751) (lf 105015777091751)) (node (lf 128108608413863) (lf 765693303332274196) (lf 128108608413863) (lf 128108608413863)) (lf 3359103)) (node (node (lf 18143888236557) (lf 13691699254) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421873) (lf 1130507971483648042) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859795) (lf 90165322481696) (lf 1859795) (lf 1859795)) (lf 116553870163979))) (node (node (node (lf 1335431) (lf 136347495497752) (lf 1335431) (lf 1335431)) (node (lf 10847144912193109417990) (lf 126457528238152) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 981896882577490058) (lf 82465519747080) (lf 981896882577490058) (lf 981896882577490058)) (lf 3326223)) (node (node (lf 7527046286980976582794) (lf 1116978477548503068) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226791) (lf 138000118136840) (lf 12819226791) (lf 12819226791)) (node (lf 1794139) (lf 909835981346619400) (lf 1794139) (lf 1794139)) (lf 3178821)) (node (node (lf 117108525670533) (lf 9150449850652492824628) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639157) (lf 1130512368456482842) (lf 12416639157) (lf 12416639157)) (node (lf 7047274569) (lf 7305766418486741418004) (lf 7047274569) (lf 7047274569)) (lf 9328721944)) (node (node (lf 103364630315148) (lf 126456051843126) (lf 103364630315148) (lf 103364630315148)) (node (lf 13624713411) (lf 1103509463866605616) (lf 13624713411) (lf 13624713411)) (node (lf 7986798679) (lf 111056043720736) (lf 7986798679) (lf 7986798679)) (lf 981901273039798283))) (node (node (node (lf 4630618117) (lf 126459138850840) (lf 4630618117) (lf 4630618117)) (node (lf 15637880997) (lf 1867980) (lf 15637880997) (lf 15637880997)) (node (lf 16040714443) (lf 101165404733448) (lf 16040714443) (lf 16040714443)) (lf 3391773)) (node (node (lf 1302663) (lf 1144039660147687452) (lf 1302663) (lf 1302663)) (node (lf 3557187619) (lf 134706147213320) (lf 3557187619) (lf 3557187619)) (node (lf 17114521759) (lf 7305577262904345001996) (lf 17114521759) (lf 17114521759)) (lf 3375445)) (node (node (lf 84023517438318590189256710) (lf 8043744285419708792884) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953559197) (lf 138004682096672) (lf 12953559197) (lf 12953559197)) (node (lf 139654017630414) (lf 7305649325995941199894) (lf 139654017630414) (lf 139654017630414)) (lf 810733704162213916)) (node (node (lf 87045020344130017658339344) (lf 126450682888250) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907840311429) (lf 1130512370872401982) (lf 125907840311429) (lf 125907840311429)) (node (lf 16712130793) (lf 8781505954281794551846) (lf 16712130793) (lf 16712130793)) (lf 17046683659))) (node (node (node (lf 1237127) (lf 810733699665920028) (lf 1237127) (lf 1237127)) (node (lf 95668988559498) (lf 1144039664040001622) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698602707) (lf 747687700647411720) (lf 14698602707) (lf 14698602707)) (lf 3260711)) (node (node (lf 5436088337) (lf 12886310976) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447573) (lf 137998105182220) (lf 103916265447573) (lf 103916265447573)) (node (lf 1892455) (lf 1044936278015803404) (lf 1892455) (lf 1892455)) (lf 3285391)) (node (node (lf 50029725442067) (lf 1035927976698921014) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691372703) (lf 1130500274633703462) (lf 106115691372703) (lf 106115691372703)) (node (lf 974931) (lf 1044917583902015510) (lf 974931) (lf 974931)) (lf 98965106671668)) (node (node (lf 12013854883) (lf 1144034160575987770) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 1130534361642156102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1148555360443678910) (lf 108863999836230) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 15302230040)))) (node (node (node (node (lf 155659) (lf 105557411708952) (lf 155659) (lf 155659)) (node (lf 15369412773) (lf 9371909865326282195008) (lf 15369412773) (lf 15369412773)) (node (lf 12101532526851584983048) (lf 738671705165299720) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 3326217)) (node (node (lf 9887580933094851559428) (lf 10469457948) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228243499) (lf 137998104625160) (lf 4228243499) (lf 4228243499)) (node (lf 12618104419007622332438) (lf 96762392346632) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3440955)) (node (node (lf 7748434236364146507923) (lf 7822239241346715402292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1130514567211335702) (lf 135802102669479) (lf 135802102669479)) (node (lf 135805726941383) (lf 909808493555613716) (lf 135805726941383) (lf 135805726941383)) (lf 3506559)) (node (node (lf 1279039888305635348) (lf 8486457137089800208438) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115624304824) (lf 1103509463463952426) (lf 106115624304824) (lf 106115624304824)) (node (lf 2040053) (lf 891809487940616224) (lf 2040053) (lf 2040053)) (lf 475147))) (node (node (node (lf 1597579) (lf 136353133035544) (lf 1597579) (lf 1597579)) (node (lf 12282355879) (lf 126459138850888) (lf 12282355879) (lf 12282355879)) (node (lf 13758972044) (lf 792716001010696200) (lf 13758972044) (lf 13758972044)) (lf 3227927)) (node (node (lf 385055) (lf 8043735265026314502172) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 16845832200) (lf 1450033) (lf 1450033)) (node (lf 14698569931) (lf 1044946171204288520) (lf 14698569931) (lf 14698569931)) (lf 3260743)) (node (node (lf 954848892909928580) (lf 12080185396) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953526453) (lf 137999849668640) (lf 12953526453) (lf 12953526453)) (node (lf 15638257893) (lf 7305793440084505690132) (lf 15638257893) (lf 15638257893)) (lf 116557561364504)) (node (node (lf 4228128799) (lf 139650191573046) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 134702926594110) (lf 14161600707) (lf 14161600707)) (node (lf 16712130775) (lf 8781505953182282924068) (lf 16712130775) (lf 16712130775)) (lf 1117010364392734806))) (node (node (node (lf 10000375941) (lf 15435874328) (lf 10000375941) (lf 10000375941)) (node (lf 127555161342116) (lf 8043744303011894837332) (lf 127555161342116) (lf 127555161342116)) (node (lf 5436465225) (lf 84667764260872) (lf 5436465225) (lf 5436465225)) (lf 3178785)) (node (node (lf 1695903) (lf 981883686356729908) (lf 1695903) (lf 1695903)) (node (lf 12148170915) (lf 1103464381473275916) (lf 12148170915) (lf 12148170915)) (node (lf 15369789635) (lf 8781316788803793485836) (lf 15369789635) (lf 15369789635)) (lf 3539285)) (node (node (lf 963857191810515078) (lf 9150566944242804670516) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 864795044384964764) (lf 1130500274499485732) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1144045712428351662) (lf 747680006884605974) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 954848888546885643)) (node (node (lf 10625612834976674545680) (lf 1671226) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 1026932878448541828) (lf 1130531062570352702) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2089211) (lf 101166478917674) (lf 2089211) (lf 2089211)) (lf 864776894657298456))) (node (node (node (lf 40133852274697) (lf 98966515908636) (lf 40133852274697) (lf 40133852274697)) (node (lf 95119232770189) (lf 9372062999808240975958) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 1044925280483049480) (lf 14698569875) (lf 14698569875)) (lf 3195179)) (node (node (lf 1204243) (lf 139649520484424) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 134702523645972) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 61029808365639) (lf 7305586274501646270484) (lf 61029808365639) (lf 61029808365639)) (lf 3506547)) (node (node (lf 85232590831888008332066826) (lf 864791188845625398) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144030826654) (lf 1103489671985922086) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 679987) (lf 84667764310042) (lf 679987) (lf 679987)) (lf 954862086377865268)) (node (node (lf 8338730055520019054755) (lf 1144040757645852730) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023109831) (lf 134705744511056) (lf 127008023109831) (lf 127008023109831)) (node (lf 3219847) (lf 127555697705040) (lf 3219847) (lf 3219847)) (lf 819754091852234776)))) (node (node (node (node (lf 548899) (lf 139646432919576) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 15302393920) (lf 125905692565637) (lf 125905692565637)) (node (lf 1486230763019452426) (lf 855765297221763080) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 3260685)) (node (node (lf 112710479126669) (lf 8043645193033766928412) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449600047) (lf 137998775795720) (lf 7449600047) (lf 7449600047)) (node (lf 1761431) (lf 108863999754248) (lf 1761431) (lf 1761431)) (lf 3277119)) (node (node (lf 46731190542357) (lf 954862082686664756) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322647) (lf 1130534358420930582) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076870068535266394310) (lf 828753600833699860) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 85770966892568)) (node (node (lf 86322065875085) (lf 8486466144289054965814) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 138001058758704) (lf 1597507) (lf 1597507)) (node (lf 2023543) (lf 12348686368) (lf 2023543) (lf 2023543)) (lf 954868679756480523))) (node (node (node (lf 7158066364012550996100) (lf 125358553333784) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879637157) (lf 1144040757645852744) (lf 11879637157) (lf 11879637157)) (node (lf 5436465227) (lf 891795194289242120) (lf 5436465227) (lf 5436465227)) (lf 3490073)) (node (node (lf 1187979) (lf 9150539909450900865052) (lf 1187979) (lf 1187979)) (node (lf 12953460911) (lf 134703462531080) (lf 12953460911) (lf 12953460911)) (node (lf 1794255) (lf 666609712812425228) (lf 1794255) (lf 1794255)) (lf 3490121)) (node (node (lf 954862087519248516) (lf 13691682868) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1116998273120780468) (lf 16443179040) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1957999) (lf 1044916484390387732) (lf 1957999) (lf 1957999)) (lf 126452897726488)) (node (node (lf 10671579287) (lf 963875879145439290) (lf 10671579287) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 138001998348358) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577781975) (lf 828759099599880230) (lf 16577781975) (lf 16577781975)) (lf 1867915))) (node (node (node (lf 13221666949) (lf 810742501396086812) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 12348293128) (lf 6107603027) (lf 6107603027)) (lf 3326241)) (node (node (lf 1140957193) (lf 981884785868357686) (lf 1140957193) (lf 1140957193)) (node (lf 819754100241744018) (lf 1130494775330652172) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1035953273856082082) (lf 693631313797922828) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359067)) (node (node (lf 18143619768341) (lf 126455917625396) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956087) (lf 1103490771363348516) (lf 69823350956087) (lf 69823350956087)) (node (lf 909361) (lf 891813891356016662) (lf 909361) (lf 909361)) (lf 10469212171)) (node (node (lf 2886000675) (lf 1117009263874179130) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 134703328395332) (lf 1630279) (lf 1630279)) (node (lf 16779215036) (lf 882802289357127728) (lf 16779215036) (lf 16779215036)) (lf 125354794778648))) (node (node (node (lf 9740205143287027277830) (lf 7084369465202851627036) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 103915460010125) (lf 126458467762266) (lf 103915460010125) (lf 103915460010125)) (node (lf 186922681647124) (lf 855775192826560520) (lf 186922681647124) (lf 186922681647124)) (lf 3244337)) (node (node (lf 5570207763) (lf 14362706006) (lf 5570207763) (lf 5570207763)) (node (lf 34638307680279) (lf 1130488178931875862) (lf 34638307680279) (lf 34638307680279)) (node (lf 65427854647335) (lf 6272586620770541846548) (lf 65427854647335) (lf 65427854647335)) (lf 3424633)) (node (node (lf 120407060603027) (lf 1026926280371077174) (lf 120407060603027) (lf 120407060603027)) (node (lf 9371810785588483047582) (lf 1130514568285077542) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 2007267) (lf 891813891624452122) (lf 2007267) (lf 2007267)) (lf 1144013270459334708)) (node (node (lf 160531180961796) (lf 954868679756546112) (lf 160531180961796) (lf 160531180961796)) (node (lf 1035945575865442438) (lf 1103512766159634536) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 3293443) (lf 8560181070686570725444) (lf 3293443) (lf 3293443)) (lf 963869282075574296)))) (node (node (node (node (lf 1204357) (lf 1116998268757737496) (lf 1204357) (lf 1204357)) (node (lf 30239724199971) (lf 9371981922920320254016) (lf 30239724199971) (lf 30239724199971)) (node (lf 120410282221763) (lf 81369229328392) (lf 120410282221763) (lf 120410282221763)) (lf 3211535)) (node (node (lf 112711552966797) (lf 9371810766343270563868) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 134701180551176) (lf 16040468655) (lf 16040468655)) (node (lf 1761493) (lf 891817184522125320) (lf 1761493) (lf 1761493)) (lf 3408193)) (node (node (lf 99516339626131) (lf 1144013269854797876) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 1130496975293464602) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076870068535266164902) (lf 882806691967041556) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 98965106622488)) (node (node (lf 86321998758028) (lf 119858981978166) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033746499) (lf 1130512369932877872) (lf 5033746499) (lf 5033746499)) (node (lf 8121147447) (lf 107757508788256) (lf 8121147447) (lf 8121147447)) (lf 126453166161992))) (node (node (node (lf 2483101701) (lf 1144030862041055256) (lf 2483101701) (lf 2483101701)) (node (lf 15637815463) (lf 14362968150) (lf 15637815463) (lf 15637815463)) (node (lf 7449731147) (lf 1071939182068416520) (lf 7449731147) (lf 7449731147)) (lf 3244315)) (node (node (lf 1695889) (lf 1026940572277620764) (lf 1695889) (lf 1695889)) (node (lf 12953460881) (lf 16442327048) (lf 12953460881) (lf 12953460881)) (node (lf 2089175) (lf 6493920523659648335884) (lf 2089175) (lf 2089175)) (lf 3178833)) (node (node (lf 30238650343447) (lf 8486457135990288580660) (lf 30238650343447) (lf 30238650343447)) (node (lf 1414164371814563866) (lf 138002265882656) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8523735087) (lf 101165136347158) (lf 8523735087) (lf 8523735087)) (lf 94568469200907)) (node (node (lf 1302679) (lf 1116998268757737530) (lf 1302679) (lf 1302679)) (node (lf 125907840311491) (lf 138004280049768) (lf 125907840311491) (lf 125907840311491)) (node (lf 206716307161192) (lf 909828290939273254) (lf 206716307161192) (lf 206716307161192)) (lf 1117019160754192486))) (node (node (node (lf 73735) (lf 1116987276057837596) (lf 73735) (lf 73735)) (node (lf 10994520702000933650442) (lf 126458065109076) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14430150867) (lf 111055640723464) (lf 14430150867) (lf 14430150867)) (lf 3309861)) (node (node (lf 2214731785) (lf 15302230074) (lf 2214731785) (lf 2214731785)) (node (lf 169328347742228) (lf 1130507969470382092) (lf 169328347742228) (lf 169328347742228)) (node (lf 1099005867797004484) (lf 909804095509102604) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3514795)) (node (node (lf 1261025489527685140) (lf 954863182198292534) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 69823216705591) (lf 1103509463061299236) (lf 69823216705591) (lf 69823216705591)) (node (lf 860241) (lf 7305793441184017317910) (lf 860241) (lf 860241)) (lf 11543199755)) (node (node (lf 11476967587) (lf 125358956036154) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 1130514570432561222) (lf 56630151028807) (lf 56630151028807)) (node (lf 210015244697662) (lf 1071961177267748926) (lf 210015244697662) (lf 210015244697662)) (lf 1144000075715018776))) (node (node (node (lf 352267) (lf 8043600157037493141532) (lf 352267) (lf 352267)) (node (lf 846771849111306380) (lf 15436906598) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 117112149942421) (lf 1044926379994693640) (lf 117112149942421) (lf 117112149942421)) (lf 3424565)) (node (node (lf 10134659219) (lf 1867948) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 1130496975025029142) (lf 65424633159703) (lf 65424633159703)) (node (lf 135805726957799) (lf 7305604288900155785236) (lf 135805726957799) (lf 135805726957799)) (lf 3539321)) (node (node (lf 981870491076804746) (lf 12214403126) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 175926223028272) (lf 1103512761730449446) (lf 175926223028272) (lf 175926223028272)) (node (lf 2023635) (lf 7453376403172240179226) (lf 2023635) (lf 2023635)) (lf 12214919222)) (node (node (lf 12148056227) (lf 1144019866924679232) (lf 12148056227) (lf 12148056227)) (node (lf 40136939708425) (lf 76967961526280) (lf 40136939708425) (lf 40136939708425)) (node (lf 3514795) (lf 8781695123058330501190) (lf 3514795) (lf 3514795)) (lf 12080021528))))) (node (node (node (node (node (lf 155653) (lf 954863182198259736) (lf 155653) (lf 155653)) (node (lf 11611185285) (lf 9371900858127027437632) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 675621309442588680) (lf 44535120437257) (lf 44535120437257)) (lf 3227913)) (node (node (lf 1663115) (lf 954848888547131420) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 9372063008604333998182) (lf 4228259887) (lf 4228259887)) (node (lf 65426780905495) (lf 101166881308680) (lf 65426780905495) (lf 65426780905495)) (lf 3522871)) (node (node (lf 12013723795) (lf 16644407416) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 1130507970141470742) (lf 105015777091735) (lf 105015777091735)) (node (lf 131407143526599) (lf 101165002129428) (lf 131407143526599) (lf 131407143526599)) (lf 3383707)) (node (node (lf 15944730714125) (lf 7896161326730020814902) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389105) (lf 1130512369530224682) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859763) (lf 101166210138144) (lf 1859763) (lf 1859763)) (lf 117656804573242))) (node (node (node (lf 1597575) (lf 139646433034264) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 1671240) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982089117834) (lf 738672804676943880) (lf 981897982089117834) (lf 981897982089117834)) (lf 3195157)) (node (node (lf 7527046286980775231620) (lf 1144000075715379228) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 134701985955848) (lf 16040452263) (lf 16040452263)) (node (lf 190221619183690) (lf 108857020432392) (lf 190221619183690) (lf 190221619183690)) (lf 3162439)) (node (node (lf 117110136348821) (lf 9371810779537410097204) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526455) (lf 1130514567479771162) (lf 12953526455) (lf 12953526455)) (node (lf 66527500755017) (lf 855765298430066708) (lf 66527500755017) (lf 66527500755017)) (lf 13691314200)) (node (node (lf 1302559) (lf 9150620988537844842550) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 1130531061630828592) (lf 14161584323) (lf 14161584323)) (node (lf 7986667575) (lf 127550328799264) (lf 7986667575) (lf 7986667575)) (lf 14227767307))) (node (node (node (lf 2483200005) (lf 1867800) (lf 2483200005) (lf 2483200005)) (node (lf 15637881009) (lf 15436709990) (lf 15637881009) (lf 15637881009)) (node (lf 1695943) (lf 855768595756695560) (lf 1695943) (lf 1695943)) (lf 3440925)) (node (node (lf 1433735) (lf 9150620974244193681436) (lf 1433735) (lf 1433735)) (node (lf 3557187603) (lf 138004682096648) (lf 3557187603) (lf 3557187603)) (node (lf 1144034166482518174) (lf 7453151215494289850380) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 3391829)) (node (node (lf 84023517546408279848181766) (lf 117659824472116) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12685058221) (lf 1130494776941264932) (lf 12685058221) (lf 12685058221)) (node (lf 139654017630382) (lf 738672807629848598) (lf 139654017630382) (lf 139654017630382)) (lf 85771235573788)) (node (node (lf 10625473221738958618640) (lf 589882) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125908377182341) (lf 1130514569895690302) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712130745) (lf 882796791798988838) (lf 16712130745) (lf 16712130745)) (lf 94568469200920))) (node (node (node (lf 1368199) (lf 8043591149838238384156) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 126458199326806) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 792723697592205320) (lf 14430134467) (lf 14430134467)) (lf 3309863)) (node (node (lf 5436219409) (lf 126455380754504) (lf 5436219409) (lf 5436219409)) (node (lf 101716973625493) (lf 1130534357749841932) (lf 101716973625493) (lf 101716973625493)) (node (lf 61029942616135) (lf 6272568606372032331796) (lf 61029942616135) (lf 61029942616135)) (lf 3482023)) (node (node (lf 50031738724379) (lf 12214288438) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200686117047) (lf 134702523793446) (lf 140200686117047) (lf 140200686117047)) (node (lf 974899) (lf 765696601867157530) (lf 974899) (lf 974899)) (lf 864790088797028363)) (node (node (lf 15235080355) (lf 1867834) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 134703731048522) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 3162371) (lf 1044943977549987910) (lf 3162371) (lf 3162371)) (lf 1409048)))) (node (node (node (node (lf 286731) (lf 116553870163992) (lf 286731) (lf 286731)) (node (lf 15369281669) (lf 1026940574693539904) (lf 15369281669) (lf 15369281669)) (node (lf 12101532530700077006856) (lf 747678904554258440) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 3178765)) (node (node (lf 1206973497100812292) (lf 1116978477548388380) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449468971) (lf 134700106678280) (lf 7449468971) (lf 7449468971)) (node (lf 14430134423) (lf 1044931877552914440) (lf 14430134423) (lf 14430134423)) (lf 3506491)) (node (node (lf 1220629) (lf 8043600170231632674868) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 134700241387542) (lf 105015642841239) (lf 105015642841239)) (node (lf 135805726941351) (lf 81369229426708) (lf 135805726941351) (lf 135805726941351)) (lf 3539327)) (node (node (lf 1279039888305635340) (lf 116560447045686) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115624304816) (lf 1130531061228175402) (lf 106115624304816) (lf 106115624304816)) (node (lf 2007269) (lf 96762392346656) (lf 2007269) (lf 2007269)) (lf 136347495383051))) (node (node (node (lf 1335443) (lf 139651667968024) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 1867848) (lf 15503581351) (lf 15503581351)) (node (lf 112713499443340) (lf 101165136265224) (lf 112713499443340) (lf 112713499443340)) (lf 3277079)) (node (node (lf 647199) (lf 1026937273742688284) (lf 647199) (lf 647199)) (node (lf 4362477615) (lf 138001460477960) (lf 4362477615) (lf 4362477615)) (node (lf 14698504347) (lf 127550328799240) (lf 14698504347) (lf 14698504347)) (lf 3293511)) (node (node (lf 954862087519248530) (lf 1116991671688036404) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 136902151184565) (lf 138000118136864) (lf 136902151184565) (lf 136902151184565)) (node (lf 16712016103) (lf 882786896194338836) (lf 16712016103) (lf 16712016103)) (lf 117656804573208)) (node (node (lf 2080595991) (lf 9372062982216054931510) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 138001461477438) (lf 15235342531) (lf 15235342531)) (node (lf 16712130743) (lf 891802891542118436) (lf 16712130743) (lf 16712130743)) (lf 1144031962157006934))) (node (node (node (lf 11074117765) (lf 1117019159478976536) (lf 11074117765) (lf 11074117765)) (node (lf 127555698213028) (lf 1026938377012428884) (lf 127555698213028) (lf 127555698213028)) (node (lf 1513254010252492816) (lf 90162369658888) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3211553)) (node (node (lf 1695919) (lf 12081004596) (lf 1695919) (lf 1695919)) (node (lf 12148170899) (lf 1130485979237498892) (lf 12148170899) (lf 12148170899)) (node (lf 15369789603) (lf 6272586616372495335436) (lf 15369789603) (lf 15369789603)) (lf 3359063)) (node (node (lf 963870385950048390) (lf 9371927873127721943092) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564735) (lf 134702523777060) (lf 1564735) (lf 1564735)) (node (lf 1144045712428351662) (lf 7305703369191469744150) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 954848892238331932)) (node (node (lf 1335331) (lf 963886874261880890) (lf 1335331) (lf 1335331)) (node (lf 1026937276495052932) (lf 1130534361105285182) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2056411) (lf 1044936280029069354) (lf 2056411) (lf 2056411)) (lf 85766739034136))) (node (node (node (lf 9739988966106397196292) (lf 9150395794262824747036) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103915460059277) (lf 1035953273251348570) (lf 103915460059277) (lf 103915460059277)) (node (lf 8043744303020015894674) (lf 765703198936973320) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3244331)) (node (node (lf 1543675923) (lf 1671340) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 138001058529300) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 61029808365607) (lf 675621313334919188) (lf 61029808365607) (lf 61029808365607)) (lf 3252619)) (node (node (lf 85232590957989897477251082) (lf 7822284278442500816950) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1144019871287656622) (lf 1130511269750145062) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1666396739890462770) (lf 828753601236353050) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 963869285364187188)) (node (node (lf 1351717) (lf 16643981370) (lf 1351717) (lf 1351717)) (node (lf 963883583311200390) (lf 138004279394384) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 3227907) (lf 1071984267011932264) (lf 3227907) (lf 3227907)) (lf 98959939239960)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954868679756480536) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 1144039662563606592) (lf 125906229436549) (lf 125906229436549)) (node (lf 1486237360290619402) (lf 882786895388639240) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 3293453)) (node (node (lf 112711552868493) (lf 1026926278626246684) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702699) (lf 137999044263944) (lf 11879702699) (lf 11879702699)) (node (lf 14430036119) (lf 12348686344) (lf 14430036119) (lf 14430036119)) (lf 3309887)) (node (node (lf 46732801155093) (lf 981883680853540916) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 137999044313114) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076870068535266394278) (lf 747678907372978196) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 85763786211339)) (node (node (lf 103914386186389) (lf 117659958689846) (lf 103914386186389) (lf 103914386186389)) (node (lf 4765294659) (lf 1130507971886301232) (lf 4765294659) (lf 4765294659)) (node (lf 8523817079) (lf 127555697704992) (lf 8523817079) (lf 8523817079)) (lf 12885426187))) (node (node (node (lf 1089541) (lf 1035944469373550616) (lf 1089541) (lf 1089541)) (node (lf 12416508069) (lf 17046683720) (lf 12416508069) (lf 12416508069)) (node (lf 5436465223) (lf 909809593067159560) (lf 5436465223) (lf 5436465223)) (lf 3522841)) (node (node (lf 1187975) (lf 9371900838335818137628) (lf 1187975) (lf 1187975)) (node (lf 12953460909) (lf 138001997414408) (lf 12953460909) (lf 12953460909)) (node (lf 2089179) (lf 6051198665889813790732) (lf 2089179) (lf 2089179)) (lf 3162443)) (node (node (lf 1237015) (lf 7896161325630509187124) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 16845832224) (lf 34638576050203) (lf 34638576050203)) (node (lf 8523735143) (lf 1071938082557263892) (lf 8523735143) (lf 8523735143)) (lf 1105944)) (node (node (lf 12819095707) (lf 125357210992698) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 16443179088) (lf 1613893) (lf 1613893)) (node (lf 16577781943) (lf 855785095410728998) (lf 16577781943) (lf 16577781943)) (lf 136354743771256))) (node (node (node (lf 13221798021) (lf 954857689472204828) (lf 13221798021) (lf 13221798021)) (node (lf 10994520702000933650442) (lf 9150566961834990714964) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6107619411) (lf 104457765650440) (lf 6107619411) (lf 6107619411)) (lf 3178789)) (node (node (lf 2214731789) (lf 12215222326) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 1130496974353940492) (lf 1482805) (lf 1482805)) (node (lf 128108474425541) (lf 765688905285763084) (lf 128108474425541) (lf 128108474425541)) (lf 3391835)) (node (node (lf 13745439023113) (lf 136351522422836) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956079) (lf 1130512369127571492) (lf 69823350956079) (lf 69823350956079)) (node (lf 7449944145) (lf 101165136740374) (lf 7449944145) (lf 7449944145)) (lf 1116978478555529244)) (node (node (lf 3422871587) (lf 1144030862041055290) (lf 3422871587) (lf 3422871587)) (node (lf 47833655337027) (lf 138001863278660) (lf 47833655337027) (lf 47833655337027)) (node (lf 2089087) (lf 8781541988576371720240) (lf 2089087) (lf 2089087)) (lf 1035913683047514136))) (node (node (node (lf 1138699) (lf 819740898920677404) (lf 1138699) (lf 1138699)) (node (lf 846773498580123812) (lf 136354072559706) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 186922681532436) (lf 882796790993436680) (lf 186922681532436) (lf 186922681532436)) (lf 3260721)) (node (node (lf 1812127763) (lf 1144031964640034902) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 137998775877654) (lf 30239992635415) (lf 30239992635415)) (node (lf 108203214782563847118798918) (lf 6493947549655459119124) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3449251)) (node (node (lf 711654513434574986) (lf 8486367065097252634678) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1144019320927797406) (lf 134701315129382) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 2007219) (lf 101165405175834) (lf 2007219) (lf 2007219)) (lf 954863185621057590)) (node (node (lf 1315079680977813508) (lf 1035933474257174592) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 8486466157489704943750) (lf 666609712007053320) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 3318163) (lf 8781541999571487998020) (lf 3318163) (lf 3318163)) (lf 981883680853491736)))) (node (node (node (node (lf 1335429) (lf 1144019866924613656) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 136352327729216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8043708269824413548682) (lf 1044916484389896200) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3244303)) (node (node (lf 6346382602072256233604) (lf 954848888547246108) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745452199) (lf 137999715434504) (lf 11745452199) (lf 11745452199)) (node (lf 2040023) (lf 891820483057057800) (lf 2040023) (lf 2040023)) (lf 3440961)) (node (node (lf 117108525670547) (lf 7822284277342989189172) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 1130500273828397082) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076870067985174806694) (lf 891813891221798932) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 98965375057944)) (node (node (lf 103364630364308) (lf 9371927874227233570870) (lf 103364630364308) (lf 103364630364308)) (node (lf 5570617411) (lf 1130514568956166192) (lf 5570617411) (lf 5570617411)) (node (lf 8523800679) (lf 108857020432416) (lf 8523800679) (lf 8523800679)) (lf 1105992))) (node (node (node (lf 4630585349) (lf 125358956036120) (lf 4630585349) (lf 4630585349)) (node (lf 15637880999) (lf 1144031966787518550) (lf 15637880999) (lf 15637880999)) (node (lf 7449731143) (lf 84664543035400) (lf 7449731143) (lf 7449731143)) (lf 3277083)) (node (node (lf 1302667) (lf 119857237147676) (lf 1302667) (lf 1302667)) (node (lf 864788446912544912) (lf 16844980232) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 2089167) (lf 828743704692031500) (lf 2089167) (lf 2089167)) (lf 3211601)) (node (node (lf 47830836387863) (lf 116560312827956) (lf 47830836387863) (lf 47830836387863)) (node (lf 1414162721943142426) (lf 16442327072) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69826438291535) (lf 891795194289324054) (lf 69826438291535) (lf 69826438291535)) (lf 94568470110236)) (node (node (lf 1564831) (lf 1144019866924613690) (lf 1564831) (lf 1564831)) (node (lf 125908377182403) (lf 134706147819630) (lf 125908377182403) (lf 125908377182403)) (node (lf 206716307161192) (lf 101166210482214) (lf 206716307161192) (lf 206716307161192)) (lf 16644104312))) (node (node (node (lf 188423) (lf 6715425576528734748700) (lf 188423) (lf 188423)) (node (lf 783720904639398026) (lf 139652204838996) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698586323) (lf 5368971272) (lf 14698586323) (lf 14698586323)) (lf 3162407)) (node (node (lf 3288473609) (lf 1409082) (lf 3288473609) (lf 3288473609)) (node (lf 101716973740181) (lf 1130512367516958732) (lf 101716973740181) (lf 101716973740181)) (node (lf 1099005867797004452) (lf 76971182915596) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3408231)) (node (node (lf 1261025489527685128) (lf 963870381587251254) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 96111964126363120197550110) (lf 1130534359360454692) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 663601) (lf 882787995705966614) (lf 663601) (lf 663601)) (lf 116559775957003)) (node (node (lf 12013838499) (lf 1035947767908483130) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 134703462613062) (lf 56630687899719) (lf 56630687899719)) (node (lf 17114783983) (lf 891820490707484740) (lf 17114783983) (lf 17114783983)) (lf 98967589650456))) (node (node (node (lf 614411) (lf 1026920781068025884) (lf 614411) (lf 614411)) (node (lf 846773498580074636) (lf 1117019166726881382) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295802005) (lf 1071947978161569800) (lf 14295802005) (lf 14295802005)) (lf 3506485)) (node (node (lf 10403094675) (lf 136354744074360) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 1103478675795738646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 131407277777095) (lf 7453178241490100633620) (lf 131407277777095) (lf 131407277777095)) (lf 3187075)) (node (node (lf 981871590588432522) (lf 1116992771199664182) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926223028256) (lf 1130534359494672422) (lf 175926223028256) (lf 175926223028256)) (node (lf 2023603) (lf 891797393983979546) (lf 2023603) (lf 2023603)) (lf 12214951990)) (node (node (lf 15369281699) (lf 125358017347648) (lf 15369281699) (lf 15369281699)) (node (lf 57729796874311) (lf 747674506507681800) (lf 57729796874311) (lf 57729796874311)) (lf 3547567) (lf 1116991671687872536))))) (node (node (node (node (node (lf 286725) (lf 12214255640) (lf 286725) (lf 286725)) (node (lf 15369347237) (lf 8043744292016778559552) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 693635708220506120) (lf 57729259970569) (lf 57729259970569)) (lf 3260681)) (node (node (lf 1155085) (lf 981870486714007580) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 139654620758136) (lf 7449485359) (lf 7449485359)) (node (lf 1540295949585891398) (lf 882802288551657480) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3359035)) (node (node (lf 14161207443) (lf 17047060606) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 1103490770423824406) (lf 135802505339063) (lf 135802505339063)) (node (lf 131407143526567) (lf 855765297221861396) (lf 131407143526567) (lf 131407143526567)) (lf 3408255)) (node (node (lf 18143888187405) (lf 8043735279319965663286) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171377) (lf 1130514568553513002) (lf 106115557171377) (lf 106115557171377)) (node (lf 1728691) (lf 891803990382395424) (lf 1728691) (lf 1728691)) (lf 119855827861562))) (node (node (node (lf 1204363) (lf 15302492184) (lf 1204363) (lf 1204363)) (node (lf 12282290339) (lf 14362001480) (lf 12282290339) (lf 12282290339)) (node (lf 112713566560397) (lf 747680004065902600) (lf 112713566560397) (lf 112713566560397)) (lf 3293461)) (node (node (lf 647185) (lf 125358017052700) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 138000520839176) (lf 16040583343) (lf 16040583343)) (node (lf 190221619183642) (lf 1044943972181000200) (lf 190221619183642) (lf 190221619183642)) (lf 3211591)) (node (node (lf 117110136283269) (lf 954862082686779444) (lf 117110136283269) (lf 117110136283269)) (node (lf 136902151184567) (lf 1130531060154433562) (lf 136902151184567) (lf 136902151184567)) (node (lf 8121032777) (lf 8560145015501272629268) (lf 8121032777) (lf 8121032777)) (lf 116557292929048)) (node (node (lf 2214846491) (lf 9371981917422762115126) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 1103512762401538096) (lf 15235326147) (lf 15235326147)) (node (lf 17114800375) (lf 828753601907441700) (lf 17114800375) (lf 17114800375)) (lf 1144030862645379156))) (node (node (node (lf 4630683653) (lf 136354743648280) (lf 4630683653) (lf 4630683653)) (node (lf 101166882275492) (lf 1144040762880540774) (lf 101166882275492) (lf 101166882275492)) (node (lf 16040714439) (lf 882790193923571720) (lf 16040714439) (lf 16040714439)) (lf 3490077)) (node (node (lf 1695879) (lf 136349911810076) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 1103463281961631756) (lf 3959873587) (lf 3959873587)) (node (lf 1859683) (lf 666609716033650700) (lf 1859683) (lf 1859683)) (lf 3424597)) (node (node (lf 84023517546408279781031942) (lf 1026940573888233524) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685058205) (lf 1130496975964553252) (lf 12685058205) (lf 12685058205)) (node (lf 131407076245678) (lf 828753600967917590) (lf 131407076245678) (lf 131407076245678)) (lf 864776894657298443)) (node (node (lf 10625612834976808796176) (lf 136347495497786) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026937276964839618) (lf 138001460625470) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16712016057) (lf 891803991053746214) (lf 16712016057) (lf 16712016057)) (lf 819740897712504856))) (node (node (node (lf 1630343) (lf 1026919681556381724) (lf 1630343) (lf 1630343)) (node (lf 103915728511147) (lf 9371981935014948159574) (lf 103915728511147) (lf 103915728511147)) (node (lf 14430134419) (lf 101166075904008) (lf 14430134419) (lf 14430134419)) (lf 3326247)) (node (node (lf 11879456909) (lf 1409096) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759972) (lf 1130494775867523092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 61029942616103) (lf 828744804740546580) (lf 61029942616103) (lf 61029942616103)) (lf 3359091)) (node (node (lf 50031738740763) (lf 1116992771199549494) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200551833775) (lf 138001058676774) (lf 140200551833775) (lf 140200551833775)) (node (lf 811091) (lf 855768595756744730) (lf 811091) (lf 811091)) (lf 954862086109429812)) (node (node (lf 12013887651) (lf 139653278580794) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 138002265931850) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3187075) (lf 1071965575314260038) (lf 3187075) (lf 3187075)) (lf 136350985551896)))) (node (node (node (node (lf 286739) (lf 475160) (lf 286739) (lf 286739)) (node (lf 99517413499013) (lf 119859653066816) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 792714901499052040) (lf 1663051) (lf 1663051)) (lf 3195149)) (node (node (lf 1206980094371930122) (lf 1144000075715264540) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 4228243495) (lf 137998641561608) (lf 4228243495) (lf 4228243495)) (node (lf 1761479) (lf 104465953177608) (lf 1761479) (lf 1761479)) (lf 3522875)) (node (node (lf 29139004465171) (lf 100067638165556) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015642742935) (lf 137998776270870) (lf 105015642742935) (lf 105015642742935)) (node (lf 131407143297191) (lf 1044916484389994516) (lf 131407143297191) (lf 131407143297191)) (lf 9059893259)) (node (node (lf 1279038238836817932) (lf 9371900852629469298742) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115624272048) (lf 1130534359763107882) (lf 106115624272048) (lf 106115624272048)) (node (lf 2007253) (lf 104465953177632) (lf 2007253) (lf 2007253)) (lf 105557948629003))) (node (node (node (lf 1597587) (lf 963886874261880856) (lf 1597587) (lf 1597587)) (node (lf 15503646887) (lf 136354743648328) (lf 15503646887) (lf 15503646887)) (node (lf 13758922892) (lf 855766396733407240) (lf 13758922892) (lf 13758922892)) (lf 3293463)) (node (node (lf 647215) (lf 8486457122796149047324) (lf 647215) (lf 647215)) (node (lf 1369129474381430800) (lf 134703328296968) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1126020317460381850) (lf 5534689831825006821388) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3342663)) (node (node (lf 954862087049461892) (lf 981896881033134132) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16711622837) (lf 134701985955872) (lf 16711622837) (lf 16711622837)) (node (lf 16712016101) (lf 891794095449096212) (lf 16712016101) (lf 16712016101)) (lf 119855827861528)) (node (node (lf 4228112411) (lf 105557948629050) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 134703329247300) (lf 14161633475) (lf 14161633475)) (node (lf 17114783975) (lf 8781541981979301953572) (lf 17114783975) (lf 17114783975)) (lf 125358956437594))) (node (node (node (lf 13221601413) (lf 17046683672) (lf 13221601413) (lf 13221601413)) (node (lf 127555698294950) (lf 9371909876321398472788) (lf 127555698294950) (lf 127555698294950)) (node (lf 1728595) (lf 91262015504392) (lf 1728595) (lf 1728595)) (lf 3244321)) (node (node (lf 7600842271574581133446) (lf 100067101327414) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 137998104789004) (lf 12282388643) (lf 12282388643)) (node (lf 15504007363) (lf 7010456379322219577356) (lf 15504007363) (lf 15504007363)) (lf 3408215)) (node (node (lf 963870386419851398) (lf 15302295604) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35738356244535) (lf 1130507971080994852) (lf 35738356244535) (lf 35738356244535)) (node (lf 909417) (lf 792716003158392854) (lf 909417) (lf 909417)) (lf 963856091224653852)) (node (node (lf 2617548835) (lf 981901273039798330) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 1103490773510832196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2056381) (lf 1044936280431722544) (lf 2056381) (lf 2056381)) (lf 963856087935844376))) (node (node (node (lf 79791760533807327459983364) (lf 9371756723147742019612) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390243469) (lf 15302606938) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 792724797103849480) (lf 1744981) (lf 1744981)) (lf 3178801)) (node (node (lf 1812111379) (lf 981901278542774356) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424645268) (lf 1103490770289606676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 56631493189671) (lf 8559964871516177481748) (lf 56631493189671) (lf 56631493189671)) (lf 3375481)) (node (node (lf 85232590957989897410068490) (lf 7896071254737473241142) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1144019871287656606) (lf 1103490771497566246) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2023669) (lf 7305658335394219212826) (lf 2023669) (lf 2023669)) (lf 981883683873701940)) (node (node (lf 1315079680977813508) (lf 17046683706) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1035941177349128326) (lf 134706147213392) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 3252619) (lf 8781695118660283990078) (lf 3252619) (lf 3252619)) (lf 864790088797028376)))) (node (node (node (node (lf 1106053) (lf 981890277923356696) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 126456722931776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12175256455500754599946) (lf 891794094777597960) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3326221)) (node (node (lf 112710479093893) (lf 105563585773596) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702695) (lf 16441933832) (lf 11879702695) (lf 11879702695)) (node (lf 14430134471) (lf 127555697704968) (lf 14430134471) (lf 14430134471)) (lf 3350935)) (node (node (lf 46732801187861) (lf 12080070708) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 1130493676758532122) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8781695141208057757862) (lf 828755799856988180) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 85771235328024)) (node (node (lf 103914386186381) (lf 9371909859828724056118) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033730115) (lf 1103489672657010736) (lf 5033730115) (lf 5033730115)) (node (lf 8121147495) (lf 130854232637472) (lf 8121147495) (lf 8121147495)) (lf 1116998269764829248))) (node (node (node (lf 872488965) (lf 14227767320) (lf 872488965) (lf 872488965)) (node (lf 15637733541) (lf 1144050653250650184) (lf 15637733541) (lf 15637733541)) (node (lf 7449747535) (lf 82468740972552) (lf 7449747535) (lf 7449747535)) (lf 3162395)) (node (node (lf 1302673) (lf 8043744272225569259548) (lf 1302673) (lf 1302673)) (node (lf 11879686289) (lf 134703730999304) (lf 11879686289) (lf 11879686289)) (node (lf 1794207) (lf 6124985642184786214924) (lf 1794207) (lf 1794207)) (lf 3195211)) (node (node (lf 30238247673875) (lf 8043735278220454035508) (lf 30238247673875) (lf 30238247673875)) (node (lf 1414164371814629418) (lf 138001460477984) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7449927727) (lf 8781695095570539806740) (lf 7449927727) (lf 7449927727)) (lf 136348502523928)) (node (node (lf 1302683) (lf 1035933474257109050) (lf 1302683) (lf 1302683)) (node (lf 1459205866317692932) (lf 16845832272) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16577650871) (lf 882806693175001126) (lf 16577650871) (lf 16577650871)) (lf 15435874315))) (node (node (node (lf 882795696851353733) (lf 981879287236476956) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1342097980609806346) (lf 9371927890719907987540) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 5839151171) (lf 107756703186952) (lf 5839151171) (lf 5839151171)) (lf 3195173)) (node (node (lf 3288473613) (lf 1116992774689718326) (lf 3288473613) (lf 3288473613)) (node (lf 169328347856932) (lf 1103478675124649996) (lf 169328347856932) (lf 169328347856932)) (node (lf 125909316706469) (lf 855760899175350284) (lf 125909316706469) (lf 125909316706469)) (lf 3440987)) (node (node (lf 18143619768329) (lf 139650057355316) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823350956063) (lf 1130514568150859812) (lf 69823350956063) (lf 69823350956063)) (node (lf 7449944113) (lf 1044936278686892054) (lf 7449944113) (lf 7449944113)) (lf 1144000076319801372)) (node (node (lf 6644097059) (lf 125358687567930) (lf 6644097059) (lf 6644097059)) (node (lf 56629748359235) (lf 1103509465208782916) (lf 56629748359235) (lf 56629748359235)) (node (lf 210015244697710) (lf 882809992917844030) (lf 210015244697710) (lf 210015244697710)) (lf 10469212184))) (node (node (node (lf 106507) (lf 7822239228152575868956) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 139652607492186) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916741) (lf 891803990382395400) (lf 14295916741) (lf 14295916741)) (lf 3375413)) (node (node (lf 3422740499) (lf 14631141466) (lf 3422740499) (lf 3422740499)) (node (lf 34638307581975) (lf 1130493676490096662) (lf 34638307581975) (lf 34638307581975)) (node (lf 131407277777123) (lf 828747003763834900) (lf 131407277777123) (lf 131407277777123)) (lf 3473785)) (node (node (lf 8043492070650799079562) (lf 105565330604086) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581121) (lf 137999850012710) (lf 1581121) (lf 1581121)) (node (lf 2056439) (lf 1044936278955327514) (lf 2056439) (lf 2056439)) (lf 981884783385329718)) (node (node (lf 160532187619332) (lf 12885491776) (lf 160532187619332) (lf 160532187619332)) (node (lf 44535120453701) (lf 675616911396012040) (lf 44535120453701) (lf 44535120453701)) (node (lf 3326211) (lf 1044942872669454404) (lf 3326211) (lf 3326211)) (lf 125356405587992)))) (node (node (node (node (lf 1597573) (lf 116553870278680) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 139650862661696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 927853687049044106) (lf 1071938082556772360) (lf 927853687049044106) (lf 927853687049044106)) (lf 3260687)) (node (node (lf 7526974222789667537028) (lf 963856087936204828) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226795) (lf 134701314785288) (lf 12819226795) (lf 12819226795)) (node (lf 2040021) (lf 107757508788232) (lf 2040021) (lf 2040021)) (lf 3522881)) (node (node (lf 117110136283283) (lf 8043645206227906461748) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 138001058578458) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1908841) (lf 101165002522644) (lf 1908841) (lf 1908841)) (lf 9060171800)) (node (node (lf 103364630364300) (lf 15302311990) (lf 103364630364300) (lf 103364630364300)) (node (lf 6644359235) (lf 134701986218032) (lf 6644359235) (lf 6644359235)) (node (lf 8523800663) (lf 1044943972181000224) (lf 8523800663) (lf 8523800663)) (lf 136348770959432))) (node (node (node (lf 1409392645) (lf 14630469656) (lf 1409392645) (lf 1409392645)) (node (lf 12416589989) (lf 14631403610) (lf 12416589989) (lf 12416589989)) (node (lf 13893198023) (lf 747682203089190920) (lf 13893198023) (lf 13893198023)) (lf 3293467)) (node (node (lf 1433739) (lf 9150566931048665137180) (lf 1433739) (lf 1433739)) (node (lf 3691421747) (lf 134705744510984) (lf 3691421747) (lf 3691421747)) (node (lf 2089119) (lf 7010429357724455305228) (lf 2089119) (lf 2089119)) (lf 3244369)) (node (node (lf 47832447000599) (lf 9150539922645040398388) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559221) (lf 16844980256) (lf 12953559221) (lf 12953559221)) (node (lf 140203773452495) (lf 82468741054486) (lf 140203773452495) (lf 140203773452495)) (lf 810733703893778460)) (node (node (lf 18144022470681) (lf 116553870278714) (lf 18144022470681) (lf 18144022470681)) (node (lf 125908377247941) (lf 138004682702958) (lf 125908377247941) (lf 125908377247941)) (node (lf 25233924214) (lf 1044936279760633894) (lf 25233924214) (lf 25233924214)) (lf 16643981323))) (node (node (node (lf 319495) (lf 810733698726395932) (lf 319495) (lf 319495)) (node (lf 95669055742090) (lf 1026940576169934934) (lf 95669055742090) (lf 95669055742090)) (node (lf 14295916739) (lf 127550328406024) (lf 14295916739) (lf 14295916739)) (lf 3211559)) (node (node (lf 5435957257) (lf 139649520484410) (lf 5435957257) (lf 5435957257)) (node (lf 99517816152213) (lf 1130514566540247052) (lf 99517816152213) (lf 99517816152213)) (node (lf 1099004218327990436) (lf 828753600296828940) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457383)) (node (node (lf 1261025489527668744) (lf 981884780365168694) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 96114251527134608588390430) (lf 1130496976098770982) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7047094321) (lf 891795194960723990) (lf 7047094321) (lf 7047094321)) (lf 117659287601163)) (node (node (lf 15235063971) (lf 14630469690) (lf 15235063971) (lf 15235063971)) (node (lf 56630687883331) (lf 138001997496390) (lf 56630687883331) (lf 56630687883331)) (node (lf 17114783935) (lf 107764488208452) (lf 17114783935) (lf 17114783935)) (lf 116559775957016))) (node (node (node (lf 1155211) (lf 100066027552796) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 16644866168) (lf 1433647) (lf 1433647)) (node (lf 1098995421161226388) (lf 882798990016725000) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3522869)) (node (node (lf 12013707411) (lf 139653278957694) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091763) (lf 1130500273559961622) (lf 105015777091763) (lf 105015777091763)) (node (lf 131407277777063) (lf 693635711844433940) (lf 131407277777063) (lf 131407277777063)) (lf 3219847)) (node (node (lf 1286173) (lf 1144014369366540342) (lf 1286173) (lf 1286173)) (node (lf 175926222913568) (lf 1130500274902138922) (lf 175926222913568) (lf 175926222913568)) (node (lf 2056419) (lf 8560181047596826542106) (lf 2056419) (lf 2056419)) (lf 1116992772206690358)) (node (node (lf 125905692565667) (lf 13691781184) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 792710503452475400) (lf 44535120453641) (lf 44535120453641)) (lf 3383707) (lf 1144013269854748696))))) (node (node (node (node (node (lf 548869) (lf 1144014369366392856) (lf 548869) (lf 548869)) (node (lf 12148056197) (lf 1026938375670251584) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874249) (lf 81366008102920) (lf 57729796874249) (lf 57729796874249)) (lf 3293449)) (node (node (lf 9887580933094851559428) (lf 125354795024412) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3154468903) (lf 134699569741832) (lf 3154468903) (lf 3154468903)) (node (lf 1540295949585891350) (lf 891809487940616200) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3391803)) (node (node (lf 12013756563) (lf 1144050656337707128) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 1130512368188047382) (lf 101717107859607) (lf 101717107859607)) (node (lf 127008828350631) (lf 891794094777696276) (lf 127008828350631) (lf 127008828350631)) (lf 3441023)) (node (node (lf 10477894764999764770828) (lf 1026937275487518774) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 869299194305118384) (lf 138000118448170) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9224480056518695862450) (lf 91264834125856) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 119852807700491))) (node (node (node (lf 1335435) (lf 1671192) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 14630469704) (lf 15503515811) (lf 15503515811)) (node (lf 13758972100) (lf 765694402843820040) (lf 13758972100) (lf 13758972100)) (lf 3162391)) (node (node (lf 253963) (lf 13691486236) (lf 253963) (lf 253963)) (node (lf 8781505959783715651750) (lf 16443179016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1558295504352788506) (lf 1071965570347876360) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227975)) (node (node (lf 810733704834072708) (lf 1035926877187407924) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16711622839) (lf 1130534358689366042) (lf 16711622839) (lf 16711622839)) (node (lf 136904835916005) (lf 8781505944386189901844) (lf 136904835916005) (lf 136904835916005)) (lf 116553869885451)) (node (node (lf 2214846487) (lf 136351656640566) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 1130534360165761072) (lf 13624729795) (lf 13624729795)) (node (lf 16712130791) (lf 101166076264484) (lf 16712130791) (lf 16712130791)) (lf 1035945571099918422))) (node (node (node (lf 4630814725) (lf 139653278580760) (lf 4630814725) (lf 4630814725)) (node (lf 1044936280432230564) (lf 16644669560) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1958095) (lf 891797393312530440) (lf 1958095) (lf 1958095)) (lf 3522845)) (node (node (lf 1433759) (lf 954862088592457780) (lf 1433759) (lf 1433759)) (node (lf 12282405043) (lf 1130484879725854732) (lf 12282405043) (lf 12282405043)) (node (lf 15504023779) (lf 8559955859918876213260) (lf 15504023779) (lf 15504023779)) (lf 3490133)) (node (node (lf 819742003734659206) (lf 119858847760436) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12684992669) (lf 1103478676735262756) (lf 12684992669) (lf 12684992669)) (node (lf 139654017433774) (lf 7305658333195195957270) (lf 139654017433774) (lf 139654017433774)) (lf 954848891969896476)) (node (node (lf 10625612834976808763408) (lf 139646433034298) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 954875284410613892) (lf 1103509464806129726) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1121531563521933496) (lf 8781541983078813581350) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 85765799510040))) (node (node (node (lf 40133852209157) (lf 8486313007608072929308) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390292621) (lf 136353804124246) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 891802890870751240) (lf 14698569923) (lf 14698569923)) (lf 3162411)) (node (node (lf 11812348044) (lf 136350985551944) (lf 11812348044) (lf 11812348044)) (node (lf 9002857885867424759956) (lf 1103478675661520916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 57731273252903) (lf 7010438369321756573716) (lf 57731273252903) (lf 57731273252903)) (lf 3391859)) (node (node (lf 85231410240267290920763402) (lf 1144014369366425654) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551833759) (lf 1130507971215212582) (lf 140200551833759) (lf 140200551833759)) (node (lf 811059) (lf 891797393312579610) (lf 811059) (lf 811059)) (lf 954862082686615563)) (node (node (lf 15235113123) (lf 15435874362) (lf 15235113123) (lf 15235113123)) (node (lf 127008023044291) (lf 1130534361910591562) (lf 127008023044291) (lf 127008023044291)) (node (lf 3195139) (lf 111063023091786) (lf 3195139) (lf 3195139)) (lf 139649520484376)))) (node (node (node (node (lf 548883) (lf 136347495383064) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 9150566950839874437184) (lf 125906229502117) (lf 125906229502117)) (node (lf 12175256455500754599946) (lf 101165002031112) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3244301)) (node (node (lf 95118293082253) (lf 7822284264148849655836) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 134700240912392) (lf 7449468967) (lf 7449468967)) (node (lf 2023639) (lf 107764488110088) (lf 2023639) (lf 2023639)) (lf 3244351)) (node (node (lf 29139004497941) (lf 864790088797077556) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505322663) (lf 1103509462121775126) (lf 135802505322663) (lf 135802505322663)) (node (lf 135805189808295) (lf 738671708118220820) (lf 135805189808295) (lf 135805189808295)) (lf 117656804573195)) (node (node (lf 1279039888305586188) (lf 8043744286519220420662) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115490054320) (lf 134702523875376) (lf 106115490054320) (lf 106115490054320)) (node (lf 2007221) (lf 108863999754272) (lf 2007221) (lf 2007221)) (lf 105562444988480))) (node (node (node (lf 1597603) (lf 981901273039798296) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 15435874376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 882787994900283400) (lf 1695823) (lf 1695823)) (lf 3408153)) (node (node (lf 81605370723245044590002182) (lf 116558702215196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 138001863180296) (lf 11879702701) (lf 11879702701)) (node (lf 1794263) (lf 5682263784414951669772) (lf 1794263) (lf 1794263)) (lf 3457353)) (node (node (lf 7822230220957683957892) (lf 125358017249332) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711688377) (lf 138000520839200) (lf 16711688377) (lf 16711688377)) (node (lf 136355080093924) (lf 8560181044298291658772) (lf 136355080093924) (lf 136355080093924)) (lf 15301926936)) (node (node (lf 4228112407) (lf 954868679756480570) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 134703463465030) (lf 15235375299) (lf 15235375299)) (node (lf 17114783927) (lf 828755801064947750) (lf 17114783927) (lf 17114783927)) (lf 1144034161180262490))) (node (node (node (lf 11074183301) (lf 1144050653250650136) (lf 11074183301) (lf 11074183301)) (node (lf 127555698294948) (lf 1026940576035717204) (lf 127555698294948) (lf 127555698294948)) (node (lf 5839167571) (lf 96760244731912) (lf 5839167571) (lf 5839167571)) (lf 3277089)) (node (node (lf 1187857) (lf 954863188104085558) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 1130493675819008012) (lf 12282388627) (lf 12282388627)) (node (lf 15504007331) (lf 7305604284502109274124) (lf 15504007331) (lf 15504007331)) (lf 3490135)) (node (node (lf 7896026205551422750854) (lf 1144039661758300212) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823350956091) (lf 1103489671851704356) (lf 69823350956091) (lf 69823350956091)) (node (lf 909393) (lf 855785094336987158) (lf 909393) (lf 909393)) (lf 981870486713761803)) (node (node (lf 2885984291) (lf 1035944469373550650) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276964839556) (lf 1130512371275055172) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2007229) (lf 8781505959779352690736) (lf 2007229) (lf 2007229)) (lf 981870486713761816))) (node (node (node (lf 9740205138888510980100) (lf 819740897981153308) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915728511117) (lf 1117018066544164954) (lf 103915728511117) (lf 103915728511117)) (node (lf 186922681647172) (lf 101166210138120) (lf 186922681647172) (lf 186922681647172)) (lf 3211569)) (node (node (lf 3422724115) (lf 14228488276) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 1130534358286712852) (lf 1499191) (lf 1499191)) (node (lf 61029808136231) (lf 693635708623208468) (lf 61029808136231) (lf 61029808136231)) (lf 3408249)) (node (node (lf 87421711769747) (lf 8043645207327418089526) (lf 87421711769747) (lf 87421711769747)) (node (lf 1144019871287591070) (lf 1130512369261789222) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 2056437) (lf 7305703371390492999706) (lf 2056437) (lf 2056437)) (lf 981883680853491723)) (node (node (lf 160532187619362) (lf 1144050653250650170) (lf 160532187619362) (lf 160532187619362)) (node (lf 1035945575395639430) (lf 138004682096720) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 3285391) (lf 891820483728162884) (lf 3285391) (lf 3285391)) (lf 98960878764056)))) (node (node (node (node (lf 1138821) (lf 12885426200) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 9150620994035402981440) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 909808493555515400) (lf 113813212455107) (lf 113813212455107)) (lf 3162383)) (node (node (lf 112711552835717) (lf 9150449837458353291292) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 16844587016) (lf 12819243183) (lf 12819243183)) (node (lf 14430036119) (lf 130854232637448) (lf 14430036119) (lf 14430036119)) (lf 3375425)) (node (node (lf 83418980732527781374738436) (lf 1116991671687921716) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925142) (lf 1130494776270176282) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076843046387410583718) (lf 855785094202769428) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 11542921227)) (node (node (lf 103914386137229) (lf 1026940574022451254) (lf 103914386137229) (lf 103914386137229)) (node (lf 5570601027) (lf 1103490772168654896) (lf 5570601027) (lf 5570601027)) (node (lf 8121147479) (lf 891820483057057824) (lf 8121147479) (lf 8121147479)) (lf 1144019867529101376))) (node (node (node (lf 1409359877) (lf 1117009263874179096) (lf 1409359877) (lf 1409359877)) (node (lf 12416589991) (lf 14228750420) (lf 12416589991) (lf 12416589991)) (node (lf 5302214727) (lf 1044917583901540360) (lf 5302214727) (lf 5302214727)) (lf 3195163)) (node (node (lf 1433745) (lf 117658213859356) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 138002265882632) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761487) (lf 6272559594774731063308) (lf 1761487) (lf 1761487)) (lf 3342667)) (node (node (lf 47830433718291) (lf 1026937275353301044) (lf 47830433718291) (lf 47830433718291)) (node (lf 1414164371814629402) (lf 138001997414432) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8523735119) (lf 7305604289999667413014) (lf 8523735119) (lf 8523735119)) (lf 139647037456408)) (node (node (lf 12819095703) (lf 12885426234) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 134705745166440) (lf 117111747289283) (lf 117111747289283)) (node (lf 2039929) (lf 891813892429758502) (lf 2039929) (lf 2039929)) (lf 15436177510))) (node (node (node (lf 1105927) (lf 11544002588) (lf 1105927) (lf 1105927)) (node (lf 1342104577880973322) (lf 15302557780) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 5839151123) (lf 108856349032456) (lf 5839151123) (lf 5839151123)) (lf 3227941)) (node (node (lf 5435957261) (lf 1144014372453990454) (lf 5435957261) (lf 5435957261)) (node (lf 169328347856916) (lf 1130500272888872972) (lf 169328347856916) (lf 169328347856916)) (node (lf 128108474179749) (lf 891789696731185164) (lf 128108474179749) (lf 128108474179749)) (lf 3318163)) (node (node (lf 18143619751945) (lf 100060390441014) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576148527) (lf 134701180911652) (lf 34638576148527) (lf 34638576148527)) (node (lf 7449747505) (lf 1071957876451164182) (lf 7449747505) (lf 7449747505)) (lf 98967589650443)) (node (node (lf 11208532131) (lf 1144031961552699450) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 1130534361507938372) (lf 47834058006599) (lf 47834058006599)) (node (lf 1720444884563640382) (lf 104465953325118) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1116978477548142616))) (node (node (node (lf 221195) (lf 7896026204447548293148) (lf 221195) (lf 221195)) (node (lf 846773498580123788) (lf 9372063002007264231514) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14295916693) (lf 91264834125832) (lf 14295916693) (lf 14295916693)) (lf 3391797)) (node (node (lf 5570224147) (lf 1117012565899018330) (lf 5570224147) (lf 5570224147)) (node (lf 65425170161687) (lf 1130494776001740822) (lf 65425170161687) (lf 65425170161687)) (node (lf 128108608643239) (lf 7010456383720266088468) (lf 128108608643239) (lf 128108608643239)) (lf 3506553)) (node (node (lf 981871590655615114) (lf 9150449851752004452406) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 35738356162593) (lf 1103509463195516966) (lf 35738356162593) (lf 35738356162593)) (node (lf 2023651) (lf 7305793443383040573466) (lf 2023651) (lf 2023651)) (lf 1035927978913873974)) (node (node (lf 11611185315) (lf 1116998268757803072) (lf 11611185315) (lf 11611185315)) (node (lf 57729259987013) (lf 693631310173929480) (lf 57729259987013) (lf 57729259987013)) (node (lf 3449251) (lf 1044943972181082182) (lf 3449251) (lf 3449251)) (lf 1035926877187244056)))) (node (node (node (node (lf 1204359) (lf 589848) (lf 1204359) (lf 1204359)) (node (lf 10847144912192639614982) (lf 9372062987713613070400) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 981897982156300426) (lf 693636807732150280) (lf 981897982156300426) (lf 981897982156300426)) (lf 3293455)) (node (node (lf 7527046280383705464964) (lf 981870486714122268) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452267) (lf 137999849668616) (lf 16040452267) (lf 16040452267)) (node (lf 16644751572) (lf 1044942872669356040) (lf 16644751572) (lf 16644751572)) (lf 3547567)) (node (node (lf 99516339626117) (lf 105565196386356) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288719541) (lf 1130507970409906202) (lf 106115288719541) (lf 106115288719541)) (node (lf 8121032807) (lf 1044936278552674324) (lf 8121032807) (lf 8121032807)) (lf 9060286488)) (node (node (lf 846763051944411276) (lf 1144039661892517942) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13356277955) (lf 138000521101360) (lf 13356277955) (lf 13356277955)) (node (lf 8523800631) (lf 1071965570347876384) (lf 8523800631) (lf 8523800631)) (lf 963886874261880843))) (node (node (node (lf 2483134469) (lf 1117012562409111576) (lf 2483134469) (lf 2483134469)) (node (lf 15637815461) (lf 1117012568046501978) (lf 15637815461) (lf 15637815461)) (node (lf 1695947) (lf 792718200033984520) (lf 1695947) (lf 1695947)) (lf 3375389)) (node (node (lf 1695883) (lf 15302098972) (lf 1695883) (lf 1695883)) (node (lf 3959857203) (lf 138004279394312) (lf 3959857203) (lf 3959857203)) (node (lf 17114521807) (lf 7231790286609372577804) (lf 17114521807) (lf 17114521807)) (lf 3342673)) (node (node (lf 84022336846697872777953286) (lf 9371900851529957670964) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559213) (lf 134705744511008) (lf 12953559213) (lf 12953559213)) (node (lf 140203773452463) (lf 1044917583901622294) (lf 140203773452463) (lf 140203773452463)) (lf 810733698323546123)) (node (node (lf 35736342732825) (lf 119852807815226) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747289221) (lf 1130511271360757822) (lf 117111747289221) (lf 117111747289221)) (node (lf 25233924200) (lf 1071957877524906022) (lf 25233924200) (lf 25233924200)) (lf 16644137080))) (node (node (node (lf 581639) (lf 7084360458003596869660) (lf 581639) (lf 581639)) (node (lf 94569476931722) (lf 119861129461846) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916691) (lf 130849265942536) (lf 14295916691) (lf 14295916691)) (lf 3227943)) (node (node (lf 3288604689) (lf 125357211877440) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447589) (lf 134699570298892) (lf 103916265447589) (lf 103916265447589)) (node (lf 1099005867796758692) (lf 101164465651724) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3506535)) (node (node (lf 1269787) (lf 125356539854902) (lf 1269787) (lf 1269787)) (node (lf 96114251522628260181950494) (lf 1103478676869480486) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 974947) (lf 8560181045397803286550) (lf 974947) (lf 974947)) (lf 1409163)) (node (node (lf 11476983971) (lf 1117012562409111610) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 1103509465343000646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114718399) (lf 1044942878038360132) (lf 17114718399) (lf 17114718399)) (lf 119858310889496))) (node (node (node (lf 1269899) (lf 9371765730346996776988) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 17047519358) (lf 3288719403) (lf 3288719403)) (node (lf 1761367) (lf 891806189405683720) (lf 1761367) (lf 1761367)) (lf 3359031)) (node (node (lf 14161191059) (lf 15436447846) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 134702523662358) (lf 101717107957927) (lf 101717107957927)) (node (lf 135805324288199) (lf 747678904554356756) (lf 135805324288199) (lf 135805324288199)) (lf 3416479)) (node (node (lf 18143888236565) (lf 981896881167351862) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691421881) (lf 138001058709546) (lf 106115691421881) (lf 106115691421881)) (node (lf 2056371) (lf 891802890870751264) (lf 2056371) (lf 2056371)) (lf 1144014369970962486)) (node (node (lf 125906229436579) (lf 116561118134336) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259986953) (lf 76971182751752) (lf 57729259986953) (lf 57729259986953)) (lf 3178761) (lf 100059450884120))))))
set_option maxRecDepth 524288 in
private def p24062 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3adc147805d0cbe17b430d8e71015d1cee7398b6106da3a647618b7d03a201f475e8eb7051e01742e585c90afe15f42ba836f06e60c8c1778e650e760c6410d80cd1d6a197c58d85ed0c3602bc221851b173213bc4f3816514e13b0e03e85c9053a0974134836f06e60c8c1224ebd80ee01e458d8b7d1c7a0a7401582609d773adc147805d0b9202bc30d85ed0cbe3ae4177837317220a745be81d1043a13945d18eb184823ac275cc05d043639d40e58b7d053a0982759c07d1ce13a661b68eb71ce62d84147805d0b923a6456b85ef00ea2df47598eb91d7a3aec0578373017a39c659781a5034e2c6c7388afc9d83172c2e48ebf892e130a75ec1d100ea0a3c30c85e98bd219a412a4eb99d722b5a759ce731d660db275dc075034602bc75cc0d3165d3ace7598b9e9d6f172c21c843b1736389c5cc4eb396c23a642f78b7d03a20a3c02e82ef0436197c2f6861b15ae01d406b8435015e068c7598eb5163606945974eb580fe39c2759cafd034e2cba758cb2f16922a947368afc9d5f03cc7524ead80d6000c09f466f8dfa19ba752cea5015d3aae37586289d5318a4753c6eb0c353a9630e81dd027d3a8e2ab8aba9d17001c1f04e8580ee01e458c4e73854217342e481bb1ce539e637d86269cdb016c01c80d902aa397e0358aef815e39b42ff463b8dc218ea39dc5cd0b9202d472f436d8b9a0db439d807d15de0adc1508e7904e63a060ef82609cf30adc5de8e778b920e0c180c30106d50ade73c8aef16b62dec0e6805d0e7601f415b836d0b9239dc5d3829704ce2e3403c82871d0206ec1b9836f05de0e0c10d865f0dd6399430d80cd085e02ba740ce85168139de5778b5b16f6073439d807d06da17341548273053a09840158e8f164e01dc7458e811ced3a2e14e873b00fa098401082b7085e06ec0664e77850201742e480af1cde186c1ba85ed06d6197c177821a95df06ec39d836d04da17342e48aef054239ce1b9836f06020e3a577cb410e760db41368ba7158609a45c68b7b00ba09fc03c85c91cee39cc1b5837515de2fba73dce7b0cb539ce39d836d04da2e9c1348b8d03a209fc1778e8b1ce53a8637d865a9d3f1bf431b473b86da3a6414b85c90e763a760dd836e8e770db439d8e998b9a09dc13d8081053a3a6a15bc36d0b9a172405880b5016e0dbc15b8e9904ee09ec74dc1d904c13a661b680b50b9202dc1b782b7174e0dd473180b9016217342e58093083e2fbc5a0838f15862f9c73b830100b201ec5bd828115dd1a8e37d86a29d2f1bf430c4e958c92070a749c0af1cda1922748c07f02ed39962bf857500c2018c18c8e649d1f06cc71e4e8d81f2051a745c05d0436196c2f285ff01b639dc7458155000601aa745c05d02aa04fc10d8e898c561b843304e87827e01ac741c6271cf71bec2ff4e5d8c96188e37e862286db17bc1b68b8c8e770e0c5de45ef810239ea1b6c36d06ea39740dd8e790bde01e41ba80610b920dcc177830d16f601740e882870436196c32f85e50bda19b430d873b174e3a0c156473b9cf20ae45a0873b019a10bc0578e8581c22fba39dcb410b9a01f403f8ae3033a2c9c0c0873a9d072e9c740c0db15850db61b68e5d837639e42e585c916223a0c1b780cb053a130c5c6847f1d0203a40798e5c9d0706ec73c83751d0617be05b80bd04fa0a5c2f78ba69d0706ec2e48e829c37020c70d4e8386e60c8c5de4e8180b617241b5836f05de09f4150814516f618b40e8821b1cff17cc3314e7d8cc602bc2f9861e86db17241b6836a9ce3172c7384e7b853a097273ccb411cef068c2e581a5034e2c9c588807f1ce139d60e8821a9ce70db45884e71820205ea2f7c5ef168139be15680af0cda39b637d861695df172c07182ad0cda179430b80af086210cc73345ef8b96037c15686730bde193c0e2817d15de05dc5934e6b83760dca577c17d02fe06045778ae31cd3012404d4e6797c2389c5f34e658b92030406183729cc7172405a80b706e5398623d812c9cbf0e3c1b74e059c0a16e272ecb271c7b172c704c07f02f51a0e2c98e0886db0c0c5de436b86da031c1b545fb8bf61a0a0f1ce3d0d0907860f081e30b0d17e623886c70b7a17e437b4e5b8b2639442fec5fd0e01396619b85690949395e2ca85230b7139560b181889ca71b1c15f85f90cf60b5a728c5930bb1393e16b8e4d8dde19de37f86768bfb17f437685bc9c97113c2384e49868a1742723c5a107b61212722c10b05ad390e2b482d69c83164c2de4e3f83b600c234bc5fd0d2d1b1636284708cff167c2ec46798e0619fa2fbc67906f617dc34d4e3d8e0619d271dc2bd05ad38e609e82fa8c87190c362c6f30d8938de2e485a50bc118c62fc86308da31c0c3684e358d821b2e38186ca9c67190c718c6f30cf138be1a085d09c5b0a6c12d4e2b877a109a26cc58b09b138a614e825a892b125c24a810885bb0b7407e81269c4f020c21e83a70845389607c81269c471724710c33f0ba1387e35481dd8dc218aa0edc1db03ba161a70ec065087a0faa70dc43f0845386622380cc9c2f17244f64e1587be112c35186fb0d71384e14c85489c2301941cf83ec9c1f084c0ff80309c1b0d1c2e84e0b853e0972704c5bb1c0f175c702c6ed1c071c0c3804e018b2e16f26ffc5990b7937f622e845f00610cd6162834d066937ee0ef829b045d) (q (ReplayFast.packedGroup 6 0x18640574f2196fa0ccc5c943018b920c021bec0811d25098e75a837c84bf0204131825e9e3f0ccc0b34f179dd2183a787c0f3027d3c2619982529de70a5c1b74edd80f2094a76dc34f06f13b4e14982608d0f1bfc3434ec780b203640d381c1027e3af6755864c84db1b5c309404b80fa0394136804a9d6b1b0c34d4e9383be0a6c1304e8197921fe449d811110d12f265e4810f022622ba5e4c835022a1f52592c6d70be12c7674981c48e1311442fc46f18b2616ea369c6ff0da51b0e37986f08d2f187c05745ef8d9e1b6438445e98dfe1b0a153c15105ad05ee15f82d682ef17bc34b8217036a3ad42f48b03166a069c02d8b93164a17342e5817b02ee00ac01680fb03422c745c082a71df22f2c5e4842f0872108c5e14bc984fe01e406f80af0c322eac2aa86fd179219a411d825503a22d9a153cb93170209fc2e480cb054e0a8c5b38f191d790a9e5c98bcb054e385e5d5855504762f2258eceb51606069c2e58f0f04c209a404c80cb04fa0a7c5a6841f17962f0c03d84391cda2aaa342c261170117a675a85cd0d0a14ec59285cd0afe15d418e831704523a04119832304e617a2342cb250b9a15fc2ba83750bd22e4418e831704523a0434242178d2e2c7c10b8b1d17230dd47908f1f1c2d2c762e685ef0d2e2c7c10b853b87162e4210bc217018e17bc58d8697163e0a0c2bf857505de08a458b8315063a0174191853b053e2c9c58981a906ee037c3c98e6f08763b1a2f4c5c911b624141a788e08a77017458c8e850bd1085e34b85ef0a76085c58b453b963e2c942e685c91d0214ec58e88db120a0d3c4708323070d2c762e68b1c8a772c7c2e6853b163b09cc1198b1c97233c844db453b8b923c8c46d42178bde1a5c2e68217071614ea592c5cd010201f413b875e8a772c4c34b8b1700ba17bc58d8b1f050617240d4837701be26dc3c98a1d055a39bc1ac8671085e1bac32f82211dfa14ec59346978bde2e447818b1a8d0b08cc13945ef8afe15d42e486851e161a5c2b78eb51e2206cc76e836f06320acc11685431e1223fa2b7c6850b9215bc1b58383163915be34b86851e1615bc2ba8ed305660e0c2f78b191db608e411685c7164a23fc28f89029db7172458b82871d7a13842998543056d3b4e3428f0b1db51a5e3428f0b0ade15fc2be85750b922414159836b06de06dc7928ed306311a16779856f0afe15f42ba85c90d0a2c7c78b82b31e421a5c1a78f25062a3b4e11882391da53c962b7857d0b9208f41218ed389b629fa34bcef30d0a2c7c78b82b31e420abc2bf85751da608b434b83149da717242a18ed3164d3c5e3428b1f1de615bc2bf857d0aea1724482834f06b223844698323062a08c411c84db11f11a16779857f0aea172475a8f17046e0c743428f2105663c8e482835911a53c862e48f21069a0d6450e4f218b9226a41a789748d0b15f42b78f17047a090c26d8eb50afe15d411b831d0d2e267477982a9058a1a1419b46978afa15bc11e824309b63c6c508468586f21a5c3424f1b856623e278bceb51de615fc2ba85c9062e3c5c15989051e36234a78bc57f0aea0c5c77985c91e2e25d450e8f1b86b22eaa78bc57f0aea0c5c77985c917560d3c1a689a89de715fc2ba8e1711b60acc15789b71de63c8475a8f17062e3c6a78bc56f0afa3c5a790c56f0afa2c7478bc23d0486136c4f14ef38b920dbc0d98b1d16263c2c7798f1710193c7e1a889629e3b393416a4f1b92c60d445d54f1989c2150278bcaf102aa2a4a77ac1b706312e4678581b31dea3b745c84f15857e0b52789cbc308722f2a787c07f1e1d3c462e48f0b03660dca787c25f04ba00ac0638e3c9e1b19f434f86f90b793ad60d88eb49e170a9414b873a9e1314cc1b64ef583663ad42bf85750b920aa439d82a51dba0dcc77a83189e0f0b141ac83368e031c0c3808e509e0b03cc7704f0385523c0639d8eff854a3be277ec5c90a8d3bee13f828116b93be62e48ef7888e151a77ac22d0a853bce2e481b706060dca747c0fb1d1d39a605a80bb1cd13b762e48edc83c70afc0f14ecd9d9a2bc40d28af29de3172c5c28e2717053bbe01a80889ddb1bac32f4eeb8c9a3ba637586029dcf172c55b8e2715653b2e02e8eca9dcb172c21c843b1dc72dc47138b6e9dc3016c0578ea90289078e16a81e3066d3b7e38186849dbb0dbc19183728bd307442f44edb8b923a7276cc0c906e53b5e2e58e2717b93b5606f80db152d17a62f48e749da7172450a853314393b4672685ba9d9f11fc2614ecd834e06ac5894ecb806e01aa727ce4f0b753b265b884ef17b1183637e860c9d8f3b04590473b86da154439d4ec59d822f72025c04b01353af603c805d1d793b0e37e86689d4f3a9c32f4ba380ba2e8a760c4431d813af60e88ba30bd317a432e4e8b8c2e1bec30545f3887210ec5ec45e58cb6198c2f285f30bfe1aac7454ebb8c3602ba2f6c0af0c2e186c2f285ed0bfe1a9c745ce8b00dd3ace37586a69d6309a412e4e9980ba017c5b74e71843a39960e582609747074410e473b8e762a9406c8b2e8e773a6403e836d1d6e39cc5b0828f00ba1cec06381a3036e06cc58d8077015e186c2f6865f17223ac45d184e5043a072c0e8826116f91cee74c807d1ce62d841b68ebd1d862df439d80cb1cca3acc75d4e6583a20a3c02e8e65043a13bc7608b989ccb) (ReplayFast.packedGroup 6 0x17242a386108d1f0ffc2f6c0590bd918463478b4100b206d4019868f1ce60df430886851d0a05dc59581a30666095c33486fd0c322c4c057425580660df45c081b51d0a073c12a468f8066032406385c90a8e39cc34783771c2e2f2a347c0330192172406385471ce617341c5837d0c2206d4373868f1e5626da347c1b500660df474281a300b21a3a373c1b500660df474281a300b22f2c347ce6f0b9214dc50e462782aa3c3a2f9c5f317c210dc5f3461f83722c0a309c617015d184679b8283170114ee29d828f05222d9a29dcb7b051a2f2a178ce7d043900ce01981b903762c0c2bf8575063a2e4401981b915ee184c0da8af100ee06ec581828d15e603642bf8575063a068c06480c700b2172c2e48611043a138429d854b15fa2c442778b071c4e2c2421c80af0c2e186437d86fd0c1619a41788f0915f114ee58185cd055214ea309c0c70176072c0e8826115f1184601981b903762c0c2bf8575063a173429d81b9006606d4578807715ee06ec581828d0cc61b5c32f86eb0cd6184c1788af903a23c22178c1b503722bc403b8af301b2031c7948b15159500ce0d180c700b215fc2ba81330066184431386e706960a3417a831d1376187c06889e11cca2b3432f8f290dd62cac34782f08c3f068c17a828d137601dc06480c700b2172473286630dae187c0578f351627172c21c843b1e65278617a834b0b9a0e2c4ba49bb836a2c4a4cdc0c70a8d243e06480c71df91b9e01986848c4f00cc313868583762cd2339c6ff0dce15aa313c1330afe15d41a5831d172109b6043826d0cc518460198b288c0f172c2e4899b069a0d444f04033837600ca17bc0591e4d00ce303815501b206d40d1805900660bdc7a58611163e2e4c0798f0f1d8e189c0be81810df63cfc56c85ff00da012c01c8b4c8c23068c01982f702aa0364146862c85ef00cc0da860702aa03640d180c700b22c5c5b380f31e1e1844763862915a205f40bf86eb15ca1a3c7348bbf16ba0a24178c33306b500ce0da860702aa0364063805900662c5c5b382f705e21844568867302fa05fc5728e69177e1a140da8b1716ce2d74199828915ca2d9403b81a300b217345b0838b04e60b8c48782d70cfa1a7c38585c9137639bc77285d4977f0164794826916c22d0c1418039055a01ac77486708ce7184456881b5162e181c0aa80d90346031c0e0862b0c9e0d5c19986e116ba19cc79482ad16c118460da8b1700ee181c0aa80d9034606040e0864f0dc21844777468580ee068c06480c70b923ca40258b5d16860a2419981cf04a6151c3348b7b0dfa3b94791462b81e601dc56b8166806706d40aa80d90346032406380c100b2173417a8b1f17561a1403b80f3006605f40ce8f3d03820e2c326864f1e521bac3708b810bd6180c314861d050e0504057847f0c5601b400983d707223d12315c039047a2d32019c1b505ea2c7c03b868501b204cc0d180b50176016479f8bc51e9200cc01a803900762b645a68bbf013a012c2128f3117860a042188e6e8c0f055406c8133036a068c05a80bb00b217241ba860705de0dac31582f5163e01dc79e8f3f0d0a2f147a48033006a00e401d8ad9169a2efc04e804b084a3cc45e1828108622bbc0384f49836a2c7c079807702aa03640d180c9018202ec02c85cb00da17fc37d85e30c4e004c0a0839108fe108c5e183991e8b0fac5e04685818e02ec0e581d10d093cfe5e283fd1e7e3d062468bc09e7b06d42e482ef06d60bd458f80f302aa03640d1805902fa070c32686eb0c0618a479e814108fe2f1479fc0c901820ff42018bc1177e0e7c1f54f3d82aa3cee06c8efb80b201c256bc6370dfa192c0e1462b86ea172430382ef06d605545b3834d06a22042303c15501b206d40d180591e76181c58b80771e1e189c31586fb0dc217fc30e8ad7015e3bec5a18f27807201aa77dc0d9016a02ec02c806b006600d4568804b01362d841348efa962b00d47a24ad783762d9c1bb8f2716c1181e0aa80d9036a068c7a58ad71636181c58a825f1e7e2c62303c15501b206d40d180c9018e01642e481cd0c5a181c14786d7164e198c7a44ad783463d2c79e815501b2016478786270df617fc7a08ad7006a01aa7a5c15501b20a043164f4180b205540d18f0f0c561b8433086270df617fc06c80c9018e17247a0862d00d60a3c00280391e863d2610f8f4789c2152a7a2c181010d3d0e5c6825f16b53d060aa81a301b23cfe143862c9e773cec2e681b5033a3cf602c815503463cf478786270df617fc31586e10cc2055406c81a30192031c02c85c90c5a01ac1408287051e001401c8b49043e3ca4270854b17193cf60aa80d9036a068c063862d05020a1c58d8f2916313cee099857f0aea06ec18e8b9116cd3ce602c8e5e9e6f0a2413f8b929d5b14342a54e8785222e325a2ce6d1689399606380bb1cea086c7328b2a8c5b016430386d70cc6086c00680051d0d181e02c86070c5a3ab2753cea704413cd62a38b409337172c2e4899b069e2572799cb391c4e2cda348c6e10d213cc65c982f515f93cbe5c889b69d2f004c0578e970bcd3a6e0db831496932d245be80811d353cae7958b2684bf076412f4f2d80c206e424881489e570ccc5c646ad8d2a1ab2794c07d04ce0972793c5c9085e3b945bd8f258532151a31ec6d70c793a2e74580ae9e47))) (q (ReplayFast.packedGroup 6 0x3ac62778af5170d2bce7438be715e62e340408e9316f60d2c29d81ad00ee00cc02c85cb0b9202bc30b861b0df61bac2ff86a715c62f84760844316222d6e26180f305ea11fc7704ae387322b8c1fe8bee95c7020401980590b9617241ef806f08fe00d401c84c315c62d6c0658eb09ddf186c375865f171a02047498b7b069614ec01980591e860a4c0e682610436008401582ef05ea051c5884e878b92111c7438ec78546151a743c5cb0b9200cc22384c31cfa3ab4743848d1d8d3b9617a862c9d8f3adc5ec843117b93ade21b843317c93ab6141828d16c13a1e0198447035a01dc02c85c9015e186c37586a70cbe3a1c7568b831ce20a7c7a34ead8b96172422384c308fe06b403b8ec103822d747368af89ce301645b78b8301020a7c7384e878b9617240198447098611fc02c816b07320f941ef84e107fa152c14f8b869cfb17242238f249cdb03cc17a8ee09ccf13bc1784e658a362fae27789e697970a4c794416182c2004a5dfc4e3172308e45f54b45806617245b38b4506dd2d36177837295972b2c2114b4587062d925a0c36d17952bde02c8be115ee2f5a595c03501152c7e27785ec963711fc0a64af5886201641cc8af49627016457ac3fd07c12b3623f81489597008c066490f8882151a315c4411df91846152854684b3020414f8261005e172c220842284ab1384178416b80b22e145f280811d260a7c06e816a8383172414f854682d709841fe8b7103b20a345aa80af00723992019c03302d3036406e8b3c806700cc0bb404b866605b2019c04b04aa06d4019837d1d0a068c06480c700b2172c0dd81b915ea243c30882591c4e07040b486370dfa186458980ae82d305a40b580f306662c0a0e0c0c7019200cc12a81bb15ea06d41be8e850346016456581c1015d184648781bb009609542e5817d0c5618445668e2716273c4c56bc33313b92b365f085f30cd710d476b461182fa18ac06380c9006609540dd8af50372012c30881b506fa3a140d180590b9602bc30b86190df61bf42ff86370cd21ad43358e27159a03cc0b68333166a2f0c79f8155082a001c0364acd96062c24373c6e7082919ae5e08333163518ae48780c7019200cc12a81bb15ea06e41be8acb0c5518861be8b7e8c3f1884057404b84aa00cc0d180c9018e172c0dd81b900962bd430f8b1304b2389c4dd8f1306662b5c566866a95af2c4421c8b0884b306e40dd8255036a00cc1be8e8503462cdc583825902aa2b5a589c37d170626ec5654af595ea0a241458bc113762f2a57ac37d17022e0c4dd8afc8c3f012c0da803306fa3a140d18059015e186437e86370cd207045df804b0382185c37d86490376068c199861e8383186c37586290c2e1bec32481bb00660df40e08b8084b32c1c5c18bc101e63c7a025c1b904b2243c025866b96262d02025c03306fa095456580ad02c2058c0be8611036a3a140d180c9018201640c08af5086a10e476b8b0915ba2f640258b550072073c129866b0dd617ac314801317720e4423f83ea95eb2b64579c43117dd2b2e7788439171909660dc81bb00660df457982590d0b2bf45a64259837606e40b1817d04aa18440da803306fa3a140d180590b9602bc30b86190c361bec37e86eb0bfe192433486b50c5218ac58d8e2704b21a1459c86e7082109660b1817d037206ec30881b500660df474281a300b2060456581551e1e0bbc0e38155036a00cc1be8e8500b209645c880051e7e01b2565cacb00962bd258dc17d166e060456d804b163e2d4a315c1b500660df474281a300b202bc30d86eb0c52185c37d86490c222e045958af90c56012c5a24af382fa095430881b500660df474281a30192031c4dd8b37160e2e0c5e0818105122b6c0258e6d16a52b662e58e6684ab05dc12a8b1b15e6243c0da803306fa3a140d1805915b202bc0dd8b4d97020a2c5e54ad99636068c30b86fb0c9206ec30fc6850c3e05540e14255837605f458d8af3121e18440da803306fa3a140d1805917022f2c59a828b030202bc56c861900961bf45a6866904a92c6e58d81769cd302bc732c6170df617fc0374b1b836a00cc1be8e8515e6068c02c890f15fa02bc30d86eb0c52185c37d86491636070458d81b500660df47428af3034601644878afd015e186437e86690c6e0ccc5dfce6502cd07060e08b2a96372c6c0da803306fa3a1457981a300b2243c57e80af0c321bf43348637177e0ccc0b68e65801a094a5dfc1b500660df47428af3034601644878afd015e185c37d86b91c2e2e1a58dc1b900660df40da8e85121e2bf457981a300b202bc30c86fd0cd2058c3088b1b0c2e1bec35c8af5177e2cf470bc3fd08952efe0da803306fa3a1457981a300b2243c57e80af0c361bac31486170df619240aa8f0f038e0bbc5c84af595f22c7c57a4bb980b205540a04b1f839e094a58dc23100652c561ff823704722ee20e0c1b500660df458c81a300b20702315c03306fa2cac0da8b19034601645698181038306e457c81551e1e18ac1a681c095fb0a247434af780760fe40374af3921e2bc621d843317dd2b360aa862a93c33ba435e46118c2227840dd8b9293c3184406480c70b92278475b8547174d2786019837d0c222df414481b516360ccc74281a300b202bc30c86fd0cd2095a4ddc5c91d591b9e144833300220962308c0c9018e) (q (ReplayFast.packedGroup 6 0x2f4c2e585c90066130c0b28b9b16b62d0421a837d08fe01dc14a866706e60bbc1868b35091a2e0c583828b1e092e6e0198bd31736199c39d8eb18b961724261857f0aea0a5c1b783730706124418c4ea9815e3aa40a04b9b97a6199c594c5c90c21199e0b285cb0b9200cc5e984c3010e3d020b2c1650cce021c594873b17892ca60b285c917a6021c3088bc495cb02bc30b861b0df61bac2ff86a715ca0f7a0b2c66717a6021c0b28b5b1d622d020b2c3fd0866199c2e585c900662f4c261847f010e01dc02c8b15168219ac59481651dae02ba594c57507a215f428d8b9a962b0ff421980591dfa09f4152829f17022d9c0e88b1507be0e441cc8f2517852c562e486ab0dae198c78c821c8ccf0f442e585c900662f4c261808700ee01643338f09052a2ca45aa8b410be638541458b35015e2c545f24b3582be17240d28ecd166a0c341b94b15873211fc02c861b0dd61a9c58a83de9c2b0df45c34b298cce0a5401985cb0b922f4c784837d098611fc043807708663bf45a08b2917862e141b9828b16720bbc18681a51e0a2c22594c05917a6172c2e48033098611fc1fe84331c29199e0438bd316d62d0421d807716523b4c02c8b450d4e1bac30d80af02ca199a5a2c43b07a2172c2e48033098611fc02c8b4507220e647928ec915e60f8a792c5cb0847020c2114ed3851e2dd25a2c43b0b96172401984c308fe01641f284ef16e92ca60438bd316d62d0421d807700b20ff47928ed7168a13bc769828b015e06945944b4580b22f4c04383d116d62d041fe8ed7087615d42be851b00ee2d144f34ed387a2172c76484ef0106108c5ae802f1da53b5e21d8ed70c2d3c961fe808717a62dac5a0843b0b96172401984c308fe016470ac3991c293b5e37d86b908952d160b280af04fa0a3c5a24ec78b9239925e9c087088e2f4c5e2873b00661724065808717a62f141b7838317693ac67398e6d8aae2e4a732c9e70a6627b2570c61b0dd61a9c5708af497a7021c223854f16812e6e4f38ae189de155c5b041618cd605842ab8b9a8cd70a141478b60814b3b244f340878066021c06780d901b6034406e8b2f04ae0ccc570807d014a2e44335834b0afe15d47628b1b1cda2dd25dfc2f512c52e462218bdc814b021c06c80d101ba2b8403e80db165e095c19980cf00660294333866b80c60a5406640a5887e0292333cb6b0cce2fba12bcae117962e1a052c08701ba034406d80a500b2111c3158be5173e2b841cc8bcb170e0ccc33382570dfa1a943358bbf07c119ae06d80dd173e0ffc5c8466787a215f42ba8e6516e9021e2e5808705120ccc758840d1c4e10fc3358bd30cce2f745e7c5c9086a3b1c56c46678106172c21f84230742389c5e7807716de3b5c0e8803b00b2100c03785ff0df6199c1294bd38cd61724758843f010e10ec2198bef1d8e196e04185cb087e108c1d08391005a008c1448077006601645ba8bd303a200ec1fc806f0bfe1bec2f1865b002639d407982ef028e2c3278fc40308953c2604185cb08460e84011841f052a0334072842c9d6f2bf42488b069d6300cc2e585c90cd610bc2618eb71d6212345ec49bb854626ea758c66b1d6e10c42e585c9006610bc749ce67098539b617a831d12c5399e2468bdc9cc30ddc4db4b6b8b923c925adc5c91d8d2d5614a8efc96a709542a04b1b9d8a2c3212ac05904a92bf60d680771cd92bce1fe8be495e30164572c00700dd19ae043828900ee06b402c80af0c321bf412bc66906660a2403b82568c57111c5f74087835a01dc043840d0c562b9412c8af10cd62b62572c40d1de22b462198b868c57172c2e48033087e130c23f808308460e841c8802f1c4e0d2c02c862b1d260964130853b052602bc30b861b0df61bac2ff86a715ee2c6c02c83df07ca0fe42778b6a8c57172c21f808308460e4420680591de22b9435386eb0c3602bc13e862b15f9021e0198e87010e2b6c2f9408795e60a440d68077006601642e585c9015e186c37586a7010e0df45c281ed15a22e0a0f6c37d03da2d0e5c3855716f92b9601980590b961724261847f07be0ff45c341ed86fa2e1c57a84e304722e2a043caf3052206b457c808703da06b403b8ae4966f00cc2e585c915a22dba572c29100b202bc01985cb0b922b9406584c3091a2c6e30b86fb0cda2e6414882ad06ee2cda572c0810066172c2e482610396076456886170df6194c5a9803903e107b6040829100ee06b402c80af0c361bac32f86a700660f440b08b711d92087411081cb00220bbc17a826107ca2c240618b1a82c301dc02c80af0c361bac35380330b9617241cc816103da032c261847f07be0ff45ba41ed8102186437e85e70c2e1bec32985ff00ee0164130801b0056072c0ec8b430072004c0f6806f01da0b4c1fc8ae51cc22daa0b0c39901020164057861b0dd61a9c01985cb0b9213bc1f2847f0986032c13081cb05e1021e040807700b202bc019829304be2f2c13081cb010e058456dc5cb0b922b46221860b891a130a0b0c6170df6182c03b8b2b15b5021e03b8059015e186437e85e70c2e1bec305816100722b3c5b88ad10732021a567c0591ccd058630c86fd0bce185c37d860b00ee01645aa8acf073200d4043c161010d2be61488077035a0164057861b0dd61a9c01985cb0b922e145ae8eb117063b042218b5b15f1) (ReplayFast.packedGroup 6 0x3b3c0b44071814a172430880a516b600cc2e585c900e206b4261847f162901c605283fd009601dc01980590b92059479b80af0c2e186430d86fb0dfa1bac2ff86370d4e197c0f6833316ce0f8c73a806f00e2138417780070a960f7c061847f027a05345814165809605ac0b28ead05022d9a0b2c0a507fa01dc02c85c9015e0a2c12c829f1e8e0592145c0770b922d7478c83e282d7012c5c98b7d04b205aa052c04b010e02941be84471ce60764145836d835a0972145c087009602941be84471ce605860ec868507fa01dc02c80af0c2e186437d86fd0bfe18dc0b081ed066609762ab8b4083db021c03b805916dd07662e58f2113b905865be8557171902961fe804b088e076405281ad1682155c5c9805916c207b427785e4814b012c223873b0096111c0ec816104a201dc02c80af07a215d42be851b07fa09745b38b7b087e0ccc57080a484bb01dc02c80af0c321bf431b86170df617fc043815f07c601bc277800316823cac0b641d98a7619ac15b41618b9a012c06580bf088e0db412e826103b209ec017807700b202bc30b861b0df61bac2ff86a70516104c0b08ae317cd104e1e885cb084210942ab8af686db2d0c5c6428b96c22d245d381cd159d07b601985c901960dcc17780bf1d722d820b5c04b010e01dc02c8ead15e605aa025c0330c56012c0f6828b00662b6c5ee428b83da10bc21b8f0917c907b62178433086a10c456c89bb1e122f62025c62b052a00cc20981ed0c560a541be8077006601642e4804b0c420dcc177830d0c4e3bf41b6828b170d189e03b8059170e2c04145c28b015e186c375862900b22cf43138b0c8c43012c0f6862b172218845e24b0197de11145ee404b83da18ac14a80770066172c2e4804b06e60bbc5838b6b06da2c0407984c31c2a11fc1458ee0960f012c31581ed06fa021c03b8059088e0db421f8b8717ca0a2c5794acd959a02ba580c04b0c5600cc2e4829506e60c340f68b0c95e702bc5cd8acd959a1862025c1ed0c560a541be808700ee00cc02c8b011dfa1a1405786190dfa1ad45e2804b1e122e6c5794b018c560df403b8059088e1a1405786190dfa1ad40f6808700ee10fc5cd8be483db18ac14a803303da104e0d68b3483db07b431580330b920a541b9830d05de39dc1a5841306fa2c0458341ed882618ac01981ed0c422b6c5e0462186fa021c01985cb0b92130c56b848d170507b6209862b06fa021c03b803300b20ff43108685015e186437e86b500962e6c7848bc28097186c37586a70c321bf431b862b010e01dc01980590b961724261847f1e120f7c0f6800f009518865aa862a882718ac14a837d00661724209834b06e639dc59a82ef061a188459c836d160301dc02c8b7f051602bc30d86eb0c522c04787815516652ce62228bb0963f3af40e34621882618ac01985c9052a0dcc186836f06ea0d2c59a808700ee0164223836d087e188414580af0c2e186437d86fd0c921ad45cd8b39161205540e346218c5639dc3104413963e104c0d684431781104e58f862b06fa111c342808700ee01642e580af0c321bf435a8b451782389c2098bc2968b18ac1be8b1f010e172c56b844317052c7e3158b45035a2c7a5a2c62b06fa111c342808700ee016405786190dfa1ad45a2843f17862e6e1cc840e968b18ac1be84470d0a01dc02c80af0c321bf431b86170df617fc1fe8087168a0ccc5b7c16d000601ba5a2c43f03db186c37586a706fa3bbc0f68b84963f08dc5d54a7197822b5c5c141658c361bac35386190dfa18dc57a8b1302ca2f0a315c0330c5629c42178eb094e329c431580331d612c1e2a38b4094e329c43158297006617241b7838315b62ec2578c0330b920a5c1b78383166529c631580330b920a5c1b7838314e206945994a71888e18ac1b68297006617241b7838316ca00cc2e4862b052e0dcc177807700b20a3c27789db9d4e02ba352c2871ce918ae3528bc50d4a00cc2e585c90c5610bc2618b6b1cce10ec5f7462b835a1a9403b80590c562dac29d80af0c361bac3538bef168a2cdc352862b035a01dc02c803316d614ec057861b0dd61a9c5f78b450b961724261847f15fa2c6a315c0870b9615f42ba8443088e18ac5c88af116e91ae62778a708d4b276c35c8b67010e00cc2e585c90d4a130c5b58b411e82172c2be857507a22bc6277851b14e11a9604380770886111c21f8bc116822f0c277839915ea103c3528acd8dfa1ad235cc6b913b710bc219843508622dac56c46b98066172c2e486b909862dac29d848d0b96172401984c308fe2dac03b81ad00b202bc30d86eb0d4e05a475b8b6e883f020c20f416980b20ff40b446b9835a01dc02c8443088e14ec05786170df61ae44ed8e1716dd276e03b81ad00b202bc30c86fd0d6a10fc221808713b60ff42098bd893b701dc0d68059015e186437e86b50c2e1bec2ff8575088e15f4221851b087e031404389db17b22bc420749db80ee06b402c80af0c361bac35386190dfa18dc04380330b962c1c199816d13b603a400780f309de0f7c5668b10960f01dc0d68059015e2c7c7774667892605221f1c059015e185c37d85ff00de0014178416987a20f7c1f1839107323c947648be682cb06b40438077001e0e640b6833302d5021e0b4808702ca172c2e4803317a63a4a043cb9b010e39cc3334087810e)))) (q (q (ReplayFast.packedGroup 6 0x1a5435f46598dae1962327c6e10c9d179e37e85e68cab1bf432a456b8dd215aa2fac6e50ad5004e2fa80128be317c400945eb8bd6004a2f3c5e70025178e2f180128ccf01743524167834a059a331c0811c59197e0408e2885bb013c16e441b8106106a051c07d0145027e03e809e89b7162c26d42e98b1e0ba2175c58f05d51076041841c8843020c210422f80c608ba130c08104c1096e040825a8bc317242f044ad8b9612b21f6c06507d9051e0308146829b01840a6414f80c2053a04ec07d0139026e03e809a814301f4050414b80c2052a0a4c0610291137e2c584de89bb162c26e447d8b1a11f2173c58f05cd0bb62c782ec85cb163c17245c78b12171a0bac07f02e905ce03f817282f301fc0bc43ef80ca0fba1f8c06507e10fae03283ea8cb710341b6463d80663b9a31bc3a71c3918d60318dfa8c5700cc55d462980662aca313c033155d18860198a9e8c3b00cc54b461b80662a4230cc0331519185e0198abe8c170184746416780ee03b40bf81668c07180c37586710559181e06d8eca8be70d0c139456f8ade06040bf8cc28adf33640c18d088a7719bc33443f380ca0fca209c6d70d25103e31e866287a31a5435b436d82ca029414b85c907063a7215bc6fb0c6909b614080d504da39d2145c013164a198a12ec0eb02a204fa0b2c03315510296052815f02ed058601581b51c7902960198a9303da1734052816107160df40198165154905860198aab04ba02940198ac300660df455083330b9a3b1c11b822d0712058212ec0a5052a3be2052c0a502ed094e0408e0a814b02940f6416186663cba052c0a502c2095c12980331d45095e0198aa4843b017410e416580662a8454b83331cc1058605281651d5a06b403b803302c22a940198a9f152e3b5402e83771cdd0956064899a82cb05940b540af8c3a02ba0b2c0a51d5a06b403b8033153e2aec5508aa500ba038c218833303a20592052c177014a07b20b5c033156d02962e6857f0aea029418e816b179606740198a9f15222a5c54482f5030221f20b5c57f0aea029418e816a84a700cc56140a5837202920b5c03315420ccc0b540a58ade02940f6c0331555029656d8253014a2f2c12f8077035a17cc74c81ec84a7029422382931df907b60198a9f15762a6c544828d007e035c0ecce8b011502960198aab010e05dc199857f0aea029418e816a838321bc1a8888082d700cc54f8bbf15210296052817682d30ac406640a59cfa02940434165815e186437e866904a50296019857d0aea2a7c5558ac306663b0428d8beb1565021e0198aa080e301943334033806605da025c6a30bfd00ce01980d901b62cbc025803301b22bc2025c0870066036c06880dd0b962e7c5e28ad704ad00ce02580330e7600cc052842f165100ce04385cb02ca2b5c052803300e2172c7898b411c4e10ec5ee403382ca02942178071010e00cc2e5857f0aea2f145ad833316ea05a458d8ec505ea0c744ae4169814a10bc5ad8071086e196c5f2416582ca029403885cb17de10ec21c8bdd1c4e2f920b2c0a502c22e045688ef1081a3a1a0b0c42f0381029602580a50e76172405282a51ded02960388bc502c202941be8071170d029603880a5178a058604385cb15ad02960388bc502d62cdc0b5807102d201dc02c81650a76029404385cb0b9207b40b081d90186032c27082550a6629d212acbe105160fc20f6c16b02ca2e34778840d15f1076605786170df619b44ed82ef0c0e0ab20b0c08102c202920b5c08700e205940b5416182c209820b5c5750afa0f4428d85cb16ea1ae45f74169835a2f120b2c16500963cdc052807116ea2f140e881ad03b10596052807116ea2e1c5e2828d01020a7c13081ad02c3072c0ec40a580962e7c038c071085e10cc21a843115b22f3c5948435086610c456c842f010e00cc2e5857f0aea17242a3829f1de202947138ec117862dc418e8b0906660bd44ae40a5886210cc21a8ad90b9210bc2a3829f1de2021c2e58bc1066611244df40718096029439d81650aae02940b0837d0d0a01dc02c808700e2059412e81ad015e186437e86b50cd205aa0b0c1ed02ca029403880330b9617240b48255035a06ac0b04255814a059412e81650aae029429d807700b202bc30b86fb0bfe01c40b2816900ca07b456c8b7b04aa01bc2018bd7073e0fac145c47f09262bf4588425580ee016405786190dfa1ad40438007081d07b60b280a500e2110c0b441d980ee0164057861b0dd6197c0438e6f04360bbc303416b95b21b9c5c641698aae2f820b2c04b00e22e6422180330b96172430540a59dfe01c404385cb014a0df45ad844514e1029603880330b96172422380a5035a06ac5e081619d7e2c0a052c07102c2111c03b85c902ca2d9c0e08281014a2e020b2c07700b201c40b08283015e186437e86b50c6e111c04385cb0b9215040b2833302da003c0068255081e3b8a0b2c5c900e2111c2a084e10a8e0a7c03b8059015e186c375865f1ce20a2c27d84071715058602580770b922e4c5cc81ad088a07044dd8b7d16c23ab4052c1d116a501c602580870b9615f42ba83d100e2029473982b70a36155c35c8b60814b012c0388087014a0df40ec836d00e202941be808700960582052c04b00e2029403b80590a76059405781ad1cda2d020b2c0330b96172430d86eb0d4e) (q (ReplayFast.packedGroup 6 0xef43974e6d813210b2733c1cd19952b3656684149cc3030400f8e089c97030c060837f06e138d6170834106612ee65dc85be98772fdc6038bf3030230125fbcbf717f2060c61d4bf7830a05fc5fb4e319bb63242716c5f702f538a60328c9107f6325270ec06518360fec60a404b802200140254e1980ca018461b83fb1861385e0328c5d07f6315a694c5a50b8d304e0328c1307fa100c6944c1380ca30541fa8c129c1701847054135827204d474b4ddb87fa100c6ed43258b560c942e34acf87262b3a70ac34b0639382e6728e0b181e0184708c1511855382e0308ce518a134e600f801502520d140964ce59a7205540ab8ce49a73340c0a98d389bf7088c74481449acb30d40a88c189ac714cc2ea4d098d2a1c2a599c347166533c60aa815719d5336666983ca99ab334c39747478e323c5438e473d8e7a1d1a38fc7310e3e0f6c3954b15841e2c541724cd380ca018c668c4c70a2d33360898e4a8d53181435483fd07be001c0364ccb85020bc22f2c5e504392fbe2c0858503d12fae147821c97cf11141f64b998bbe152a455c4250742106a432c5af0bc11fd60d580f302891f4657985be8ecb1d943fa87d1022622aa3fac10f022a20c23b2c7f510ca044449b47478e221c9408a87188e7b1d9439e81130e8d1d96088810f0ec915862b0856317312f9619785c697c30b2c08e82ea97bb0d441bd4bd9809a028a5ebc5a70b8d2f4e03e8081041e09e25e7c20105d92a86550806e97971b2c2434bc581062f0e03e8428978304447254bbf867a0b925dcc6ef0cee05ea5d8c11317573c3416b4ba7840a09d25c8c2bd021e0b5a5c5c34117211da61ac86828e9702045c5874b0302060c680474b971601f40408cb702fe334a3a0c51d09b51ca622884708e371d043a5871b022a1ca23a5c111021e1da23a0c7150e82044c3a545a38b4638e25cfc3590cfd2e6e2d1813d0222121c71a8470973311c45c9c2d70cfa1b225c8c07d00fe06725c6c07d010209e227ac4f50b0d2dfe1a18b7e971701f4040807f1996358c0c28cf095a310dc5684277856609da5bfc20104f117ee5be85fa85f7166417d4b7d96fa34140c18cd48bf72dfc6b242fb85f616f42fd86f89613163c5844b87810601fc23084ac9707009405d8146970306140bf8cd0965f0cfc5974b7f99ee06146664b7d82fe060465e4565809a027a2afc55f0aca12120f3c1e503ce161a5bdc05d039a178a5bac439073213bc1f24b71836605ca5b7c59b0bad2dae22283f087bb03cc0d5805b1e463aec77085e71dda0f7411147018e021bb25b3caf31bfd2b0e56183de96c3013c0964b5d8dae183a363c6c702812d6e040829d01992d562f3860096a7016c7544b498b66161a29dc27f055a14ec76e4b458876138c1f04b43836204040a74b41891a2cf622183f0964b10f45924b3983660a741b44b3789320f1a59ace310d352cce04c81a0965f0acc1c74b2b84020b92594c5930e1104c607d8172825704c400c812a964b0e9c1f643cf813209ea1e2c3c5003a0f3a58dc04d084a0e841e34b158b061372589c45b08f90ce61a7833896230ef423e4b0d857a0d4417d4b09867a1742174c2c705d12c1e1de84dc96071a24718817a960301dc03d8ae108a21b1636286d495f32be416b4afd899613240184af98ac616f257bc58b0ba12bce75a837a95e3048c175418d822a063219dc2bf06752b8e36185bc95c311442534adb9d76002c10e4ad9873e0faa56bc41f08460e842164ad187320ffc025c3e1009601ba1adc28306ee1a5c209835a959f00ec1fc83e11587012c0364abf80fe12ec25980cd003e05d255dc10702e52ade0d782f5027d0a2e145821c8a1300e403745038a0614242c34ab389a2161a557c29705750eae1d583a90b0d2aae35683de955304a4552c34505c92a8673d821c953f073417b8e7b04352a6e2bb85c6952f0b1c1724a9380c206dc0664a91806a100c546c06d1e2e0222544c38306d129c60dd8368933706ec4cd49dd825204c407e82e493b70e4c1ef49bf838626ee044860d0c951bfe22386fe93370a9470c48819dd6070a37fc5df0dfd09c613885d090df12341f547038c263a5237fc2a50a911bf601582148df706dc379c49102991bae1778ee08dd33ba403746e7888a3842372c58f0b120cc2371c44501991b862ef82a506e11b7626b83ca8ad71a4c2b546d99dd23bea36bcee900d51b3e1cf83ca8d8f3a0c03546bf8d2a0dea1d2c3a50746161a35cc49307d50c6e776821a86270c4c2bd831a84db01d413641d980ea0762178c05d05e11ade02e89da8bcb017c2f246b581ba3c7a359c07b17351ac61468afc84bb069c12e46af834e2ee2353c1a71e951a962198b128d3f01d4595406f80b201ba035c05900d501b602c806c8437017410d408b80ea022a0b6c07702d90f8602f83e0882301ec20843df80be0f7a1f2c05f07c9087e02e821e84470174111422180ba08820a2c05b0289050602d81408287016c0a1413f80b604fa044c0750111023603a808c882b01ec20a46818de61a02320c6ff0c8117ae37585ea8caf1bac32b46138df6184a2f1c6fb0bc51a7637d86b28d2b1a7c34e468d8d3e1a3233ec69f0cf9191e34f86468c671a7c31946938db21b3a342c6d90d8d19be36c86b08c8b1b64322466d8dc61b72335c6e30d5d17d638185f48cd3) (ReplayFast.packedGroup 6 0x96c63e426d957a09b464f41938326090c153419383a201e421980c501820184011801f01c6064c30d8f2502d638f476683991995064e0c9858f0be9064e0e8828700f2018400f8015025a049c2c6847b0ba230bc0c98e35188a0bbc1ee42f98b1a04b2179c0c500463c941b642a784ae3214551826d88f61eca020c39b006603d407b80c300c6015c00f8015004218ac55c8c77192632ac2e282a708f632742e882e1024e05f41a38e35032e096c1778bff19020104121826d19110a9e55c862b0f6503de1fd83f7193a18ac45540f580660e6c0328629194603d420088ab193503d607b80f5006601946488ca50b8a315c1cd847f093e11ec64d82a70f76165c2dc86ef0dda19dc365848508a61db40bd8784854f019406080c508fe130c73980e100c230c40d3806318ea324406180b300ae048c1718abf18ce311c02381cd00ee03cc15385970b721bd4376866d0d96121422a84530bd617c43968ebb1cfe04f421a82230abe13ca153c7350ea604f40df877d063e1e5207bc03300ca324465285c507362ac431480f70f5212643d940f781ea00cc0328c9118ae03841cd806318ea018461880c50182015c07b82f905e60bd42dc8c990dde1bd437686770bd219ac70184091ca20a9c261870f0e5639cc2ef85dd194e10d41af8673072e11241718c67008e073409a44498ed605ec3c1435f80ca018c26284eb0a361e9a153c49909721e9439487ae81ef01946488c5701c2018461881a7018a030c060801f002a03dc64c82a709861264096832106520dc2153c06500c230c4060801f097239cc2ef870f194e10d47048ee101e6311a07bc0651922030c060801f00420d2c07b84b90f063824623833304c231fa07bc0c50182018c030801f002a130c24c848f025a0b6c18e87730efe2ca43ba40f5806601946488ca50b8a315c07080611862069c0318c7500ae12cc257871d054e1ea43d585930de21bbc3768e030bb2175414682f5086a3b8475d800d01ea03dc776867309d6088a153c03300ca0184618806318ea324462b81a701c232942e284b3095e1ac406180c1027a0a9c3be835f0f2a090c643837706de32621afc06506463242153c03300ca0184618806318ea0e6c6488c57034e038465285c5096612bc358849f08f6326c2cb85b90dde1bb433b8e030d96158c242845500ca32940318c7519220a9c1408243190d0a9e0328061186204f42598c9107360d7c2ec877f08920a9c3b8444982460c7c3aa81bf0f2d0d7e0328061186204f409b871d096603840d3839b00ae1c6422480af0d220d7c1ae817b037e1dc409187548e331c7407085d5086a1c6238ec06500f601dc65084ab188d1c6603280611862069c0318c751922015c3098ebb0c921c641718c67008e07342f5471980ca018461881a7003e0054093817d038a0d3c16b87608d63015c38687350e561cdc2cb86f10dda380c36585d90baa121414682f5086a115c75240338736019403180610066100c20283f90d62126424e8dc51aba366c06c8155034e1cd439585970b721bb470186cb090a114c39684b30e6e3a1c2ec46b187f2100c1d9806500c2007c00a8d671aba04b40948d9b05c605f406c8155034e1c946d54033873600cc03286b11156376c6ee46b187361ac40198c090b1a126424e872b0e6a165c2e882e10e321c74605cf0d02f530260198e8c980f36441fe8d8e9517365c1fe8d98915711ec74647b39a721742392c88105ed1ac60198023003e0054358847b079604b4094858b1c911ac603280610d620ff473b8d588d63356c0aa8d988beb0b842e8439d8dde19dc71d439b8736019460a8d2d080e100c609806119d2341c0aa872300ca30540308ce91a0e05546978d1b0b8a1cd4738849f0e4a12e439b86f10dde17a4239439b87360ff41ff8d3107360fe41ff83fd00c20e7468e85c51a16036467880631a260184675872b0e1a1cd41ed848109060f5c2dc86ed03a60754147828d1a66348c3418e7c89e314a41e5439d893211fc03084af19d634ac36e8d0f1cc2342c67e80d919e203cc17b8e830d5d0e6e1cd847f00c6302c0308c031516303c30c84b9095e301c60c81a701c2387421984f11cc21744602807701e61ac47708c1105de392a1cdc063181601846018c0f018a301c0d38c191826387421983fb01c217141cd83db0902120c1ce84f103aa01d403d807717e6305c60284ab115513c60318c0b0502090c606439d981e17140318c0b039a074c60486ed09ae16e43d941d5834e0bc20e9c1d503a617d21cdc0631816018460180570e1e1ea41cd839d051a0bd475d8ee11d66003c07a80f707ca13c42768e98873b3a5460e439b89de0a3c75d8eb307ca003c1ce839b1dc20be41798e998b7217d43764e9598221a0c2ef87aa9caf0fdc64e4cd58e6a16f472b85bf0b221cc428e8cd49d27131c26d4e8d803e005409681291d13163c724466f8b7e102c33786f699970a0402b8f230d2e332c2f38e7f09e213b407a80f7043617d409a86ed0b721cd2743c28d1dc939f62ef87368a3319dc16c45158a3215dc28a4d679bc2335e1fc8ddc8dbb008c00a86dc96bb2d740444ccf999e359c0c18cd6999f06140bf8cce8ac715a42b184849cef05546cb4d3b80ca018469d81531a0d2c4622c8b109ceb164c2ea4e7380c6019463a828f051a329c2ef8c989ce3))) (q (ReplayFast.packedGroup 6 0x1c3421980eb0112015c645823d18d2073400983d1082104e601e862681ef02242e28033026a054438680e1034e095c21983fd01d6042c06080f7077a135c24f847f02822d4c755864d0386071c0be817f0556090c39e8c3f17fa2aec38082ea81ef00cc09a81510112171439a870d01c2069c12b83fb08660ff40758057004600541e5821907b60f4c24184810b721bb437c8695048204e402180f703aa2dec3158649051a0de40e341d580c61ac207bc1a702a2010406180630042399c3108bfb07ae174407b81d384d6096a09cc06318c2090c0e98c630502075209ac13904ae022401983fd008202cc00a861d17f204d404f8e0d013904d61fe8e17026a010c311413587fa2fe42128c59073201ec0318c4d1c2e17141218c4f0502038c21980eb00ae076471584d7093e312c23f81cd0cb2179c09a865d0435076603d8063189a090c627828100c6313402b852f09c209041458c4a8273095c1fe80330112021401e80d703b2385c2148063189a015c011801507921c8c26b8c4b0272157a0ecc25707fa385c019825701120ff40318c4d01ae00f404280570486313c1208c4b027209742558e6082730734140808b03b2183c09c831a8d63090c63643d7834e03ac031805707ae3a940e382ef06ea0ddc38c8c708cb310cc07580c50186015c62c8e1700f60e6436e82431896313c02181cd01c60a040098b530d5a06bc5ba83e518a6317c2708b988c5703840d3843307ae3a940e382f506f10a2e0e6828a8c4b12ac0ba46238482312a275c2ef16710f5e32686491d56184c1eb81408813162c71043f7834e03640758607050217fc7748e791d421abc1ed83d715b509a61fc83fd07fe00dc075806500c6015c5458d871b4609a466d807501a209046c081cd07ee0bdc1e98b5484d309a41208d8084d3018c6c3803700ae07341348425048636846c5807b07322d5430343f7839a01d406882f70bfe39e47508b7b02820f54054821c84bb042c5fb8710811300cc0858e0b0111086624c872a811302246498e2904ae10cc0198061185603ac0318c6f01860304059805718a21c340d380e107ee3aac55b825d0282323417783d3043202bc32781c703860dd40be817f06e22afc62042198e1a018461580eb00c631bc02b82810432320c2f58043047e31921fbc0611856069c0318c6f00ae007c3268ebb03860a340be817f09d63232044c06501120364603426987ee189432c81f0811300cc01b806b04ae0ffc1fe8de90c021024134803304ae0ff40308d5301d6188c30680370182008c00f801501120f1c1fb846d19be045c315817d0d610226060801f084a337c044817d03061ac60b98d7284d300cc12b83fd00c2354c07580631b76180431185ff006e015c01180151bce01ec1cc8b7b0d62369c6e486dd09ae11b41e4811702fa09a4214440984ae0ff466b43f78166008c00a809d078e05f438e42fb85f6100c2028df685f737bc2038df084af095c03282fb1b1e0fdc6c480650812090c6ce43f78066095c17d80651b1e042c69d80631b0a181c3008655006e0fdc6ce8409880e366a1fbc06300ca361439682411afd0bee0198257006e0194031806102ae1c9420483f70152069c0d48d511a8e35746a58403080e181c6ac8d5f0bfe18042e28ea10c4619543a9846d022e0034077821b05f61cd23a9c06100ca018c6a386dd1a821cb60e681f087ef095c019815701b200dc1fb471d88da045a204c72504ae0364019803700ca0184204871d1aa110262048257080e1c9401980d9006e1c7403280610486357a204c72504ae00cc03080651aba069c06c803708111c9601980c100ca007c0be817f0e4a05cc6bd4725803e05f4060803304ae100c203817302fe05f40ab80d900ca02cc031806100ae00546678d6d1ae234dc6bb8d7d013a069c2128d79048601ec2188d6f0c0e0a04577471d834e1022388c1990e211c6606180c106d11c3e0d380d908111c06060801f032a05ca36bc6d70c991a460c2869084d302cc00a826901351ac603c81d10bcd1a4606980888c5700f40c1811684af019401980611862095c0a88c5684af00cc0328c9118ae328c0708257156218a42e8425780ca018461881a701d6018c63a80c30182015c12b81c30c9a3aac12e8ab705de32641bf836884af0304032801f02fa05fc12b4627830a26fa2fac58108f917c622c847c8bbb019462a8c5b07ea315a2afc243189d13ae5b88c40891f018461783f5186911561fd8e5688930bd4353440982aa0fde440806a87bb131c26c43d9848637421cdc1cd04350e5e29984f286db14cc1a88b6e86bf303c68d83fd1a390be606d82810c262d4c2ff800300d50bce5ed840317990b860e882f0854f0a1c5d1426d8e021bc212bc173188d076614081cd03b2022c1ec860f1dda08720c9c2f304ad03de031828104fe31aa07ac5991da238ea020c023002a16342c583ca80670e6c01980f501ee01041fa826d032605944558c8e84db018c31088ab18e5064e21980c50046064c000800504da11ec7468f2505e6029478182a684db0be40308057003e00543138c9f185e31542e885c5034e0384170835f024e0a1c71a8ebb05de0c6a0c9c0c3004209b430b82610b8a064c043426d85f209b42e885c503260d7a17cc01f002a163c17c435f8186007c00a802105c234e4093847b068e) (q (ReplayFast.packedGroup 6 0x167409947ab86a20de22ecc0b90985133e2d8858703e313340f84227899e089a099c6cb1c06114c24385d9026638522f7c3b708f906ce2ce813d036617bc24347a997961bb23d3c08315951e9615e811305ad1bf602786fc8e9b0cbc3a64797966a0b5a371c0650dc511ae017846a8f2b0eac1f9478582262e4a3c1ce070b791dfe36884a48efb047c10982ea8eeb14b45f2470982261c2220ec43f0839089e11385168783162c2638b48812b02541e0842c8ee7132c0fd84dc8ee31494494419f80fe01f40cf41e9899607a23b6c59317551dae02d8eae8eab16cc11684c70a52144a226c44d0ad21d523b0c5170a2611141f547559c8a11f23a9c52b0b8d1d362958bd683e716b40f947478742108239ec52514551cde34f82d88e6b012404d473391a62e443f145f7821e06fc2fb4731899607ec26d472f87b604f46a8472d822611c2395c05307951c9608986228e47235c38fc8f3027a1f9a38ec1110ff91c665c984728e2316cc18c46c7898e16cc363470d82261f2a358c6b11bfd1c265c98ccc8e031b2431981588dd70c9c2e342d5857a0b52370c1150c451b7615482728d8f08b428b46238ac2188a2fbc3510bed1afe35f870a8d67081413946b1857a3c72354c5bf0dde19dc0bd82d7057a258a28cc5190b791a7e72685be8d131a242c98ae28d230c8c1894673867e17f2337c35116cd19ae015802d04c2032c21145e5818e03242f24663805a007409646578b26195a32cc4630061098e13185bc8caf044c38446558b3e0d442eb462b8216057c0cf43af875e108a314c17b1c9a1bc22f2c261005e108a2cdc51f0b36179438346278a4a16e2311c5bd0a831bbc33b85e90a8117de2fb8e3a8abf14b42af46218a4e0f722a1c2b30a85166e2cd8d628c3b14cc52c461b822a044c3ec45198a321bba307c4650b0d181e08a81130f91180608887088bcf113c2f345fd8b1217422fcc52909b5179e2cb85f8873b0e746ff45e58d861bc22eec53316dd170e10284dc83c70d3c0f1455f840a137a2adc20509b5150e102827a8a83390c23843978b360e5a298c0dd0d51022e01f808a88ab0ffc22a4523889e2e6a276c0d71521123e21b86b283ab10c40ea4483836a1892205c03d0d2106ce1a8867e832706ec370417981a21a7a062c0770b9601ec5918e27164201e458c837d162e0964593857d0aea102a011c5cb02f200b474880c9084606cc05240218042030c130801f018238f474280610c36085c07980650c52008c2e580c5084605ac21b819300c6188414085c9098611fc0d580a51daa1bac1b9448186862f4a237c4ef0515105603b807906751046223829f0199102e277851b0f690fde221848d15b10f66296832f1a510f5e1b188648097012c10f43d58b06145a1cac1a70637055474342df88820a7c2a2428b80961792135c5a10b2e167454142698a42149453d425d87fa0bea12bc533145d0866516851f145107ce2c383a503e3133c01841d98b2638142ea41d5872a10520e9c4fb17cd04d60ef866281db0d0c58a40898a82032c2a14043839a086c0f986550cb90106026809a806713bc5f540158c0219540f8401380c2004c0ea8c350112186c12b8135008238642e28033048630a40718063184a0a0421980c1003e17440e980151c420d1c1a181730e7a0cc46108c1f09320bbc0bf81a50d6e0f6c3a640158026075412b81350082018430d8c350112386401982431852018c6128241184607342e8804301c60a04219801517ea022c059c60f00af195c0f8401583a602cc0308057002a1c0404f8c1f084a03b46198c210732069474b41d381860184010807900ea309c0e98bf483ab095c0098061011200cc08583fd07fe35842e28d3d19e20364009825707fe01841fe8d6101121cd40ea82431a990756386801300c2095c1fe80631a920ffc6b08033006e022402b82810c0e17fc1208ea11a86073454f821d0b320f5427685b90bc61bbc07880ef0ce504d6030848f07f20ff46ad401384ae0194009813507f22a2c0448257026a0fe41fe83ff002637d40318dc30066054c02b83f707b104d601980130e6605442ee4013811200cc1d98013026a14742e281d502a21cd433781d5006604d40a8825703b2126438f85290e5d07660ea80d9006600dc04481350b8a05440d380eb093e11fc36341d5811204d42e280330026075428e83b303b2102c33586f519a9076601982570112004c0ea8268827311442374135802600cc09c813503ab054c62d4135826a127404481350b86095c01180150796334c24d871e826b04e40098023002a1cd409a83cb03aa334c39885231b45075639a8023002a04d41e581d5008216f437786770aea15dc26d85d103d6022416f8746827300cc0a8808904ae008c00a81390b86126c24e8cd90e3d04e601981510046005439a8135079604e40eac5910b2a334c39841398066054439a8135093e11fc38681a700260ecc075825700ca018c2de86f50dda19ac70184b90e6e17642ea853108760a4428a8b530e620364271840a826b39c412b806500c6008c00a83c707922cdc24e82190e3e1cd4241851519a614c42d6873701ef17f42ea4013806604d40a88723006604d40a880e1034e095c1fd83fd011204e407b8c01084a32a42ad8c8b0026010c11e8c688027095c1cc83fd07f6018c63c803302a2) (ReplayFast.packedGroup 6 0x34403741c5888e15120b9c29f04c1045e116824681673304683818119f100fe01f80b30115023623d808c81ef0d040ce408d811a072406980f7007a11b41ba811702e6126403a83f7042e06c461983c1034a07121e0cc471882312402f843306060c1c6218c3d03520a3458e421781a602141ba8c3518622c542198217035206946168c1f070601fc0738b2708161854334844b0026155c4cd8c38842f00f406981c48393034c07b808d007a0dd44dd81c882e70dd4069808d007a03dc0ab86d703910236069849901ee0dd424e83f7042e023401a8173038b26ec0e24173834a069c29b81b102e633aa1c2cd3107fa34ba046c0f70932127410b808d070a300a046c3f701a60dd40d88537034a02321c2c0d301ee0dd40d3808d838a192c306808c842f021459083750f962274450821718320e146018b15027a0c8c439438587ee305421980d3036230140d281c50ca20dfe334844a842f034c01a8155042e165c0d48e5b114612cc44f84530f51085e0e286e90c99085626b8214837b008c10b4179806a01b207bc58d0932127423d80f7030a18641fb818102fa034c04280750ba238844738537036a06c474884a1095610a441481bd02f20f041c2837f182a306460b8c0d1822017c219839905062b321e0c15519e205ce1fe8ce881ef061423d861908ea12641fb83750b1a03dc2e88e210a72061430c817d010a06d40d88e9102e612cc2558019005a03a40838429079223a42a68c1518061c8c1e08a3b07b629122a6c18501a61534675871f163d15361fe8ce902aa20aa29cc1850302034c042807519f233f46028cf50a6e10cc01a838506fe33cc2fd82830352300229bccf919fa0ff46024179962a06c467a40f788f605e42a680f682f30614069807504da07640d485390a6e153c60c817900b23a2a58fccf1163e33aa61fc1b502e530ce0dc814c8a77073c29d411781d6045a615c02f005a30aa617c5571991045e0d38151030a00f408b81c698570b441d24b1f834e2c7c09f4c2989c2073410e41b1820206c2613c43d074e0fca612c01105e110761d0841c8bf3131c2fc4c2381f2052a610ce331ca90856029821495370cb41048a9b09b5307626683e70a2d1da6299851f0ed1304e1b0838c863f0cf4104831e98131d34197852d064a18d4123431f863e2a5a603c05308bd300602c8e6897ff10dc1cc83de97fb036c0374bfb857e1db2243c34d066d115e0758457090d2fe608a8e3a97ef0af45c94337857e0cda242c44f09091ea63d48e0097eb0fe46fa4beb82a20dea5d5c15302a23172561c5f509b9269e0f382608a870cfc2a1414182a20502215c09908551df61a2877c8117035404547799c4e029236ac05b1d490d6e0d4835a8283069c0a04531880600ec036400f82aa14c41fe81dd0d5e003c0018ac28c4f12cc4cc8779134e258c5d5898b0932264c4bc86270daa114c252816310fa2fac1a388d297d716345cd46278b2e1b0c3134bab896626645d584b913252eae3bc89a70b2e258c40285c90c021e1443e8e8912191de63bc897512f212744c5849b1326113c5d586cd17d51e1666682bf0f092fae723874d13411de6402877910fa06fc5fa477997d612cc3bd84bd0ef212ec0668981012302443da4bf5893a262c2598999100a2dec4b14beb97d614fc4d084b9132612cc4cc8453093a25e44c58bab0d9a391a5f5c4b9132612cc4cc84530196169471b82a1093a25e44c58bab0d9a391c4d0852b0a2a144c26683ea97cb06fc5bd4bd3840a3a4a595c343165516b62d6853f0bc12f361a185d0979701441e34bab8bd21b4c25989990272128c1d9840d084e26025d1ce551c6605ea579caf30b752e6e2e485d097330afc5c9c10f17552dee228811108e2190c72a47978f2e11a25bac07d010610aa5b7c07f010612b25b3cb25084d2d561de84d88feb18e475587f49693131c59bc5b3045a1d8259ac4c907761362593c15702a230a2591c5830aee0c5a285c50b0b0d2c861a081a08fff0d3c3ff4b198b66145a53dc3c314f52c5e26581fd09b526ae028812c8fb326ac50f40c180fe3824060803084d709ac3ec4977842625da577c3450342067408c8aee962b33946288e11181d045e72e811694d30f6c5344b0d8776117423e460f8b62183a577c07f0061117e041845e919b0d441a788cc95c70d3c19b45798a2a1ecc31b41b183620522010c021033a068403f816101f63a3c02880a508bf0e840184421884213241d084dc828303ac0a0441b853a09821d6c3ad0835075e23e84990af2161422f8dfd03ae2b6e18c8315036e05222ecc0b50bb125de1a2897682df05bc0cd459f8b3e2c324d5c9ef069a26aa234c34f06f505c62348171083a12b24bbce0f15162b6a4b2c96512ed2b6e08c82e692af0d3c4ab4acb86322afe0828586957702dc05a836e956f0fec2038c90953f136c2c184c909960bac548c11900612a2e16482cb006129ee1a283bb14f50b3616682cf00611e0e2c9878281ef164c07b42f980ba0be253dc12314c925de4dc835912ed29965f082eb059200c2232c5b508ca0b3c2c34a2d88a6391a514c34f06a2256a408c34d102125ae4d7835912d525961a8834f12c926fe07e80ff0b0d22ae16783148fcf0d3c2ee47d98b2a29923ddc2430a2d1ed62148ad7082e386a3d9c5b10a251ebe1cf83ee8267))))) (q (q (q (ReplayFast.packedGroup 6 0x1adc17786fa8a1f12542ef8cbc8a0f141c2218cc08a0f331427b8cb5136632dc28384471991141e0e8803309de19943568507073210fc66145078d4a2fca24ac495088e141c31d84950a16040465784f7196a0414081802b158e2b1428784e10a06330428281ad835a0054074802d06660b842f6c16d086e12842118cc28a1f151424a41b7892e06da283c495020232bc0d68077002a13dc65a805d0a1602bc21786610056151427082a70a0912562858cc9020232bc0d684f7196a017403b80150a1e125475d8eb30a0e11fc2498cc109de30941f2450789ee32d4016850709de0fbc66044958206040421d84391982330c24a8c268a1f13846648507820232bc0d684f7196a00540158261196e204417044f7913e0414081802b158e2b1411784f71982141c287858689ef0414081802b045e0404657801509ee142e4d28cc48a0b098465b44f789ee2fca27eccc7046a32ca27bcac5158e1414664843b09c201dc0d1814d0b62161c27b8cc707fe13e42f64287827e0a164038cb0802b0a1c00a8cc9050a13f200ac447050e09f400f80250056068c0668261196e151400a88d68a0b141428549b588fe2b646604287996a0a1c65b827d136700ac13041a397e633140d189a581ba2fca4b8c3f513b50fce12f8cb683470fcc65a81a3037206ec6568cbd06370c6c65843f399622fcc4b883f292e7036c5f943f383760fca4b8c155037232b24b2ccc109c20fc2408c43b08722044660480782aa2fca1f9c3f3196113f61118cb888df200466343f3844632e45f98cbd06ee0a0c06c880708de32ca111c237197506de22283f2829f06dc0a7404b87fe139c025400d848632ea004c1af00b60bd40048ebb1dc23bb40068222801300240058dfa802b2fcc0e7850d198213f466380cf00720ffc00a806e92c3040c55f49579cf601ba46eccc903270e0c0c94147828e32b246bccbb046632ca466c1a90506184a463c1b9029122b606e806e913f0c1c65d48678f2a3302170c07905c1214e65b8b39195d085e071828f07fa085a1f1ccc509c20a04428807305520f8c2198435198233240328cb101ce266c65e8449195a125c31b48518002002c550481b80f610c41f148118a9a330a403c2331975200611d8cba89f3068c37944f5806633020d0c4f909e9023e1a3808f0341091e12389e9069a26923ffc99f14260d344f247db8fb625c41ac89b28fb70d441a7895e8fb3091c1a8834f12c11f4e46688d7069a23723e1c71d1022206a38ec71d100d1efe4b287d88f731b1441c47b78f6e1ee4429811310a11ee60878111118d1ede3ee87c3022a1f6a374c04d0b161634374412f80a204ba374c3a10dd119a602686688f3b1f4c456811310cd1c763ff88008d8b186c38e886c889f114436284a28367113c0d9479986a2255a3cbc98d13a60d34501478f93ae26541a68a088e970ff41fa8c9e805f006c01783ca833f048c0cf40738f621d7c039851d0e96147c5e987988e971494039419f868a067a3a1c2090bf11b1e228811108e115be03e808116fd150e1de8b7480e702fc014886f00e601f40408b7f0ebd01ce2a180730f7d06666c681551a9d04b60a98d1680e702ec012856f028e066413b80bd002e0da409681270d8e020c03e807300fe1d2c6578cfb19ee33e467780d1006a0a240d483ff086e3002096c02500fa005c03f812c8adf147429b419980fa009400b807f0ade04b60cc849d02591c8615f879685f714741ff82fa8e3702f405d83688adf15bc363c49d0e3515be00b8025024e020c03e807f0d8e02cc2b783ff0e4214743ce83ff0f1e02f403e8027037e32c468180d1006a0c9c56884e109ce08bc67f46c7802e0094093851d0e2a1e7436387428f3b02ec0128325065e051c67246c7817a02ec01286c7028e0da43ce46c781020c9c3638d150666345a3cec74b06661eda3a5c0810e9634043ce8ce28f6f01f45be8d0519ce1e760aa87148d8f02f405d8d2906dd150e2a186c70a3a14dc3dc85210f391b1e2a187b10a3a1b1a2a1c7b10a3a150c263855b0ebd152e05e80b10575150e05880bd0a86227c13b82ba8a871ec405f80bd017601f428e85430ab615dc2a283690bc2152c3db40b3999e02ca44fc7b1136a1d7a2a5c0bd017e152c013822f113e139c4b949b580fa02045d343d58af60f524b9c0bd017e152405e8027045e31ec27187b691d306040e148e788f60f2a451c5b3114509de03e80810ebe0cfc13b48a3845a145c2c18314913f329c2728c74913b2c9421442d1805e00b416845f5877a17d45834467805a119c61f84ac83fb132c0fe8b0690570d0c1008272821b0b0c08682d690072af44158be88f9b0ff420187cc8fd30ff45a847c58fd2200c08a87c490e7386c213482d8b12163424f47cd8f9a2f7a415c3fd17bd20a606e80db1739087e0e6821e8fe3166476882d4855b038c15647cd97aa014c33447cb851e0a045d247a9839a1c8e140821c8e3f2af4375c241154d1ba621283cc8dbb08bc122453181ba14c236bc59915e519a62c5858d0d9d1946458811310d5192e3f887cd022a20b230cc5b3063918561a6833506f2094436e454f8b1a38322a6c48d0c6d14e60858bb88147012405145378b561baa237c60305ed11b62e585d087830c8454b42278b62089c60e8030848f28644da835912e5085e21d846e8393) (q (ReplayFast.packedGroup 6 0x33040068445185d018e662805d000e33040068011196a0a045f9897300b201e41708ebb09c23ba40308cbf073e2f9c61740618076100c456405d800e33041fb848d197e33145f9803b0156001c660800d002232d42188403115a330c2ff81b7184d00ce003805d1981001e662800d002232d41408bf312e6068c10b803307fa10cc664828b09c2001c65b8081053e03340308cad00c603a402c86131d76300457285ff1dda001477d813d0435018e0d78062800f004465a8bf3001a0a04219897307fa0a2c27082171992001c031c6ff1979001e0088cb503a201e42198bf307fa0034140897300b200540d180071d762b94776847f04360bd40a48cac800f10cc5f983fd001a004465a8281002a068c0d78cad00c6086c3328ea10bfe2ff4003814908fe2aaa031c1af195a0bbc27c401180220a8c664800d10020772008ccc500c600340d18801198e01cc01980cc801b32e400681ad002201cc0d184e509ce3324660801f85321b8a008cbf3044201840318065195a007c65a8cc107fe030c142877705ea32f465d823d196600e403785ff00222372142c22117e6019466083ff00c632d400f82ef050a32cc11e8cba81872fcc110806519820ffc0318cb500c2007c28e83d501860bbc2d98319047a32cc142c21f0072255a061ccbb04420a1406181a315110a165f98063196a0194660801f197a0a34207828484430884664855319890a161ff828a844301cc5f981a30532331406689a5088a11046608cc315ea1aac73f8ad1007232cc1188cb5054e0fca0a3c2f5028d07762aa8cc683a700547964033888e30ba008cea10d4600cc0088b44836f0a044b9805909c2206c4288cc30c260f8c21a8cc709f63322074c2df00f6330a038c39f03a500360068cc680bb00540d18070803f03646584015805a0a4c660805d195e0054217843705090056662850b002a0a4c660801f195a32c40078bf2815f155c66240158a16007c65683330442007c65680af027a0bbc0db8cbd0526330402d80151d763ba40ee80e9196a0174657801f195a016c00a82e105e232dc0e68b391966097c1ba8e6f197107761ed8efb17e502be0db8cbd03ba0a5466480af088e177c7a3829a836f0a4c660801f195a03a465a805b002a0bd40ee80af1d763ba4776829b07b606dc5f9429b802a03a435b8cb4852b03a465a82931982005427786b704430174657802d00f6330c21f822083bb0174657802d0196077403d828599860886255842283bb03a465a801f195a016c00a8ebb1dda0774664829f0cce32da0eec29319820054277822081d3077414d8cb700f2005414a8cb912e6007c656805b054232f40d7861f07a20a1430986490d2e104c75d8eab019603a40d18cb106ee0d6c3578bf286b706bc23f84c30ba6071c09e835c850b0174657829319821284255848f1985077600f8cad050a0772143c155196107765f982931982007c6568cc50a160054074802b050e0774199c1a719610a1e1498cc107fa0004036837f0c11077602d86d50c3e3ce417786ad000e08bc27086a4815f00ac03c850480bb0a1c65e8333197201740d181dd199202bc65a801f195a177c5f98cb1169a1a9a143c333050e32e2199c1dd199202bc65a801f195a06ac03b829319820054074850b17e632c46628155086632ec36a82ef05ea064c65e4287815e32d400f8cad17e61124658405d92e6077466480af196a007c65681ab0526330400a80e9005a032c152829f197a32dc17a833300ba17b41ad41dd8a160a4c660843b015e32d4277801f195a06ac03b805b002a1a5c30f8e7f0d5a07740198bf3002200141f2813d1cbd07761498cc10876007c65681ab002a01dc0578cb509de1ada057c50b092a007c65681ab00ee0a4c6608015015e332465d823b198e2fcc271868e815f01dc00f8cad0356005402d83ed092a02bc0ee80e900560a8c11782ef050d1256149840f198111be2ef85d887db0fb4237435b803e32b403b805b06660d6c65843ed852633041f6840f886633121f6c50b09c2007c65681ab00ee0a4c66080150d1e2fca149c443005a21ba0dbc06f000a086a0d6c2231969041665881550c59017631c8eed03a20bd410d401f805a0a4c6648105003e06dc660401f803e0a4c66482a3196a017414f8cb703a2005414c8cb9043a139c66382a5197a199c65d82ef020232bc1998973034605341208cb304ea14ec25c87d280bb007c1498cc9054632d402e8101195e0a9465e829f196e0ccc14c8cb912e612540658077002a03a4016865d1dda3a7c2f68eba820b007c1498cc9054632d414f8cb703a20a6465c8973054a32f40658101195e04140818015158e2b142708503198206b4207821c8527007c27b8cb905260a5465b8cb509fa19741f684e1054d0fb627e865d003e13dc65c8295196a0a4c65b81d109ea007c065802d07d913f60808caf003e13dc65c8297197a0a4c65b8333052a32d40e880151d863b7227bc4f7196a0404657801f054232f414d8cb7066613f41bb8cb089fb25cc29d855509f913de4088973092a04046578077002a007c065802d03461ae466084ef0d6e0bbc3794495820232bc0d28cb0803f00b4283801f0d72330200fc50f1992009400f81a30a0e03340678495197a13dc65a8101195e0054277843b1962069431d450f8a1e141c2a3463b80ee) (ReplayFast.packedGroup 6 0x114424c849b095e0d1c1a180ab09de139c08a86230972213c4f78be514ed139e25c84e71072274c52a817b037e308227cc1bf021e13dc4e88ba314a513de1bd86990d3619dc3618af889df13bc25c893e89df13bc25c891889df12e44a58be50ff902ae1a38343015612e443640ab8686126c1a38499095e22bc27788bd0f9e221406180ab181513be277848f111513be27a84ef09d513d6729872889df188c25c861a88a3126424d84af068e0d0c19f845109de223c44b885f0e4a1f22277c49909ea13bc37084b9140513d625c892289df126c25c8a1e88a30cfc1a1834709de114448e891b12421fb4238c111165111462778471141e28044dc881902c6114427b86c688e313bc2c984f5102a204c404816308a2045423884f78efe1b0227ac10f1816188c4d744ef9122223c44b885f0cae1f22275c4eb0ca20444087893c89d720dc3eb81150ff5139e08787b889cb043c25244e3869e0d3443f44cd9a1a2eac69f44a5837e1c8224ac6890845123e311846988d2220c08987c688d30454087880a88cf278c5088edb14fd0a2614682891b5d078e0f581e2889305fc2344441869e396a21ec7db0ffd108e1a78336883315ec2b9857f0b0a269a0a7c103029d079e2c1857b0afe16140f3837d02e6144a209c5990b262652069c1a501a5103e1fd874a87e7106423343ed886625c20a1c5b10285012e1a1804a82f303440bc41c9806a07221f1c5b1183909ae2db826a87ab14b454d43d18b9215d42be80890a2e11142e58e270c2202920f9c5c903e50f261a28a9e859f0b3c56540218b9a0082135c59304d50eae31b8428809f013c71f40d381a623a21c5c04d074210941e44381870217421adce311bc10c162348eb51c810b161a682c4852b0d0414a41b38b4e3a4c1198cd0814f029c0d987f8814f029c24d89528367029c4a98305064e24340d988691286148c24e893a860b0c14053895306b6171a182c0a712a616a41d589428367029c4a981b30936250a0d9c1b312aa172418241b3814e254c1c5821b0e9a1274486891f127606cc3fc438b8ba611fc49480a70716254a1d5c47f1252029c4a985a50b4e25541c5c08912a22cf4299852107b637e41adc52d12990b1616285a2860b029c4a985890ba20d1c46540a791960c144aa84b3128e12e44a184530b2e172405385bb0dde1b4c252894d0b16383448a816310d10c163b8826d122a0d3c48f830506b6232c49885cb01321ed21bfc637084d0dbe2638b06814f0c94053435d845a1a42182c30506b725342c58e2111950cce00a88ca864b00544a6431b8222179a182c8690b9605dc48a8163128d0bf61b2886485f30cfc15986b285eb14cc540419983323232178cd951aae055464b42e18cba183404542df88f60a12153c05111cd0a7e29683248537360c6a2815518dd056e150822e80b7016c02c815a852b0ae41c7400f8866003a149c1a703850a3e2488c328517043c089888e850f394438286870da63962074c43f01d10a160288663079509a61d583ea8447006c015812884430a84538421f823e04640f8421d85c62d8210dc52b0a6d08663ce8219022204543fb42199066043c49c4217869a0d644fc420f833a01240cd420d81fe19620efcafd041e13720eec343041e29920e9c04901390746514896c836f09a410c41ad869a06fc36b41a386862a2c1754193877e11f20a3c1bf0fa1050e26683e70a21030e061859314e904161a18201078103a61d084228187165c25c8a5e815f00b400e8126815b02ac454810f126902ae088811310c502a61a08388814f147c4a8408f822a394c23940658b1e2f32031c5c91e160dba02ec34515e1012e106812505d500ce2c185770629005610285f8802304ac58a400d884a1d1a005c71d0f860d441ac8808800f0d041c54003809a117a000c00d197600041468cbd051e33241408cb9032600041408cb90486331c0e98cad17e632c40aa8007019e000c65982f70bfe3a8473c828d197a02b405480b9158e2b14177830505fa050c10f804b08fe1384433400380020a0411e8cb88003004400580010156074c6568007019e2fcc4088cc5196233240018155196a32ec0c98e871979002e00080ab03a632b400380cf17e60bbc005810519690046073800680173314001c40f198210d4664850d168100060e98cad17e60a1c0058001196a000c003801500f201dc65b8caf03be2dc4047865e8003074c6568bf3050e001c0678011197200cc1ba8603000e033c5f9806b00c6000402e40338016074c656803306660172031c1d3066632b202ec0111972074c6568007019e02e45f980590c263aec72f82f90bfe3bb4002847f1df608741ed89648067074c6568007019e2fcc03c8077014e32dc65784eb0c59004600581d3195a001c0678bf31962069c3168cbb05de0e0c001807900ee214a001c1d3195a001c65881a7198a033c05c8bf300b2184c72f85ff000600ec77d8b53197e0ff44da400b8016003665a80070446039a005c1d3195a32f40d78007019e0c6c5f94007800e3304006800b006632b40d78cbd035632bc03f8065133602bc664400b998a01740038cc100ca00340088cb505022fcc4b980150346018c65b80c3197e00ec2018061180217fc03d800b1d42330c10d843d05de2d6c0a38cbc8187001c660839f000e33044378cc5000e))) (q (ReplayFast.packedGroup 6 0x12bc347851488f30d0c2c781e70a1e16a223bc3430b1e0f2c04b805104f2079c17541f38d220054515831f0c5a15bc23b8411165604942d483b70932109c31b825c83470d0c5f0858f076e0efc2d481f308f2068a23bc6b30ade0d0c100801514562f842c7831f0d3613e409282db03e211dc3558579084d1ace100837d046e17ca355c6170a06097234dc56f04020edc1df847b034518b631686918e8623e2267c3e70a3511862e58b8708c2133a0a3c8471426051c4604659863e0d4442b81470fc508ae2f78193859219640c985a881ef2c8407d80f6842708ac77b41ff8246017423e821303fd1a3e71384268d130054475462d802a2902277c4ef0491091e3ec82468b03165431645078b021a442ea44db823e081c0fc84da823f0d1455282ed023e16a226dc3450a0e16a417342238592088a1e4c3c909b6160c3be462d8b2e16644c8431f8a4a147c18f8a2e83ff07fc29144d9898e2d5447544659666290212cc259014911562c6862c85f70bec22a8c9b0802328a1b9cab719260ffc6f0431f8e7a005429288e4861b09541b9424b8b320af45d8411b81f2231a084c465063e172439e851d02360054102855b09be1a242c08583097a1aac259854f1d22092c23d810882370c7c347830d06c6046a186c31f061a1a3c2d7851d0c6617841148299049a0c8c08dc73d08ca136418f81fb00e6082c29185af0b92162c28e8b3517361acc16683490236135423e468f8e7a1a6c28f852511c513562c584d50d1d1ade1a38af688cb1194357c5b7093d1aae2d785e10c66184614c861087bb12ec066430d863e1cf428e85af045a11941ee84c719a20e7c3b043038b5e0c74114863284970c0c186824a89b30c8410482e908f60824355431f88ca149428f831f0e7a147426c86ae87bb0f7439e46af8e7a149428f83dd145d13661de83bb169228821eec51d07b91196292851f0e7a1194517431f863e147c2928a2e863f1cf428e85b3045a3344263831f09b22cda1bcc4d90d650c7e39e84650d5e149428f873d1462249c18f89f306f227021e0c20907811abe357851f0e7a11943928a588d5f1cf4232851f109111962c5851d098e08b43aa83e307a2119435746b3841607ec01846af80e614742fc8731041600c2355c51d09bd1a9626484cb0cb11a6e26387408d2f0ffc1fd8c188d23046c23e44d9873e1362347c4750b0d1a26039851d09be136c1e185d487730ee426c466197de004a04fc019013d083e107809f01ed197e1b280cc8cb3049432c43d7888e0f5a32cc11d0061195e19182b9071914fe4a78847173227921bcc34f06f114f629f853d0199194608d803086f3390437c86950f0615541bc446388c6133a324c099033910e61598244842f10e410b89688c7700e438742178872085c4d6443988720d343cc897c8c6707142f0462d88b2133a311c5050625187e08481930061186e15782b50199184615182488c1312fc06646039c1203da2f6c10b166511ae1a3846a85a30b4413445e781921512271c5130e19088e11182ea82d30ae40b440138026138a086c0130219013e009804e81ab004c06a41dd802607720d1c0130345077e00981de841b004c10641f1802607c2267c013099d087e009821e8007004c00145df8026301a2eac01315f905a60098168844f004c11343c980260f2222fc01308bd075e00981d68ba7004c57745ad802625da2d4c0131515168e0098a7a859b004c16641f3802607ca2c9c01316b514ee009899a819b004c0664031802600c2291c0131bf9144e08a81110fdd143e04b82788a1706fc0878e2c88d7026413c402b805611aa283c013023e2a420a4c0f9029114164b081488027004c3cd44fd86820e3a27cc4f905d5017609184f900b90f7e21983de89f3161423e44f58402017220cc2bd0e110f3e1a383ce881f11f42c282e684bb09746558bf51bed0a7614e841884bb09742078ca4830713d40c181811a1513d6000817f19b513be1be827289cf1cf453e44a980ee1daa1d6c4a9087e0eb2209c5970825138e6fe847c8947178426144958a5a14da184c3090b0d04b60968c8c88230d0c5e7410d81021042056c10d015a2232247c58d0ba111c603c827f1d750bd617a8a8488d31afc2ee4451836a10fc71e802d1e49113e1a388c488830d942d644398f32271a1bdc1b51d210a2e145881286ab131c26e435380fa09d215fc6c50f7222cc087893e850f07ac74941c1840a29020c7c05309ae1b3a086c0ad038103560fb8203006102b6271889906b221c2055c0ad105e04543f94069895e0d1c1a1849b09321144055806901aa043445e84eb116213d4445410d8882123c44140d590d6110442e40698156114424d8343093212bc23f834700d203543f987eb0ff60d3c0b1828681ab06fc06a810d122e11c4489410d837e2dec182894881ab24f4182891080d30afc0df810f0e420dec2fb835306aa01a44e88781139a164c2de876d04c61bbc37686f70ad20b0c32086d31c0618c40c7815901aa3b8473a8439094501a61aa83530bee043c0df87210c4615843c589c513be1ca436086c91c0618cc33e815d02b204340348ee10baa10e4227437b821e06fc27c84f706f6277c34c85e90e510afe15f84eb022a11a424a8163105d0afe15f883717f6202a15fc623107e203c39482bf02c61b0476f8ae28157) (q (ReplayFast.packedGroup 6 0x47413c849d0822126461180ed06d600743df81991085047608e82ed081e08240a68a40823b11ec092811d11f208242ea84dc80172e0c03e807f162a002c2fd8714818f031c05a82ba844f0aec36e4213854239aa0a1c2270426050a172cc951b2605546aa42d58b1e14bc23184da825b04b46a74279867a0ca4584857f05ca082419e832916120b541ad8b09067a0ca42bf82e504f2126c2e58e270afa15d42e482b1047e243c30b8511036d0d6e052816b0cb63c021a6cda307fa36721a2c4cd02ae0554676432b884e2c9412e402d805a0f2a13cc32904f10c965d58c3684f309e41928bbe86170c2c63743258afe2c2213cc32504f2082424e8b0909ce185a192c33d047e0e3a186c63704b90c2e6db83fd1b750bee02883ca84f309e424f42eb87aa23e2170c47311dd09a627f8268854b0a9418642db806e00d4000425d85f6097216acf01070d0a361b9828c85170d6c1458cd71925053623d83b702990b260e682e10e450a3664a8de907fa378a145cddb07ea323a143c0cb1db1077602882a7005a04a2076c1dd01d905ce0b982ec84af095c519427987aa0cac19e8f1b071d092e2d3832d0ea5087e2e58af68423150c1de85068403108c224817a83fb0a8c2f041938caa15443d5416f8bea0ef40fe8211002505360c982e680bb181c145401d863e00744ba85bf0dda380c469805d002a268431389a90fce258a02ec99d003b0174125814d003a12e432c8904803b092c18f85990b721be434a86ed1c061bbc343805d00d205bc2c7801d040218545cd828682df01740a6831f0b3216e43778677014e38ec24c8bc8829b092c18f85990b721bb4701805d029a05bc00e84b911b60d3447f85dd120905be0a6831f0b3216e4377867700ba029c24c8278829b092c18f85990b721be434a86ed1c061bbc343805d00d2053400e820102de087c30a828793ce0db44f6416f829a007402e824b063e16642dc86ed1c0612e453c836d14fd0536143805d00d2092c18f85990b721be434a86ef0cee16dc19880a705aa07ac0a6858b002a05bc15487ab1736296c3d2884c829b0c7c2cc85b90dde19dc0a680a6850f126402e424b91c2205c18f85990b721bbc33b824b112a2e44053805d14220a1c4ff8601095e2832143c20103fe27f2125c24b003a2854508821f143a1da44db424b80ba205c18f85990b721bbc33b80a7142238ec12589fd02162c444ff42798fc61e94477421f868a07ce2c58b9a83e3130430441df87f232520d6c4810791067e28984e310c1017602e86ae829b38ec085846480bb01740d6899d11a61dec0a683bd13010536102812189ba2b0c3b984c90242194202ec14d11ca05340d681f10b6e017419880a7073a042c47f88f9161a0fbc47883db033e04f43f1419f9866354202ec8f9041201720a6c14d13ea05340f88581063e16e43768679144a207c16289c282df09cc31a8244829b06b41a381f10b020c7c2dc86ef0cee16dc0cf8331014e38ec0858b33148628e41ed814d027a209a0a6c6ed0d961bbc33b8489089a1ebc6a8814b02de05320cfc19f024613d4100841100ba087c52041ad835a077c0f88581063e16e4377867703e6029a0ffcb070a8607fa0efc1ad03be08243af88eb160e07fe35285f483bf23e40d6c1df035a08140f88581063e16e437a866d014e07fc4bc887d13422014313899307b62e4c4d48567072d07fe1ce810b0bea209c11188a683bf06b410281df03bb0eec1e1847b03b9077e1a18be103be049427c41ad933a0c7c45f8843142206b44f141938b0a064a007c0d9001d017602e819f03fd05c6016817084b313241dc414f8616053a115c45d0bdd06ce29381b283bb12040ee42238b322fda06fc0df119900261468008841b101c3e641df8902077a08fc5ad023d07c60f8899d0a52005426c41f1803a029c0f8820d073a29042f688f8841b14a414386b083e31abc0f888f90a5213620f9c73310ad07c600a81f3063e00742df81f104b21bb433c86ef0d0e189c259820d101a205c3ea883d02c6121a106c10f116e2254162888883e7007419241f1863e1aa405341a3821e210a0b9c05113b901760cf85a2809706fc5ee401d8d220074159832903e5007600e869104020d0c00a862d0ade012c0d186b304860f3c2f9827b044605cc04b805d03e20bac094802d079612bc43941f18b62160c26785a880bb0d0c2c78b9b00b9068e100834308222cac16481f113ba025c13d81a304f107c623583cf03470abc130405d863e0414115404b8d2218b42b7801d04020d0c5f083cd08b2012c2e481a300ba17c409281f108aa0b6c0c983f307ce0ec420b81f3056a0abc26087a683e708042f9837d0419012e082834306d6012c595857f091d012e22c85b1068608045f0856f0b1e1acc121821f0be6012c23081f108aa1de40f943cd8d220d0c2c78b9b0d22041400a8259863e08ae20985bb0dda1be4701869508ce154421e85d714fd087e2c282db04550836100824483e7161c12c851a83cf01441e6401d83e61a4410083430b1e18b42b7820d08222cac0f3847908d600744ee420d8686163c5cd80150d5e28ac18f834304021acc00a83e308ee15bc23c82eb043e088c2158279012e0832215c261055e13ba10fc56f04020f3c215821f055e243c2bc420d84020d0c175856f0b1e11ac111820d0d56) (ReplayFast.packedGroup 6 0x169425e80fe813f342c62d81531a79023661d818307fa02ca019c2bb053e127c19180af03fe042415d80db0542045c07b81351b7a082c177824d192a097c6e586671d4217fc019809f014233840e4808d03ae08ac0a5408d811a364a019c58b00662d5209ac26b02120c8c0f5820b09ae075c08585b90dde19dc16c80a681ef162c191824501ee2c1c019c3810065036e2d7836303c102be15d829f093e0aec2c58e2f06460aec11681ff02120a8409a81df059e08a405783ef05a606b411882ab01b506b607b8131877a137a06dcc951b960bbc6098dcd029204c406d827f1aaa35d417281ac85a70c8c11681df047208d460980f702922c1c1de8b2301120a2c1a582570f060bc441142cf85760a7c24f822d044a0aec1918b0d03fe0b2c105823100260b3426a830f07190b2e2fa80f683ff0aec19182a103fd0b1e31d8afe85770c8c59788f8855710bc1f885491bc610ec6f542a582121a0a0c1c1831ad2060c5c08cfc8543081417c837d087107fe24a8902822f07fc08b42598a52131c12c8b3683ff0d8c2d7852903fd045e29484c70eaa08b458c8445022e0ac42a34117845a131c2d9858b0a521d541e882cf16320de408b42958b5609de29385c684a314cc53f40278b66009a073c09301cd07fe1ae88a3092e07fa115c0af07dd04b6057822a813f13f4054829505620d84096809e84970b1c55482e883bf077c2e7804b89720d8c1eb84bd0cae012c066422f845a1c42013c0270e21089e00b802907962dd210fcb6f096203320fec1f70bbe2f0c06a408181020d4a04fc1fd013e3822107c85703ba23ba103c1211481012e1b185af03fe172419182290096188a0ffc323045a0d7445588c683f30ae41588277019907d6180816483d308ac30f41ad835612a2055c17d015505c623e80550cc104b65c584b10259028e421872514ad02865ec80a301422c4c0fa41218d1203de07b82070b921adc47540f781ee1264090831f04d616ec37686cb03fd048618f81ad01ee081c4758347171a048424c826b0b761bbc34383c307760b34002817108b607e4018815f044a07a412880a706762722104c0a7177227b207bc00501ed081e5218595000a029c4538827173227220ffca23148628f45168a3881ef28dc0538725104d027e04f80f683fb0d0410741f9883a12b20fac4990bb1045e294811683c322ac463831281ef03dc301404b864615dc2c18363009618ca0efc363071106b60d6858b03be0d1c5cd81e1003a108471080a5054a07be159873a83c3077c0d68347043d077e0d6801d0682162c717846d0afa108426e80a50042398c2b241dd822a15842a085b8835b0c7c00285bf0dde19dc0d641d18d3e2fe20d6c0a7114e26045c8882681db03b410b83db048d067601581e083330d9c32f415b83b62aca082c72911dd009e07c8ada800b009c002810505d50016002802707aa172403288f8829b190c5e0409b94d228d2013c09b000a041401389028297378c0ef8dde8137163c04d83431735026e013809b041223ea04dc14b004e23ea00dc01b0135052e25c814b1482009c1ea8a46828733c46b24129845e056c0fe40ff86d218ca013c279004e041400e402791f2082413c802706420b1c174814d01fe13742bb814304523a7418b80f91e5903fe47c8209004e0c8417488eb03fe01441638aa5025203e40a6827901fe134c5918abb155e093a07fc8f90412009c19082e911d607fc02882c7154a04a407f83b302160f042e681090b1e161c2c885b90dde17a417041898b6e12e424f4173885a012404d842701720eba0a6c8f90b6e23ac25c8209029707fc24f4143858e0c6474d82c7062a09e47798244809716bc1b282290629009e13c801c804b06fc0c4400b870a306a002c279029a0824005832d003a001401281ad04860f3c523400584f2002c196801d150a0b4c0a6827906d60824005832d003a1efc0b9808905ea36a40a180050ca63a840cc80270bba1c1438586870d2a012c2908ded048608ec6e7882b1b820aac128839b066a27aa0a1c01d0286052c0ccc01d1435009e00e80271a120662025c82112f6012c45041999096268c02588c282e71d0c0a6414b9202052c42c414d84f2002c196801d14f9052e46a835108d206fc3f24143803a241a096c4b50199048e23d81dc823b16c424f4119868a0c9460d40c188be10a2005c00b07aa0302005c27900160d0c01240c180160d0c47c400b80160f540b98b2b11f1002e005808904f200741b5811c8017048c00580c1049604641734123825a0bb4104824b0182048a096c0c104960464005412384f200743df82cb02960dac09688448233048c24f40c18016163c0b98aa505ce07e4103811908c205340a184db018201f40ce414380520f9c0a1414d801605cc1738119154a081c0fc8743093609e40cc8029029906661b582d5003a1efc0f64173801615fc744414d80fa174a092c61d14b500160f7800503e903b63c781d106b228a44d840bf8f2e25ac1a7835112b1009e00e82f51506285c32a89a2804b0074481400b81da15bc13c80ed06d602c40058017004a04a423d80bd004e02fc1048355044d02fe0768029017e005c012827906d6002c094849907d611ec1458a2a81db03b4595857f00c903b617580ed04f20dac47c820902e60d54044801d023b1efc17a8dd881db)))) (q (q (ReplayFast.packedGroup 6 0x112c04286bc8093028429889e10d6900d6050817d006a33740c88d831ad606940248db51b7603840e1864d1dd201fe2988c6e809300d466e8d83032235ac0d2817d014236ec07081c30c9a3ba40248c6f06163cea024cc6f006a33746c181911ad60694050817d1b7603840e1864d1dd23cec01a8cdd1b0606446b581a5014205f46dd80e10386193c2038dbd08f6063c024403582fa02c46da8c6f1b0600d46b5807f01f636ec056830b073e0a9c08f81f2806b360c637803501a205f405089bb01a502c60be80a118de13b46dd40ad81c2028401a8a8c810b31bc05086d8809f001409740498c0a036405082f71b4900ee28f8844801f18dc6dc4003810a0494067800f1b0602e40018db518de04d401d86050c9e070c0018db5024a04d4637803b0c0a193c042800f1b0602e46dd80cf009e33740728db10092155c0e38dbf06ee11bc6d94049809e33746c180b51ad605fc6888049010a03f40018db5026a02b40928c6f007617fc34e80df1b7602c425081d51b720e9c2d48126816b000c6da8125026a31bc01d85ff0d3a037c0428dbb016a041c0ba84830261013e0018db5024a04d4637803b0bfe1a7406f8d83010a36ec05a8181009e35ac6dc810702ea12840ea40df82fa000c6da8085001e360c05c8125019e31bc09a88810075000e0018c6e817306a40d38db3029e3512027c1850171000e6c181031a8a069c09a8059010a36ec06783f71b6e10cc02780e51b6203e477484711b5e079406f807b00ee36e46b581070005037e0428d8307ee36dc02780e51b6201640818d45034e36ec21980cf026a03e477484711b5e037c14e8db281bf360c1fb8db7009e03946d88dbb086604d402c80df0bfe046a081c085001e040c4634135801e02142c1857b016a2d8c5b28505053504c625081d51b7104762468db6823731bc07cc1251e75003e6c18c6f1b7612340078db6817304746884085817202146db8d83009f33746378dbb08660494067804f0d7a112a05cc12518de360c0508f3b017217fa007c47f0922003c6a240b98d46021405080ad1b6a360c0728db118de36ec6db843300be04945b18b650aae15746df8dbd017236cc37f84e103422bd423a8b1b1b7102e61a5837701be0e343c640ad81ca36c46378dbb1b6e10cc06780b9016e2b3c27085570a8a36fa050cd83023631ba042c0b916c62d9407c808519ba0394126408596ca2d8c05c80f91b7a0fdc2468dbb014236c463780ad0aa636fc04287950bb6384a042cdbb010a04940678b6316ca140c09a8db90862112a056cd830d7a1aec774860d026202b209ac42d075902866dd8b6516c602e405080f9891a09a459e40a18aba36f2027c1251b7602d40588b6316ca3acc77481790536055c0508d1101f2052423f85b509160fb41ef8db50722014423d804f026904c609280b502f20a6c2498148824b36ec18583f71b6a100c637411d82fa06046b580fb0c49046e14d81570922046c68840ad88163442050cd8318de0a6c0ab860b1a21026e2f68bb8811f08140904069821209b2031c5a70239011e0cf881d1136043c4924043801a00842c58015040a010c58b855b09be04c42bb83b31c42011c03487af00c6125404d80a106d60014095808f015a04941238521042d04966938d2104ae0ffc60840ad843214840cf89f1124a26f410b881d0a16226a047c12b1d020dac69a81d91a4a14cc09280ad014e023c4f640a1814204a4157824883b30dac1238d248137022430880a080c704c403140478b1600342e84043801a1024002852d002a076454081ef09a61324006858b0ba201a42278a6703ea010c1ed809b13ee24ac4e284e51041010e0ec81ef0a5a005426484d3040a00342c585d116ce018c02381f505ea01a45338a81098a010c10441f5896621ca021c5a10a3a13cc36d86df0cee1a4c02140478a5a07bc2698005001a162c2e88015099615dc102820103ea04a4198842d04de0912021c0051bca37cc6d6823b04860cc40238ca71b8e374c17782810d4e010c2268488841307bc269852d03b200545b3820905ea02246cf42098a5a07bc2698005002a2d9c0fa83311b1d07d6102852d03de134c006858b0ba2005403185f500d2132c2c1820883b300340ec806915ed07660f784d30996160c1028015001a162c0fa85f5091e388400e81d9041312f40a4842d060609bc11841d98a3a0014085824b041214740ec424b814e2ee47324231810206ec1b2841b04ea024c066843f084d04362c9810d094507d6296849e83df0814583852d001a162c2e8806380d2127a006c5c90afa172c2e68015040a156c04484dd00c60294006827b04860592031c57f0aea17240f7873b00c60dac0fa82431de900862c580991c1a15f401085c28457179471e41e3869e02640f186990cee1a1c0bd862b066d078e76d82a90c920f3c0af81e284430364381420186aa02220ffc005014d07ce23d89aa83db11d41e5414b829607b41ff83fb18b507b66cd840718ad077e1a081f283b7169c13b41d78cee17a416b85690e5906b625d84bd088203320c1c6950cfa1a34100414b869a3172035c2db00d504d612589aa822f18dc3d7842681ef0b441f540ed88621ad201dc03b00da14c406c8d8681b700ac0ed40b3844238da016c5c906d6029420681ed01da18f200cc019005902be14b8e368143) (q (ReplayFast.packedGroup 6 0x12343dd822e81f703ec07ec5890b1614ba07dc0fb097204042c4808901f904062c4858b036d03f617a8bf081f716340c4831f01122fc42c58a790b1616340c4825081f32fa455e80e510061b9c2018bd481e32a9c077cbb307fa2eba076c5cf171a152a075c59d06b238e2019c005006503964728a2b0086288a070c7e703061c2a03ec7f100fa03d2067c34703c5002e0058697019d034e00280d301c2029c39287d481c3001406bc6e1014d034e002804b0062007a064c005119102f625d84b3035a024c56b8428816b17240ce8128816302d412e404981c201b4024404b8162029a024c4b901c223ac0ef84b3009601240f580d68093012405e404b81ca03842c583630192012a05ec31f000a034a024c36f00920b2c1de8172809718cc05e804a81cb001425985af063e16442dc86ef0bd215dc07080d111ea03940f5810b00920412072c31f0b5e038400280d111d607ac0ef85f501a503862db84b9093e163471188f881bf16dc29740d7800a0342069c20f014d034605386b111a5033e6968c15080e34ba04fc1b303b5011604f81190296101c1fd80451829032e11681b10c31032612c80c901061bbc33b812103d63c544e4400d801a1022064c0050665008e0118e66818b008c2f540b98976043205ac5c5051500ae4d3802b04c102960df88b4813b29d42d2809d0eea20ea04eca2714ea126c2c4809d0f5a2974197874d009629ac59e899718661cba04ec3d914e9025620c878512b9021e45d86e114a101ee0908079812a084402440778226075a03ac21d05c61bf2032c24f016a0c22011c065004616fc18f802280cb001405386ef0d0e10543c4402380460194002875680cb008c3de809d093a126c069875a80471ef424e87bd00ee01ec032863f0da23b7c0118ae1094e114c24d879e80470014011876f082a1e1a032c0050046027403b807500f201943a7876f031a1e8203cc09d010e01dc03a87450ec606343c84065800a027403b807500ca062c06781bf0e4d0196002873f0e9202e43894023804612cc3e04023810e1ef404e802300ee01d403c87510f121e4c19c868b0c8a0194053818d093a1e8a04ec7bd01920d1c2fe807b00ea01e42e580c5014a2b4c04e8adc814b03140b085cb0132034420d8261014a032c20f40d1818a01ec03c845117090326002849d0eb61d5c38b811301921d62043c7bd01a20d0403d80790bfa172c062808702d60276335809c81a31ef413c80d1014e008c24d867301a701dc03a87390e2e034c3ae402380460312069c14d031903463de849d04f21d9c3938749021e03243c040cf80ee01d40c680a681932c0c20a40b982262c0204fc143013d02d612482ff049d02c647787250fc502be3b28ae915d6174201ac7c5006a21d4089885a815b29844ea834f140d028e22d8b13071612b201dc03b1081028614c80ae813b172c115408f874607b2042c54302dd020e08485be80ff3c540bd807d83d6042c2fc82ca80db0814021812080bf0acc17c8205181101461938294809f171468e4049960e0482023c04704320f6c325404582a230c201ecd2f16d634d201ac111021e2422018c021011d007e05181fe8037058c783400f869e0a92001cd83001e0c2c05080351a2231bc01b80d900da17fc15b8e79003636e40078db7086e017c03d801f19ba000c6a280eb034e04fc3098049036a06ec6b58db306ae059a001c045003e3374026807d007a28940078db7003636e421b8399014200d46888c6f006e036403685ff0d460f842d0805f00f6000c5b18b65037201240d280b9035235ac6d98101168614ec1888dbf074a13a401881cb0bc603bc078856b08ad012603e801b1b7210dc1cc86a307c2017c03d80030c2609f40668447010901160248db4807b003c6db801b1b7200d4688847f09222ffc04e8d44801f00d424683f708860fac1d4847d001d006e00d8cdd1b06007e01a8d11030a007a00dcdbb007a36d4050807f00a2360c6dd80351a2200f46da80ad1ad601dc0d28045009e10fc041800304fa03340dd8db305120a0c6d882670036096a027c0351a22360c0568d6b034a01dc21f804f1b7600f46da8083000639b4022827d019a06ec6d982910512094c6df404587ea10cc1c9805f01c2011430986a1076902b65b18b65015a06542e840ad89560dea027c43f1b76360c01e8db5006a3444027847f091a12446db8d4508660fd44ed809d9c3e0502027c05118de02846dd803d1b6a14c4302864f0866017c6c180e1010600d46888003009e033413e809d1ad612ac20f409d80ee06940bf8220810b14d46df407f810a17fc03f408588fe00f46da86a307da0472028c6371b6d00f601a8d11007a337400f81851b0500f60268003084a02742b283a116ca153c1e3401f9b76035c01a8d11007a02845ae8c6e801f003c1cf8dbb07d60324028801f1b790146007818f0f5e01441d583c50242149c5234051873e0134278401f80e6000c2ae85531b62007c6df404f806a344405081b9036a35146c18d6b02fe0a4a007cdb51b760284637800f0a6227840764035806a2d8c5b28085015a01246da805108f60e7c02786cf179603f41d5889d098e183a024cdbb010a31bc02484310a9a36e2056c003006a074c04280ad093211ec1bf40ad800600d439a8b6500ca04aa042cc6f1b6e36ec185843301ba) (ReplayFast.packedGroup 6 0x6e000831f067e00e401d846d000600fc37880f50dde043c343801b101900fe000803b067e11b40018e2112be058c0de403b863e21ec37886ed1c062e7c443403984f22532012c28b01c9002629080e4800729b447a8003004228f2001c83d01ca000c0048a6f0012000c012820511ed00960048003004a28fc1de85f5160e010c0b94003917600e408780c3000606fc28c84f704c616f41118b9917261bbc37686f705820b0c32086cb0c62016c0ae8159007e019c0d7818702da18e475580c5028a0f4c2b140038006283201cc00500122524464806d1289009645d8009000a000c0558039123a252449a81bf0186062418d85bd14ea1bbc37b83050cde1904318802502b206ac07987f502d900e6004808714e5002624d80090076127402b81bf115200e420c8879092a22e202bc49b001200ec24e8039000627fc20c896f092a282a01dc003014a2812004c039093a0024002812b0936340c2e2803b149201dc317815d064e263c15e8719080a343201dc003000a127409580390012340c02b805900ce0c9c01d862f0d9a056409e8137027625bc4c288790f0a333438485610d920b04323802502da18e406283d30909015e002849d025600e40048d030b8a057431785370077002433b8e3b0bd233344c24039800a00e424a89448073001424d89410006247443181bf121604f424e893501561c045e04023863e14e42fa400391ea0034001802314e6012453a8109000a25144ec88b9034618a2011c003092a29b2004c10f022622a2001c00314e60024002802310c6035c49a4023810e00260118009063e00e4042810b03fe03d44cc4039840e07ac002892d0fe225fa011c02301ca149406488d110aa074447640238012001418f88d100fa2322004c997063e00144a288b901ea043c41d4003893a000c0118009149e265c20c883a8047126c52f4009893a027400180091152261441782bd172219d433c80eb13990026001800d012a1f7a001c005128a0034464400181ca00ec01c80030b1616242c6800115722a740048aad0046092454c852f039a138439182c90cca2a1c35686690dd22ac455a843307320182011c58b0b1a00040048aad15721cac1cf8ab107f61c7a004c0011572100455e86eb00022ae41fa8ab108022af42c585890a5e13ec560843509c200ec0718039153a2a6405d8023151e069c54a4001807600e4001858b0b1220a40008b7300ae2f441fc800917b62fa429784e11766090405d8b5716161ea475085ff05ee055459d40578002015c5ed83ff17d201ac1208bb280d7162c2c48be90a5e138402b8bdb00722dcc01d858d16ae1ea4164866515be1ab43748be3073210dc030c49f08fe0f9202bc58b0b1a0f1401c8b7300760e7c334872b113a2b7c5ab84e10591000601d803908060ff4203800116ee2da45b680710aae2de2000c3fd080600041068241175a16340c78bae800300ec20180390006162c2c482490a5e000408183f7169d000627083fd000620a42c4858d0f521974750860d0bfe0bdc000807305e500062c585890b1a163c142808b00022bb40a9849f09222c12000c58d0b1e162c14283c50cd20eac000849302a62b2201dc0390006162c2c4858d173a2a8c5af8829007617fc75080e508060ff42038b95172e2e840c780710a5e2d1c3e58c288077000c2c5858d0b1e01845ca803b0a1207240378b4715aa00dc5738b8f00ea198c095809903cd00ee0018061172a162c2c683fd078a2e5c1cf866905f60eac573806b0926054c57d403981b2162c2c48039007606dc5f4403b84762eca01cc0ed0476037400180c701b2173c01d8375064618d413980fd17422d645c4803904fe073c15680570ce100ee076823b018e03642c5858901f618d418380ef007615740018afb02aa2cb2077c003174203e407740fb81da08ec00180d90b9e037413980fd1742155c07d8bf10452071207ec58b0b120c7c47d40fb800615b45d0855717e20a8c04485e701fd03b600180dd01b203f412740dd800608cc5c78233046a15745db40c7818e2af400180dd1545036607d80ed01b214042868be901df155c5f840d981b203b4080823b01dd040e3f48b5681df03bc07240d981da0362080c80301c903ee076800317422e745518501172e03c61fe80e481db000c0768559173903b606e85550aba2fb428680af17b503762ae8ab881b32af4063c23b154d02ee2c4858d0926127a057c3ff01c901ce246849e801310142008ab8800720b424880730012000c07d856d0ae60c641c1861880e7002411680fa8013002400182b9046e08e45db8073056207c42e782130711002607d85710ada039400483e90a2e090c0784009800607e405d800305720ac42e780af018e08fc1218b4b154e00241c48b3102fa2a4c16340c7800603ec2b8856d157a145c5db8b77167e124c1c180d9161e0e545e340af81f6000c15c82b1017607c42b8851d04aa1eca004c58b0b9e16342c7812b015d000e07d810301ca08e412180ed0202138423f8bb3154e000c06e83fd018e2ebc5d484fb09262eec57f84350011040e08080e50dca2edc5d98407154d031e063829709720dc2076c10101da1c6c0dd82af0c3612fc1b840ed81da040437240ed855e0ad408181f100e603b411f8bb6820704045d48589003a1efa080c0fb045a15c42b685730922))) (q (q (ReplayFast.packedGroup 6 0xaa01cc007005614ac5a0402b800a2ed46f0800b004a00560f982df000e1704269803e801b0014053800d005620cc3ee8015106100ae00189ff01c22032006c007000600e401589ff037e17dc087803b0b8a0014095847f008226240068533001200f2020c987002a233a01dc0050256340a01cc003000e0c9c002812b092a27fc4188937006706fc0878d028057000c00389ff005600a452589830a5a001419380511a5224cc5318a4d01c2272a015c8350006001c4ff8029000a24cc2fb8001149900a624d800680470c9c00340178f5e346400b8d1c803b14b4003400f80161ebc007401b8036346a007cc910016003c6f140138f5e375400b8dd6801f004c6f0400b801602bc00e8c928017008c64a400380160cbc00184fd0152059402b4003893612743a6832f000a000c095800f1a3e00a468c804f002e303a014c49d000a04ac19780030e9a126c0078d1f0f5e346c027801b81e2303a007c00f1a321ebc68d80af181d003e0078d1c8007006c00280270f6e006c00280270006017c3b2401b82160d040cd815f036a00a400d80a9065e001a014cb8b064613f40b484b702ee00ca00dc10b0682006c0cd4027893a001a011c0f11bd1007e24f80630b8d00761fd80e4802f100c0724013880e0392007c40101c900361ed80e48007000c275400b8016000c0068a7c8017000c48140078006001c4818043148d001e53e80038026007400380830dde19dc0018016800f004c0118003000a0d2402c801301061be434a800311fa237c00788d88007000c0e082068007007c003800304060014011812d178a0b340fb85230212002c12086170932081411e803b075610b4214847b01ce009c2d781ad00b5009e21f8023003e009c1bd84c3037207a2013c0e5000e008c00984ab011a224c44388c1069e00aa005c00b003e12640728027022e0a32013c01f000e000c0028023025a2f1406a8109040a16cc11688ab017a00e2005c00b0006081406f400b803e001c0018203000a008c0968bc5093208140fb8027001607f411a85b3115602f40204027846a001c01185b705ba009c297400380da2f140018097003e0efc0038055021600a2001c01f000e01b400181090b6e0114025852f009a0abc15a8617091e09941378171011e014c074842880a712d410f404d8b6e01b4001852f008a0922025c5b7000601b4297802300da048c001832b01c90116001804500da037a022c045000a008c00f812d000e0894291800300da042430b84d100c9011600f84990006045c0728239046e0a32001c01f00da001c01180050f62000c022812d0599000e03687b10006011604b801f077e10b2001c01f000e0014011806d0026126405e802b015a165c001853f1181000e00f8007000a008c09680bd0932004c03685b3045a0114065802b015a0c7471280830dda039409980030962028c1f5808d117d00ae084802a808b001c020c10900730d2c015c0690046004c0a340238056008c0038109000a029c47c809b13c500c61288a788057008c00f80070212001403d83bd03d607ec105800b02161cdc0534029821200144f18bb9014d008e520803111d5005e00f8005002d004e00380830dde19dc011801f000a236c00988f88047001c15d83230541007e00f803901a60c7c00a81ff0312008c5dc89d30b36273a011c039003e00c40028e8080373c4400d400f9db61544007401791b6004e03f80a680172dd40094001802e23ac00b800b016e000401180410852008c25980e880030004011c0e50936109c31b80b08003169424d800b016e12745e284bb000a172402c8023009a065c00083cb0096066417e82a3064e0782000c00b093a0fdc1d9849b01420394259849500061694002828f013e000429680450492029c40681eb1e2a19ec34281391069008e25987b480172f1425d84bd09660334048849d0936005c00585c50046001409580e50f6e0d7a005c005093a00a424d80e500160c34213400b82560fdc3b2800a8053039424e801700560fdc2968005025600a2015c0e50c422d0405840298f6e002a011c52b1679005e24d80170976018200bc0170b9200ec00b85c90966126c2d2849d00ce039401180b1078a014c00c80c08047081400bc023056a008c25d80e509361274015801700520fac03783c7016101be02182268057028425e80cc8047008c2d28275093600ac25984bd017100ae011849b04ea127405b84b30b4a172401540238046127424d8071097601ba038c4b30b4a14b424a801500020922037c0e5078a02c4030c5a5000a172459e821b00c1008e04080930046127424d84b30b4a01bc2e2852b048a000425e822907b901be24e849b096616941248537000202cc25e853c80d712743b24001800202d2032c00100c900ae000802a80cf000406d4061800203da02dc00102b501660008b9a80af00041c0404b800230aa024c0011c1900fe00089be8077000413840238002388a003c023000a001c0f5820501a1008e0038121004601e400381210046008401cc0050095008e0038039000a048418f80a7004601f44b14039800a00e4053898b115e088c41a4039863e001405381dd10fa2f2407a4007803a001c47c401b800238ba003c01b063e00e41598007069609b201cc04914fd006e01c8049063e006c4cf88c1057a1664727810f108d) (ReplayFast.packedGroup 4 0x1e15e87050e0e1c2c33b86810d2a0b5c5f5859e8007008c00080070006011447c4007800601140028007005a000c02080090052045c0138005002900260028003004e04ac022882500322294019892e800f000c0208089008a00c45de804880070a3c00780070052000400183f1050e004c6464003804e0014001800900020afc01480170022029c0238c91006e363c38781150015004600280270006004200bc0090006009c01480051aa200440234009800a009c001812b000e345c0008029050e0fc40044007800a009c001812b005200040038c0f002e001400080270006001c00ac12b0013006c0044007857e00d41a8804b014d000e007802900060094003801d0092001400a8b150fc1001e0038024801f009c01c4007804e00a400f800e80030004003402d80d6001a001c0030059013600188e08097000c02e4045892a001a020c21b000d00fe00180be807b157c003403b80062842017c00312e900ae00189fe8033000c4fd400d8086209a005c17d001900260138039168237840058007004e0024012817d1b2200ac002852d003200bc1e28f2d1666354c10a8da70c76324a012c02700722d040124039800e126c295801e8013001c24d80270056347400280391bd2007c00482188073001c296806a8057001c01c8bd71682)) (q (ReplayFast.packedGroup 3 0xac00780070cfd002e01380a70012044c000803e801307fc0058009000600ba005c00b0012000c469400b8016004c00880cf0042278a008c011002a1e144e44015805228e2009c02900160024009800312b6129443b40138022002400187851302010c4af40118012000c007c0271315002e01480270012000400580031319002e00080090016000c3c2896680170024000800313290026013800900560af438c83b3009a00f401d40099c7619dc34c86751c06064c01380010012002c0148a4c8017009c71d86750cf204f4162859f13a5002671d867b0d0a19dc34c86751c0633340148001032628ec530804311e5) (ReplayFast.packedGroup 1 0x21f8c00180010019000e4218001800a000c0138009014e044c0008a5b004e002c05380090226))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24062 : (runProg 6 (evenMask 217) (s24062,get4 s24062 0) p24062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h68 h76 h84 h93 h100 h108 h111 h112 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u111 (R u108 Z2481 108) 111) 112)
  have u104 := (R u112 (R u111 (R u108 Z2485 108) 111) 112)
  have u128 := (R u112 (R u111 (R u108 Z2486 108) 111) 112)
  have u80 := (R u112 (R u111 (R u108 Z2487 108) 111) 112)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s24062 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4800 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z901 84),Z5615,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1830,(R Z6729 u68 68),Z1830,Z1830⟩,Z3352⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4966 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5864 u53 53) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2204,(R (R Z6824 u68 68) u104 104),Z2204,Z2204⟩,Z3575⟩,⟨⟨(R u65 Z424 65),(R Z5305 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,(R Z6196 u28 28),Z1372,Z1372⟩,⟨Z2649,(R Z7070 u80 80),Z2649,Z2649⟩,Z3880⟩,⟨⟨Z654,(R (R (R Z5460 u38 38) u53 53) u117 117),Z654,Z654⟩,⟨Z1634,Z6460,Z1634,Z1634⟩,⟨(R u121 Z2961 121),(R (R Z7406 u80 80) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4847 u76 76) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z942 u20 20),(R (R Z5658 u38 38) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1922 u117 117),(R (R Z6749 u68 68) u80 80),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3390⟩,⟨⟨Z297,(R Z5000 u100 100),Z297,Z297⟩,⟨(R u71 Z1172 71),(R Z5984 u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2295,(R Z6863 u68 68),Z2295,Z2295⟩,Z3632⟩,⟨⟨Z484,Z5350,Z484,Z484⟩,⟨(R u84 Z1422 84),Z6268,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u56 Z2672 56),Z7138,(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R (R Z4004 u76 76) u100 100)⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5499 u53 53) u117 117),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u65 Z1692 65),Z6526,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z3032 57),(R (R Z7474 u80 80) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4559⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4889 u50 50) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1011 84),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u71 Z2019 71),(R (R Z6769 u28 28) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3452⟩,⟨⟨(R u71 Z327 71),(R Z5046 u50 50),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1244 57),(R Z6026 u68 68),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u111 Z2446 111),Z6894,(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3707⟩,⟨⟨Z515,Z5382,Z515,Z515⟩,⟨(R u126 Z1542 126),(R Z6348 u80 80),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2872 u117 117) u120 120),Z7208,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,Z4060⟩,⟨⟨Z779,(R (R Z5527 u93 93) u100 100),Z779,Z779⟩,⟨Z1757,Z6576,Z1757,Z1757⟩,⟨(R u108 Z3105 108),Z7604,(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R (R Z4719 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4940 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5806 u50 50),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2121 121),(R Z6793 u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3503⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1326,(R Z6084 u104 104),Z1326,Z1326⟩,⟨Z2613,(R Z6999 u28 28),Z2613,Z2613⟩,Z3823⟩,⟨⟨Z606,(R Z5426 u93 93),Z606,Z606⟩,⟨Z1585,Z6408,Z1585,Z1585⟩,⟨(R u57 Z2940 57),(R Z7285 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4258 u93 93)⟩,⟨⟨(R u65 Z851 65),(R Z5565 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z6652,Z1788,Z1788⟩,⟨(R Z3259 u128 128),(R (R Z7749 u28 28) u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩,(R (R (R Z4778 u22 22) u50 50) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4813 u76 76) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z905 84),Z5624,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1842 u44 44),(R Z6734 u68 68),(R Z1842 u44 44),(R Z1842 u44 44)⟩,Z3359⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4975 u53 53) u93 93) u117 117),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1143 7),(R Z5956 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2213 u44 44),(R (R Z6834 u68 68) u104 104),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3593⟩,⟨⟨Z436,Z5317,Z436,Z436⟩,⟨Z1376,Z6212,Z1376,Z1376⟩,⟨Z2656,(R Z7076 u80 80),Z2656,Z2656⟩,Z3885⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5468,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6486,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7437 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4407 u53 53) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4857 u38 38) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z948 84),(R (R Z5693 u50 50) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R Z6753 u68 68),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z3425⟩,⟨⟨(R u7 Z314 7),Z5013,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R (R Z5992 u28 28) u68 68),Z1182,Z1182⟩,⟨(R u111 Z2332 111),(R Z6872 u68 68),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3647⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5359 u53 53) u100 100) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u84 Z1431 84),(R Z6300 u80 80),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u84 Z2696 84),Z7145,(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R Z4012 u76 76)⟩,⟨⟨(R u7 Z713 7),(R (R Z5505 u53 53) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),(R Z6534 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z3047 121),Z7538,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4614⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4894 u53 53) u76 76) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 (R Z1019 u68 68) 84),Z5753,(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨(R u56 Z2036 56),(R (R Z6774 u68 68) u104 104),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3469⟩,⟨⟨(R u71 Z331 71),(R Z5200 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1270 121),Z6034,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2541 121),Z6900,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3715⟩,⟨⟨(R Z541 u76 76),Z5395,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1547 u93 93),Z6360,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2876 u120 120),(R Z7222 u104 104),(R Z2876 u120 120),(R Z2876 u120 120)⟩,Z4083⟩,⟨⟨(R Z784 u48 48),(R (R (R (R Z5538 u38 38) u53 53) u93 93) u117 117),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨(R Z1761 u100 100),Z6596,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z7647 u28 28) u104 104),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4738 u76 76)⟩⟩,⟨⟨⟨Z159,(R (R Z4948 u53 53) u117 117),Z159,Z159⟩,⟨Z1108,Z5816,Z1108,Z1108⟩,⟨(R u121 Z2128 121),(R Z6804 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3519⟩,⟨⟨Z387,(R (R Z5257 u22 22) u100 100),Z387,Z387⟩,⟨Z1338,(R Z6130 u28 28),Z1338,Z1338⟩,⟨Z2625,Z7046,Z2625,Z2625⟩,Z3840⟩,⟨⟨Z621,(R Z5431 u100 100),Z621,Z621⟩,⟨(R Z1600 u93 93),Z6418,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2947 57),(R (R Z7302 u80 80) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4276⟩,⟨⟨Z859,(R Z5580 u93 93),Z859,Z859⟩,⟨Z1808,(R Z6682 u104 104),Z1808,Z1808⟩,⟨Z3320,(R (R Z7761 u28 28) u104 104),Z3320,Z3320⟩,(R Z4784 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4825 u76 76) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,(R (R (R Z5639 u50 50) u53 53) u117 117),Z909,Z909⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z6739 u68 68),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,Z3376⟩,⟨⟨Z288,Z4983,Z288,Z288⟩,⟨(R u7 Z1149 7),(R Z5964 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u111 (R u108 Z2222 108) 111),(R (R Z6841 u28 28) u68 68),(R u111 (R u108 Z2222 108) 111),(R u111 (R u108 Z2222 108) 111)⟩,Z3610⟩,⟨⟨Z453,(R Z5330 u93 93),Z453,Z453⟩,⟨Z1386,Z6232,Z1386,Z1386⟩,⟨Z2660,(R Z7097 u28 28),Z2660,Z2660⟩,(R Z3974 u76 76)⟩,⟨⟨Z683,Z5476,Z683,Z683⟩,⟨Z1659,(R Z6496 u28 28),Z1659,Z1659⟩,⟨Z3018,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3018,Z3018⟩,Z4431⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4862 u50 50) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z997 84),(R Z5701 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1981 7),(R Z6757 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3437⟩,⟨⟨(R u71 Z318 71),Z5019,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1213 84),(R Z6002 u68 68),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R Z6886 u80 80),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3658⟩,⟨⟨(R Z492 u76 76),(R (R (R Z5369 u38 38) u53 53) u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1443 u76 76),(R (R Z6310 u28 28) u80 80),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2825,(R Z7165 u104 104),Z2825,Z2825⟩,(R Z4030 u76 76)⟩,⟨⟨(R u71 Z742 71),(R Z5512 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1706,(R Z6544 u28 28),Z1706,Z1706⟩,⟨(R u121 Z3058 121),(R Z7578 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R (R Z4680 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4921 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R (R Z5764 u53 53) u117 117),Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3475⟩,⟨⟨(R u7 Z335 7),(R Z5214 u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1282 u93 93),Z6052,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2556 u117 117),(R Z6927 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3733⟩,⟨⟨Z547,(R (R Z5408 u53 53) u117 117),Z547,Z547⟩,⟨Z1560,Z6374,Z1560,Z1560⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z7250 u28 28),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨(R u1 Z823 1),(R Z5549 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R Z6610 u104 104),Z1765,Z1765⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R Z7707 u104 104),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩,(R (R Z4745 u50 50) u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4953,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1119,(R (R Z5828 u53 53) u117 117),Z1119,Z1119⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6809 u68 68),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3547⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5281 u22 22) u53 53) u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1353,Z6172,Z1353,Z1353⟩,⟨Z2633,Z7056,Z2633,Z2633⟩,Z3860⟩,⟨⟨Z632,(R Z5437 u50 50),Z632,Z632⟩,⟨Z1604,Z6428,Z1604,Z1604⟩,⟨(R u121 Z2951 121),(R Z7355 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4310⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5588 u100 100),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R Z1816 u100 100),Z6710,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z3325,Z7801,Z3325,Z3325⟩,(R Z4790 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4836 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,Z5646,Z928,Z928⟩,⟨Z1902,(R (R Z6743 u68 68) u104 104),Z1902,Z1902⟩,Z3384⟩,⟨⟨Z293,Z4990,Z293,Z293⟩,⟨(R u71 Z1165 71),(R Z5974 u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z6849 u68 68),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,Z3615⟩,⟨⟨Z472,(R Z5339 u93 93),Z472,Z472⟩,⟨Z1391,Z6248,Z1391,Z1391⟩,⟨Z2664,(R Z7129 u28 28),Z2664,Z2664⟩,(R Z3986 u76 76)⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5484 u53 53) u117 117),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u1 Z1672 1),Z6508,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z3022 57),(R (R Z7463 u80 80) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4496 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4867 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1003 84),(R (R (R Z5721 u38 38) u53 53) u117 117),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1993 7),(R Z6763 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3445⟩,⟨⟨(R u71 Z322 71),(R Z5030 u50 50),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1225 84),(R (R Z6010 u68 68) u104 104),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u112 (R u111 Z2433 111) 112),Z6890,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3689⟩,⟨⟨Z499,Z5377,Z499,Z499⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6328 u80 80),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u56 Z2834 56),(R (R Z7192 u28 28) u80 80),(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R Z4055 u22 22)⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5519 u93 93),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1744,(R Z6564 u28 28),Z1744,Z1744⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7591 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,Z4704⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4935 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u53 53),(R (R Z5779 u53 53) u117 117),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2112 121),(R (R Z6787 u68 68) u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3495⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5229 u22 22) u50 50) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6068,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2607 u118 118),(R Z6940 u80 80),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3763⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5421 u93 93),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1566,Z6394,Z1566,Z1566⟩,⟨(R u56 (R u54 Z2890 54) 56),Z7265,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,(R (R Z4199 u22 22) u93 93)⟩,⟨⟨(R u65 Z843 65),(R (R Z5560 u50 50) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,Z6632,Z1771,Z1771⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7740 u28 28),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4958,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u118 118),(R (R (R Z5853 u50 50) u53 53) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2171,(R Z6816 u68 68),Z2171,Z2171⟩,Z3566⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1361,Z6188,Z1361,Z1361⟩,⟨Z2644,Z7061,Z2644,Z2644⟩,Z3864⟩,⟨⟨(R Z650 u93 93),(R (R (R Z5450 u53 53) u100 100) u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6446,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2956 121),Z7377,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4354 u53 53) u117 117)⟩,⟨⟨(R u84 Z892 84),(R Z5597 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1822,(R (R Z6716 u68 68) u80 80),Z1822,Z1822⟩,⟨Z3337,Z7832,Z3337,Z3337⟩,(R (R (R Z4795 u53 53) u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4803 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z902 84),Z5616,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1831,(R Z6731 u68 68),Z1831,Z1831⟩,Z3353⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4969 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),Z5868,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2209,(R (R Z6829 u28 28) u68 68),Z2209,Z2209⟩,Z3579⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,Z6200,Z1373,Z1373⟩,⟨Z2651,(R (R Z7072 u28 28) u80 80),Z2651,Z2651⟩,Z3881⟩,⟨⟨Z657,Z5464,Z657,Z657⟩,⟨Z1637,Z6468,Z1637,Z1637⟩,⟨(R u121 Z2962 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4386 u93 93)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4848 u76 76) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,(R (R (R (R Z5659 u38 38) u53 53) u100 100) u117 117),Z943,Z943⟩,⟨(R Z1923 u117 117),(R Z6750 u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3413⟩,⟨⟨Z298,(R Z5001 u100 100),Z298,Z298⟩,⟨(R u71 Z1174 71),(R Z5986 u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z6864 u68 68) u104 104),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3642⟩,⟨⟨Z485,Z5351,Z485,Z485⟩,⟨(R u84 Z1425 84),Z6272,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2674,(R Z7140 u104 104),Z2674,Z2674⟩,(R (R Z4006 u38 38) u76 76)⟩,⟨⟨Z705,Z5501,Z705,Z705⟩,⟨(R u65 Z1694 65),Z6528,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z3034 57),(R (R Z7481 u80 80) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4575 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4890 u50 50) u53 53) u76 76) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1014 84),(R (R (R Z5743 u38 38) u53 53) u117 117),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z6770 u68 68),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,Z3454⟩,⟨⟨(R u71 Z328 71),Z5049,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1245 57),(R Z6028 u68 68),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u111 Z2453 111),Z6895,(R u111 Z2453 111),(R u111 Z2453 111)⟩,Z3708⟩,⟨⟨Z518,(R (R Z5386 u53 53) u117 117),Z518,Z518⟩,⟨(R u126 Z1544 126),Z6352,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z7210 u104 104),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,(R Z4068 u93 93)⟩,⟨⟨(R Z780 u48 48),(R (R (R (R Z5528 u53 53) u93 93) u100 100) u117 117),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1758,Z6580,Z1758,Z1758⟩,⟨(R u108 Z3107 108),(R Z7607 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R (R Z4734 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4944,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R (R Z5807 u53 53) u117 117),Z1103,Z1103⟩,⟨(R u121 Z2123 121),(R Z6795 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3505⟩,⟨⟨(R u7 Z344 7),(R (R Z5253 u22 22) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1328,Z6100,Z1328,Z1328⟩,⟨Z2619,Z7041,Z2619,Z2619⟩,Z3830⟩,⟨⟨Z609,(R (R (R Z5427 u53 53) u93 93) u117 117),Z609,Z609⟩,⟨Z1586,(R Z6410 u28 28),Z1586,Z1586⟩,⟨(R u57 Z2941 57),(R Z7295 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4263⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z5573 u50 50) u53 53) u93 93) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1790,(R Z6654 u104 104),Z1790,Z1790⟩,⟨Z3317,(R Z7752 u28 28),Z3317,Z3317⟩,(R (R (R (R Z4780 u22 22) u53 53) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4816 u76 76) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z906 84),(R Z5626 u50 50),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1844 u44 44),(R Z6735 u68 68),(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z3372⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4977 u93 93),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u7 Z1145 7),(R Z5958 u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2219 108),(R Z6837 u68 68),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3595⟩,⟨⟨Z440,Z5319,Z440,Z440⟩,⟨Z1379,(R Z6214 u104 104),Z1379,Z1379⟩,⟨Z2657,(R (R Z7077 u80 80) u104 104),Z2657,Z2657⟩,Z3886⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5469 u53 53) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6488,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7439 u80 80) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4858 u38 38) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z950 84),(R (R (R (R Z5694 u50 50) u53 53) u100 100) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z6754 u28 28) u68 68),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3427⟩,⟨⟨(R u7 Z315 7),(R Z5015 u50 50),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u56 Z1191 56),(R Z5996 u68 68),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u111 Z2336 111),(R (R Z6876 u68 68) u104 104),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3649⟩,⟨⟨(R Z489 u76 76),(R Z5361 u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1433,(R Z6304 u80 80),Z1433,Z1433⟩,⟨(R u84 Z2701 84),(R Z7147 u104 104),(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R Z4014 u76 76)⟩,⟨⟨(R u7 Z716 7),Z5508,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R Z6536 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z3048 121),(R Z7547 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4618⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4896 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R Z5755 u50 50),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z6779 u68 68) u80 80),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,Z3470⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5204 u22 22) u53 53) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1271 121),Z6036,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2542 121),Z6920,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3716⟩,⟨⟨(R Z543 u76 76),Z5396,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1553,(R Z6362 u28 28),Z1553,Z1553⟩,⟨(R Z2877 u117 117),Z7241,(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z4084⟩,⟨⟨Z811,(R Z5542 u93 93),Z811,Z811⟩,⟨(R Z1762 u100 100),Z6600,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7650 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4739 u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4950,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1110,(R Z5823 u50 50),Z1110,Z1110⟩,⟨Z2131,(R Z6806 u68 68),Z2131,Z2131⟩,Z3521⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1339,(R Z6132 u28 28),Z1339,Z1339⟩,⟨Z2626,(R Z7048 u104 104),Z2626,Z2626⟩,Z3854⟩,⟨⟨Z623,Z5433,Z623,Z623⟩,⟨(R Z1601 u93 93),Z6420,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7322 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4278⟩,⟨⟨Z864,(R (R (R Z5582 u53 53) u93 93) u117 117),Z864,Z864⟩,⟨(R Z1813 u100 100),(R Z6684 u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z3321,(R Z7768 u28 28),Z3321,Z3321⟩,(R (R Z4785 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4828 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z910,(R Z5642 u50 50),Z910,Z910⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z6740 u68 68),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,Z3378⟩,⟨⟨Z289,(R Z4985 u50 50),Z289,Z289⟩,⟨(R u71 Z1158 71),(R Z5968 u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2224 108),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3611⟩,⟨⟨Z456,(R Z5332 u93 93),Z456,Z456⟩,⟨Z1388,(R Z6236 u80 80),Z1388,Z1388⟩,⟨Z2661,(R Z7102 u104 104),Z2661,Z2661⟩,(R Z3975 u76 76)⟩,⟨⟨Z684,(R (R Z5477 u53 53) u117 117),Z684,Z684⟩,⟨(R u1 Z1663 1),Z6500,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z3019 57),(R (R Z7451 u28 28) u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4455 u53 53) u117 117)⟩⟩,⟨⟨⟨Z35,(R Z4863 u76 76),Z35,Z35⟩,⟨(R u84 Z998 84),(R (R (R Z5704 u53 53) u100 100) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1984 7),(R Z6758 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3439⟩,⟨⟨(R u71 Z319 71),Z5020,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1219 84),(R Z6004 u68 68),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u112 (R u111 Z2430 111) 112),Z6887,(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3661⟩,⟨⟨Z493,Z5373,Z493,Z493⟩,⟨Z1461,(R (R Z6312 u28 28) u80 80),Z1461,Z1461⟩,⟨(R u56 Z2830 56),(R Z7166 u104 104),(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R (R (R Z4034 u53 53) u76 76) u117 117)⟩,⟨⟨(R u71 Z745 71),(R (R Z5515 u50 50) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,(R (R Z6550 u28 28) u104 104),Z1712,Z1712⟩,⟨(R u121 Z3059 121),(R Z7588 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4686 u50 50)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4927 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1044 u22 22),Z5766,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u57 Z2095 57),(R (R Z6784 u68 68) u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3488⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1288,Z6056,Z1288,Z1288⟩,⟨Z2589,(R Z6934 u80 80),Z2589,Z2589⟩,Z3735⟩,⟨⟨Z548,(R (R Z5413 u53 53) u117 117),Z548,Z548⟩,⟨Z1562,Z6376,Z1562,Z1562⟩,⟨(R u56 Z2884 56),(R (R Z7252 u28 28) u104 104),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z4114⟩,⟨⟨(R u1 Z825 1),(R Z5550 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1767,(R Z6612 u104 104),Z1767,Z1767⟩,⟨Z3211,Z7717,Z3211,Z3211⟩,(R Z4746 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4954 u100 100),Z194,Z194⟩,⟨(R Z1124 u118 118),(R (R Z5833 u53 53) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6810 u68 68),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3548⟩,⟨⟨(R u1 Z398 1),(R Z5284 u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,(R Z6176 u80 80),Z1355,Z1355⟩,⟨Z2634,Z7057,Z2634,Z2634⟩,Z3861⟩,⟨⟨(R Z646 u93 93),Z5438,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1605 u93 93),(R Z6430 u104 104),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 Z2953 121),(R (R Z7357 u28 28) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4330⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R Z5593 u100 100),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1817,(R Z6713 u68 68),Z1817,Z1817⟩,⟨Z3326,Z7802,Z3326,Z3326⟩,(R Z4791 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4837 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R (R Z5648 u53 53) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1919,(R Z6746 u68 68),Z1919,Z1919⟩,Z3385⟩,⟨⟨Z294,(R Z4992 u100 100),Z294,Z294⟩,⟨(R u71 Z1167 71),(R Z5976 u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z6856 u68 68),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,Z3616⟩,⟨⟨Z473,Z5342,Z473,Z473⟩,⟨Z1392,Z6252,Z1392,Z1392⟩,⟨Z2665,(R Z7130 u28 28),Z2665,Z2665⟩,(R Z3988 u76 76)⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z5487,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u1 Z1674 1),Z6512,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z3029 57),(R (R Z7469 u80 80) u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4498 u53 53) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4877 u50 50) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1005 84),(R Z5724 u38 38),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u7 Z1996 7),(R (R Z6764 u68 68) u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3446⟩,⟨⟨(R u71 Z324 71),(R (R Z5032 u53 53) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1232 u120 120),(R (R Z6012 u68 68) u104 104),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z6891 u28 28),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3690⟩,⟨⟨Z500,(R (R Z5378 u53 53) u117 117),Z500,Z500⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z6330 u80 80) u104 104),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2842,(R Z7195 u80 80),Z2842,Z2842⟩,(R Z4056 u22 22)⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z5520 u93 93),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1746,(R Z6566 u28 28),Z1746,Z1746⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7592 u28 28) u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R Z4714 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4937,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5785 u53 53) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2115 121),(R (R (R Z6788 u68 68) u80 80) u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3498⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z5231 u22 22) u53 53) u93 93) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1317,Z6076,Z1317,Z1317⟩,⟨(R Z2608 u118 118),(R (R Z6941 u80 80) u104 104),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3786⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5422 u93 93),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1574,Z6400,Z1574,Z1574⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z7267 u104 104),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,(R Z4215 u22 22)⟩,⟨⟨(R u65 Z845 65),(R Z5561 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,(R Z6634 u104 104),Z1773,Z1773⟩,⟨(R u111 Z3254 111),(R Z7741 u28 28),(R u111 Z3254 111),(R u111 Z3254 111)⟩,(R (R Z4768 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4960 u50 50),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u118 118),(R Z5855 u50 50),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 Z2177 108),(R Z6817 u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3569⟩,⟨⟨(R u65 Z418 65),(R (R Z5301 u22 22) u50 50),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),Z6190,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2645,Z7062,Z2645,Z2645⟩,Z3866⟩,⟨⟨(R Z651 u93 93),(R Z5452 u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6448,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2957 121),(R Z7378 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4356 u53 53) u117 117)⟩,⟨⟨(R u84 Z894 84),(R (R Z5602 u38 38) u50 50),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1824,(R Z6718 u68 68),Z1824,Z1824⟩,Z3339,(R Z4797 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4809 u53 53) u76 76) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z903 84),Z5617,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1834,(R Z6732 u68 68),Z1834,Z1834⟩,Z3355⟩,⟨⟨Z247,(R Z4971 u93 93),Z247,Z247⟩,⟨(R u7 Z1139 7),(R (R Z5871 u53 53) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6831 u68 68),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3589⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5309 u22 22) u53 53) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1374,Z6206,Z1374,Z1374⟩,⟨Z2652,(R Z7073 u80 80),Z2652,Z2652⟩,Z3882⟩,⟨⟨Z663,Z5465,Z663,Z663⟩,⟨Z1643,Z6472,Z1643,Z1643⟩,⟨(R u121 Z2963 121),(R Z7416 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4390 u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4853 u38 38) u50 50) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z945 84),(R (R (R Z5676 u53 53) u100 100) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1957,(R Z6751 u68 68),Z1957,Z1957⟩,Z3418⟩,⟨⟨(R u7 Z306 7),(R (R Z5006 u38 38) u50 50),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R Z5988 u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z6867 u68 68),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3644⟩,⟨⟨Z486,(R Z5353 u100 100),Z486,Z486⟩,⟨Z1427,Z6288,Z1427,Z1427⟩,⟨(R u56 Z2683 56),Z7143,(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R Z4010 u76 76)⟩,⟨⟨(R u7 Z707 7),Z5502,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),Z6530,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z3045 121),(R Z7491 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4586⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4892 u50 50) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z5746 u38 38),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u71 Z2022 71),(R Z6771 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3456⟩,⟨⟨(R u71 Z329 71),(R (R Z5052 u53 53) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),Z6030,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2507,(R Z6896 u104 104),Z2507,Z2507⟩,Z3710⟩,⟨⟨Z519,(R Z5391 u50 50),Z519,Z519⟩,⟨(R u126 Z1545 126),Z6356,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7217 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z4071⟩,⟨⟨(R Z782 u48 48),(R (R Z5530 u93 93) u100 100),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R Z1759 u100 100),(R Z6584 u104 104),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u108 Z3117 108),(R Z7613 u104 104),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4946 u50 50),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1104,Z5810,Z1104,Z1104⟩,⟨(R u121 Z2125 121),(R (R Z6796 u28 28) u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3506⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z5254 u22 22) u53 53) u100 100) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1336,Z6120,Z1336,Z1336⟩,⟨Z2620,(R Z7043 u28 28),Z2620,Z2620⟩,Z3833⟩,⟨⟨Z615,(R Z5429 u93 93),Z615,Z615⟩,⟨Z1597,(R Z6412 u28 28),Z1597,Z1597⟩,⟨(R u57 Z2945 57),(R Z7298 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4274⟩,⟨⟨(R u65 Z854 65),(R (R Z5576 u50 50) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,(R Z6656 u104 104),Z1791,Z1791⟩,⟨Z3318,(R Z7753 u28 28),Z3318,Z3318⟩,(R (R Z4782 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z4822 u53 53) u76 76) u93 93) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,(R (R Z5628 u53 53) u117 117),Z907,Z907⟩,⟨Z1871,(R Z6737 u68 68),Z1871,Z1871⟩,Z3373⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4978 u93 93),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u7 Z1146 7),(R Z5960 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u111 (R u108 Z2220 108) 111),(R (R Z6839 u28 28) u68 68),(R u111 (R u108 Z2220 108) 111),(R u111 (R u108 Z2220 108) 111)⟩,Z3596⟩,⟨⟨Z446,(R (R Z5323 u53 53) u117 117),Z446,Z446⟩,⟨Z1384,(R Z6216 u104 104),Z1384,Z1384⟩,⟨Z2658,(R Z7080 u80 80),Z2658,Z2658⟩,(R Z3895 u76 76)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5472,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6492,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7444 u28 28) u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4423 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4859 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z952 84),(R (R Z5696 u50 50) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R Z6755 u68 68),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,Z3428⟩,⟨⟨(R u7 Z316 7),Z5016,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5998 u68 68),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R Z2346 u110 110),Z6884,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3651⟩,⟨⟨(R Z490 u76 76),(R Z5365 u38 38),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u84 Z1435 84),(R Z6306 u80 80),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u84 Z2707 84),(R Z7153 u104 104),(R u84 Z2707 84),(R u84 Z2707 84)⟩,(R Z4018 u76 76)⟩,⟨⟨(R u7 Z719 7),(R (R Z5509 u93 93) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R Z6538 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z3055 121),Z7551,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4628 u50 50)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4900 u53 53) u76 76) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 (R Z1021 u68 68) 84),Z5760,(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z2083,(R (R Z6780 u68 68) u80 80),Z2083,Z2083⟩,Z3471⟩,⟨⟨(R u71 Z333 71),(R (R Z5208 u22 22) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),(R Z6044 u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2547 121),Z6923,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3718⟩,⟨⟨(R Z544 u76 76),(R (R (R Z5404 u50 50) u53 53) u117 117),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1554,Z6368,Z1554,Z1554⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z7243 u104 104),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,Z4086⟩,⟨⟨(R u1 Z814 1),(R Z5543 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,Z6602,Z1763,Z1763⟩,⟨(R u126 Z3199 126),(R Z7695 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4742 u76 76)⟩⟩,⟨⟨⟨Z163,Z4951,Z163,Z163⟩,⟨Z1114,(R (R (R Z5824 u50 50) u53 53) u117 117),Z1114,Z1114⟩,⟨Z2136,(R Z6807 u68 68),Z2136,Z2136⟩,Z3545⟩,⟨⟨(R u1 Z392 1),(R Z5269 u22 22),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1340,Z6142,Z1340,Z1340⟩,⟨Z2629,Z7051,Z2629,Z2629⟩,Z3858⟩,⟨⟨Z625,Z5434,Z625,Z625⟩,⟨(R Z1602 u93 93),Z6422,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u121 Z2949 121),Z7325,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4282⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R (R (R Z5583 u53 53) u93 93) u117 117),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1814 u100 100),(R Z6686 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z3322,Z7796,Z3322,Z3322⟩,(R Z4786 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4830 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z915,(R (R Z5643 u53 53) u117 117),Z915,Z915⟩,⟨(R Z1897 u53 53),(R Z6741 u68 68),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3380⟩,⟨⟨Z291,(R (R Z4987 u53 53) u117 117),Z291,Z291⟩,⟨(R u71 Z1161 71),(R (R Z5970 u68 68) u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u111 Z2226 111),(R (R Z6846 u28 28) u68 68),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3613⟩,⟨⟨Z459,(R (R (R Z5336 u53 53) u93 93) u117 117),Z459,Z459⟩,⟨Z1389,Z6240,Z1389,Z1389⟩,⟨Z2662,(R Z7108 u28 28),Z2662,Z2662⟩,(R Z3976 u76 76)⟩,⟨⟨Z686,Z5480,Z686,Z686⟩,⟨(R u1 Z1666 1),Z6502,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z3020 57),(R (R Z7452 u28 28) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4462⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4864 u53 53) u76 76) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1000 84),(R Z5707 u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1987 7),(R (R Z6759 u68 68) u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3441⟩,⟨⟨(R u71 Z320 71),Z5021,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1220 84),(R Z6006 u68 68),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u112 (R u111 Z2431 111) 112),Z6888,(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3663⟩,⟨⟨Z496,Z5374,Z496,Z496⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6316 u80 80),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u56 Z2832 56),Z7172,(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R Z4042 u76 76)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5516 u93 93),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R (R Z1735 u38 38) u50 50),(R (R Z6552 u28 28) u104 104),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u121 Z3060 121),(R Z7589 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4695 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4929 u22 22),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R Z1046 u22 22) u53 53),Z5767,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u57 Z2097 57),(R (R Z6785 u68 68) u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3489⟩,⟨⟨(R u7 Z337 7),(R Z5220 u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6058,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2596,(R Z6937 u80 80),Z2596,Z2596⟩,Z3737⟩,⟨⟨Z551,(R (R Z5414 u53 53) u117 117),Z551,Z551⟩,⟨Z1563,Z6380,Z1563,Z1563⟩,⟨(R u56 Z2885 56),(R Z7255 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z4118⟩,⟨⟨(R u1 Z827 1),(R (R Z5553 u50 50) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1768,Z6622,Z1768,Z1768⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7733 u28 28),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,(R (R (R Z4747 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4956,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1125 u118 118),(R (R Z5834 u53 53) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u108 Z2164 108),(R Z6811 u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3563⟩,⟨⟨(R u1 Z401 1),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1358,Z6180,Z1358,Z1358⟩,⟨Z2640,(R Z7058 u28 28),Z2640,Z2640⟩,Z3862⟩,⟨⟨Z647,(R (R Z5439 u53 53) u117 117),Z647,Z647⟩,⟨Z1606,(R Z6432 u104 104),Z1606,Z1606⟩,⟨(R u121 Z2954 121),(R Z7360 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4338⟩,⟨⟨(R (R (R Z890 u20 20) u22 22) u50 50),(R (R (R Z5594 u53 53) u100 100) u117 117),(R (R (R Z890 u20 20) u22 22) u50 50),(R (R (R Z890 u20 20) u22 22) u50 50)⟩,⟨Z1819,(R Z6714 u68 68),Z1819,Z1819⟩,⟨Z3327,(R Z7810 u104 104),Z3327,Z3327⟩,(R (R Z4793 u50 50) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4839 u76 76) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R (R Z5649 u53 53) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1920 u117 117),(R Z6747 u68 68),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3386⟩,⟨⟨Z295,(R Z4993 u100 100),Z295,Z295⟩,⟨(R u71 Z1169 71),(R Z5978 u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u112 (R u108 Z2280 108) 112),(R (R Z6858 u68 68) u104 104),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,Z3619⟩,⟨⟨Z476,Z5344,Z476,Z476⟩,⟨Z1393,(R Z6256 u28 28),Z1393,Z1393⟩,⟨Z2666,(R (R Z7132 u28 28) u104 104),Z2666,Z2666⟩,(R (R Z3994 u76 76) u93 93)⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R (R Z5495 u50 50) u53 53) u117 117),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u1 Z1675 1),(R Z6514 u104 104),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z3030 57),(R Z7472 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4879 u53 53) u76 76) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1007 84),(R (R (R Z5728 u38 38) u53 53) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2016 71),(R Z6766 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3447⟩,⟨⟨(R u71 Z325 71),Z5034,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1239 57),(R Z6022 u68 68),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 (R u111 Z2437 111) 112),Z6892,(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,Z3691⟩,⟨⟨Z503,Z5380,Z503,Z503⟩,⟨(R u126 Z1539 126),(R (R Z6332 u80 80) u104 104),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2868,(R (R Z7197 u80 80) u104 104),Z2868,Z2868⟩,Z4058⟩,⟨⟨Z759,(R (R Z5522 u93 93) u100 100),Z759,Z759⟩,⟨Z1755,(R Z6568 u28 28),Z1755,Z1755⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7595 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4715 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4938 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5790 u50 50),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2117 121),(R (R Z6791 u68 68) u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3500⟩,⟨⟨(R u7 Z341 7),(R (R Z5234 u22 22) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1322,Z6080,Z1322,Z1322⟩,⟨(R Z2611 u118 118),(R Z6961 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3789⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5423 u93 93),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1578,Z6404,Z1578,Z1578⟩,⟨(R u56 Z2897 56),(R Z7273 u104 104),(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R Z4219 u22 22)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5562 u53 53) u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1779,(R Z6636 u104 104),Z1779,Z1779⟩,⟨(R u111 Z3256 111),(R (R Z7743 u28 28) u104 104),(R u111 Z3256 111),(R u111 Z3256 111)⟩,(R (R Z4774 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4962 u53 53) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R (R (R Z5858 u50 50) u53 53) u117 117),Z1129,Z1129⟩,⟨(R Z2187 u110 110),(R Z6821 u68 68),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3570⟩,⟨⟨(R u65 Z421 65),(R (R Z5302 u22 22) u50 50),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1368,Z6192,Z1368,Z1368⟩,⟨Z2646,(R Z7063 u104 104),Z2646,Z2646⟩,Z3868⟩,⟨⟨Z652,(R Z5453 u100 100),Z652,Z652⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6452,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2958 121),Z7381,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4362⟩,⟨⟨Z897,(R (R (R Z5604 u38 38) u53 53) u117 117),Z897,Z897⟩,⟨Z1825,(R Z6720 u68 68),Z1825,Z1825⟩,Z3341,(R Z4798 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4812 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z904 84),(R Z5619 u50 50),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1837,(R (R Z6733 u68 68) u80 80),Z1837,Z1837⟩,Z3357⟩,⟨⟨(R Z268 u22 22),(R (R Z4973 u50 50) u93 93),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1141 7),(R Z5954 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6832 u68 68),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3591⟩,⟨⟨(R u65 Z430 65),(R Z5312 u22 22),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,Z6208,Z1375,Z1375⟩,⟨Z2655,(R Z7075 u80 80),Z2655,Z2655⟩,Z3883⟩,⟨⟨(R Z673 u30 30),(R Z5467 u50 50),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1654 u128 128),(R Z6476 u104 104),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2964 121),(R (R Z7418 u80 80) u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z4855 u38 38) u53 53) u76 76) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z947 84),(R (R (R Z5683 u53 53) u100 100) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z6752 u68 68),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,Z3422⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5008 u38 38) u53 53) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1177,(R (R Z5990 u28 28) u68 68),Z1177,Z1177⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6868 u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3645⟩,⟨⟨(R Z487 u76 76),(R Z5358 u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u84 Z1429 84),Z6292,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2694,Z7144,Z2694,Z2694⟩,(R Z4011 u76 76)⟩,⟨⟨(R u7 Z710 7),(R (R Z5504 u53 53) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),Z6532,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z3046 121),(R (R Z7526 u28 28) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4602⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4893 u50 50) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1018 84),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z6772 u68 68),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,Z3458⟩,⟨⟨(R u71 Z330 71),(R Z5198 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1265 121),Z6032,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2535 121),Z6899,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3713⟩,⟨⟨(R Z540 u76 76),(R (R Z5393 u53 53) u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1546 126),Z6358,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2875 u117 117) u120 120),Z7220,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,Z4082⟩,⟨⟨(R Z783 u48 48),(R (R Z5531 u93 93) u100 100),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R Z1760 u100 100),Z6594,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z3119 u128 128),Z7617,(R Z3119 u128 128),(R Z3119 u128 128)⟩,(R (R Z4737 u76 76) u93 93)⟩⟩,⟨⟨⟨Z156,Z4947,Z156,Z156⟩,⟨Z1105,(R (R Z5812 u53 53) u117 117),Z1105,Z1105⟩,⟨(R u121 Z2126 121),(R Z6799 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3517⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u104 104),(R (R Z5256 u22 22) u100 100),(R (R (R Z386 u68 68) u80 80) u104 104),(R (R (R Z386 u68 68) u80 80) u104 104)⟩,⟨Z1337,Z6126,Z1337,Z1337⟩,⟨Z2623,Z7044,Z2623,Z2623⟩,Z3835⟩,⟨⟨Z620,(R Z5430 u93 93),Z620,Z620⟩,⟨Z1598,Z6416,Z1598,Z1598⟩,⟨(R u57 Z2946 57),(R Z7300 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4275⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5577 u53 53) u93 93) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1805,Z6672,Z1805,Z1805⟩,⟨Z3319,(R (R Z7754 u28 28) u104 104),Z3319,Z3319⟩,(R (R Z4783 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4824 u76 76) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z908,Z5630,Z908,Z908⟩,⟨(R Z1893 u38 38),(R (R Z6738 u28 28) u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3375⟩,⟨⟨Z287,Z4981,Z287,Z287⟩,⟨(R u7 Z1148 7),(R Z5962 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u111 (R u108 Z2221 108) 111),(R (R Z6840 u28 28) u68 68),(R u111 (R u108 Z2221 108) 111),(R u111 (R u108 Z2221 108) 111)⟩,Z3609⟩,⟨⟨Z452,(R Z5327 u93 93),Z452,Z452⟩,⟨Z1385,Z6226,Z1385,Z1385⟩,⟨Z2659,(R Z7090 u104 104),Z2659,Z2659⟩,Z3939⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5473,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6494 u28 28),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7446 u28 28) u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4860 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,(R (R (R Z5698 u53 53) u100 100) u117 117),Z969,Z969⟩,⟨Z1977,(R Z6756 u68 68),Z1977,Z1977⟩,Z3433⟩,⟨⟨(R u7 Z317 7),(R (R Z5017 u53 53) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1209 84),(R Z6000 u68 68),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u112 (R u111 Z2428 111) 112),Z6885,(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3656⟩,⟨⟨Z491,(R (R Z5367 u38 38) u50 50),Z491,Z491⟩,⟨(R u84 Z1438 84),(R Z6308 u80 80),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7156,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,(R (R Z4026 u50 50) u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z5511 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R Z6542 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z3057 121),(R Z7568 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4646⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4903 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R Z5762 u50 50),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨(R u57 Z2086 57),(R (R Z6782 u68 68) u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3472⟩,⟨⟨Z334,(R Z5212 u22 22),Z334,Z334⟩,⟨(R u121 Z1277 121),Z6048,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2548 121),Z6925,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3722⟩,⟨⟨Z545,(R Z5407 u50 50),Z545,Z545⟩,⟨Z1557,Z6370,Z1557,Z1557⟩,⟨(R u56 (R u54 Z2881 54) 56),(R Z7248 u28 28),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,Z4091⟩,⟨⟨(R u1 Z817 1),(R Z5546 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u100 100),Z6604,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z3206 126),Z7704,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4952 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1116,(R Z5826 u50 50),Z1116,Z1116⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z6808 u28 28) u68 68),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3546⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1341,Z6168,Z1341,Z1341⟩,⟨Z2632,(R Z7053 u80 80),Z2632,Z2632⟩,Z3859⟩,⟨⟨Z626,Z5435,Z626,Z626⟩,⟨(R Z1603 u93 93),Z6424,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u121 Z2950 121),Z7346,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4283⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u50 50),(R Z5586 u93 93),(R (R (R Z886 u20 20) u22 22) u50 50),(R (R (R Z886 u20 20) u22 22) u50 50)⟩,⟨(R Z1815 u100 100),(R Z6688 u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z3324,(R Z7798 u104 104),Z3324,Z3324⟩,(R (R Z4787 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4834 u53 53) u76 76) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,Z5645,Z917,Z917⟩,⟨Z1898,(R Z6742 u68 68),Z1898,Z1898⟩,Z3382⟩,⟨⟨Z292,Z4989,Z292,Z292⟩,⟨(R u71 Z1163 71),(R (R Z5972 u68 68) u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u111 Z2233 111),(R (R Z6847 u28 28) u68 68),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3614⟩,⟨⟨Z462,(R Z5338 u93 93),Z462,Z462⟩,⟨Z1390,Z6244,Z1390,Z1390⟩,⟨Z2663,(R Z7128 u28 28),Z2663,Z2663⟩,(R (R Z3983 u22 22) u76 76)⟩,⟨⟨Z695,(R Z5482 u50 50),Z695,Z695⟩,⟨(R u1 Z1668 1),Z6506,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z3021 57),(R Z7461 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4466⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4866 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1001 84),(R (R (R Z5713 u38 38) u53 53) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1990 7),(R Z6762 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3443⟩,⟨⟨(R u71 Z321 71),(R (R Z5025 u53 53) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,(R Z6008 u68 68),Z1222,Z1222⟩,⟨(R u112 (R u111 Z2432 111) 112),Z6889,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3670⟩,⟨⟨Z497,(R Z5376 u50 50),Z497,Z497⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6324 u80 80),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u56 Z2833 56),Z7181,(R u56 Z2833 56),(R u56 Z2833 56)⟩,(R Z4046 u76 76)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5517 u53 53) u93 93) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,(R Z6562 u28 28),Z1743,Z1743⟩,⟨Z3071,(R Z7590 u28 28),Z3071,Z3071⟩,(R (R Z4696 u53 53) u117 117)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4933 u22 22) u53 53) u117 117),Z88,Z88⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R (R Z5775 u50 50) u53 53) u117 117),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u57 Z2099 57),(R (R Z6786 u68 68) u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3491⟩,⟨⟨(R u7 Z338 7),(R Z5221 u22 22),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6060,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2602,(R Z6939 u80 80),Z2602,Z2602⟩,Z3756⟩,⟨⟨Z557,(R (R Z5419 u93 93) u100 100),Z557,Z557⟩,⟨Z1564,(R Z6382 u104 104),Z1564,Z1564⟩,⟨(R u56 Z2888 56),(R Z7256 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4191 u22 22)⟩,⟨⟨(R u65 Z840 65),(R Z5558 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,Z6628,Z1770,Z1770⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7736 u28 28) u104 104),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4957,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u118 118),Z5837,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u108 Z2166 108),(R (R Z6813 u68 68) u104 104),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3564⟩,⟨⟨(R u1 Z402 1),(R Z5290 u22 22),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1360,Z6184,Z1360,Z1360⟩,⟨Z2643,Z7059,Z2643,Z2643⟩,Z3863⟩,⟨⟨(R Z649 u93 93),Z5441,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1614,Z6442,Z1614,Z1614⟩,⟨(R u121 Z2955 121),Z7370,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4350⟩,⟨⟨(R u84 Z891 84),(R Z5596 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1821,(R Z6715 u68 68),Z1821,Z1821⟩,⟨Z3333,(R Z7825 u104 104),Z3333,Z3333⟩,(R Z4794 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z4845 u53 53) u76 76) u100 100) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z941 u20 20),Z5652,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1921 u117 117),(R Z6748 u68 68),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3388⟩,⟨⟨Z296,(R Z4994 u100 100),Z296,Z296⟩,⟨(R u71 Z1171 71),(R Z5980 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6861 u68 68),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3620⟩,⟨⟨Z483,(R (R Z5348 u53 53) u117 117),Z483,Z483⟩,⟨Z1421,Z6260,Z1421,Z1421⟩,⟨(R u56 Z2671 56),(R Z7135 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R Z703 u110 110),(R Z5498 u50 50),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1689 65),(R Z6516 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z3031 57),(R Z7473 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4555⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4881 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1009 84),(R Z5730 u38 38),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z6768 u68 68),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,Z3451⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5043 u50 50) u53 53) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1242 57),(R Z6024 u68 68),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2444 111),Z6893,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3696⟩,⟨⟨Z514,Z5381,Z514,Z514⟩,⟨(R u126 Z1541 126),(R Z6342 u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2869,(R Z7200 u80 80),Z2869,Z2869⟩,Z4059⟩,⟨⟨Z770,(R (R Z5524 u93 93) u100 100),Z770,Z770⟩,⟨Z1756,Z6572,Z1756,Z1756⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7596 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4716 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4939,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5792 u53 53) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),(R (R Z6792 u68 68) u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3501⟩,⟨⟨(R u7 Z342 7),(R (R Z5241 u22 22) u50 50),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1325,(R Z6082 u104 104),Z1325,Z1325⟩,⟨(R Z2612 u118 118),(R (R Z6996 u28 28) u104 104),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3791⟩,⟨⟨Z599,(R (R Z5425 u50 50) u93 93),Z599,Z599⟩,⟨Z1579,Z6406,Z1579,Z1579⟩,⟨(R u57 Z2939 57),Z7276,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4240 u22 22) u53 53) u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z5564 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z6646,Z1787,Z1787⟩,⟨(R u111 Z3257 111),(R Z7746 u28 28),(R u111 Z3257 111),(R u111 Z3257 111)⟩,(R (R Z4776 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4965,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5859 u50 50) u53 53) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2189,(R Z6822 u68 68),Z2189,Z2189⟩,Z3572⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1369,(R Z6194 u28 28),Z1369,Z1369⟩,⟨Z2647,(R Z7069 u80 80),Z2647,Z2647⟩,Z3875⟩,⟨⟨Z653,(R Z5456 u38 38),Z653,Z653⟩,⟨Z1633,(R Z6456 u28 28),Z1633,Z1633⟩,⟨(R u121 Z2960 121),(R Z7404 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4366⟩,⟨⟨Z899,(R (R Z5613 u53 53) u117 117),Z899,Z899⟩,⟨Z1828,(R (R Z6726 u68 68) u104 104),Z1828,Z1828⟩,Z3351,(R (R Z4799 u76 76) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24062 ok24062)
