import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s28825 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (node (lf 10773132750418740527108) (lf 109964048269376) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 118211393151171) (lf 7969930263337716285448) (lf 118211393151171) (lf 118211393151171)) (lf 131407143297191)) (node (node (lf 614411) (lf 1835019) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 7379562415175108132908) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 118757322850326) (lf 5436465227) (lf 5436465227)) (lf 202317723713584)) (node (node (lf 14161240211) (lf 126458870685798) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827497320592) (lf 8486367065097252634678) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 103367511432038939215151174) (lf 7969930285327948841008) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249018049)) (node (node (lf 1270031589404983306) (lf 8634040080386325397528) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115691372719) (lf 9150611991234194735176) (lf 106115691372719) (lf 106115691372719)) (lf 123710025162911) (lf 3309873))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 136352864600136) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852101) (lf 111060070252556) (lf 48933703852101) (lf 48933703852101)) (lf 130307900334283)) (node (node (lf 1302673) (lf 16643981323) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486564) (lf 8634112148975479734316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714443) (lf 130852622024736) (lf 16040714443) (lf 16040714443)) (lf 1666396739890462770)) (node (node (lf 30238650343447) (lf 125354526933016) (lf 30238650343447) (lf 30238650343447)) (node (lf 169328347856932) (lf 900825483422728250) (lf 169328347856932) (lf 169328347856932)) (node (lf 135804116066455) (lf 130855037943876) (lf 135804116066455) (lf 135804116066455)) (lf 3547567)) (node (node (lf 10805829787) (lf 8855491081263790243864) (lf 10805829787) (lf 10805829787)) (node (lf 106115557105825) (lf 9150639020528540401750) (lf 106115557105825) (lf 106115557105825)) (lf 1153045214564909264) (lf 3244351))) (node (node (node (lf 11074084997) (lf 900803497418096664) (lf 11074084997) (lf 11074084997)) (node (lf 127005875298467) (lf 15705309290) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311039013001) (lf 84672327663636) (lf 119311039013001) (lf 119311039013001)) (lf 1941733)) (node (node (lf 3288473613) (lf 105557411708939) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 1080962874132086836) (lf 11879702699) (lf 11879702699)) (node (lf 16174948553) (lf 122056931524646) (lf 16174948553) (lf 16174948553)) (lf 7986798679)) (node (node (lf 7896026205551422750854) (lf 8412526029114077249560) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512780695877238806) (lf 1053967664244621370) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120901657) (lf 7969885260326791331908) (lf 8120901657) (lf 8120901657)) (lf 3326231)) (node (node (lf 10625612834976808763408) (lf 12080070708) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15235326147) (lf 8855491123045232099428) (lf 15235326147) (lf 15235326147)) (lf 15369789603) (lf 3162443))) (node (node (node (lf 1630343) (lf 12214951990) (lf 1630343) (lf 1630343)) (node (lf 58827831894059) (lf 7896017206044386557996) (lf 58827831894059) (lf 58827831894059)) (node (lf 129206509461699) (lf 118757188632596) (lf 129206509461699) (lf 129206509461699)) (lf 132507192090855)) (node (node (lf 14027071633) (lf 123158725189704) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 1117012566435889204) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134419) (lf 107763548586026) (lf 14430134419) (lf 14430134419)) (lf 17181909238)) (node (node (lf 84122774184073) (lf 7896071238244798824472) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414164371814563866) (lf 8634103152771341254720) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1117015867454455960) (lf 118761215164496) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3227943)) (node (node (lf 2886000675) (lf 15033876534) (lf 2886000675) (lf 2886000675)) (node (lf 15369576645) (lf 93467615510536) (lf 15369576645) (lf 15369576645)) (lf 125909249589412) (lf 3375461)))) (node (node (node (node (lf 1106053) (lf 3424627) (lf 1106053) (lf 1106053)) (node (lf 10773348927599370608644) (lf 125357211287616) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 7896134315035445444742) (lf 122054918258696) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1071983720075411622)) (node (node (lf 1663115) (lf 15301640203) (lf 1663115) (lf 1663115)) (node (lf 1351104630041640972) (lf 7896107278036934131756) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 104463671476246) (lf 5302214727) (lf 5302214727)) (lf 132507191877809)) (node (node (lf 3556941843) (lf 1080989262411497483) (lf 3556941843) (lf 3556941843)) (node (lf 3557187619) (lf 981894682143948854) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748167) (lf 130853695766576) (lf 119311441748167) (lf 119311441748167)) (lf 1157561459784024256)) (node (node (lf 119857170497674) (lf 1026943870544150552) (lf 119857170497674) (lf 119857170497674)) (node (lf 105565935485086) (lf 8855491107652069310536) (lf 105565935485086) (lf 105565935485086)) (lf 1008928926708973726) (lf 3473717))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 126458199326806) (lf 1368103) (lf 1368103)) (node (lf 12101460473106039095364) (lf 130851279847436) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1071986469458690250)) (node (node (lf 1433739) (lf 119858310512647) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488437388) (lf 9150666019036560490540) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125297862) (lf 7969786163542802956324) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1859795)) (node (node (lf 100615582834835) (lf 136349643374616) (lf 100615582834835) (lf 100615582834835)) (node (lf 99517816152213) (lf 1080969471201902650) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 1622086) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227913)) (node (node (lf 10671579287) (lf 11543199788) (lf 10671579287) (lf 10671579287)) (node (lf 1153027620231151776) (lf 1053967671760863332) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 1153045214162190496) (lf 3375425))) (node (node (node (lf 13221601413) (lf 1035911486239457304) (lf 13221601413) (lf 13221601413)) (node (lf 11208532105) (lf 128658162139236) (lf 11208532105) (lf 11208532105)) (node (lf 972888033719779464) (lf 6493992585651732906004) (lf 972888033719779464) (lf 972888033719779464)) (lf 62129856929895)) (node (node (lf 5435957257) (lf 15033491514) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 8412580087702768582708) (lf 11745452199) (lf 11745452199)) (node (lf 16174948497) (lf 114360350015526) (lf 16174948497) (lf 16174948497)) (lf 16712130775)) (node (node (lf 48929945346069) (lf 7084369463003828371480) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802505322663) (lf 981894682815037504) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509721) (lf 114362363281476) (lf 123709622509721) (lf 123709622509721)) (lf 3277083)) (node (node (lf 106113677861009) (lf 14631206964) (lf 106113677861009) (lf 106113677861009)) (node (lf 14161633475) (lf 7969624018563054534664) (lf 14161633475) (lf 14161633475)) (lf 15772442819) (lf 3342673))) (node (node (node (lf 9740205138888510980100) (lf 12885426183) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 819749694074175532) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027415749) (lf 7969849205141493235732) (lf 14027415749) (lf 14027415749)) (lf 132507192058031)) (node (node (lf 1543675923) (lf 119861129830486) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 9150620987438333214772) (lf 12953460911) (lf 12953460911)) (node (lf 680005) (lf 130853293113386) (lf 680005) (lf 680005)) (lf 2105581)) (node (node (lf 119307280507017) (lf 9150449835259330035736) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058221) (lf 1008923977697640520) (lf 12685058221) (lf 12685058221)) (node (lf 122060489244826) (lf 130856380121176) (lf 122060489244826) (lf 122060489244826)) (lf 3195179)) (node (node (lf 15235063971) (lf 131953610063926) (lf 15235063971) (lf 15235063971)) (node (lf 1026930679425286276) (lf 114358336749576) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 56631493189671) (lf 3359079)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 136352327729216) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 90169349013516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1925227)) (node (node (lf 9887652990688889487364) (lf 15436177510) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460059301) (lf 8634040091381441675308) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731143) (lf 1261594) (lf 7449731143) (lf 7449731143)) (lf 9445818464107209818288)) (node (node (lf 810731505810817156) (lf 94568200896536) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3691405331) (lf 8412679167994082541622) (lf 3691405331) (lf 3691405331)) (node (lf 122610110881943) (lf 118760007204926) (lf 122610110881943) (lf 122610110881943)) (lf 3227907)) (node (node (lf 2214846487) (lf 1117015863091724312) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 1053965472469172310) (lf 35738356162593) (lf 35738356162593)) (lf 123710025179345) (lf 3408183))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 1835226) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502125765) (lf 7969930265536739541004) (lf 119310502125765) (lf 119310502125765)) (lf 1071985919098699946)) (node (node (lf 1695879) (lf 864790093830291508) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 7896026217641687826484) (lf 4228259887) (lf 4228259887)) (node (lf 1513254010252492816) (lf 130852890460196) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 2023543)) (node (node (lf 118209782161559) (lf 7895981166252251250712) (lf 118209782161559) (lf 118209782161559)) (node (lf 99517749035156) (lf 1035937872303685690) (lf 99517749035156) (lf 99517749035156)) (node (lf 5973401673) (lf 122060286967896) (lf 5973401673) (lf 5973401673)) (lf 3293453)) (node (node (lf 14966579351) (lf 14631141420) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 1053967672163516516) (lf 4765294659) (lf 4765294659)) (lf 6778806339) (lf 3522881))) (node (node (node (lf 1105927) (lf 11543085067) (lf 1105927) (lf 1105927)) (node (lf 11812520100) (lf 131956831289446) (lf 11812520100) (lf 11812520100)) (node (lf 1486230763019452426) (lf 93468420816916) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 7584211047)) (node (node (lf 9731940489) (lf 900825483422728199) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 8486403092794760036404) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353681) (lf 7969786166841337839658) (lf 132506252353681) (lf 132506252353681)) (lf 16577650871)) (node (node (lf 18143619751945) (lf 9150404799263056248856) (lf 18143619751945) (lf 18143619751945)) (node (lf 1107989974220161190) (lf 8634040102376557953088) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136904298930377) (lf 111063962566726) (lf 136904298930377) (lf 136904298930377)) (lf 3244321)) (node (node (lf 864779649745617040) (lf 128654940913716) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 4899512387) (lf 7969660047360073564168) (lf 4899512387) (lf 4899512387)) (lf 55531981545509) (lf 3359063))) (node (node (node (lf 13490004101) (lf 13422362631) (lf 13490004101) (lf 13490004101)) (node (lf 8633859947400709554314) (lf 8486322023603420708908) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906513093) (lf 87970996813846) (lf 15906513093) (lf 15906513093)) (lf 1080995317913796782)) (node (node (lf 10134659219) (lf 1035945571368353878) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 1026920777309962294) (lf 11879686289) (lf 11879686289)) (node (lf 5973254165) (lf 1441840) (lf 5973254165) (lf 5973254165)) (lf 7449862207)) (node (node (lf 119307817394313) (lf 8412616101106624823320) (lf 119307817394313) (lf 119307817394313)) (node (lf 4362592315) (lf 8855401035659521736776) (lf 4362592315) (lf 4362592315)) (lf 1826911) (lf 3375405)) (node (node (lf 12013887651) (lf 14362001466) (lf 12013887651) (lf 12013887651)) (node (lf 56630687948871) (lf 7305793433487435923464) (lf 56630687948871) (lf 56630687948871)) (lf 13208400238163494748198) (lf 3391851)))) (node (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 15369347237) (lf 125357748158536) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 93467883945996) (lf 40136939708425) (lf 40136939708425)) (lf 1630363545428901930)) (node (node (lf 774698310208405636) (lf 16107044875) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390243469) (lf 1080987067414872108) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 114359947362336) (lf 14966989007) (lf 14966989007)) (lf 974899)) (node (node (lf 98966046916740) (lf 105563317338136) (lf 98966046916740) (lf 98966046916740)) (node (lf 12282388643) (lf 1053965470321688630) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631447) (lf 108864805060676) (lf 122609976631447) (lf 122609976631447)) (lf 3326211)) (node (node (lf 4228112411) (lf 9150611964845915668504) (lf 4228112411) (lf 4228112411)) (node (lf 175926222913568) (lf 8634103164865969160278) (lf 175926222913568) (lf 175926222913568)) (lf 123710025113761) (lf 3391803))) (node (node (node (lf 4630683653) (lf 10201686040) (lf 4630683653) (lf 4630683653)) (node (lf 15503515811) (lf 16107913328) (lf 15503515811) (lf 15503515811)) (node (lf 119310502125705) (lf 5903633724897170210836) (lf 119310502125705) (lf 119310502125705)) (lf 15906726061)) (node (node (lf 7600842271574581133446) (lf 123157517230134) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 864790088797077556) (lf 7449468971) (lf 7449468971)) (node (lf 123709085573321) (lf 118758262374436) (lf 123709085573321) (lf 123709085573321)) (lf 8121147447)) (node (node (lf 6715326495144419672198) (lf 9150359763266782461976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 30239992635415) (lf 125359358771258) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106505241) (lf 1949806) (lf 48934106505241) (lf 48934106505241)) (lf 3260687)) (node (node (lf 35736342749209) (lf 128654404042796) (lf 35736342749209) (lf 35736342749209)) (node (lf 5570650179) (lf 1080992568462671978) (lf 5570650179) (lf 5570650179)) (lf 7181459491) (lf 3227975))) (node (node (node (lf 581639) (lf 12080021515) (lf 581639) (lf 581639)) (node (lf 11812503688) (lf 136355548954736) (lf 11812503688) (lf 11812503688)) (node (lf 15772278987) (lf 107762072190996) (lf 15772278987) (lf 15772278987)) (lf 7449960551)) (node (node (lf 10805715081) (lf 1035933474257108999) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446959) (lf 8855401024664405458996) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839151171) (lf 1392682) (lf 5839151171) (lf 5839151171)) (lf 25233924214)) (node (node (lf 10330573015638421454868) (lf 1026904284635545624) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076653868811560468630) (lf 1080983770222166080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570696) (lf 122059079008326) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3227941)) (node (node (lf 8265006124671624741008) (lf 105565330604086) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 6778560517) (lf 8191029983444245594120) (lf 6778560517) (lf 6778560517)) (lf 195719848296484) (lf 3277151))) (node (node (node (lf 7379382255801213173892) (lf 1785863) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 963864884029112364) (lf 1417261) (lf 1417261)) (node (lf 129756332376204) (lf 7969786155846221561878) (lf 129756332376204) (lf 129756332376204)) (lf 1076488969238724782)) (node (node (lf 10403111059) (lf 131956026171504) (lf 10403111059) (lf 10403111059)) (node (lf 12953460881) (lf 1116992771199549494) (lf 12953460881) (lf 12953460881)) (node (lf 52232775720983) (lf 7969885249331675054128) (lf 52232775720983) (lf 52232775720983)) (lf 210014103650366)) (node (node (lf 972865490711134344) (lf 9150485864056349065240) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228341815) (lf 1053965471529648200) (lf 4228341815) (lf 4228341815)) (lf 123710025195735) (lf 3522861)) (node (node (lf 55528357404707) (lf 15435874362) (lf 55528357404707) (lf 55528357404707)) (node (lf 127007083520195) (lf 7674737322161552801800) (lf 127007083520195) (lf 127007083520195)) (lf 131407143526567) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 10773348927599370608674) (lf 117660629778496) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 127007486173379) (lf 114358336749576) (lf 127007486173379) (lf 127007486173379)) (lf 135805189808295)) (node (node (lf 1155211) (lf 1835147) (lf 1155211) (lf 1155211)) (node (lf 11068262641749675245580) (lf 8412580083304722071596) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465223) (lf 122055857782806) (lf 5436465223) (lf 5436465223)) (lf 202317723467824)) (node (node (lf 7748434236364146507923) (lf 131956428824688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 8633941017687197483062) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 114361021104176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17248952545)) (node (node (lf 120407194820755) (lf 8855401009271242670104) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691372703) (lf 8634112164368642523208) (lf 106115691372703) (lf 106115691372703)) (lf 122610245099727) (lf 3375413))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 125905692565637) (lf 14631485526) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 118756651761676) (lf 44535120437257) (lf 44535120437257)) (lf 131407411962059)) (node (node (lf 1433745) (lf 16644137080) (lf 1433745) (lf 1433745)) (node (lf 8707655931444491223180) (lf 8855473077860397006892) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972615) (lf 118757993938976) (lf 14966972615) (lf 14966972615)) (lf 2023651)) (node (node (lf 47832447000599) (lf 126454038577176) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347856916) (lf 1026926274868150330) (lf 169328347856916) (lf 169328347856916)) (node (lf 9076798002144061571270) (lf 114362497499206) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3383707)) (node (node (lf 10805829783) (lf 9150638986443679940632) (lf 10805829783) (lf 10805829783)) (node (lf 141300197630113) (lf 126458871365734) (lf 141300197630113) (lf 141300197630113)) (lf 1013431976446263456) (lf 3277119))) (node (node (node (lf 13221568645) (lf 963853892201398296) (lf 13221568645) (lf 13221568645)) (node (lf 127005875364007) (lf 16107962480) (lf 127005875364007) (lf 127005875364007)) (node (lf 972891882211819716) (lf 87970862596116) (lf 972891882211819716) (lf 972891882211819716)) (lf 15906676909)) (node (node (lf 5435957261) (lf 109955995090951) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 7379562419573154644020) (lf 11879702695) (lf 11879702695)) (node (lf 14027399313) (lf 1359910) (lf 14027399313) (lf 14027399313)) (lf 7986798647)) (node (node (lf 1253401) (lf 8855247886883911794712) (lf 1253401) (lf 1253401)) (node (lf 105015642841255) (lf 1053968763756265530) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426767385) (lf 108864805060676) (lf 66526426767385) (lf 66526426767385)) (lf 3490073)) (node (node (lf 106113677910169) (lf 105565196386356) (lf 106113677910169) (lf 106113677910169)) (node (lf 13624729795) (lf 9150639029324633423974) (lf 13624729795) (lf 13624729795)) (lf 15772475619) (lf 3342667))) (node (node (node (lf 1122313) (lf 475143) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 8486313016404165951532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314800843) (lf 122055723565076) (lf 129207314800843) (lf 129207314800843)) (lf 132507192090831)) (node (node (lf 14027202705) (lf 1026930675532202056) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795126800) (lf 1026943872423198772) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569923) (lf 108863060230186) (lf 14698569923) (lf 14698569923)) (lf 140754200477912)) (node (node (lf 119307280507029) (lf 8412580072309605793816) (lf 119307280507029) (lf 119307280507029)) (node (lf 1414162721943142426) (lf 8855464081656258527296) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066955) (lf 122059750096976) (lf 122610245066955) (lf 122610245066955)) (lf 3309863)) (node (node (lf 11208532131) (lf 125356540198966) (lf 11208532131) (lf 11208532131)) (node (lf 13490495621) (lf 7969786148149640167432) (lf 13490495621) (lf 13490495621)) (lf 1062975421309026468) (lf 3391845)))) (node (node (node (node (lf 1138821) (lf 3473779) (lf 1138821) (lf 1138821)) (node (lf 11611185315) (lf 126456722931776) (lf 11611185315) (lf 11611185315)) (node (lf 8486430125394151096454) (lf 130851011411976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1108012517094375590)) (node (node (lf 1155085) (lf 15435874311) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 1008916279237083180) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 108861718052886) (lf 6375989323) (lf 6375989323)) (lf 1153054011731837136)) (node (node (lf 3556974613) (lf 1080992560946429963) (lf 3556974613) (lf 3556974613)) (node (lf 3557187603) (lf 1008916279908171830) (lf 3557187603) (lf 3557187603)) (node (lf 119311441748119) (lf 107764890763326) (lf 119311441748119) (lf 119311441748119)) (lf 3162371)) (node (node (lf 981871590588432522) (lf 1035951069798907928) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 864796144030826654) (lf 9150639012831959007304) (lf 864796144030826654) (lf 864796144030826654)) (lf 1008928926708908190) (lf 3506485))) (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (node (lf 56628540137507) (lf 128657222615126) (lf 56628540137507) (lf 56628540137507)) (node (lf 99135164195684672269221896) (lf 104463000387596) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1071986469458690218)) (node (node (lf 1695883) (lf 1116987274916986924) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 819754092120686644) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 96768029491236) (lf 1712209) (lf 1712209)) (lf 1859763)) (node (node (lf 118207768879251) (lf 6641602569237720039448) (lf 118207768879251) (lf 118207768879251)) (node (lf 103915996881045) (lf 1116998268757737530) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061472918) (lf 130855172161606) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178765)) (node (node (lf 12819095707) (lf 105564659515436) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595480224) (lf 1053968771272491110) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1859683) (lf 3408193))) (node (node (node (lf 11074183301) (lf 1053925885017407512) (lf 11074183301) (lf 11074183301)) (node (lf 11879637129) (lf 131956697071716) (lf 11879637129) (lf 11879637129)) (node (lf 972891882211819656) (lf 90169885884436) (lf 972891882211819656) (lf 972891882211819656)) (lf 7584211051)) (node (node (lf 3288604689) (lf 128649974464523) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 8486367063997741006900) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353737) (lf 118758396592166) (lf 132506252353737) (lf 132506252353737)) (lf 16712130743)) (node (node (lf 18143619768329) (lf 7379517368183718068248) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322647) (lf 8486403099391829803072) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762043081) (lf 118760409858116) (lf 136903762043081) (lf 136903762043081)) (lf 3293467)) (node (node (lf 123705863905425) (lf 15033860148) (lf 123705863905425) (lf 123705863905425)) (node (lf 15235375299) (lf 5534689829625983565832) (lf 15235375299) (lf 15235375299)) (lf 15772442787) (lf 3375445))) (node (node (node (lf 9731907717) (lf 12886007872) (lf 9731907717) (lf 9731907717)) (node (lf 129204227498147) (lf 7084369473998944649260) (lf 129204227498147) (lf 129204227498147)) (node (lf 15906513099) (lf 104463537258516) (lf 15906513099) (lf 15906513099)) (lf 131407411994831)) (node (node (lf 1812111379) (lf 123159664713814) (lf 1812111379) (lf 1812111379)) (node (lf 16174686383) (lf 900819985864540214) (lf 16174686383) (lf 16174686383)) (node (lf 679957) (lf 108863462883376) (lf 679957) (lf 679957)) (lf 2105533)) (node (node (lf 88520954912905) (lf 7896107267041817853976) (lf 88520954912905) (lf 88520954912905)) (node (lf 105565801316524) (lf 8412679177889687191624) (lf 105565801316524) (lf 105565801316524)) (node (lf 122060489179290) (lf 130856782774366) (lf 122060489179290) (lf 122060489179290)) (lf 3244331)) (node (node (lf 11476983971) (lf 136351656640566) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 118756383326216) (lf 1630279) (lf 1630279)) (lf 61029808136231) (lf 3424615)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 117661166649416) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 91268860657676) (lf 1646665) (lf 1646665)) (lf 61030076604459)) (node (node (lf 9731940485) (lf 15704342535) (lf 9731940485) (lf 9731940485)) (node (lf 95119232770189) (lf 9150548925446248644652) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 96767761055776) (lf 7449862223) (lf 7449862223)) (lf 1153054011731607728)) (node (node (lf 83572884127876) (lf 98966247473176) (lf 83572884127876) (lf 83572884127876)) (node (lf 12282405043) (lf 8486466144289054965814) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415303) (lf 122058542137406) (lf 135804250415303) (lf 135804250415303)) (lf 3260675)) (node (node (lf 4228128799) (lf 8486529178191163850776) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 1080987070233444438) (lf 175926223028272) (lf 175926223028272)) (lf 141302345490649) (lf 3424567))) (node (node (node (lf 2483134469) (lf 83571943604235) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 15302606948) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 110514274869385) (lf 114358605185036) (lf 110514274869385) (lf 110514274869385)) (lf 16175177963)) (node (node (lf 1433759) (lf 123157383012404) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 981884786404933684) (lf 7449485359) (lf 7449485359)) (node (lf 14027448521) (lf 104464611000356) (lf 14027448521) (lf 14027448521)) (lf 991351)) (node (node (lf 100615985488019) (lf 1008900884731887640) (lf 100615985488019) (lf 100615985488019)) (node (lf 846776247694688404) (lf 1117002666804314170) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8120901719) (lf 1769560) (lf 8120901719) (lf 8120901719)) (lf 3162383)) (node (node (lf 14966841503) (lf 15033794604) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 1117018066946818148) (lf 5033730115) (lf 5033730115)) (lf 6778806307) (lf 3547567))) (node (node (node (lf 73735) (lf 11543863340) (lf 73735) (lf 73735)) (node (lf 96768164659336) (lf 136354877866086) (lf 96768164659336) (lf 96768164659336)) (node (lf 12175328513094792527882) (lf 96766955749396) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 62129856897071)) (node (node (lf 10805715085) (lf 900825487650652224) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 9150485879449511854132) (lf 16040583343) (lf 16040583343)) (node (lf 8855446076609906933904) (lf 96768432144426) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1117028512710705334)) (node (node (lf 48930482233365) (lf 864774695634288664) (lf 48930482233365) (lf 48930482233365)) (node (lf 1107989974220161174) (lf 8855401031261475225664) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709622395033) (lf 7969930297422576746566) (lf 123709622395033) (lf 123709622395033)) (lf 3277089)) (node (node (lf 1008894837821472912) (lf 131953475846196) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 55530236715075) (lf 5903633718300100444168) (lf 55530236715075) (lf 55530236715075)) (lf 195719848542276) (lf 3408215))) (node (node (node (lf 10268844169) (lf 13422878792) (lf 10268844169) (lf 10268844169)) (node (lf 1053937981860438154) (lf 8633895976193365557292) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14027366541) (lf 7969714098252183502870) (lf 14027366541) (lf 14027366541)) (lf 8855513644349823500462)) (node (node (lf 10403094675) (lf 1117010364392734806) (lf 10403094675) (lf 10403094675)) (node (lf 16174686381) (lf 1035927976698921014) (lf 16174686381) (lf 16174686381)) (node (lf 565269) (lf 130853695766576) (lf 565269) (lf 565269)) (lf 210014640652382)) (node (node (lf 720660063086346376) (lf 8486403077401597247512) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356211743) (lf 9150548940839411433544) (lf 35738356211743) (lf 35738356211743)) (lf 6376054863) (lf 3391789)) (node (node (lf 15235113123) (lf 1785914) (lf 15235113123) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 7674728314962298044424) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 13208400242012120989734) (lf 3441003)))) (node (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 12148056197) (lf 126457259802696) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852103) (lf 7969786150348663422988) (lf 48933703852103) (lf 48933703852103)) (lf 1630361895557480490)) (node (node (lf 81605370723245044590002182) (lf 16107266160) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 1117015864433901612) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730831) (lf 118757993938976) (lf 16040730831) (lf 16040730831)) (lf 811091)) (node (node (lf 98966248267908) (lf 109961363914776) (lf 98966248267908) (lf 98966248267908)) (node (lf 12282388627) (lf 1080987068085960758) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 111063828348996) (lf 118211661586583) (lf 118211661586583)) (lf 3449251)) (node (node (lf 6375596059) (lf 8634112137980363456536) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421873) (lf 8634112172065223917654) (lf 106115691421873) (lf 106115691421873)) (lf 141302345441489) (lf 3440955))) (node (node (node (lf 4630814725) (lf 810731504870522904) (lf 4630814725) (lf 4630814725)) (node (lf 12282355879) (lf 16644784248) (lf 12282355879) (lf 12282355879)) (node (lf 119311039013061) (lf 82473304375316) (lf 119311039013061) (lf 119311039013061)) (lf 16175177957)) (node (node (lf 1187857) (lf 1026920779659116598) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 900818886352912436) (lf 4228243495) (lf 4228243495)) (node (lf 132505178595529) (lf 130852890460196) (lf 132505178595529) (lf 132505178595529)) (lf 974951)) (node (node (lf 7895918115861830975622) (lf 810731499703140376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307581975) (lf 128657893703738) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882073) (lf 108864402407486) (lf 66526426882073) (lf 66526426882073)) (lf 3293455)) (node (node (lf 35736342700049) (lf 131952938975276) (lf 35736342700049) (lf 35736342700049)) (node (lf 13356277955) (lf 1117024664016584816) (lf 13356277955) (lf 13356277955)) (lf 15504023779) (lf 3260743))) (node (node (node (lf 1122439) (lf 12080734260) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 6715425585324827770924) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 108861583835156) (lf 14698504387) (lf 14698504387)) (lf 61030076833871)) (node (node (lf 11879456905) (lf 1035933476472012864) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 9150548929844295155764) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839151123) (lf 130853293113386) (lf 5839151123) (lf 5839151123)) (lf 206716307161176)) (node (node (lf 10330573011789929414664) (lf 1053925882802421784) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638576050203) (lf 1053965470992777280) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008925627905540248) (lf 8781650087062056714310) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3309861)) (node (node (lf 1008911880453030032) (lf 109963377180726) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13490495683) (lf 87970057289736) (lf 13490495683) (lf 13490495683)) (lf 125909316706469) (lf 3318163))) (node (node (node (lf 106507) (lf 1785867) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 123156845510700) (lf 26941055131685) (lf 26941055131685)) (node (lf 129755929673868) (lf 104463671476246) (lf 129755929673868) (lf 129755929673868)) (lf 1974385)) (node (node (lf 12013723795) (lf 125359358771207) (lf 12013723795) (lf 12013723795)) (node (lf 16174817457) (lf 7379562420672666271798) (lf 16174817457) (lf 16174817457)) (node (lf 48934106488855) (lf 8191246178216592326704) (lf 48934106488855) (lf 48934106488855)) (lf 1720439936224313406)) (node (node (lf 972865490711117960) (lf 1008923974476415000) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4228341807) (lf 1080987069293920328) (lf 4228341807) (lf 4228341807)) (lf 123710025195727) (lf 3178801)) (node (node (lf 55528894275619) (lf 15704342586) (lf 55528894275619) (lf 55528894275619)) (node (lf 118211393167559) (lf 7969885227341442498568) (lf 118211393167559) (lf 118211393167559)) (lf 127008828350631) (lf 3375473))))) (node (node (node (node (node (lf 155659) (lf 3359091) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 14631305280) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127008023044291) (lf 118756383326216) (lf 127008023044291) (lf 127008023044291)) (lf 1108016365720846534)) (node (node (lf 1269899) (lf 15301640199) (lf 1269899) (lf 1269899)) (node (lf 1351106279510458404) (lf 8486367059599694495788) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6376005711) (lf 1228822) (lf 6376005711) (lf 6376005711)) (lf 141303419363537)) (node (node (lf 1220629) (lf 136354475335800) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 9150449851752004452406) (lf 3691421747) (lf 3691421747)) (node (lf 103367511405016791359471638) (lf 8191327243009885143088) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 17248952513)) (node (node (lf 86871821664394) (lf 9150548914451132366872) (lf 86871821664394) (lf 86871821664394)) (node (lf 105565935550638) (lf 8855473093253559795784) (lf 105565935550638) (lf 105565935550638)) (lf 122610245099679) (lf 3391797))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 15034138710) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166948361) (lf 122055186694156) (lf 48933166948361) (lf 48933166948361)) (lf 131407411962027)) (node (node (lf 1695889) (lf 94567328596012) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486540) (lf 9150620983040286703660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714439) (lf 7969759141945038684196) (lf 16040714439) (lf 16040714439)) (lf 2023635)) (node (node (lf 47832447049751) (lf 128653061865496) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387137825643986964) (lf 1035933474257109050) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8191327264458147414166) (lf 118760544075846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178761)) (node (node (lf 12819112095) (lf 98967589650476) (lf 12819112095) (lf 12819112095)) (node (lf 869299194305052832) (lf 128657894621290) (lf 869299194305052832) (lf 869299194305052832)) (lf 1153045214564909216) (lf 3309887))) (node (node (node (lf 10000375941) (lf 123155503964184) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 16644833400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7969930299079227113608) (lf 7969714097152671875092) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1941677)) (node (node (lf 2214731785) (lf 109955995090955) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 7896071253637961613364) (lf 12819243183) (lf 12819243183)) (node (lf 16175079633) (lf 107763280150566) (lf 16175079633) (lf 16175079633)) (lf 7986667575)) (node (node (lf 18143619768341) (lf 9150395792063801491480) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841239) (lf 1080992560946430010) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622509769) (lf 111063828348996) (lf 123709622509769) (lf 123709622509769)) (lf 3195163)) (node (node (lf 123705863954585) (lf 109963242962996) (lf 123705863954585) (lf 123705863954585)) (node (lf 14161600707) (lf 9150666050922397696102) (lf 14161600707) (lf 14161600707)) (lf 15504007363) (lf 3178833))) (node (node (node (lf 9739988966106397196292) (lf 475147) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 8855247897879028072492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314768067) (lf 1212436) (lf 129207314768067) (lf 129207314768067)) (lf 132507192090799)) (node (node (lf 7674638256168252833928) (lf 1053952273296474184) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702701) (lf 8855464075059188760628) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 114360618450986) (lf 14698569875) (lf 14698569875)) (lf 16712122584)) (node (node (lf 88520954929289) (lf 8486367048604578218008) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953559221) (lf 8634112159970596012096) (lf 12953559221) (lf 12953559221)) (node (lf 122610245001371) (lf 130855843250256) (lf 122610245001371) (lf 122610245001371)) (lf 3326247)) (node (node (lf 11476967587) (lf 126456051843126) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 104462731952136) (lf 125907571875973) (lf 125907571875973)) (lf 129757741613220) (lf 3457381)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 12148056227) (lf 128655746220096) (lf 12148056227) (lf 12148056227)) (node (lf 8486466154191170060422) (lf 81373255860236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1108016365720617126)) (node (node (lf 9887652990688889487364) (lf 15436144742) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915728511147) (lf 8633977040986658373676) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731147) (lf 118757322850326) (lf 7449731147) (lf 7449731147)) (lf 1153054011731837104)) (node (node (lf 99516071190675) (lf 1117021359777448042) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959873587) (lf 8633977046484216512566) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881991) (lf 108864402407486) (lf 122610110881991) (lf 122610110881991)) (lf 3187075)) (node (node (lf 1302559) (lf 1053965468308422680) (lf 1302559) (lf 1302559)) (node (lf 105015575691422) (lf 9150666034429723279432) (lf 105015575691422) (lf 105015575691422)) (lf 1008928926440472734) (lf 3522869))) (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 131955757547606) (lf 56628540203047) (lf 56628540203047)) (node (lf 12101460473106039078920) (lf 7969885229540465754124) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1071986469458493610)) (node (node (lf 1302663) (lf 98965375107124) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 7084369478396991160372) (lf 3288719403) (lf 3288719403)) (node (lf 62127843434569) (lf 118758262374436) (lf 62127843434569) (lf 62127843434569)) (lf 1728691)) (node (node (lf 100615985504407) (lf 6715389545532692463640) (lf 100615985504407) (lf 100615985504407)) (node (lf 103366241173668) (lf 963880277192015930) (lf 103366241173668) (lf 103366241173668)) (node (lf 9076798001593970114710) (lf 1654858) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195149)) (node (node (lf 14966579355) (lf 109962706092076) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620231053472) (lf 1080992568060018794) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 6913040483) (lf 3440961))) (node (node (node (lf 13221666949) (lf 1080947482513244184) (lf 13221666949) (lf 13221666949)) (node (lf 11879620745) (lf 136354743648356) (lf 11879620745) (lf 11879620745)) (node (lf 972891882211803272) (lf 91269397528596) (lf 972891882211803272) (lf 972891882211803272)) (lf 62129856929871)) (node (node (lf 5436088337) (lf 131948912001031) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 7896107282434980642868) (lf 16040452267) (lf 16040452267)) (node (lf 123709085524113) (lf 122056931524646) (lf 123709085524113) (lf 123709085524113)) (lf 16577781975)) (node (node (lf 48930482233367) (lf 7896026202248525037592) (lf 48930482233367) (lf 48930482233367)) (node (lf 135801968320663) (lf 8633977051981774651456) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441666201) (lf 122058944790596) (lf 119311441666201) (lf 119311441666201)) (lf 3178785)) (node (node (lf 123708011454617) (lf 125356405981236) (lf 123708011454617) (lf 123708011454617)) (node (lf 8338874188302428700867) (lf 5903624711100845686792) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8634112179769926238370) (lf 3391829))) (node (node (node (lf 10268778629) (lf 12885426187) (lf 10268778629) (lf 10268778629)) (node (lf 129204361715875) (lf 7379517379178834346028) (lf 129204361715875) (lf 129204361715875)) (node (lf 14027415693) (lf 118757188632596) (lf 14027415693) (lf 14027415693)) (lf 131407411994799)) (node (node (lf 3422724115) (lf 123159664746582) (lf 3422724115) (lf 3422724115)) (node (lf 132504104607919) (lf 963870381587251254) (lf 132504104607919) (lf 132504104607919)) (node (lf 729157) (lf 114361021104176) (lf 729157) (lf 729157)) (lf 1941693)) (node (node (lf 119307817394325) (lf 981894680130682904) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564735) (lf 8486466154184659615816) (lf 1564735) (lf 1564735)) (lf 120410617757850) (lf 3260715)) (node (node (lf 12013854883) (lf 12885426234) (lf 12013854883) (lf 12013854883)) (node (lf 56630151028807) (lf 1114120) (lf 56630151028807) (lf 56630151028807)) (lf 13208400242012121219142) (lf 3457383)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 14631370824) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453701) (lf 93467883945996) (lf 44535120453701) (lf 44535120453701)) (lf 1630363545429098570)) (node (node (lf 11611021453) (lf 15704342539) (lf 11611021453) (lf 11611021453)) (node (lf 103915460059277) (lf 1117012565899018284) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448523) (lf 104464342564896) (lf 14027448523) (lf 14027448523)) (lf 1153054011597390000)) (node (node (lf 98966248267922) (lf 100065759117336) (lf 98966248267922) (lf 98966248267922)) (node (lf 12148170915) (lf 9150548930943806783542) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 1556542) (lf 119311441649815) (lf 119311441649815)) (lf 3293443)) (node (node (lf 6375612447) (lf 8634103130781108699160) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 1117015867252473942) (lf 175926223028256) (lf 175926223028256)) (lf 123710025179297) (lf 3522871))) (node (node (node (lf 4630618117) (lf 10201653272) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 15436824678) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119311039013063) (lf 118756651761676) (lf 119311039013063) (lf 119311039013063)) (lf 15906726117)) (node (node (lf 1695903) (lf 900819990092513334) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 8412535051706494795828) (lf 3154468903) (lf 3154468903)) (node (lf 15101206735) (lf 7969885242734605287460) (lf 15101206735) (lf 15101206735)) (lf 8121147495)) (node (node (lf 118209782145171) (lf 8412490000317058220056) (lf 118209782145171) (lf 118209782145171)) (node (lf 103366241058964) (lf 1053959967663112250) (lf 103366241058964) (lf 103366241058964)) (node (lf 5973401625) (lf 130856380121176) (lf 5973401625) (lf 5973401625)) (lf 3211535)) (node (node (lf 8191210140627843104918) (lf 125355869110316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5570601027) (lf 1053968771675144294) (lf 5570601027) (lf 5570601027)) (lf 7181492323) (lf 3162439))) (node (node (node (lf 188423) (lf 12080021511) (lf 188423) (lf 188423)) (node (lf 11141415048) (lf 131957099724906) (lf 11141415048) (lf 11141415048)) (node (lf 13893198019) (lf 7969786154746709934100) (lf 13893198019) (lf 13893198019)) (lf 7584211023)) (node (node (lf 11879456909) (lf 123158188318784) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 1008923976355463220) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 108863060230186) (lf 1728595) (lf 1728595)) (lf 2039929)) (node (node (lf 48929945329673) (lf 900803493190123544) (lf 48929945329673) (lf 48929945329673)) (node (lf 1107986125593821334) (lf 9150548936441364922432) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136904298930329) (lf 114362497499206) (lf 136904298930329) (lf 136904298930329)) (lf 3178789)) (node (node (lf 1008911880453079192) (lf 136351522422836) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 6778560579) (lf 82472499068936) (lf 6778560579) (lf 6778560579)) (lf 195719848542244) (lf 3490135))) (node (node (node (lf 13490069641) (lf 14362001419) (lf 13490069641) (lf 13490069641)) (node (lf 1053936882281627786) (lf 864785690750566444) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 129756332376260) (lf 8191075027137100775446) (lf 129756332376260) (lf 129756332376260)) (lf 1080995317913600174)) (node (node (lf 12013707411) (lf 15034171527) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607917) (lf 1053942375476838454) (lf 132504104607917) (lf 132504104607917)) (node (lf 1531272257321074708) (lf 7969849220534656024624) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 210014640652350)) (node (node (lf 972865490711134356) (lf 8633977029991542095896) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4362592311) (lf 123159933681736) (lf 4362592311) (lf 4362592311)) (lf 6376054815) (lf 3440941)) (node (node (lf 8338730055520019054755) (lf 1835066) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 7969876220142187741192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 108203214782563297027211302) (lf 3457387)))) (node (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 15369412773) (lf 128656283091016) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453641) (lf 96766418878476) (lf 44535120453641) (lf 44535120453641)) (lf 13355938164155175485482)) (node (node (lf 1187979) (lf 16643981319) (lf 1187979) (lf 1187979)) (node (lf 103915460010125) (lf 8634103141776224976940) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 122056528871456) (lf 13893198023) (lf 13893198023)) (lf 811059)) (node (node (lf 1237015) (lf 117657945423896) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 1117015865104990262) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 114362363281476) (lf 135804653068487) (lf 135804653068487)) (lf 3482023)) (node (node (lf 6375596055) (lf 8855473066865280729112) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421857) (lf 9150621006130030886998) (lf 106115691421857) (lf 106115691421857)) (lf 123709622460577) (lf 3473723))) (node (node (node (lf 9463472261) (lf 819738704125280280) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 15302656100) (lf 15503581351) (lf 15503581351)) (node (lf 114912455598217) (lf 7969669061156398088212) (lf 114912455598217) (lf 114912455598217)) (lf 1974509)) (node (node (lf 1140957193) (lf 1035927978913873974) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 963869282075623476) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353743) (lf 108862791794726) (lf 132506252353743) (lf 132506252353743)) (lf 974935)) (node (node (lf 7896026202252887867526) (lf 7084360455804573614104) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437512784544503578662) (lf 131956428636218) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901705) (lf 130854635290686) (lf 8120901705) (lf 8120901705)) (lf 3227927)) (node (node (lf 1297054836638023696) (lf 136350985551916) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 13624713411) (lf 8855473108646722584676) (lf 13624713411) (lf 13624713411)) (lf 15772459235) (lf 3293511))) (node (node (node (lf 1237127) (lf 12214255623) (lf 1237127) (lf 1237127)) (node (lf 58827026571307) (lf 810742494819418156) (lf 58827026571307) (lf 58827026571307)) (node (lf 15772246211) (lf 111060607123476) (lf 15772246211) (lf 15772246211)) (lf 61030076833839)) (node (node (lf 14026940553) (lf 1116998270033264704) (lf 14026940553) (lf 14026940553)) (node (lf 62125695672337) (lf 1026940573888315444) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698602707) (lf 104465013653546) (lf 14698602707) (lf 14698602707)) (lf 25233924184)) (node (node (lf 10330573015638421454856) (lf 1116976278525132824) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1414164371814629418) (lf 1080987068757049408) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1117015867454570648) (lf 130855172161606) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3162407)) (node (node (lf 2617548835) (lf 117659958689846) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 7969714090555602108424) (lf 125907571876035) (lf 125907571876035)) (lf 129757741859012) (lf 3342687))) (node (node (node (lf 221195) (lf 1835015) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 1053936877918699564) (lf 26941055131661) (lf 26941055131661)) (node (lf 129756332327052) (lf 108861718052886) (lf 129756332327052) (lf 129756332327052)) (lf 62129856716849)) (node (node (lf 14161207443) (lf 125359359058020) (lf 14161207443) (lf 14161207443)) (node (lf 16174686353) (lf 7896071254737473241142) (lf 16174686353) (lf 16174686353)) (node (lf 52232641470487) (lf 108863462883376) (lf 52232641470487) (lf 52232641470487)) (lf 17249018097)) (node (node (lf 1269787) (lf 8412679151501408124952) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 1117015866312949832) (lf 4228341791) (lf 4228341791)) (lf 123710025195679) (lf 3211569)) (node (node (lf 55528894341157) (lf 16107044922) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486189767) (lf 108860778528776) (lf 127007486189767) (lf 127007486189767)) (lf 135805726941383) (lf 3408241))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 15033958464) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023109831) (lf 8781623031379431981064) (lf 127008023109831) (lf 127008023109831)) (lf 1108016365720846502)) (node (node (lf 1400971) (lf 15301927012) (lf 1400971) (lf 1400971)) (node (lf 1351106279510458380) (lf 8855301941074556616748) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449747535) (lf 130851950936086) (lf 7449747535) (lf 7449747535)) (lf 141303419363505)) (node (node (lf 1677893651) (lf 136354475368568) (lf 1677893651) (lf 1677893651)) (node (lf 3959857203) (lf 7896107283534492270646) (lf 3959857203) (lf 3959857203)) (node (lf 122610110882003) (lf 118759067680816) (lf 122610110882003) (lf 122610110882003)) (lf 17248821441)) (node (node (lf 119857371897994) (lf 123159933288472) (lf 119857371897994) (lf 119857371897994)) (node (lf 105565935550622) (lf 9150620998433449492552) (lf 105565935550622) (lf 105565935550622)) (lf 1008928926708973774) (lf 3424565))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 125358687682646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 1146892) (lf 48933703852041) (lf 48933703852041)) (lf 131407411765419)) (node (node (lf 1302667) (lf 963864884028997639) (lf 1302667) (lf 1302667)) (node (lf 8707709974640019669132) (lf 8855491092258906521644) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845519) (lf 93469494558756) (lf 16040845519) (lf 16040845519)) (lf 2023603)) (node (node (lf 84023517438318590189256710) (lf 131951596797976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347742228) (lf 1053947873035026490) (lf 169328347742228) (lf 169328347742228)) (node (lf 9076798002144061571222) (lf 122059079008326) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211529)) (node (node (lf 14966595743) (lf 100067101294636) (lf 14966595743) (lf 14966595743)) (node (lf 1153027620231151792) (lf 136354476015736) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1153045214564843680) (lf 3350935))) (node (node (node (lf 11074117765) (lf 1026904287253135384) (lf 11074117765) (lf 11074117765)) (node (lf 11879637157) (lf 126459138850916) (lf 11879637157) (lf 11879637157)) (node (lf 936859236700815496) (lf 6272631656766815633428) (lf 936859236700815496) (lf 936859236700815496)) (lf 1957999)) (node (node (lf 3288473609) (lf 14630207495) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 981890283963154484) (lf 16040468655) (lf 16040468655)) (node (lf 15101206673) (lf 108862791794726) (lf 15101206673) (lf 15101206673)) (lf 16712130791)) (node (node (lf 13745439023113) (lf 819738698957897752) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 7896107289032050409536) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930391) (lf 7969930296323065118788) (lf 136904298930391) (lf 136904298930391)) (lf 3244315)) (node (node (lf 123708011454623) (lf 117659824472116) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235342531) (lf 9150666053121420951658) (lf 15235342531) (lf 15235342531)) (lf 15504007331) (lf 3293521))) (node (node (node (lf 79791760533807327459983364) (lf 1138746) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884532267569981440010) (lf 9150395803058917769260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 130851816718356) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507192058063)) (node (node (lf 1204243) (lf 1080973871060746312) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 8855473082258443518004) (lf 132503030849709) (lf 132503030849709)) (node (lf 981902380672499858) (lf 118758665027626) (lf 981902380672499858) (lf 981902380672499858)) (lf 17181909208)) (node (node (lf 119307817394327) (lf 8855301930079440338968) (lf 119307817394327) (lf 119307817394327)) (node (lf 12953559213) (lf 981902379933417544) (lf 12953559213) (lf 12953559213)) (node (lf 122060489244874) (lf 122060286967896) (lf 122060489244874) (lf 122060489244874)) (lf 3162411)) (node (node (lf 12013838499) (lf 128655075131446) (lf 12013838499) (lf 12013838499)) (node (lf 15369543813) (lf 108860778528776) (lf 15369543813) (lf 15369543813)) (lf 1892455) (lf 3539301)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 15369281699) (lf 131954281152576) (lf 15369281699) (lf 15369281699)) (node (lf 8486466157489772093574) (lf 7969732107153134878732) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 9076870067985174806694)) (node (node (lf 1206973497100812292) (lf 15435874315) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 97318390292621) (lf 8486466138791496826924) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 118757591285786) (lf 6375989319) (lf 6375989319)) (lf 1085498367919390896)) (node (node (lf 99516071190661) (lf 1117024658312331376) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691405347) (lf 9150485880549023481910) (lf 3691405347) (lf 3691405347)) (node (lf 135804653084887) (lf 114361960628286) (lf 135804653084887) (lf 135804653084887)) (lf 3195139)) (node (node (lf 2214846491) (lf 1080987066072694808) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 1026943874704900182) (lf 1581121) (lf 1581121)) (lf 1004422578034032798) (lf 3359031))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 136353804124246) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455614661) (lf 108861046964236) (lf 114912455614661) (lf 114912455614661)) (lf 1062978719843958954)) (node (node (lf 1433735) (lf 864790088797028363) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 7379517383576880857140) (lf 3288719399) (lf 3288719399)) (node (lf 62127843385361) (lf 1343524) (lf 62127843385361) (lf 62127843385361)) (lf 135255098540210)) (node (node (lf 118208171548823) (lf 7379472332187444281368) (lf 118208171548823) (lf 118208171548823)) (node (lf 103366241173652) (lf 123158724673594) (lf 103366241173652) (lf 103366241173652)) (node (lf 1777753) (lf 1704016) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 12819095703) (lf 117659287601196) (lf 12819095703) (lf 12819095703)) (node (lf 1153027620096835744) (lf 1117024663613931632) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 7181475939) (lf 3473729))) (node (node (node (lf 13221798021) (lf 1116976279532273688) (lf 13221798021) (lf 13221798021)) (node (lf 96768164659336) (lf 128658296356966) (lf 96768164659336) (lf 96768164659336)) (node (lf 1663051) (lf 6494019607249497178132) (lf 1663051) (lf 1663051)) (lf 62129856929839)) (node (node (lf 5436219409) (lf 136348770959418) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 981894682009731124) (lf 12819226791) (lf 12819226791)) (node (lf 132505178546321) (lf 130853024677926) (lf 132505178546321) (lf 132505178546321)) (lf 16577781943)) (node (node (lf 48929945346057) (lf 8855256894083166552088) (lf 48929945346057) (lf 48929945346057)) (node (lf 855784546461073558) (lf 8486466149786613104704) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136903762043033) (lf 130855037943876) (lf 136903762043033) (lf 136903762043033)) (lf 3211553)) (node (node (lf 123708011454609) (lf 126455917625396) (lf 123708011454609) (lf 123708011454609)) (node (lf 1613893) (lf 81372987424776) (lf 1613893) (lf 1613893)) (lf 1876069) (lf 3490133))) (node (node (node (lf 110511187370117) (lf 12886040640) (lf 110511187370117) (lf 110511187370117)) (node (lf 783720904639398026) (lf 7896026213243641315372) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13624713357) (lf 130851816718356) (lf 13624713357) (lf 13624713357)) (lf 1080995317913796814)) (node (node (lf 1812127763) (lf 1035945571099918422) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 119858981716022) (lf 12953460909) (lf 12953460909)) (node (lf 729109) (lf 118759067680816) (lf 729109) (lf 729109)) (lf 17181802684)) (node (node (lf 119307280490633) (lf 1008916277894905880) (lf 119307280490633) (lf 119307280490633)) (node (lf 35738356244535) (lf 8634040106774604464200) (lf 35738356244535) (lf 35738356244535)) (lf 999919527894007962) (lf 3309867)) (node (node (lf 15235080355) (lf 13422362682) (lf 15235080355) (lf 15235080355)) (node (lf 56630687899719) (lf 130851011411976) (lf 56630687899719) (lf 56630687899719)) (lf 13208400242012121219110) (lf 3359083)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 15034024008) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964805) (lf 7969759128750899150860) (lf 48933166964805) (lf 48933166964805)) (lf 1630363545429098538)) (node (node (lf 11610988677) (lf 15704612970) (lf 11610988677) (lf 11610988677)) (node (lf 103915728511141) (lf 1026943871886327852) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448519) (lf 108862389141536) (lf 14027448519) (lf 14027448519)) (lf 974947)) (node (node (lf 810731505810817156) (lf 10201022488) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170899) (lf 1026943872557416502) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631495) (lf 130854635290686) (lf 122609976631495) (lf 122609976631495)) (lf 3318163)) (node (node (lf 2080595991) (lf 8855464059666025971736) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 8486529212276024311894) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 141302345490641) (lf 3359035))) (node (node (node (lf 2483200005) (lf 10200743947) (lf 2483200005) (lf 2483200005)) (node (lf 12282290339) (lf 15705260138) (lf 12282290339) (lf 12282290339)) (node (lf 114912455614601) (lf 130851279847436) (lf 114912455614601) (lf 114912455614601)) (lf 1941739)) (node (node (lf 1695919) (lf 963870384875814966) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 8855256909476329340980) (lf 4228243499) (lf 4228243499)) (node (lf 16174948559) (lf 7969930278730879074340) (lf 16174948559) (lf 16174948559)) (lf 8121147479)) (node (node (lf 118209782210711) (lf 8633850929201975492632) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 1080981565829988410) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 1818718) (lf 66526426882121) (lf 66526426882121)) (lf 3244303)) (node (node (lf 1318945) (lf 126455380754476) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 1080990369439416422) (lf 5033746499) (lf 5033746499)) (lf 7181459523) (lf 3211591))) (node (node (node (lf 319495) (lf 12080701492) (lf 319495) (lf 319495)) (node (lf 11812520072) (lf 136355146301546) (lf 11812520072) (lf 11812520072)) (node (lf 14698537163) (lf 104463537258516) (lf 14698537163) (lf 14698537163)) (lf 7584210991)) (node (node (lf 14026940557) (lf 123158187737099) (lf 14026940557) (lf 14026940557)) (node (lf 62125695688749) (lf 8412679166894570913844) (lf 62125695688749) (lf 62125695688749)) (node (lf 712787) (lf 118758665027626) (lf 712787) (lf 712787)) (lf 206716307161176)) (node (node (lf 48930482233353) (lf 963853888912834584) (lf 48930482233353) (lf 48930482233353)) (node (lf 1107989974220062870) (lf 1053962172457893952) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136903761928345) (lf 118760544075846) (lf 136903761928345) (lf 136903761928345)) (lf 3195173)) (node (node (lf 1008911880453079184) (lf 12214288438) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6778593349) (lf 7969669054559328321544) (lf 6778593349) (lf 6778593349)) (lf 1603336999258325028) (lf 3211615))) (node (node (node (lf 13490135177) (lf 14362435670) (lf 13490135177) (lf 13490135177)) (node (lf 1053937981793255562) (lf 900814488306401324) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 114362766885004) (lf 91269531746326) (lf 114362766885004) (lf 114362766885004)) (lf 1080995317645164718)) (node (node (lf 14161191059) (lf 128657491320938) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 1080963973643714614) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 7969876242132420296752) (lf 1761367) (lf 1761367)) (lf 210014640521278)) (node (node (lf 972861642219094152) (lf 8855337958876459368472) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576148511) (lf 1080983770759037000) (lf 34638576148511) (lf 34638576148511)) (lf 1576312102153994270) (lf 3457325)) (node (node (lf 1351717) (lf 15301640250) (lf 1351717) (lf 1351717)) (node (lf 118210990497987) (lf 107761266884616) (lf 118210990497987) (lf 118210990497987)) (lf 131407143526599) (lf 3539307)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 15369281669) (lf 131954818023496) (lf 15369281669) (lf 15369281669)) (node (lf 48933166964745) (lf 108861046964236) (lf 48933166964745) (lf 48933166964745)) (lf 131407546245347)) (node (node (lf 1187975) (lf 16644104312) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 9150611975841031946284) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972619) (lf 1310752) (lf 14966972619) (lf 14966972619)) (lf 679987)) (node (node (lf 30238247673875) (lf 14630977560) (lf 30238247673875) (lf 30238247673875)) (node (lf 29140480991253) (lf 8855473083357955145782) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609976533143) (lf 1605700) (lf 122609976533143) (lf 122609976533143)) (lf 3514795)) (node (node (lf 6375858207) (lf 9150620972045170425880) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 8855491115348650704982) (lf 106115691323553) (lf 106115691323553)) (lf 141302345441441) (lf 3522875))) (node (node (node (lf 10000343173) (lf 864774700399067160) (lf 10000343173) (lf 10000343173)) (node (lf 15503646887) (lf 15436873830) (lf 15503646887) (lf 15503646887)) (node (lf 119310502109321) (lf 82473304375316) (lf 119310502109321) (lf 119310502109321)) (lf 16175177901)) (node (node (lf 2214731789) (lf 1116992772206690358) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 123157382381620) (lf 7449600047) (lf 7449600047)) (node (lf 15101206729) (lf 118758396592166) (lf 15101206729) (lf 15101206729)) (lf 974903)) (node (node (lf 7896026205551489900678) (lf 7896017195049270280216) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11437512784544503578646) (lf 1035953265466703930) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973286937) (lf 7674737355146901635140) (lf 5973286937) (lf 5973286937)) (lf 3277079)) (node (node (lf 1297071879269629968) (lf 100067638165556) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 14161584323) (lf 9150621013826612281444) (lf 14161584323) (lf 14161584323)) (lf 15369789635) (lf 3457353))) (node (node (node (lf 1368199) (lf 12214255627) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 7379508371979579588652) (lf 58827831877675) (lf 58827831877675)) (node (lf 15772377291) (lf 114359142055956) (lf 15772377291) (lf 15772377291)) (lf 7449960527)) (node (node (lf 11879587985) (lf 119860190306376) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446929) (lf 1080983769416859700) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430134467) (lf 8781505956480817807402) (lf 14430134467) (lf 14430134467)) (lf 140754200477912)) (node (node (lf 88520954929301) (lf 7379562404179991855128) (lf 88520954929301) (lf 88520954929301)) (node (lf 1414164371814629402) (lf 8486529200181396406336) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1117012018962432152) (lf 114362765934666) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3211559)) (node (node (lf 2885984291) (lf 14631223350) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 7969732104954111623176) (lf 15369543875) (lf 15369543875)) (lf 129757741858980) (lf 3514795))) (node (node (node (lf 352267) (lf 1835143) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 1080958476085575724) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 114359276273686) (lf 1695823) (lf 1695823)) (lf 202317723713616)) (node (node (lf 12013756563) (lf 125359358771211) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607889) (lf 8412580088802280210486) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641372183) (lf 7969903263730184568880) (lf 52232641372183) (lf 52232641372183)) (lf 17249018081)) (node (node (lf 10404224882845061103626) (lf 8486466127796380549144) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 96111964126363120197550110) (lf 8634103157169387765832) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 123710025162959) (lf 3260721)) (node (node (lf 55528894275589) (lf 16643981370) (lf 55528894275589) (lf 55528894275589)) (node (lf 127008023060679) (lf 111059801817096) (lf 127008023060679) (lf 127008023060679)) (lf 135805726941351) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p28825 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3746c1424580be091213bc08704ed09be043826e84e3021c1384273810e09ca6c0c0871b0109d6043827488170184205413980ba04e209fc05d027d050602e814080f3016c03c40998106026209ec05d027904ee02e813a830b02140c24189810a0622206c0610819103e030840e881301842044dab878636aa6cbc0431b2d35be02f8d6e9d770b4c72947678ece099275cc6410ddd38660d1805d02be386275bc5c900493ad61448eb38f121dde40187769d631c0c34a4eaf8c8a3ab63838db09d5701740d1816502713aa61b48e898c8a0a82735c6c90dbd38ae15880cb07220b823b4ce2b0ed138fe32284749c23069c2ca81d28823018420847a589ba15b23a4ce3f0e911e863ed87a48ec30aec02b81991d1238441d6c761101e1e821d2c3ad0dd60e923e1c7a70f8536d6708825f1b691d8e0038e6b0ec53a9e0d180b89d4b04a40814d8587760fa239cc0431b09026e39c809a9d47154c2d44ea181c6125c05c4e9f81c63a7624c80b89d37275c1ba89ec9d330ba405c4e9785d602e274ac5950a511ed63da87249d27020c04484789d230ad470842f785ee02e23c0c09b0f02049a747c3470719119e04484669d1b1f142584e8b898a1a52048c02901211cce04d8733103e1c940344e138e66026a118ce130461201e41188070d413a261ad837e9c1b014c70647a38ff21e8a70dc09b1c3607023b7c7db0edd3a1e0d783509d0b0b1c33c474b833201f41bf817f0f4a1f6c3a547358e6a026a710c35b013638840bf4e83858e1a2a740ce71073139fe1b889f69cfb1ca43974e7b835639e6162838884c701fc1314e7786e20e4a73ac8290f33208c3cc4e3f8ff21db214cc08301aa0a6471f4e73839a16a2738c8150f5939be4e88e6d82162492735c7db0e291c7e38f87ce9cd31acc36c4815902e205239dc73b0135399e3ea87df105d1f3641187cc9b670c1c19147678ece36cc1704e65848e0d42731cdef0641398626286909cbf0c1c1904e5d83560e3272dc5ad1afd396670583ae9caf0c341bc835e9c17034c7054825904e20946fb4e55871a06941d74e53893602e271ac0d11c6939361838e4c9c3f099404d8e1f0ed1394640787609c9f1d44394c80f0e5139361908ddd06bd1e5e41387969c970ef423e4e4980f60a040484e47816a0e32722c3211c8737bc36c42e38ed238ac1714dad807e36b26f8cdf10db11cb6410872c8ef71dec1714e419aee1f8270bc6a11c2e1f8271fc047013138be03f805703c238bc1328e3d8ebe38ee41087689c73015c7174e378136023c399881f0e5538d6041803d013138ce4db89cf03fa291a551c64b15451cde39b809a8f73203c3dc47bd8ec61f6c3de4e31893e163a717c1e1046138b604682e10e5a38ae410877c9c53022424a80b88e7b203c39e47818e7a203c39b47178e2e1e02705c0831c15389e02a870c9c1b019404d8e0d0e4938963fc87489b6b36d41704e23859e0d523aec81f0eb91d1641087448f6b207c3da4e218e8a387e41087349c3b0694162839f0711386e706874c830f02140c3470d81361ccc386874d0379386607881389c2f209c4024da9811236a270ac8290fe3208c3f84e138ec6026c38b873a831702140c54e1183c208ba0c5c0f90315383e170877b81361dec706c81f0e65382e02280989c130284400c0a307191c7638e88009c0f15c42d34e058d661c8c37a4e03895611d2700c21d1b7135e6251858e8f2b1acc6bc4387894616821c2c38701660e12390c7210f2937766ee879683db07b40f786ae8e3f1c7c40d4dff9bc61c8e39188249bfb01cc0bc4dfb82620d526fcc6b50dad37de35986f69ba7374c3cb4df5860e37ce36d8df1864637be409878590461e1238dc8150e361eb41c947238e46204436d4ded85aa0e4a6f5c313065d37a637e86e09bcf1bf436f4de58d661b6a6f1c6bf0ded37861ca833f0f521e3e413878e9bbf20946eec8270f05376e18283229bb301dc2254dd782460cfa404c8090d41375626486908e871c7c3a14dd3904e20426e8c71b0f260cfa3e8c8270fa11e1e40b878685db0bfc17680b89b9f007c01085cc9b9b0b2c1374dcb85be06ec1cc4dc9859209c26e3c63708be11d26e2c6f30cfe370e41288270ff5370635f8375067936fe04381e5059609c26dec1e5052209ba6ddc089093a0f0c2334db986ca0cb26dbc6ff0dcd36d63ae8db3903e1dea6d8c3670ddd36be05280b503a536b602d80d902d601e239fc7f90e7d07a605580b10049079e0f381e90d5d1496366852500c212742054dab80c212742044da9893e119a6d3c6c90b0d36963458695058e368e25380b89b4303dc2734d9f8d461aa42934d9d8e021b9a6cdc6c70dc9366606c81a302ca074a6cbc0d900b605c421f80789b2b05b42b041db81e2044a0eac1db014207526c9c5510dcd364624c84d29b1f02cc0eb4d8d89621ed440f87c49b170b1c33b452b8a561a942924d898b2e1bba6c3c21d0bc9162624b8061085e0eec20545878b1202d42c34d83892e360a6c2c05b01ba10f403c4d83886e134a112c4df09c21ab41968225042600926c0c1eb04dd35fe36c85d51afb204c3f1c8230fc535ee35686a5047e0d5225cc4b9099a02e26bcc6d90dea20446bbc82710492e4e2998b929aeb1ae436d4d7385b61a0a6b8c30d06de0d726b7c1eb059209126b6c2db0509) (ReplayFast.packedGroup 6 0x12fc1f44fe386ce020c04382f51fc53fb605580a701120214048858d0ad532ce1bc8794985730ac13f8cb29fd7204c3c28e5e9fd3022404184c508f13f9e2d785d4907320e4085885a9fcb1b146eb4fdf86d23f7a7f1c63f05493f863f6879c9fbf08541534fdd8d723f726e8cdd110553f7619f86db0e4220727edc24d075d3f6626984788123022404287a480cf00a404880669faf12fc2d44fd5991e335c1ad8d109fa71fac4154fd183e207cc3574fcf80fe0ab439d4fcd80ae077438543f5891a0edc2f583f49f973dd42334fc98576067c39b4fc7821e0cd27e2c51b078a10427e1c1ab03093f0635d86f49f7f069405c4fbd81be3eee0d380b89f7312942074fb785820a2c7dac1e504dd3ece0208078904b20944084fb18c960b6c6844faf8bb23eb66be86d89f57137c28e83c70d5d3ea61fb80249f3b01747ce45d78b5e175a7d3c6a90c153e9678c86169f471a047d0c71d10313e7e7918d749f1b1b247c647c38f86001a7cec0610a553e6e30082449f1b151c7c64e7d9cfa02327ccc6410bb93e5e04382cb01713e5631b862a9f271c3c39340918e4e1cb4048478180aa1e027c8c27d03c2098a7c7c04f00493e3637f86de9f1703640b880789f1317147c3c6cf0d5d1da615682e10ed2098a7c2c1a901f205027c1c50d1f03128c2074f6d893a3db23d6c7870f59337e12f864b19bd37fe1bc8dfe9eff0b141c64f7d894e362a7bdc5ad0ba91f862f787db0fc13de610a832c9eef1c043774f7589ba15a208dc0f30309045608d800d02293dce32586f49db71bf476d4f71859a36f27b7c6330ddd3db61e1840a9ed71bf43774f698d3a175a7b3c63b0d293d963c683209ec71aac2f14f6188be3bea7afc8131cd13d761e78dc69eb70dc41b04f2180f601fc7904f498d6616f422f85671e9218a27acc1311eaf1b442964f558da20d4a7a9c70505f61a327a8c365043a0cd27a7c7070b413d3638186ee9e971c0c26585a89e93191c2b886f29e8f0c141ba833e9e8b0d943774f4386260cc27a0c365065d3cfe22f856c9e7b1e6c3c38db29e771b4409883529e7315c42b44f378c96186279ac09508f13cce2de86289e63117c2b34f2f8b820092796c6ed0dd61a2a795c07708993ca638282fb075d3c9e165838885ef17042df802485cf0b9c17b4f258d6e1b6c791ce7107293c8616d82869e3f16f42ef4f1d860e0d8a78dc08100fe3c4a78cc8150fe53c5e17783a69e2b205436d4f138b5e186a72ec2cb1cb93c4604180d301713c3e37684749e1b0eec21884089c97392c23347b58f6a01a274ec1a701c23a72785c5c30c513c261638689093619ca783c0f91d55160e2c184dd0acd3c160d480f903093c0e2e186749e03154c2d1474f811a1d3c0de4eff81fe061277ecd9d1b6e075a77dc4dd0af2159a77cc1a103093b2631a8ec8820306140c381010acd1d6613d81df05c5081e3ac82070e213b1e0d9858c9d6f19dc76386748bfb172c75b45f7804203d407b84110bee17f43574ef78c6e3b5a77ac5cd0d5d3bce16283009de306940e84eef878e0f143574e2180fe0adc71047158eb61c521d1c3a307421bba776c49708153bae078816102253ba635186e09dcf0c4c1964ee5836204e2771c6370c5d3b862de85dc9dbf0bbc71a4ea780ba3a9a404c02910113b762d685d682ff0d6c0cc817e9d3f0b140d98e9e9db718f43774da38366368a406c1df04ca20341024ed98226046c07a832c9daf19dc33a85c30c5d3b561d883f29da7198c05c4ed181e2050275dc1af00ba3aea767c1bd011e1d3e396874e9d9b0efc1f44ecb894e389a6d1c2d31b453b262de862e840f0f541034ec78b86182a762c6330c5d393e72781bc9d87128c204480990120192760c30706b93afe1f4864108f13af624b84089d630c843c287ab07253a8605180a107111d363a681be9c5f0eec2084e2d834a0e22713c2d30ced0ed61da85d2854712fc758429f85461bb414f4e1389821a52171c2ad05c609926dac2d30711209e31b86ee9047007c07d832f044d208639480648ff309f4156807f0ff2000c3b3481f8c720a9240bc7b107290efe1e083bf0d5d203e3c78782901b1d643b5435786ae04ea405c04b022d2026393872d011d0d5e3688350869f0d3c35383569007015c6da419b8336389a3b3c2ad0ecd1fe603d8e2c8463015c11845258a4a149a3fac0611d41024603d80908fdf0ad4717406980a601a2032c05300c9019e029806682ff01f40bf422f80ae08ba132c07f04c9060603e8180811b01ec04644538102114a1f9c05907e50fd602c83f48467015c119423580ae08d2093c055024d11460408450811f01ec047426780fe099a3f5c81710111f7e40b87ea8f27205c3c9477390461dca388c80f0e211d6640787588f83207c709470b903e1c2a3d9c81f0f811ec63d987b08f3f1ecc3cf478d8f661e323bcc7b30ef11f563ef87d48f9f1f7c3e747ed90061fd23f4c8030fd91efe40187be8fcb200c3f24719904e1c623eec8270fdd1f6e41387e88f4f1e9c3ee47c98f4e1f223adc7db0eb51f663fc87d88ea71fe43a9470f90421c3a3abc8210ead1a8640686a0900b202c3504719900a1a82003c719000d1c5638a80068e271c4c00347118e22001a387c70f000d1c2e38580069d23015c7484dc9810e37226e6c0871b9936f60438dbc9b07)) (q (ReplayFast.packedGroup 6 0x1c7c36e47b980c2017435486a30a59001632883751f8100066b187b900c231d423484730002316c60f80051ab215c42b588f4800b016c0308be7017a1674828880880032f643dc848f18ea104c23984691ac615c4058809f00be01740288c651a5a32146618c270102067427f80bd11d2134c0028cf120f20002002c05f1986017464284691a5a01443448d3919060af41fa8143000923a62348c831ab215242b588e898eb31d4697504f8d5a1a9c2964e398d6e1b6a000c0c7055e1f043c08725000201926b1c061209e2f62612cc2520e5350e6a184251aad326620c841f1a95309620f841d1ac130260f082308f73309483087b890ff0ad471c47b9984a018402d87b917fa016c602805b10fd2fa64128e68912f2f9c5f5887f88362fa23dcc87f184a3024030805d00b6165c2cc8be717aa2fac5ed817919321ee444b853d109d35365fe841717ed349e00980090231327635c8e431bb5302602d8c08984b2f6443f8c250832108c1e78061193a16446934c9d80c23472612c87f18ca30942c88d2f00c210746944c25984a320c0b68c9c984b01846939079083a358c6a680c508e620246125079802600240a18112a0ef0184694507590261e146ed50739aaa109c6ab50718dae1eee38c88108f73053427d8842800b1eec3dc873f0e6e0014093506f8b76177a833c6a90d4614a2306c785064d182630686a30c114186030904f9a66107c6944d239a3e10646944d1d9a46106468e504788e6309a6acc0ad023531d60308c751a5134de35986f29a27117c3144c8b83ba411a63ac41d17b1236e1b88df688a30edc228483f8f0a0c823e5c5ad0ba5076669b906111b620fc3e5854b11c202b404f814303b2322c5ecc05b17d91f2e8278bd91a2602b469b809f107e050c0ec90610a5e236c255806100b6356463a88e102a2111c1e788eb0d8a135c3e584f498eb02c4056805d0b1a31d25ecc0ad0162017402d904f0b1a2f62827c83f1ab2048c4754d59815a34dc04f883f0286076400980091172419c08b8ccc9a2702b446d80b10b1a3562645c06100ba10748278c8a907f236c41f8d5920c202c4056858d0a9e211241fcd3720c202c405780ad20ba0e2c41f906f11a621041ba854f0b1a344a41fc0ad1a6e02bc1c590610162152c2ab883f0b1a20f41ba8d12a0df20f42ab88b4a0db18ec2ee506386ce0bd41d74ccd80ba016c6664d19883a108c68c4d378e021b848318d36a0d71b2c8004d5980c2016c6ac841d181141a632186eea0cf1b2c8264eb1860a3ac2832cf651ef5418e05880ad0d92163246dc8db20c3418469b4dc58ca23712830c0b1015a018402e858d0b161b2426e85289933326402e805b1e072fac0a68bd4999b30fc6668bcf00ba016c6b5c14517a9333602e8c3f1933016c5ed4c83802600240894c3f987e310c0a38c7098ff051c63f48ef815a027c0e948db91de236c0a1855b0d92050c05880ad013e1b8480086fd03b2134c64c48ef9906236c05680b10a961634830806100be016c82e8f0311de358c6b5868904ad23be05680b10b1a01744774c8391b602b4058854b0b1a0174666905d1e0623be45e8c8311dd418602f8cc0999b02c4057806100be179c33b8ccd1ad735642f58d6a91b7211482e88b91e06417405680b10a9e16342ab80af20be41841c58d1311b6418c1f788eaa0c70dd446948db86ea236a781c0b1015e018402f86c70dc2182c30686fd1e05418605680b10a9e163482f90010d8e23ac83083ef120141862ab88e0a0bf0184693505d815e02b402f805d069e1b2c8008388a0b70dd46f190598726415e3d88830a0ab002400a86410c8a089a829c785064530fe0a58151187d215e42b8834a0a3018402e805b18fa2f9c827c14b192d3d8e32182211ec60cb2826c05f00ba0c4c1aa4c9980ba016c63f8be902963262825c06100be41262dd860aa08f0abc1184de1832e06646f050458d521ab40fa5043807a034403c504183d2102a81fc4a508153a3e1678e8ea07b0294051867881a7034c04c503b89be1a4e1e586ae82bf057c09d468f8d1e1ba4349458388ae160a81cc5450b423e7425c503782fa113c2b550358fba1e0a819c1cf098e169a818c44f0c2940be4e6810b124140b638184c50b51215e0858856a057204c3f185d2a0531b4435750278d961b8a192c69d064940961eb90238b5e174a810c4dd0ace3db42964f718b7a3b247b88628a03f117c23d501d8b76177280dc6d10a450f9632485b50c290f761ee83e50049406603b8176a02f0dd41ca5015874e0b543404d219a422fbc20c8d2aa0271b1c8004f659eca1f9a807d00f10c1404604180870c860884153500f8106021c1778215053d219e10a833490c32184433500d80ee0962805ccd9184e09f467850098cb2321a3e5c7cb0fa2140a75fc089010600740058ebf08ed401e05580a90112021c35186c71fed401604480850ad5400e36386e09907048c64150018e021b8244bc5471cd5218644b88609fff07341d74897912e214a7fecd770de93fbe04480871d92020c00e800b1fdd225e0448083003a002c04388831ffa225c7648fef8c6e3fba7fecfe9113602ac05480a7010e18441c6867506f2337a7fdc63b0ddd3fe617d86949fef18bc31886330ced3fd632386f49fe708742ef4ff18a82042c6f94fe98c7a3fa27f7c47b08f2) (ReplayFast.packedGroup 6 0x41468288de49b8b1acc6e251958d9e08fc2dd8606a2671b3c8995059a0b21bd28c9cfa31cd14646328867ea31f182c30384a50811438e32090e2a31b0924304518b8a9e366a8c4c6470d01461e71a8446a30b07f48c1c6b3230339a46bf88130d3a20fa8bfc1390a592efe2da8bbea2fb1b3c2e386aea2f7011406a8098a2f301e412c5177a2e217528bace3508f945ce3f987df0bd945c66be86d6a2df17048b6c20f0bbd45ae0658c8aa2d30bec12851678cb2448470a8fc0a24b18ec8924ff98e0a3fe2856c63f21591c6e38d86d8a2cb191c16a86909d630dd47584fad9f5a408a78ccf19224145868908e1522c1458e08590caa2c3196435d86f2a0e30c1483851099d0644228afc2fb0d1d45761f7853722ba1b6a3edc7db1021457640c87e90bd9456e2d686b51afd1b0e18286c30e31456617e8694a2af16d432c90be9e5f17942ef83e71e5d455617d83a69d073a0c34a5153a0b243c2742ce850d2945463678354a29f153c735514d8b7640828a5c4dd2035445e3679116a29302cc0e851478216246a8a2c7e30f0a0c9c19084f31ed1440e8818d749cc70c1473186daa2870bf405c51418dfa44d289fc6d10262149a89ec2fb1a4544ee26285a6a27313142d05137898a1a2a74bc2fd1d2d44d636586e0a26708fc1a851318aa2379a897c6b50db144b616a868ea25707342d2512983fa449e18283208d270f2434951258dfa1a2a891c1f720dd2e3e2998b8ea24316d432c8614a23f385430a511d85ea1a52889c3052225446e249877aa2330b541505117847e182a88ac2f3220d0f2e1e585cca22707dc1904495892a1284348511185e61a52887c6cd0c09443632c8fc0a217110c021844aa213128433c4817902e20c2883c2190541441600088e0a2070c1473151018d9a183a85ec3672179432e86586daa1ff119c24a847c9e2b1e6c3598f14a1fb0d9c7bb4f9f86de3e7a87dc3751f3d43e60d583888987130c05c50f78dfe1bba87ac4df00493a0674086daa1e70bcc15450f18d7e0dd437a50ef8d9a148a391c5b50d6a1c8a876c4ab0b4d43ae1b88e691ba63b026f7cdb31bde39a2874c4a1059a09dc0118466a1171ad484583e4a1cf435485ad0b510552de629e8b7896f714f45bd50e59bbe1bd2871c3e1203943863288e04a1bf128433a50dd897e169a86dc4bf0b41436681d8466a1af1fc43fe867ea1ab1aec32886f2a1a705c40e950d18d8e1812633cc670cfa317a5c2c64b0cb22e125dbc64b0cb22eda867c64b15cd43361798690a197183440950c99b421aba863c4e10d5d431627081351ead430e0858918a1831c0c2d34ed19da205e26eecf1d1bba397a412c8250db542fe1f785ec8c3b16d432c861ca17b0bbc1544c25984a2e2285dc64b1c0941d683a8d74a1733cdc32590b78fda20b437a422387ce088c2f14c6398ae319c3788c62a16b205473450b3839a157a858c6511f8142be0d080b8a15b0bd46914f199e3237e2855c2190bc942a61eb8faea14f1acc6bf50a58432177a851c00110e507ae0f582c904ed4286079811884a710cc129509f8342075a178c2f1055142761bc8e57213739d437a4fcf8fda0f92573c65915cd3f263288cb29bff1afc6ff474f817e1d3a7a4c6371e9138860cc8e20904703c4411476780fe1d9a404c6bb1011392602b8fc88bef12942fb47f981821fe26a1c6b71f9d00ce0198e48993332646a14f718dda3dc2061c0c3011d384e31e8e12851f035414750638e0a418a0afc1a302bd3a3e0d78e8e9f370b447cd509986ea378a6c9c6ff1b253cce31a8f32a0230da48084d8185923602786c07d00fe3c72286c4a30a1a3c3284bc1fd0511425640a86d8a1270db4848c57117d1423e3fe8680a11b1534295508b9e321b6a844c6cf06aa421e355860aa10b16f431a85dea1071a0c7d086dca1031ab41aa4ed1827e3b440bd50778366162a823c04b023140ae6968d390c2633627e7c53309ae14127b1c91b0a7a24a26bcc6d10d9e1032612c6510c962e0a44bcc25112d019601480648a2f145c6bc42bb83ba0aec1174eeb807e3baa73ec1ad023533b62e3802488a71acc2294ceb99d633b46e4c3bb1d79348e382869098ff07ac6e44065817a39f40324bd986d23d8a477c6370b921174314467183c60912337c66f016e19c23f0c6510dea20ac3c987df067a1a742f747b38b5a3dec32887e0851f0a3c3c0c0490131081e01c82068edf074c75681d08e4f1ad42d6902b0db11c8e3dd86d88b3715a423344538e461bca074c19101961e02046c59b0ddd0056131876f1f9d0006000805b002a0234074814702922faa074c08d20ee017402d8bd5083e3202046c001020a0054666814300b641dc02e808d17aa107463f859d11dd023600a8001028e2f6200ac05b17da41dc030841d002a02f469190471a5d0056000802b00ca41dc20e8001005602bc030805f00ba014400a87250e4e1ecc3968d231986321469780e908d211cc6968c2709120edc229808d2102184413c827119b10e6616d83989c9f06440628e4e904320843a8508180fe0784387507f8c7a177a83ec6d106b100060008bd8a0f71ba423e507380c2017c366860aa0c310545fb50519f4219fa727c14b1c9e01926b1c63b2039356640c86dc800300040308d2299bf07741174c7586e2337a474c25f1ae1202632885ec8e3f))) (q (q (ReplayFast.packedGroup 6 0x31845f5814719014b5e05980b50ce94b56041808908f54b4e04280890ad94b462b092cfa35234ca966cc9918094b2e7b68eed08e94b2609a85292526149a963c6cf047e4b1609a8354a58704a41aa52c1826244fc3568f54a57f0bac334868ea57b1a943538102a50749f494152bb8c760f9c8df52b98d9e08fc8c752b78d561a8c1a952b5846e07d24a3c371128d4ace0d98388963b1b3c3054b0b96162c72108c5c10422177a8f1c6d123c54ac681e8690a55f0c4c7c450e586e2439472f52ad84be0a125a3c5330a7a2d1a955c5791ee935ae6578c2704fe336261fcc3f17b635ac5e75035a06a185a954c27b07254a9e13d8ec0a18f1b348634ca5a07a1a3a622c0891889306e26b8b66982f1bac3464c0f981e334460d827f1951303e607827b0502305a607cc0f04fa3292534c37506e229a2952c37106bd4a8e93e9028a48f12642c642c1858209ca814c4dd205146ae92391aa9eb33d6480d52a185820b1c315529f858209ba94ec36d0f294a6e0d4813a8187013c2ee4035806a030a94cc1e504e931ce0d480f9027131161de8024965f14f45974c3da52a0b4c7234bd7816e09ba5e8cbd7188a2f440a58c3c97af2f745eb815118e52f760a2814717b94a5e1658276a43f0d541a881af02751d2e050921e856f0adc3a551ada35a15b23a5c35b0e954a561698678a527128c2054f478d7e3d1a948c37107294a3e2de863b1e6618bc0f29280a51b0c4c814528b88b611d21abc357069d03a607780e8901f449c4078f46a4db1b3c93e86ae960b49b4582528986e22baa943c7dd0c2d4a161dd927e99df0d5466bc0fd0d5d32b66778cad04f6335a941c6d1218d4a06317866504dd49fe18a8317004949f618c927ca4c3017c0579260a4fb0c6c0124b2b8cf21a3a582cb2b06f22c1292cc35506a20b2c0d7838892d349644b4527b8da2138418d86aea4f31b446fd527782620d3a84dc6ad06a13d662b08f590ab10d861b8909b06c12be68788af90de949d629e8b2ca4e734446778391193549c61b8835ca4df13942b6526d86ea2be61b88af8a4d704dc7ab526986e20d7473a86f8a4cf03d407b86aea4531acc91450a58b7a18e485252659fd639a2931c3712161498602e80ad07120d3a92fd0b51a6d49761ba8e04a4b718e475652598a6615044b0525786da3dca92ac4a308952d562998541130125e64bc853f0a6a2dca4b4cb550a6a25a2725ce4b08f1494e359924ea4a30dd43ca524f89da3eb2497c53d0a8224ba926c5330a8224c2544c53d0a662a22925c53d0a662dba924c53d0a662d9a922d245130214c44ba52478d9a181a922c53f0a6a2dba4bcc9790a622612549ca930a6a24e2772c5291dca148a8c0c1fd2301490612d9240a4870c041275241889e186a91fc0a301420e2a91ec23706a948ee1dd840ca47316bc30a523784ae3ecc128523582463202919c4cb0d1d48062a29200a4634834196522f86ea0e4a7d1c64b1f46379285fc649217d3d2e2a28f4aa2631b2c898522d897e01dc2a9844c9ccf1af473386f2a4570b6c82c52298d7a1afc58a4e4b893e392a913d0570de9489640b90f0a4471b1c910c6ff0aa21b7a7ebc6ff0aa23f5a90fc0a50b1d487637f85550dc53a8e25f8ea2a43712fc2255219898e12d405c474b81d61d2a90bc6cd0d5e33b62e28ceca3a7171c8e9521580ee09528bed17d0049399e7338502a42742d48cb48258d662092908c11d069d35666ac85d4a41f0ac40678e0e9ff318f42608ff8a2ab1c148aa4f659eca175a906c20d04360092905c6cf047e17141fc860aa4130ff430552079afe48160fb8db8a4070b4c16786088fd70c1435f87eaa4030ffc22151ff880e183a8fec63d08f947ee26f8f88a3d747ac6b64d598fca356200ac2ad002947e6067867d05661dea838c6b920e13ff617e84cf0d1d35f636b8d7d1fcd25ee2a0853312f51fee7fe87faa2a70dd432591528fb3026c3ec8576a3ef0c148fac10b064547760fe91dca3e739047f34e15a3da385437c4de78d92152c6f351f183ee0cb28f7c54b0dc942de85b91ed8b5e185a8f5cfe70ef21f9a3d7c7af0725130e3d68322896712cc26151dd860a41925b4c5270a52128c2c5496fa3ba2da429a896ea3d302942c647af8e3a1eba701c3cf1c05479e2278e02a3cb08742f051e389be1aba8f0c64b2325477e22783cf08e94776298853f12f5476e37086e70d92156a8ecc64b21e12db635d8b6ca3af0b6c34051d58c961afc37951cd8b7647328e9c2390c1547460ef87110ed6098a8cec1e52339473e2dd85e0a39b0ffc88751c78d9e471a8e5c63b20dd472631d85e4a38f0ffc30551c59c4a1c4a8e1c10b12f141f6098907ca383192c33f4f878b763e1a8dfc21f0bc946f616d871aa3770f7c2f151b1a36226428dcc53d0a8225ba7d2cfa50db11eee35a85b50f7637e28dbc3e10bb946d635f86f4a36716d432c8616a36314fc5be47e18d7e1f8238fc71f09e946be18286b906792c2e29e8b0aa35b127c2c64fd98106022404e80ab1fb146a68d485330a7a2da28d5c4090c1145b62e0864122d946a65be85311729469e2da86490c2d469635c86b71561468e3058605047a19d28d0c64b08a5467e8cf853b0a862da28cfc96f0a6e25ea57ec6b90d6e2bf287fd0ff08f546761608270a337087c2f051998d6637ca8cbc64b1a6d) (ReplayFast.packedGroup 6 0x272c72f81f70856290c1838a451bde0dec1be88111aee206438e888110fa34dc39a867f1982464a39ac7990cfe464c24282dd04f61cd41b1874501d6060237dc3650b6708747734035940e29143598063102235dc40c871d10261f8c440887d0df6290c67589b32302272c1b28dd10cfe34dc37a8681090a067c1b682d505ae0b741d287350e5a27d465989e11dce37ac0fb8e0b0baa3dec7d785b3147e08c401a823f1825422623285669ba3291435986fb148626cc8c089cb1ba2018c40987990c8e192c3288a41147e170c31589f504b636041ae836d06f22784189904d8d9e0d426e8c69d0606481a675ca070df6290c52286b300c620443c78d771032204c3cc8785110602c413c836705de33ac85e82a104b63744520826b13ea41343ca90b11d82191c51f89cb0b863c2c7bc8ee7066a0c0c353831713c2011419e802504520f0c307504d910221f41bc837b06fa27848268651147e417e11f8250a09b20446bb88190e3a19fc69b8cc10d013746325890499d707dc10a91b68df70bec3828a450d66018c4088d770d1a191c37a836d19aa26cc8c086fb1395335617d870506ce0e9a031cdd11366018c82690010d4e1a8c6dc85df139628f40fe8cae982b26cc0fe828104f6272c1b28db9066a0e9c1d783151c16373460a46fb86ca0e9a2c4cd9d08820962215c2fb0e0a472c34a868d0bbe126c2de867905a20942031cdd1211a417c521904d05f61c1451f81f7136645048008d9d0d2a1a344f086a30d9214bc2558647144a1bec51e821d0bba272c1e7843b08e616241828a1706420fbc3c48ceb183e1efc13e842b19aa018c6b782568df71aec2d6908906ca27d44e5830706f2397c27ec7831aee1e3c38c86fb09fa0cfa82fd08d147e07dc3288e69148a1c0482f8a3d1ef639043f387e306da1e343fe868105aa0e9c1b291b793ea43a672f89caa0bf07dc10e89cb20d6417c4f088292162435e1bc89f4a11b404c826505f8f0a397c4fa4dd186ce0bbc82f8a3d1ba207dc8269089910602c48098701147e0e9c1d7836d034a390452186950d1a0b4c96e4e41a16239047bd4dd185de0d9c6e8505f85de0d9c10c8dd185423744826ce6914893746809906b1ab735bc1284cc1819e121470749058b5e1f943f692f10ba90eae325929d07560b548c94903a1ae1852480c04f1889203e35f880e91fb17ac69448f58d7e37446f148eb874607421d9c3b300761c4a399c0530e650b2604382c901710fce24483b707e509ce075818f030107ce139826f03e618a2470c5bd0c5523566ef8db29193426482b9290917308b42f748b38e0a3dba422c30706bd140626b85008f7305f472b41d9823205da058c06100ba076448280b111d61ee448088c91206235445988f50da222e418286511cd2000492f881311c215c43c2908d23ea211246ac8d50d4e235435681d9120a232448187b912021ad436c88111aee02c4475806100ba356a46accc111aa076448287b912021ad436c88130fc638046dc88fd1f4307dc7bd4cc183b2241446489030f72240435a86d9102235dc05888eb1982001445c48f583b2241446489030f72240435a86d9102235dc05888eb00c2017447a8d5b8a5a15c486a48f5816223d44754cc18da24132464c0b111d6330445c86d1209a330445c88c91ab5398e2b88824919322cc29781d9120a1ee448086b5016223ac882854d0db62114409810b0f0a23226adc0b111d61b44030805d0a5223d626e88f49983076448287b912021ad402f805b04aa07dc660852f0db6398c40988b30fc608747bd88fc99830004470806100b6130422547b9816223ac0ec890500c2017483987b920ce15c429790e889f71a0427ccfa10db102c66ad89010162422445c40b1a5ea13dc05880ad0b1a13e419d8cc089f3017c6ad890100c2182432392f509ee076448280b1015a163470284f909f6417a660d2f5197b018402f8cbd09fe3302722c5bd0c6a46da6adc1d9120a1adc6ad88b925fa22cc182805f00b639140fb8254a5fb4bd40ec890500c2017c02d825503ee08746618d2911fa13ec2f48d58919336cc4644d5b83b2241435b805f00ba016c12b834f05aa0db46ad871b11a94bee02f805d25f31aac35183549ab7017c02e834f06da016c12b92f509ee076448280b1015a0bec2c689030bce02c405780610cf61944870867709f213ec6ad52f7860e1c62844c06100be01748444397818e03141cb4f93819203340ae454b9f2601a20ecc1d920ba22e20ecd2f503b215c4030800111c2152c47584ff09f2048c42285571a49152e2a58f9ca5eb017464252f3861a0dbc19e52f1a3da07dc12d82a0a5df18fc38282f50d194bb6367904ca43b0b541d350e980c2017c304864708a5407e0d9838c8ec73f4413b42bb83ba1d8c15d47b38d761eca6f0c3651e51088e32282229b7b189c8744033818200ca401c637203d0846321821082bf03c40af47bd8d9648721fac18f1bc109861308802833701f40cd42358bd60fd43de823485230a446de9299044e0b3479952eb8b8a1022974c03f00f13de61b48f78a5cf17748b783dca5cb191c33f52e386d21bba970c14125bf0c5c19752dd81c2394a791cf230db14b6e1638fbc8987130c9484e859d0a1a2a7f9c5bb1fe5466e03b81310a9a05da825c31b06321b3c82585bb24160f748cd927ca5b3)) (q (ReplayFast.packedGroup 6 0x347a28ecf831f02147436f5389801600749a883e8a1ef15542a78586a0b7189c23c48df8c661bf434a88410afa0bf46d248d388be15b435286e09083000431980b121ee18cc37e93890d2a0b5446f80b100ba016c37385551082320c82e8c3f116a0e8482d88d2a713131405848df8dfa1b842b886a51e62000446f538785f609629bdc0a9013a09549bd8256a70b08fc12b53838112021c76248ed8a6623b27f9c6411fe5374e6ba8dd31ae13f7e04180871fbd220e7f48882a6ff002c00d937ea703033c9075017a02e426240fc083010e207a9bfc2f3044d4df604180870dd21bac153537b842a0c02624c27f04fa31229bcc2f30d194d7e05480a726bd4dde3198678a50f4ab412f92870ee14dd61b38860a6e73b5c3165371828e315a9b7c6eb0dc1130e18384c2a6bf0e349af536d811a1a529b5c6411fb20f8496a442b8c7610aa9b4c64120dd421e3539086a6cf1c147a253658152029c1c4536389820fa29b0cff91b593fde05580a90112021c7fb535f8106021c430836705de3c5c37482a49e2f0d9c78b535d8112020c25f8478a6b73fa476b4f2f8c823cba888c6eb0dda44429acc02109c64a762b6929d0acd4d5e50790b1141545c68b89022a6ab192c35986d71f464cac40c535388ae15ec2b35351810e0224764534f86d20854150522786e2489c948534d81b23eca9a5c2290bdd4d267f188609ed306947aa483f8fc63da441f4e438d72390c893534785e6384a70bce170ba54d1624184b0a68707347945341838a16042d2533f859e0e2299ec1c50366169299dc6b91e454ce6038933787c6113281cc57f2071262e2a0898aa66b042c4ea498f8a82263a175c2eb0476095a96dd2db0d152b6e56d810b13094cce2a0897c95d3267c0858ae8a66319a496e532f899a072c2d44363860e097c1b151f3a3e63dca996c6390b8618aa19dccc3190a0cec68a4fa58b6a19247d2511986de35c41c9825b22314cae16a8904a3d7097c8f553298792158c2335327a4ce0092992c56d1cfb39f42b353238c86088483753218432190c2ef531f81b2074a941d28300494b6e25392daa63b18ec3454a8786120c8a542ca8521622a1a98dd0250a7a45c298cc379061a0d7298bc64b0c2d4c5690791eca627129c3bf53118c821792987c0f301ee15a2986c4c508e92e765ce8535133d426e352909a96032c941bc8b00a61702f40345309859a09da983c497081d405e82b90169e07168407085a48eb72a2445544f989f21a0a398c75b0e611dfe1698674837f06fc3a9c7530efd052e7818157029632023a2c745030120860148820824f03bc093530581de0602981cfd104dd4c060d58100a5ff09f415682e0a5fb3f446e652f5885e3722978c0fd028129fe227856686bf0c341af4a6594ca36cc53f529d835a061294dc1b1027d495e6668834a43b0d1c1d2520f83be09ec3b44e0f80fe0ab413d8e0ea40f010c39c8079087e16a28fac6cb0dc947be37f85a881f303e494d51b7827e04f4050800d00f1460624e83c3082145a631d8f5291c318d4470434180aa015c1a05113a086093a874c6ed0d29434e078813ca11f06bc09f508d826205e280ac04f044d3f4e36491ee9dd308747e9832d0dda1bac77485de9fa71a9c35586e10dd2177a7d7d27f004a04341974fa18c1210dc12b4f1f8b8a10143054d978c7608748b78d870bbe0cc41e0804d021a009269dc6b50cb21bca675cfd30ded2a4e35686a70a4d24ce2a0893290fb493454947d78aee06043a287d689fb18dc7bb406396720de458b4035940e00d437684fd19d621f45228d3b00c6290a69dc2fb1e5245546ce8259034a03648694063947e1bb4374865100c60b5417789b30c8218dc51e8a411a76423a031c3a7075e0db4858882d00c628f48008d9d04b21a8c6cb85e090fb00d4320887c9ba31e54660919290fb281c01a84fd147a18f452186d510f933ae01a863d140e00d427e8cea9a771fc48f6825f13e933ae521901310fa190451e487d948a1acc37686e91cd220446bb887d13660bbc31c83a724ae290243eca451cd2204c3cc86b32302272c6dc837d0d5a27d44f083791cae2fa40be857110f913f650381f70c8228f427e8a3f202629143598d7f0b5e18dc52044fd8dda1ba435d85ad0ffa290c17d8633148219648ad83a7148a0db46759141139640044f086c9060a289427e83208ffb19447bd8e410fc60db43fe901499d7404c37682fb1bc2455431981a520023674353832f02da36bc0e9929501c21a3a660c36d243930be2ee84692501305669d8cfd185e373413e8ce29827170c303487d8ad228c239ac485033e483a2fac383074916261b6822906a10df61b28ee680c719442d686bb0fd217bc1148250806b281c0318813103220443f187850fd21c746bb803520261c0451f86bb06fa28f42d687350b12290c32890b11ef61a041b682d5074e0d9c60a4589a02628fc38082fb22d21a5434690010452162432386c90bea285c1f78a248e6b018c409878506fa28f48098a3f0fc63e821bed06b2002278435386a31c02177c88989ca806b27d401a8a3d140e291403188130f0a0df43ca887d08561cd4521487d83ee0874874437d806a28f4503806310261e141bc89e10df6272c72f81f70856290c1be87358c963c7c520437d940e00d451e806310261e141bc89e10df6) (ReplayFast.packedGroup 6 0x7c0895149814645229dec01f00463cbc1f44d05809a3b3267dc0491d99231e32591ec82ff01f40ef91c502fd22a6454825f118d1ed620c87b507e5145667d851f0a2a341267dccf90a2233ea9ddc23724f14ee612f91a6a1eb03dc87a4da79b4e0d3a6fec1c91bf94ede11d838124ed45f62bf85a3092e14aa7f0c6171fc20d7273ec313255e45f23d2ce7d0f493dbe17b8221272537ee3818f6e858b1b3411f8dfb24ee04c435686ab0a4e14a475084a30366101405c926d058a01b49d0824e9a2718dc68953b5804609bc13a82cd11dd4ece2e5937ea76305bc34543258fc61e1419285d4a5cf18f47a651bfa5ce45bc17b83dd237d377e8938ddf21e14476382863f22393b4e3328ed2a75f0da493f8332a75b0d9419a53ab86ca0df40258deaa7530c4c0878330a74f0c4c79d53a587fe4e8e11f860882b31b740ac874310354d063759340a743012c0208176a73f0c4c93c435b9a2a33641ad8c90a73b0bcc31f8e8a8f5f1ebc340539b8c8a4b8a9ccc369042a3b9a732c36506260df473283a6a5b30ef42334f0183963c027ddc4ab0b45329e08589d2983b042c4e44b958a822e5260cc089093e3eea608cca7183a304413d8c1898771ba437683a6972b14d45ca4991897e11f24bdc43508f905564bd8990829f4b640a78c3b02aa2f520a7c14f02922f3a2c6cdaf0b194e5e35286ad06a52fee284842317f52fd603d82ad04fa1dea5edc2b517e9052e0a58bda9d6705f41ad856d089e459a141c2831d660c829cac6490cfd4e4e32185e2a723191c470538fa632395c13287498e9206029c5c379061a048c29d8fdc9e73395c1bc817d1e7220929c4c25f263144b66f28375103a38143d88647225a0e4a9bfc45f1dc54dde04c80a301ae371c13853378dd24ca623a928988f64a1e06b8098a3731aac35183509f7f19242da928699a7190c10c906e8f8312140cf87c099570b4c7df49538286045461f473781961cda373c6e706ea0de44a94ca7994e334c13f8caa994f0a0413e8ca68d130b1c3448300a3630d946f551758cde19dc250862e82cf059c09d514380c202e400e840a8e6f0acc39b50078b7a178a729c0e31ca515962fd86030d5d158e2c785630aca3cfa7e2c6371e153e3e24382bf0e6d394e1638e529dab004403c4e95882a3b52733c68909a538ae0598276819303243994141835e05026d3c24b0749335e07d8cd69b4b016c06d80b89a8f064c15887c098e30efc7c74c09801a3e2a034c0c900d1300624f932897eb01fc6044b0185a60e32171c67d05c506fe7158391032606fa579ce950a591d6617e869501ba0962284c50917ea10746a34509882a106460041efa37246c20f6c60105a212940f6841123021d620f6c1ed0c020b442528f6d0eb2102a0f6c0a700be0fdc0f781ed0a121384579823700492bce26093388e7f0cb46f586878096044a0f6c60103da06cc0f784a505a219e4319834316ce10c421a85130c4611d2342c63f05e64d3a290d12f0fb636920f7c4c103da07bc30084a505a219e4319869505f60e120f7c705070907b630082d1094a07bc8c086790c661cfc37586870d0a31c409b8fc50a4207b2578caf115fe0de45914af186ea0dc45784a6b96020dd457945138a2614243574a6994d229ac1bc8a7485c7033c1714c718c0246047b683c3014e0b4463884331b4e19c415091749b4f017c0388b6c98e318048c08f6d0786029c168805f18262db499b82590862011c23e4c138ce209625edcc9b17b6053c638473f85a218040f7918118261cfc0078245026e0c4c7aa473f85a218040f783c31eda460460980a700be49fc39f8f9b0ce2007c19881130a9a04bc03b8179034e06840e28f75146136962d685f098731acc37a4157829e05540ab8c388e7f0f0c053927f0e7d24ce4998a9a98372a4c7aa4c1383de129430082d10cf218cc7b68ff9268e304a0f6c1ed1f35304e1b586ee96db49f47aa4b67826e2c26368852692e7244408589a483df180416884a503de10443acc3c71d8a19e20f7c60105a212949bb860105a2129433c862f0d5607bc122873f826e3d521d9c73f076502f6065875880cf02f40334971808a04624b6d37f054d25560d58102929716742b04947877a0fa246fc6611825234e0e285a2908307142d246f39246042c4e746e7928e25220d6c6fd035a1b8236fc37113e91a2e06e92e88a3b0dd494441ad8a3a131436486a5093206b228ec8410c661bf434586631d061a5428e86df200e3ef436486a523de06b66d3858d035a3cfa28ec51d0c661bf434586610c8e14bc3738ee111a63e342aa88df161244d42b886f3105225b44b989711296135c2d68807061a2552584cdc716cd25b62b884d71cce048c6e38b0891bf1af45b648d38a3a2dd46e386e78c661bf434586631d061a5442093890dce06b48a146e78dce210431986fd0d16198c741869527123ef41e7851d0c8e15c46d288d31f1a237c2c781b112da1bf460d50f79e8a045260dc52f0dc230fc35881050de620a43e68c1b09e9234e28e8b750dfa234a6d2c6fd21ed1b9e9c486330dfa1a544208da48a3b1bf4319869510821b9c9c593890a3a369606d80431b4a01e40d690f791a643da579c37115e5147631986fd0d16198428e938d9a5234bc20e8beca0c31074830538b8dfa18cc34586610a3a3e0e6948d2f082a)))) (q (q (q (ReplayFast.packedGroup 6 0x411c0058bf1053d04ae0a389f2824f1594013814706ce3e3437583850a9216a40db85a10ae2049c4f6901715dd049e0db81271192049c8fc89ea824f27642a483791a2103d60de8e9a804f051c2b28055030e15240138c8e80ab15249a040278aca1bac2a4802710823e74781814706ce03d4095852b1b3e049c02a8d2c825704c41c24127990213dc0a18197024e1d043d3812b1a6103d62b2854901ea3442095c48b0aed03d62b28549004e051c1b392c1037a27ca06bc20b042e009202ac6eb0dda38a41e18dbb21b609a4315866d1dd9009e2b28549004e308c2b285490b32326c0c7857f0b0215c40a1836906ce09e4041846d052a0a7414d847301ae1d4402d803d01720aac02a897102ea04c41c292730ea6315428a8cf519a232a467b80eb006e01641d8817e80ab0aac0c7814309ee0084073812b02ea03d43a7838524e61d4c63c805507651d4e06582e10ea607023a8c17902f604ac4b843b380fa33446548cff19ee31e40ef83b3024d06f61b887b8804f16642b28549028613dc01381bc8e9f1b447118b6c804f0da40a182790256326c0c7874f004e00c408c8c608e7b02a41c441bd9902049c39e8751037a326a3dcc37913b115960a383690aca27223b7cf0303a216922b2c14706d2247c2b28f8d147515964f986b30db6204c3c28c1d1b65051e1b48367223e1ee49558579028e15943b7852f142227b44e18919060e042c8cc476f8dd61bb478185a503421dba2b2c7b90dd6152498641478f724fec2a4852f255605f427b8369028e30242b2914d1e2a4d62604c1470f724fec2a4852f06d24aac0be84f70aca30248a6c9c110b221546f2837123f244ec40e8e05092606e40dd87b10fb20acc73b4c098f724aac0be93fb0a5e051c78285450af237948cc8f1510261a7c181830513de1f3427a89d707ae1b44814914d13ed15964898f15122d051e88f87b927f615241b4854525563c142bc836709ba051c3688f570aca4082582d3351251159678285651dfe06ac9fc4147822a0e14582892918ae3c1463d92ff028e3be46048be4a7f71bac98687b8a6132ae472b8aac8f730da44e589f527f61b441b3911f0d9a29145038a3f13c23f243dc8a43261213bc6d953fba7f60d9c503836913961374a0985690ae227d446d830723f220a43c284ef0645504e0be94130ae24fec1b38369139627d450388db1cea1d8aa09d11f148a1374782852706d20d9c297817d13ea281c78a89caa7f7447c52253f39e4e0a7a9f4c36f06bd447e364936e8dbf1b7c50346f9a23e1be2940c4dd25014ec622f84789e2b3c543b1513ba27637923dcc6bf06f2209436d857110263dd43cc87b8a6b3042c48b5281a502159a986c45b1df615e42d084bf25014c2e2bc9138a6130dd435f86eb0dda1e0c3c28d770f561bd41c9864705aa1a322b2c56506a94bfe62b8c95028a31ea940c4dd1eea3c1429248d591aa236a8fcc371104945760d58efea22b4aac2bc8ef90b4d14462888f051ee91d8e1b8884482831a9c356876281f703ec0a050818d561a9c3568fd103d64c24303503381fe06220dec18f03793e4607093f29e3f1aec9f44f01855e3e4222dc45b26b1122606092fe88a312242284e7b873639ea733c0e31ccd3b8632293fa899b13347804e9589063a52344c0e30d11059e0d181669b9318f4986402980524c2a6a0c6cd1e3d0b2602f82c89a7f11049d841a98c6a3b820c5c1a9031533be18d8cee97bb18cc9404487890e47e2148c6b722b908d615e823483cb07941484823801a208a0a4c14917b925e64b589789827190c88a4bfb8e0e40ca5fccdab1b9211e25f9cc1304ad06f605f81bc97e30b0c7de4127832e049a284c1c30749107e3529080882f2fc4284841f0836105c5f94bf197f62fc4212842117f12fc669f842717e12fee5fd8d40a823190425f83e108e944e638191388ca70b643298680a81f0dbca01415982460562a06c37921c1502e33e8ca0a8131134717844a8b1b069c2c654078b76412430282d127fd501612081f4a8070c347f250578d7a0dc473b90570ded500622784bf08e94ffe2538674a7fb19443ca53fb87c242aa9fcc23f069d4fde32886bb0ff5436e2a990daa7eb15546db53f3893632aa91ac53b24694fc62a4852aa7df05f4955513b9ce24a426a9c70322752fee5fd8d52a20f190c1b382ef220d4fb61f4804908f12f1e0fe9064978b336c614827d19e52f0e5e18bc50cb22f1a5e1c64b0ca22f0a733c49b1ccd4fae7d7810f1bd54fa62da86590bdd4f9e0ca819310490406080856aa7cb170c2e38276a7c74c2414f53e18aba132c2af506d87c241b29efc45f264a1394089804d008a200a9eec62f0c524f6e16686769e8b1c1c7a247fb8ff619fa4b5c53d0a8214cc4b552dba5b61a5270fc07f1c3d4f6602683e8a7af14a40788ee4a7ab093c9e9c2cf04894f461b2832d0d4e4002371c32d0d4e1b8a9e7c651232507260e493c6a00f18d480353cd861a201a192c1fd064945160fe91449feb16ac34b8ff50c554f2e9bf93c98d523cfa7f5cfeb1bc93b162fe8ec4a78f0be41d753798dfa4de2350c5ad0d821a829bbc45f264923ae06f88ea852716f49bf8641200e200c0f2804705264dda9e2c70106ca0ea29e1c3e126213ea6584901b026a3ea296cc49f25b14a160309284a7833bbc20453bf801e) (ReplayFast.packedGroup 6 0x13147b340518c9213ea000c001113e0e2c851886b00be017467f81d90162340c42185331c7220743d888111aee2f54419805f00ba01447318df71c0a13fc2ba8573072e1c3415e88b49a0715148488f9c99ff02c48518cbd8aa631de851806100b6486a5eac5331e4922d665e8c7689ff018402e805b17aa13fc5f341d986da0dd41a7883c822f3e742b8806100ba419c18e81d900c2017c0098009022e316c6269073109217ac92f488d8aa602c2443d0a30a8a02c21c5c38b20f233321c5c143015a027c0e8433b8e0633fa057c88d1bf2204c3f181f7043a3dec4434001a0ba00046c980b0800302bc056838b00020cec45a4cff8c7e4b8a67bc36d0677017c02e833a99eb344c3548f30916f1adc35c88b699d72ff468e8c0299cb18a431782cd26053386165814097fb34648308bfc99a30f847cc480f8246203a0f1c5c103c6177a654cbb104be2ce2469c54911a52e8e04290ae8ef31564967454f8ef24ab2204c43300860eec124805b0812153c20580ab016e4ef4122454f8866010c1dd824926d20fa2204c4330086102403c805b008610cc11b83bb047e410418d801924762e542d584e108164a4c1f58229227e14bc2a785490b062e8c5d386b51bf21f6c2f84409877610cc021805b013a029493e840b081209042fd8b949927352c6ab84151ac1323e368852920ce1ab45ca4c798c7e0a8a5cad1e3250505565ca81549893022462493ea89cb1abc271c4e509c6009262ad40b192531261e492ae986719144c84c1d8b52069c2d04c1b8b7a049c9ee4c098db2204c3f884fb04f6185a5f8c6b50c9244bc5e5915b09f62064907871d019e19fa5e5c6b51f4915de2de857696db1344348426583c20ad413242e383c20b8a58ad37117c9219e1b4886695f32edc5dc4aef814202d42694aa99a9e33843098d4482ff05fc6cf4a8b8a7a2a2a552c05b007e4c9a54fc1830b0a3dd2293c4dd0a4d23f669c88fd198525c643e8c6092a32a7c5548e41154924662e484650c61235665389268c431aa4310856c919323244a885331299232629a85411629205e2728112900b3124606427d99ca30cc13e8d028f9f3bfc81980ad08b649fa3dcc3db25151ea607184d28f4f1c0c262869508f203543a0478b902e42c23a9c6a70d56181a3a0c4790f0211d20a3c147148a13148888146852f1bac37691cb052e1a520a3c027145e1af45228147147515de10c9392828f29643a98a21004e28bc26b836913aa27fc18383671422051c52683d706e2385c37685ab0b5e295c22f937f1a260a54323847909561fea0a3c89f114615dc2d581470e82295a0a3c22308b61bb40a3845f26fe11e41358269004a486427281831e7d15de0138a2f14b21d4c51084d706d227544ff83070dda20143f4857714ae16f422f8f710bbd15de52c90bf0aed1d4e0138a2f09ae0da44ea89ff060e291451d86bd0f1629341f090e30ea650441498a53100a113c7e78a568f171bac1b38369004e28bc4ff86bd097e135c4ea8307113e228c508878b1d46436c0e581c50ae215ec05c837119d616ac2d78a5704d24dfa3c5c4d713aa0c1c58289290a6a36cc3c1878b0e321f3c2d784f51eba295a3a9d0e314a60f842da8a57052628ea3a8c1f71cbd1d3e13585cb25691d062d785b5149a15de6698a528a43117c7e24515a782183a261c31b1d490d7e3238d12853b172c0fa414d8dd61bb41798219210a1a3437586ed043242ac7b382110a41051e14a829d0bc211bc771412b80ee153484640e98d32414a02ac371059100f638587550409009e01381471461009e01384ef0a2a00f4095836f061a009c02a8f8d028e13dc1b4857715c20c8c3c187851aee1e3c3cb87ab1ae20d7c78686bf09862be484c8f471cee124c15c814d01d115de28a803d02561bac013852f0d720dbc99d86d9036e20442d28d770ae2236a2b2c21905e647243468211210a3d9c290c47327c5145601e836900aa051c0138f8d15de14542b88ab309de23544f545158dd614bc2d281b709de130c559448b8b022d9a1acc14d17950aae37590e880ab0d64375914f00aa04ac01e8027028e0da41b3848b0ae214bc28a9291036e0aaa28ac7a91aee236c51d42c9872a39c473442ab85920c6c155448b86b2015409880270a5e0d9c54982aa86b30da40a38027007a04ac2458515160a1acc1ac857106e237dc41887b12522054c48f435986d22c1436880270a5e0d9c37585a50ede04dc0d2852b1526367c1ac83eb045208fc99086f30a4240ba28ac12b007a0da41b38147004e122c29786eb0a2a15c42d2876f026e069460d45158a2a2b842a089128a2b235451d448b8dd6009c2978e6a88db1aac35483b3826a040a121c6d104850766004801300b60762164c13102ea423401f811885573cec99f927882ff4a4c83341278cda3c2a01ec367028e2812013c3670aca152402a8127004e04c4368805f00c202bc29483890d5a41f2013c12b0aca01543758549004e16842d4857f0396049c1b38147030e05fc09886d102ee0aac01e82438a5201be9cb82cf083d00f6376803d07860eec23a403d82620d9c0de93a100de00f49498243069e38749f942ab839615241c480b9010e3f520dec0a924fa1d3a0bfc36724c20da40bf8e1d07123c9c1679279063625c4823829e82ff04c41b492b724ee49ec164811912e2)) (q (ReplayFast.packedGroup 6 0x1d02874c63d0d29436e3828c3b0d1907ce0f9862ca17f42ac1aa50bd814247a2857c4bb099e02e260bc6ed182d42ae189813b01e20cba851c63d0f4d422623c85670126138a83ec6090c0e128c9754cfb88ea33ec23c4b6b8a662daa83dc4bd017141e6381863d226d41ce3818b06a0c31aa428d8b1ca0bb12f474b90c0927f14cc2a0893e98f30bcc63c5055836602e2829c1cb1955411e39f93bf026a323a820c579229540867778448a02f0f6c23a4fff839e0be41d24ff5909a27da67bc6cf047e3f747ce8cf6899b1d2c2664fdd86364b0a3d6ce5f0f5a39da7e7cf7316c13ef609481769f5f0c4c8d88f9101e20d527d4ccef243d3e9611f91c69f3f08dc10682549f3b086c9d44f97916e2e527c8c8b506f93dbe8789165245d0eae38381cd07553d8e26f8d109ebb073c9e34f3b81e6044a79cd3810cfd3cbe08f8a209e4b18f47a94f158cc23d4a400c1a51002074a745c2fb160f18f4745411f960e047c792852f142e150478a8f629e4b276c08f8b071bca204c4f783791c0a191c9778799135a395c98c825f02fa096c50e93cb14293c560e6902c9dff0d948aa4eed839a0e92293c5790a4d047e583811f142e14742978a01059206dc816411f93b614744f7811f14012dce26e8f388faf113c77d411f861a35d46ff925d22763f745b98813092606549c5811f0f321f5c9524b73861a35d46ff925d22763f74409881d09261e643d89319254a39dc1568b728a4b14ac29284051ed921362a0884c96fb15c46a94b7b84be42da5b9c0cb03352cce12f88c6965f3e8c13d88c6965b0bbc88990bc961f096c7fa4b0b8e0e3ffa583ca15160e2e045c68b0f16661afc1bc8b2d0f3e2c2a596c8310dea42c47b98647170e14845c54b0b86f21afc72b931902fa096c5be92ab27962dcc5c584d71ee616bc9e68828960f285477f8b2d0a5e14cc5838b0b16f63c445b84b0b86f21acc585879f10621bd48588f730c8e3bb2585ce5702fa398c9558a16960f14bc5858f11160d2cb62978b2f0a662cb4788d2ab0af23bec9408f05078614aa77fceff13dd3c0e2e1937e9dff276c50f83791c0a191c6f288111aee1acca068f731ddb286c2908a1c97b70de418686b324ba35d47cf8813102220746ff81950f321e3c3d8849326320cf473b80cb17b53b4e91792f305b61fba765c64b0bf93b161c28d149d3f0b6c9174e9d8cd619b405c451d8a3a2bec28e83791641375617f8dd49d37097c8f64d8f8146363a74cc1a3027d3a5e05280b503a139f645b83549ce306bc2964e6b84aa094406d80789b4b09446d282548a2b1aa4356851499070be46414e63944214cc5094ba3a27238a42d4400180022e8a647c001191d139600084e489c700042714b9580022e52624c0011891035e00080d6837b00040de4e5380023e4271cc00127d538a600092da9c47000474b4df980023b126d1c001275d365e0008f6e9833000460c4d19800243d2676c00119d9344600092169a0700047d442c580020b1267bc0011cf9335e0008ed2999b00047144c71800231c2480c001120132f60008e52995700046554c89800249b217bc00105ed320e0008e9898ef00049984c4580024b725fec0011b2d2f560008fae91f300048df48f38002311245fc001254522f6000927e9177000490c48b7800249f2259c001096522d6000920c913f000479743dd80020f72446c0011f79221e0008f9685cf0004173487380023c4242bc0011d39213e0008da29093000474f42ed80020bb2112c001044902e600080b88973000425c402580020092421c097054d20f618993c08d431e34350483b8e8202640088da8906b191487e45fd8e3a4cac340453ba7da11d20acc63f26f1045e9f68dc6822318dc22f937f0c5a170c76540b188be4c042b540af8002138c8448024813f00042fe4061800248c202fc001041a48342e484e480bb096c9c8405b8dda43da00bc0f10275004e66b813a8003428c05880010aa231da004c5b5217d000600b883500be005c009800900c2044c000809f00ba016c7a0814f199a38446814061913e018400b883b00be215c443811680c3002400980170222017c02e805b110e053a02fc05f0012004c00b80af0222018402d815904a9018644f8017015e14ec97d88b50002017c02e834f06da37e417d801700c22c74424453b90861adc41e88b510760c1442b8df282b337e4000905507463332057cdf90002005c02e80af2362056442788f3117e3334091839f19ee32220accdf900020d94057833500be01847a0908703ee3d448d888b702b20e7c68a8cf71176396c45e4159802e495a057c017190502b629d8158802f227c00b8bd50161005e00b8cbd0161005e00b85490161005e297888d015e00041b28df905aa02b402f805b002e004c2ac8d19030a0bec12a821d27b2344440c871d00c2016c4398ceb17fa02342c8846b0d0615ac47c4e1d86ca349e38381cd075102be000837d25da02ba446c88d1a4e3462446c88d220937e602f805b04ad34c631b8f449a5b1c147b34d1da0f60eba68cc00100ba016c0e68172909b042c6fa4849909e213487088489a2322dc36b4d0380c201748274cff8c7a4d9a5eac00100ba016c0e68178916b1504299884290d719248eb4833897e111a27fc57920410e5e10e908487170dbc9548d7080a31ad402841d98e06) (ReplayFast.packedGroup 6 0x1ec45978af512fa48c41eb86b31671260685d8cc11f4525f629b854312ae2534498897d13020c341bc825f0c9616bc7f0406396062d7436a8f2f0bce467c35986d710261f8c53d838f00c62c648128b1680c7018c5c88b3b27162632031cbc100c642ea53dc6b30dae20743d88b2f16322d6c5ed8e9f14f52cbe6f288130fe21acc85d864b1f462bc453491ed05ba35f416d825f241d2c0e6fb8b5d0daa3cbc2f3853d16ae0d946f288130fc61fc458189e7134e278c5978fe69607379440987990e0e0e3c5818bc113f62dcc51b4b039ba2192c5244af595ea2c0c53952319bca20446bb86b315e232a485d923096af1b7440987e316ae4aac0be928313ce40944f152838f32395c94189fb0fc640925abc6dd10261e644ef89f317b62a0c5e08b569bef179c6fb937b81de4de65188365201e4c04940c45b176137de5ae86d503de278435c86d7102235dc518856113ea116c940857106f237da96ccdbb25b214b29b8c4d308ed4d0610d804d06692d7636a8b5d0d9e0c4c11f920b06aa4d649a080771f3a3f747cf802526f646c40b192ed11da34ca9a0c3130d9e08fc1a88355035e42ac37583651d420e2473c81d105a64e149d1843708724d04699535986261b3c11f835106aa06bc90593a50efe0b4c0558faf07114d0629785a902a92c0e581933585b639da8bfc3712175374e1ba8d1496bb374c807836516ba4c045d883f906ca403c9808bb122fe154c902c45b146145fe1b2900f26022ec403b8f3987b611225aecdd306ca1b545ae89e11f9e1acc46489e313ce35f40fb83351db201c412c82d51f452f0635c86d710321c7440987f11afa16bc85d864b1f464c5c1bc8f3896bb374c1b28bc10e0e3f3c5ae8dd10c9624925aec6b906ca1c1c8bf86d710221e3c5ae933513f6481451553358d721b5c40891711afa16bc0fb8db906064b26274871896bb1ae436b88110f1e2d745a08b99240b0de4a01517f96aa41163258dd09f9f15147e74bc18d721b548228a3d14621b5c40987e322fe2f048e9c55d1a652f061ff86cd178145fe2d586ab240a17527e7d00f1f9d4116807852f02aa3f3e1ff86cd23a64b22769d22f0cfa4972712ca0d22e214cc5014dd3870a03d468a4b398db220743d888110f1e3eb45068dd3167227ea6e9ce9f24992ce635c8b391da6374a654caf11f9d2ec645e933481df278450389f50d720dbc18686d9102620443cc878f1ae24fa407792f2967349fc1b789af28062442571c21905de096247fd2d727fe45fa47dc25b20891c4e4ca91d912c5060635c8ae311f623fc5d8910320ea1b6c01b84eb0212204c83887990b7216dc389870b1c4a1d541028b3919520d8c760819903014b269618db91e82086c964533f8c9649725aec64b16b94cd65ea801f00c123e637486eb05410f7610e83dd06620cb408688f89783160c8d14bbd97822ef4999c65924b9242e0d98f7e9213242c78d890895cf2b9c4e843dd8d560c5418b83dd23c94cc610e93c2a657278c52489b5144e28244fb853324fd4c9e4f48a551376283c47489fca61b073470e8ed19da206bc0bc53018436043c9d652ff85de08548064e738e0e39ca97dc533144d4bb638381cd1d454bae299854113054b8e29989dc95ab14cc56a52dd839a05ea43fc36705de2c2a3a2c17b01e205e2077c87f067e065c07787450ebd463624d8674a30f09446b782a0957b10dc8c64a6193a22b1455e8a6111d22ac286dc36b1ff52c4e35a8b129ffb40f47fe4ca588fa46048c34047808e32924c4c541131119c617d825904ae19c416882cf21b545768ae81ab02360cba96dc1b30a594b2668c93d6a5871ab418b8ee4a58306cc0d7852a9f430bec3829155075e06941c68669047a3e8495f52b5838e4662957c0a303a54aa6857868e9ab71a1410a82f31ab52c4e35b86b91625159631f8564a54f16d493d9074a54707dc2154e8ba0860962541ca8316c24e245914bb98e0a3a2a5aec9f706f2381259ed2d707192c6e5dc8b5d16362a6493f8b3ca52728c4945c4e3030615b293ec36924f94a0e5048bdb13ed495e92b8efea4ff097c6e9527d842a1a14840832c9fe31ae41828ff0a4f713ac838526d871a4986051823d246d495e1c28de103860e343348f24a4632f6c5a0521b8daa047a90ccced0c0d485e2df921698273a5c2d1414d829a304a90bc3df1f3148369338112a31f16ec82483bb231d47e609893f0a06f138489f461984be0d8c81b8618a3d30f8491651e38216150486548f98dda23e28e4c6431d59471e9e18976a243087c107802494ff44842b88a7e90930ea42d288490b5146fe1c0834e8a1b41bc37491cf210a16a428685a69f2f0f7c7cb450d8a1a501a1d1c3a30b4d46662be85a6a2cb16f493d49878296261a8a7c383025a0d3a8a6c4a5088d329604c82991949452e8c08476a27f1b44964513b82ea05dc039909ea26f43e40814c9b97d631840a88c9aa25f06f4959511fa61e28c288ed2ef223a394c66a417f8b7e05fa888c4c9096e02e2696c2fb1a59075e05280b503ad44266b185bb07be4ae2882cdcf24cd40c683c863d20621e9a87ec70327393fae6f2881d0f62204c3cc83711fd64a9c73b4e2f8a664cca4bfc5410a6625fa1c3c4cb0e06154c6ec8f2b070e38ba87bc70320f218f426291090f4d40c63239030a1eb373c93d50bda17a))) (q (q (ReplayFast.packedGroup 6 0x204c0dd8b5f09ae16bc9e68b2483771b5c40985b5037622e41bb84d7279a2c8a1bbc6d710321fa42da86490bde015c38e939500a2033c5e583f110221e3c6be8bf11c1e0ddca0148b98dae204c26b93cd16511eee32e8673190a1eec4b08ff115891eee09187ba8ce704f409f8f852536007c01080fd016602d413b859b0ce640aa0ddc5b512ce258c26b81ba8f7724f426b83050f762592399d235027e434c0d18c9a8cbb145463c84cb15fa1b5c40987f10cb6321439981230cba2d3a399c7f112ca19762da90308cb704fc94d81a3218106ee9e68bf082b7048c056815b037206ec39943f18b6a196c1f885ec8a9716d432e88b887631b5c40d874310221f4409180ad0a0a056c0dd83b10a952c46588918514dd2ce632891d6965f264c5cb940f167d2c6e5cd899b281e2d0a138c13d027e007c0598270801327a44ee800913c92c6638e87e90c9200248eb89ae962f16d45e5864900a2096c2f782d5053e08a4889417f8b7605fa583c63d1ba92c0e3818b6c913f485c44f48d3898a47f21a2c58111a503ee1a280fa95eb18ec6174ae584f2305215dc0570575152e029854a8f6b03045fa473f86261cfa017c02f0f691e9626e87a49537032c6a341bf819606fa02dc6eb00b525fe4bf8b9c95172a2c54d4ab5a022365a004c6c1001129ce179863f1fce24140fb864704b21104347492b925623a449d4937926e29cc548940f14f90f4e1e985b10ba525ae08a8c6512d6438c81748e5802604544728c651cde438c08a8c65205e1b744bec8130fc625ae811811509e63192472c6d502bd238e4e1933f13a5232602290fe8f9f2ad4572933f1591145636a91d2895316ec10e91e51ea2114e0268ed88807434c09e83171e8105062a0853d12bd047e299854112ad03be35285148027004c22980ef1ef2219c10a82ef1d5207ac670824f02d60e92077c0132732179c077801308a6219c08783690c8a3f7c5d8811f00ee154c1fc8f38823f004c9cc8cd30daa047c29e80132732114c66986d5023e219c08783690c8a3f7c5d8845b13e6277c359927d070a1b5c40c871d0806096c0a088e314950506433810f06d219147ef8bb108b627cc7bc87cf02823f52201c6d710261e6498c41419ef24e6c433810f0c8a3f7c3e7836917620854178816302de05b40468593036a23240a080b91d52115420182d5231212a2464c23d05ca093a425c3db13210bc6322809505e1210e1e686a50c1521060aa8d328e6f08f4172825088a7004c10a83690c8a3f7c4338f7908a6004476c44df9cd23b2c40c44538c8a0da484088431179004e7f98012878b25e40afc55f1a65004e009815f078a46c417d8de126c24e121e2c15f00260f1418986cf047e0d441aa81af047e0e2473c8669257e0bac9308abd04a1057e00984df24ae137c009815f0e061cdc297888320f22c1c32386671c46114c0e28b7c8e6f1c0c262863d1fd22e8a26fc01309be0d946f09155034a455417d8fa124d9137e009815f0e06137c26290790e6e191c07a8e048e6f1b542978969119216841ba909089bf1c0c366863d20f23fa458386671c4616046a981a303421e9c9558fcb1b76137c296415f8bce03ba031c2c104a1004e009873700c61b3c189823f24f20d441aa884123620e040b1815f14861c1c73985a525da463483e484180c60f1439b40638e6e004c42588e506ca387458586b31efe06cc420852f00c523960098a4290831c1c42048cd97262c6a39bc7370d9e0c4c11f8355119a0d941be88230e7d233639b83130d9e08fc1a88355035e004c466813b1f5203c42d58f4303ee4bac3599177149523369ac897c8e6f004c35988e525d6018a32fc6d7103a1ec44088fad11ee0f641ea830d061e0c4459488cd0e22497487d922f0cbe4f9c39b48f78b5e4b247d648e580261acc36a884b14863f3c797853d00c71b5c409879900c5212e009884a91c74c6c52a484b8d66211e36c88130f324c9a031c9fd14aa27a49c489ba80272d7403186cf062608fc1a8835506da004c93c8f9d078a0d941be91b11e0a08340af816307563b3462490bb104a15c499b856b0b4a2e921d5c6d5075646a21e2c3130d9e08fc1a88355035e0f147a18e7902c2093a1e2c6cf047e0c4c1a8936506261b3c11f835106aa06bc7ee8f9d19ee22d467683c51b6a183a009c06306261b3c11f835106aa06bc1b68b5d00260d941be93ab2156208c4238e052176191c53d88f7275608fc3678faf19da1014307484786fa07dc18986cf047e0d441aa81af06ca42ac359836d0a5e23944718543109647cc42348e586fa08349d591b11a3225aa471c8e523e6238a4b5d3ab06261b3c11f83511f5e33b4202901b26264402009c3130d9e08fc1a88355035e0db44be801301f204ec35485ab01e23d0c4b581f71bca42ec41288130ae21f8c2b485d5175125f618986cf047e0d441aa81af1cf23a841c4897d0152263253dc09109ba34424c6c3130d9e08fc1aa813523f622d24becf4325d2093a031cb5d0bce1b547978b0300c626341b286b30a7a1b5c40c871d12fa4dea1d5c3ab2495263629e8b2f13ce1acc91883d713f62f6c712497d8e0e2c2c0e68e1d05aa3dfc34181b321d9018e5818b5d0bce25f403149819da635cc4dc497d8daa3cbc4be898d06ca1c1c4c089e7145624949c589fa931b1acc4be86d7103a) (ReplayFast.packedGroup 6 0x7e40ae801302b607e40ae8013002a281c5078a0b140a1f5c84541f983f2057410e801320fe16ac6ad82011aea204c3f890310a0508060fc815d0026356c10e907f0b561ae4240415d83f21ae400a86d50dae206440e871d0f620e2c100848f02ba16ec3668d33022a319446a897323ae0e6416d8d730c8e06dc67884ab239a181c2b082470a19123e10086b90dae204c3f186d51a66123c4b5856106d64b9a247c38b022a319499986f284030e2c35c86d710261e140fc80150432334c0138201267e23546ed89d287171ae436b88130f0a270c8618dda867307dc89389c282bb1ae436b88111aee204c3c2933f0672376c8fb84eb02b90ce657390f0840f19bc69a41f983f20ce41c5848f0a96004c103454b8d721b5c40987850f9e47dc99f8996891f1ae436b88130f322a0a1c5c339071635d440987f107e73c6c99f86b90cbd0e2e2d783390d721b5c8b8881309d24f345e08b2886730fcc19c8013071628221f9c1f90d7200541f98013091e4c6c281921b0e063ff42a284cb1e9630740e84503a66628fa247c6b90b5e120636b88130fe240c450343f38d7225f436b43f18e0618f41bbc4c51edd081e99f8bbc83f30ddc009820703f20e2e9998a4686ef081c19ccd7510261e148178ddb1399081e0fc8015040e004c6ad815a840f06e46ba88130d724c6c3f18819004e271410388e2837335d440886b90371081e5398d3283f307e4103801316be1ae436b88111aee19645788fc0840f1ae436b88130f0a258c8fb8ac883f307e40098d5b1782283a100c2f30c7e461a0fcc6b90dae20444e181b9860a23da0add33f26662942083c6a725860fdc45e40ad85e618fc74582a8802b00544f3801514560fc40568015124a1b5499883f2815b0fc40098b13002a1b5c40e87b11026080419c8107015a17b436a855f16261b5c409881d0f620ddc083c79917362a445cc85ad1ab20e2c59a40ad802a0fc40098b130dae204c26b80ad133626542d693cd12b502b600a83f100262c4c100841306720c740568b130dae20443c7940f16822c4c36b88110fa2048c6a184d70a06123c02c88130f1e503c40e87b110361d0c40c871d0fc624dc58d8b4511961f2c8ad865307320b6c6b991d71b960f640fc815b03720e4c7c78107040d0ce636b8481102508061f88013002a080419c8b9b16de152c5cc4339802a0fc40098201067217b64ba899b132a152e1eb8726840300541f8801316261b5c2a588111aee08042f68b9b000a2e7a2f6c01507e2004c58986d70a9608044088d770672266c00289a0867300541f8801316261b5c2a588110f1e503c4fd420196261b5c40986d50d0a31e46b7855d1996080464683391722135c0918807133616b44ca454b90262c4c240cb6516a22d842d684d7279a2c9a1f8c01513ce00541d8c6dd10261e144e88e6d1bb501a62da80688587135c35c84808523451c4e24201827a04fc00f8e2a8377452443940698cb20a4200ac6d502be06ec00a806900262c4c36b88190e3a080416189e5134e0b7e43589e885870804034801316261b5c40c801506d2191499889e513d209c44f1420180d2004c58986d71026005410087f113ca16d481889e084032c4c18e86d504f2085463c82f30d0a15746b78cb91996341c0ee82af045e1d7c3ab820304020f648b84069802a1b744098069002a245435b89bf109a275a115c2c3048901a64a68ab1021603a46fa8aec802b005403481bb04564cfc4c1422b9aea204c3cc86d51a66157463c893111d2255a034c015037601a41159331002635d440c871d05be28a4516886b135d0b7e1b48645145a28a451382718c9217f2115c069266200546ba8813144e1fc42d7822b144901a600a81bb1aea204c3c2806923ee4cfc56c40698daa00546ba88130f321e14699855d18f247dc5304015837601a4009801504e24cc46ba88190e3a1ae44938923124221ac5e580511afa244412d82d503ee3aa2138c4c12259098e8578694802b01a42098015266206ec009888f04c635d4408878f165d0056056806908264cc400a426389ae35d440986b90b5e45c41ec880709e60c4418783b0802b1ae40dd8d75002620643f488130fe2152c00a8909177a1ae40918d7510221f4426b85031a86123c40d874322e20f64279815a845731e481840ad82461b546998c850aba4f8432d40698376104c26b8069015a08ac13190e31aea204c35c8271128216bc9e6893a84e335d44088d7720e216bc38942639aea204c3c28943224e41c40fb85af238e265a115d33f02bb26744a183050e4502b603488e5024619cc64240698daa06ec6ba88130f3234cc2ae93e118f234bc03480ad0b5616bc2da815d0456472c0fb8e43125508ae6ba88130f3224d4474895882bb41b44c940ad89ae35d440986b9279a41c449d40699aea206c3a188110fa2048c6a18c851f260164241813d1f0a423c13880e7192234547108cd8802b048c6ba88110f1e503c40d874310321c743f486b90b6a152c1f8886b1796192402893950bde0b7c02b822b002a098c0dc876b015a0574394802b00d106ee36a81bb02bd12062da872307de17c419c8d4287e7157c1bbc733236e48d20ddc9d911ca104c57e86d710321c743f488130fe219740dd8b4f16a616d432483e500a24e542f6848107e6033c6c641bb8f76197457e93310dae)) (q (ReplayFast.packedGroup 6 0x1e6447489f4840300040038201004e0884000803d000e009c31e80f5267606dc17386b90db220743d888130f32272c16189f485cf152481642c38586390a100c0070002080405686b90db220441b98a3c815b18f405642018c7a1ae401e86d9103a1ec44088d770402001c01e80270c7a046e35c86d9103a1ec440987990fc628f44fa82c31fcd00f601e86b90db2204c3cc89ab271227b201ec001000e00f4013811b04434044110810f021a2ad41ef8bb084430884322833305ce1aac8dd42e7844240441998da30d56088a08dc0070002281c01e833b0d721b644088d77091e1ae436c881910261f8c066931b1fce486c25f8345097e07dc04b80830c8a009c17392ab0f72046c6d142e79d962d6201ec03d0d721b644088d77141e03d47b942df9f5a493c279907511c5033698d8fad24360f3c619403d807a18f40038001140e02b62a4902d098a4c2c89c81cb1076392a01ec03d0be2281a01ec007004e18f4000803d140e15248168703098a44e40e285710afe0b9c348864724bd00f631f8087010625b415240078d72000436a83390db2204c408881d0f3235dc3d8803d000e02b406682df088a14f473142df8c821ae41b48221223214cc16f83751ee62cda066c0070d720332187d02d1c16234a066c53309da3eb451340ad8daa02b48d488ed07b902b635c924f171d001e35c83390db2204c3cc83f3000e4cfc9934007800e02b42c1803c800f0fcc35c83390db220743d888190e3a204c3f887991022152c28191711e3623dc98d83d507b20c34188830f264e218c4d480070732475c6b987c90c9a0334258454b87e602b435c86d910261fc42a5932a87e700f435c83390db220743d888130f320da41f982210c8644642db933f13f916de01e83f3015a160e32d800087e700f405686b906721b6440987f106760fcc28140ad807a0ce4056858313ea49fc4d945838c821ae436c881d0f62204c3cc8369044244644fa40ad8d721b644088583015a0dce1b989f48b070da432286b90db220743d888130f3228f44fa8d7d058707dc88c41819e3648e478982b923a102b64fb927f152d00f60008181007a0b0c56a80ad0a7a14cc56640ada1c602b2277c4ef1bb50b7e320820085871ae436c88130f0a376c277803d8302000416f803d0bfa238a056c6b90db220443e888190fd247a44e389c50586273a01ec1810c820b7c19c80010286390c0fb85830b6e111483786b90db2204c3c28ddb1c8600f40568652888b19042a990e307c2504425f8991230238d422245b78d721b6440987851bb6390c13c8cd3007b042401b86b90db220443c783050682173c27590710e4616dc2dc888f0079194e35c86d910221f4440c87e9145a287c1618a508b07060432982de87e30f944e740ad8d721b64408878f060a0d0440e87b110321c7440987731e420e648eb82db1ae60334327864d015a1c6a16fc9cb05be060435c83390db2206472181f707e2233432093c320de285c58c8a3e87e31ae436c88130f0a376c4088cd3147e16d427586c285bf06044e586b90db2204c3c28e431bb607dc83f85ab24f506060c082df07e214cc56b43f18d72493a16fc2df25f506e629e8b6a83030ce40c081b9139a1ae436c88130b5e45c427493cd138106e60dc83f10a074cfc52543f18d720fc436c4181830206e435c86d910222afc1b9c30d11ed04961b98125067d0ce62c183390002004c28144f1a022219c7bc8bd9021e13c2281c6b90db220443e888190fd221bc1ee85028673160c50380010d721b64409878523d21974320833920dd197635c86d910221f4440c87e90a05196e7f4850c8ca700042fec5f10943220c31d92170f4e41e483984a11c46119c0e2857d1aa517c638185648bdb16bc3f188071fce0c0c8f84583941216bc35c86d91026280c35c84d7279a27b22a5c5af206114365fe821d0d5641fa281ca0114060b0c50544f187be22f2247cca916c512061bc90ba86c714f44bb42df8d721b6440987851bb613c47d6400180020e143738d1480031504000415d86762782056c3730e1900562b08ee4800305744f3815d000202b400a801305bd00560ae8001091e005436e88130f32269c4ef89bf255605f41b189d685bf1b744d389d910321c7416f89e4815b00542478001015a034e31d916f0e0613147f492bb0f4e41cc83c92171d060bf4250802501722a7c23340ad82ba00042478703002a1b7440987e313c6277c26290230af244541e78d53001a034c469400182ba0004009848f002a27944ef8efb089e3c62000c6dd10321fa40ae80150002123c0138219015a334c35989e51dc22c5c4f44001802a009c247815d0dba204c3f187f1090202b428186cd13c6277c48a864505e23bec9558583089e31cc789852704b6151415082a705ca410c00089528a071b74409815d0fe2123c00a89e513be3bec22783e513d102b663c80ac891f05744f0448183ee08647f389e287632bdc58f838b86e244321bbc64b1f4642ec8cb87350cfd05760ae838b06ee0ec435c86d7103a1ec440c871d130229521d8c37702ba0e2c00a83b10026085401386b90dae20743d888111aee204c3cc8a550c8a446424043b182ba0ec2240c00516850e2e1bb838b0d721b5c1f8c81d0f6220446bb83f087170574520437782ba2832100c70306ed07e6882811282bb) (q (ReplayFast.packedGroup 6 0x2e41c680190e7d0eae07d815f0abe404c835867082d737840af40fb82be0d9407d816b06731c141b2824d06720ebc1d38deb0386403c1d58b010d1d0eae7298f2481f7057c07d870506ca4d0c6f081c9038605b477e92ce81f71c141b2832f0d4e37a407d81c3039a15641d540fb86ca03ec1d445279fc644720b5c33502d63ca2238cdb9062a149a1d5cdeb0755070605f8e1a82bf07043298471248a057c1b287012002476c35384a11f660cb2238c65303820d9432e865b161611c452b465d86ca3674800816f0d4e0cba329c1c10cba49140af865f0e0e070432e83651b6e4004809906b1dd21a94353832d065e07dc10d820d022615bc01080f30ce64f141ea8f7f0366166c2b686528ce71c1c2ca85690ca5197e32e81c1248a156c699465d8382196c1ec8e1d0cba0df46dc8255062a4f4c0098a568cbb070432d83d90a620d9470e81cd01f62c2c38381f7043a091c194865d03820d94980900f1762116c51b465d86ca1972298d24b174214c45c5465d9a66058c1aa86cf052f0a5c52a465b83822902329c2971759193e4d18975132a1acc85443aba5c205da0e0c1c10daa0eac1e245b98042004408944f188463af46b04419814602cc0e943ab83820d941d584191b723b9c19a831502d6004c23883a527a60942238c36508320cd4773816f0daa0ba469991a90e0e387499e838c88331b541b2824d16161de21d5c1c106ca0eac6dc8ee7062a004c12c825505d209121d5c21d03821b541d581cd0ef10eae0e086d506ca106469991a9261a0eac1004419842a083410d81c10daa0d942ac87071616387414c80fb1b7e0ca4086841904263d1423885a7262640aa20cc3650daa156470e80fb021a2c2c17484a10026193c90d86d30cde16e4675808d08d613c45548419095d193e1b286d50ab238741c1866f0c9e3334815464f9d7e11dc5ea8455017107061c781c08c9b0c4c0ed46138b8a182486f83cc85170a2c8ce4497892e1ea22fec36506261b3c1a883830bdb0c4c36790be8b733bbc0f493c08b6f0c4c41e8eef03d1084e48083bd04260fa22c1c2d3167903ee19780fb02e515be12b93d3074d152e48585a68a4f4f541d34503875e20041d344f197fe2f843098c0a89db32646a644af9aba35443098ce2895334bc5f684231a3d12863838f5c891f192c3fd44459ad2341c33e8d6088073dfc1c692af075d07060e08445080614bc6db89788807123c5108445091e157c383820706ca12a420183130d9e39941c1823f217d100e2018c81094227ac0918a2e891f12bc24744a1923a245426b86c509422482257d0130cde192c69c44a18b5e0f5c70b830d122d123e516906b0806249c4f48123202619bc8048a5088a71af48ab4445948a156c6ce43dda62646342d141c183820f741ec8e1d088a3fcc1b68365145e293426b864b0d7a1bd42f68828888b2f0c1f9c66f1a710f7652c83d986ca2c2c38387bd0aaa1b8c126930c838329146ce90130cde2edc380814306ca40043538db9065e05b40b78163075e32845f78c87053203140c88c29104207021eac0b71c8d0ec60d98ec7016e0e321b9c56f1461076e196832f0096076a1a2c3ff0d9a4b0c294832d065e138434342079786081a19dc37d049a423219cc16b1fb50c4602693d905cf008408942df88a60cd214bca490ffa293a100c53d0a662ddc5b8819b8da21524098852683031f6c36c415d9b92119c6d4905c82371c0c89c84c51b92307471840cd8fc61fc481191df247101a6359864b1811002622d88b6800f3e246768c888003001c4f380070002066c004854900d23c444ef4069819a066c8f4800080130004066819b000e0024278844513ba276c034815c8013001c4ec80cd033600040a18009088a046c4f4885f25c6277442e89a713b61adc16d908309f63a0438d84ad095e193c100411b800203340cd84a10013001c066819b0002046c97186dd103247a466987e90012276a08dc007019a066c26292e7052e1acc36c881113ba26fc4eb89e509ae046a0aec01313c9033600389e30b5e001c0cd80cd13b21acc36c8813103220443f8871d1aee05744d3801313ca21ac81883b082bb0da4322815d249e4d544f440cd819a001c4f140cd8002001c0cd80cd0a92277c9858181058726fc8c289a68303191401384df13d103360cd80070002060406688130fc6408c1e783d7245a486a156ce0b0132131c2d44181800e060435b89dc8303001c0cd864504f216bc36c8fad1afe204c40883cf00761e143f884f307ae0f5447b89bf10ba36cc4ed830b28020602110c4cb1e5508060c9870c8337001c4f0415b83ee460a08dc5b525ed033636c86b71622469201ec3792161001e01e86b9000e1b6440e87b110221e3c6bb88130f3200040a189fb01ea0c349f48d71252232cc84c8e77067e0ab40658493033500f650680078d7200f436c88111aee476410080070d72211a003c0070002009c0668221000e191401382010d7200f436c88111aee47644e986b90db220743d888130f32390c0fb911913f903360038201007a000416186b90db220446bb864502360e142a482df01ea03347d688f7249e025c2798303061a056c63489f3021a29ea08dc02702350b0e100803d0d721b644088d7705860b7e8ec8a4a85871ae416f4201807a001c0008201015a26cc35c86d91026) (ReplayFast.packedGroup 6 0x36c12580791a8205bc0b08a930a5236443eb40c78c6e196a017c0c7005d109e5bf8b831c822e2209ccb1518f5005609c86fb027203843688313002a109c235835506ca2c2c11f873f1a6243d2235c36516161932213c0e102721b4400a8707084e0e7c73244278272005407084270a924232213c6d106260df41b281db048e0d5209cc365002a4b9c238821508e2005438380e106ca21842358b0b075e071c09c8427065e1ab43538317062a2bcc38380e106ca22d4202856e884f0054235886108e2012c1b28b0b0e0e0ebc0e3813901c2083468c856f0d9a109a235c86109520054070846b0a924b72235c0e1002a0d9419784a105d211c418b88b50a960e7c7c6821d048e35047db81f70e0e1cd47a28d31117611ac78481af187e40ac32747358b4e16047bf454b8d4e1ab438383651c3a0ea40e380b90272100457944a988e22184254839f06ca005438380e10a961524424454b802a0384430847109520e7c025811301e64aac17487071f6e3d14698854b08d622ec96b883a89530ba41b2801509420874025870701c23e3470e83a91c32071c05c857f022600841f48f2f09521cd429544a98fea12a2238c01501c211c4177876a88e3403c6dc86a70d5a0d9419a8707075e11c470c8427884e2bca3b5c01501c20ba4410839f108e15240bc812f0ed5211e00a882106ca0cd46dc8315253e1aac3538d31241a004400a80e106ca457495583d50b06119c41dd02b146d20861748365066a45ec6dc80150942403c35386ad0e0e03841d48e19038e2bcc05c84070fea1f5e7b687cf08ed1ea612f89fe802b038400a84978d92400200ac015273233fc24b801501c21b4418993ab23620df41b285b3041a3b343d490f50e7e4e9c9cf81310706457412387d70106022404e80ab26e11f5e3688ecd172a34641e5856d266e2da46ca83ae8f530384368831306ca16cc9d58ecd236218dc3d486ee8f7b17243548bb1013e158489f47a98c6e4cdc7ec8f6d0cba1f5a2fdc6371fb2027a24bc01506fa03841b2898d047e00649cf873e802b33fc00a442596f2295a00ac015084a125c7b6836504b2087410a820d0436361499b856e892f20ec00a80e106ca101424b8335065e0c5c45a449781c20054212842784b2012c194820d084e17ec12b4425802a0d9424b87bd084a0cd41978299062e1f3c23b83c31169109600a84970f7a10943d447bd8016020c044886108ee40446c247a99eda0ba4177917b108e087410d8d8508ee2bbc3fa4425802a038420387a9002a038436683651fe63cbc3de832d1a0a083410d882108491ef60708ff31e5e005420283650f9e22f498087bc88e30d942384015a01e0d9400a832d065e012c435856103df07bc699401581c20c5c35386ad002a4c041b2886ba40a2ec2423c25905d2206a41ec1a504ae0b3c1c6483b90c219147ec48218ac2144c1e38bd4903736e412a8315048920066d783d507491f6e1ea8daf27891f5e1898561208d1f3e9a092848273386496f81388dcf1b9c61847bd8ac210923ddc6950d1a132425b82d31d76255405c44ed89da4b323dcc5c3084d1d0e3198694884f431c7b18024884b1d0c21384250842300a213cbf7084e35223d3c5790b4d14fe497853f127112f69a684bc8ed70df41c6475797c6340420e8cf88e87352c6b08423180913c66a592cd09e2301239ac59d19d51cce7da862f0dd2395461d4729834a0e32389c2570ade2fcc9e9870708311b9e213841d185919ce6d586728a4f149c83146879b563ee479945fd847e17f2269c2991cb1106620c83a487b32e1461240e187b20d9426983351b721aac07086a706fa403c18a8aa508ba1a1c2698db90d56038435386ad0d8718dc672468786ca134c19a83d91b721aac01f80e10d4e48346d683170d5a0bbc43f83a51f863cfc51844d387b203841b28041049a087410682151c6a134c7d9934d0d0e037468e44d387b2085471a824d01c20d9458584d3142d1976044845d1761134e19c821d0cba0d941268b0b2352156403980410c6e134c36186e387d20ef423c46c39ac2352c23b84151b56355a269c4d30156126c4778bb08c63373431786310dd232ac1d7468787d20ef432fc63711de1724329862e87b30f6432f83c48d0b1c1c424465f87b203843808d3123b516de4bc8d3287b30f6412c930107b20df48078db9117a0c5418b86ab01c20bbc174929f0d0e16dc12a93d1048a3cbc342930d0cbe105c6d586010c611a1e80388f31d9116de4798ee287b308341b283d916161de4380906b202615ba1ecc3d90d0e16dc0e692ce8b6f1a1c1ec85b70e0e4b3a2dbc0e11a621a1c0bd8329043a05e41b283a91da20d2c682820d26021d142db83d923524b3450b468787b20384342cd310ab119ce7dc863087b30f6450b80e107b20d94980906b201e2ec432f9013095248ec9c6465f9cce23ba0e0cd67186a341c6b08ccb19460654242807b055e015c0e0465ba2ea18aa329c2cd04dd0eae0af8d8b22ea17240f4415f8c5618b4044809e81c30d940af80e10756378425ecdad06690eae070938702bd05ae026920c81f72f7c65b841d1969038607d815f06ca03849a68f2881c305ac1d580fb1b3a057c1b28eff05f6087410d8257059e038434784bd112e3cbc8d8873f270a0d246e7920c897b18047dc40e1834a0d9407081d3097a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9c1b68be881e70d94030870702c20c5c12683a707aa085410e80151b26086c08980f30042134c13e83b11b9e499c36992ab08ce12fc23b43b19a62018213ec36500c21c1c0b08317049a0e9c1d784a1201e0f5465580151b26092410d8113157a182490084391a62004c4948a5904fa14d4517431780c20d943838317074e20f41d7437392fe4bac3fe8e2e844b08944a8431780c2403c1b2801505d20c5c1b982e90e0e242c1d4859924aa22321b9c7070d0a071c25c85a0862f058410d8061043a0c5c00a8545002a364c36981131a62441218bc161043601840898317073e3dfc0d98061002a1c1c86e4317802a403c10e8d93048e0ba416a821503ee0d9425087070752071c2ca859d01724c3c1fe84470c120f3c3358013146e28cc4f985d70fce153c54a4161802a36e435386ab241a01c412c80151b721aac03083651dce4d7c353920d00e205ac3838161062e0e7c424431785d24d7c38383a9038e12e4226416186ca3b9c00a8db90d561a9c906807102d605841cf8f7f0366018400a8707106610d42d3416186ca3b9c030935f002a36e435586a7241a01c4174816b09421c1c1d4859d038e02e40b083fd103505862238014820f48e45df861481c315140834061802a3fe403080e106ca0cbc353900110820184070836502c20cba070c01506ca03841068215043a086c03091b1065e218445e8317020e1a9c800852f07ee1aac35681f706e637341ea83cd210e389c1d883d51232057c83b86e91ce2100a1e6ce8f059e407c2964373a00214bc0fb837307632914359823486e70f341fb837307610f361748418876309bc32d86e918760ea417c8daf1c223a9c29643738c16360417843459fee2e5219dc3ff1f4a08fc30485c50b8607a433a40db8b92057c0f4867680c3018406d8339a0d6070218ac20d002a3e44638902085e3117477140db81c2087403086d106520d940ed8355047e0d9439f80db21e9018600a8ff900c10b9e2e486290c5e0b3439942e3887e095a097d1ad0ad10186070821b022604bc0308a3110024c3c2c68ec707490b7e12b8603089109f622185f7088904be070821b041a0184194821d03ee00541b285030e02044c0ed8021025e0d1451893df0b9a499c3588d33148a262472d898a846b28f46be8a40844b2f0c5e2412f86ca018428180e1041a085400a812f044a1c4a097c36500c2140c38080e1041a403c10d83290f7204ba112c6e91c6a34fc21f847c80c308d4030822504fa404c3ed841084fb070411ac061201e0be4174801507f602e413e82de80c303848078225116a083410d82e9049a00540308449089611a494984b280c30d9411a855d0e0201842c683b107510186070900f044a08d42ae90010d46404c45a80f301ee3edc3ed8d8b1f2a018211ac2350a1e0b7e070900f044a447c45a423581c20ba4123821506ca08748078225116a208c07b823504360be42968e111efa0be41748fb705be48346e7862d0dd2242c1d442df893e02e413ec585146108d636686090a5a129c75b422581c2086c1734213804233b4309845d108507062ae884081c30d9419a80e1002a01c476c40e1a70e038412c41618d4e40042ae40e19b721a9c800825506fa0ba440d8db9062a0bbc13780150d560d94070855d05be11243008f95025f004c52240e186fa0ba440d8db9002a0c5c35586a70d5a0d9419a83ff221e23fc06dd3df146101862cd8372802b018400a80e106ca128406d8b0b0a920734126824b05d20cec19a8db91dd6403c549917d0b02369206dcfb300f200fc19a4061802a038427b8365071e04bc06d833706fa46c49d583130da207dc12682491b5a0e949cf835506da410c03c868b026a16cc9cc820d013a029405d806118e237345ca898d1c4e3bbc81d85c902c207042578ce3198e357467e8ae505c507060e08e95082a1edc1ec84271c7633a46678d09186e098478041c1998a351411a8d4e82c335946648d5f046a355206dc0db025f378400a83651b5a12f419c833481b7036c00a80e106ca403c700821d1ea2089435386ab025e05bc0b085290f9e1782097c03f2419036e06d801501c20d9480782151ef20bbc43386a70d560c546d68aa5075e0e94374825105524d3c1ea93d305e2410c443840502de4b0206dc01501b60924126804110c238d4070836503820cbc35686a7062e22f46a0821304fa04bc6c187d6825f0f54097852d03660f32210c4151a9d04be09781690a460f3622d858a84fb0e942848d991f1614a45b48f6d2539084e00a824d00820d9425e846a8383038400a80db092e0834124824d008207dc4308e3506ca0e3c6d683291a320ebc1d286e906da11c435186cd0952152c0a1807302de04345ea81610426360c2008f6d1f563614713863103824a5c545827d084a10845544213802a09340208e3501c24b042958d91079a084c3a043cd86da324c1e68a8b093e221c572841b04f9152e366836d1c6a1a2c03c80a50a960b9c205454b89521b8c7c144a9a4362e345c38e41170111c600a80db00822184070820d1a320ca41b2847102de2f540b08eef0a5111c600a80db008209346d6846b874a382403c40db90c236e400a8365066a00fc45e83150d4e1ab46d680e101b609441d293d3059e3a3c1c6840525b5036e4308db9002a0d9419a803f117a1a9c3568e3501c2) (ReplayFast.packedGroup 6 0x422a29dc9f7097b45fc931837111b6293c2388e04895326a44f68b3913f10ffe5218a3f13ea498c5034107865a3e741898061020e1b3c11f904d22a2004c7ee81af26ca3a8474e9218820f018436e881d0f62041c1ccca05136212f451c4107820e018436e83ff149628241cc89f722fe29221ccc45b0c6e0c5422f86eb07310ffe03081070d661b744088d7707fe12a4507838b94aa27f41c58a5089531b7440987e30a76283425489aa8a771b7440987e30a76152c8bf89b88a970dc48de453b93f626a4254c5af00d23f9a1ffc45b00c218dc18a845f0dd60ffc50789fd06e212a21ffc8190e3a0e6450591911c061c9a1ccc8111aee0e644d49263136d0e6640e87b110321c741cc8d73036e12ac751853a8787138c1e14107820e28f218bc061274e4e7c11d92b321f23dd2083c32d0dba206438e88131f3a0ffc5218317020e290437685358cfe148e25580cc8a271aa4969450f88be083416f8f9d0626017c2718129256e3cc4088d2fd02210ffe51e8a3f0e4e0f3c1ff4509a7d235c4281c25b02fa4f2a269d03d160512f616d8e7713e512be6e191d689532fa423bc79508e315c4235c64719e909be026804504dd119e9ef8a3a88c31b9c5e4433b898a11f44a3874083873db40e180230675115610e907f0d560cc2225cfb3049a112a226cc2b19b9112e26886948893010c39c915900f111162a986eb265d10f603a843f0e7230740e885a8886701144c840db8b96036a213d2a106011096349802488330bc4012440b9b5a1bac37684690b52169c0b78e4b0af2157a202c3cd04b1100e2e181271f6a18ba200cecd07d21a8c17843ff90064a1c6e343c388be3cc494592472179031e0e183c30b92031a1fdce350d1611f21fcd17b049d0f368bd830101c611f21e4c5cd0a25036e04f80db010e057a1e1cf6d03860f1c20093dc84134014271856884071bfc801410795f22edc08340038406000c10443b1843a401a1d5c5c905e34ed417843738146029433b40db8cde027c312861f0152036a19dc5c901c10cd62ab86e4865b018407a80611d890c5618a865d1fde0a5c5d8820d0cbd0ca651d845b11462ec218bca3108b63fb45d8431584363f1a115c2590456095214bc335065a043c35686a70d560a5a173c021003a1194271929c85c7086c106865d0c6e0b7c2e48fd917a90b7e31b8ee30ca618a214bc65d0d8509f637485a084df12fc31b847c842b1bfc9cd42138ab615843648de88387102c81f8f6d016e07ca070c63317ba18a2050c0b301420c02063c40f17ae19ca030c061018e4bb400a40c781c241ac0638a4482c3116c7f68024818f28c40b0806106ca038477381f7018e41ac37d93010d6608d40c49280836b058c699416180c2038437d801506ca37ac0868ee7041a0c4c06380770da215349cf823f062a00742e690291461041e3288bb481c34de403040c786ca22cc030836501c237ac0868ee7041a41ac980810702c2031c0128d33031323b448340c786ca03847739399002a018403b80c702da360412b416d8b920bc2063c5c92416031a0b0c06106ca03846f5810d1dce0834189930102da058c0b08025010e02a40c48247047e0ebc7fb86e901b506261aa91510d463fda0b0c06106ca03846f5816d1dce08349cc8015241617240b083af074a1ba46e683810cb505862e4801501c2482c1b28ee7018f0ba47db80c6820f01841b280e11bd60434773820d06264e64980801500ee1b442a6908d274e4edc09881c31df2373419d83450d52036c3108b6881c30184070801500ee495c33840e18c6e041c0708061201e0d9419a8867260206d45d8410781c201848078365066a4c040b08bb081c301849808365201e2ec42e48023020e08540708161074e373417841618b923edc17840e1820e09bc194821500c24c041b2900f176217240108023002a01dc374870102c20b9c1de84650d2611840c485870da60b7c07082571b9a17fc31541618b920ba41238fb702c218bc1fc83bd0792084a137c32900c24c041b2900f176200847b18637042a01849808365201e2ec40b081b58cba0b9a0b0c02100460ba47db83aa820f005403092ff002a0d940309301201e2ec403b82590b92008c94f82f081e709bc32d40e182da058c1d281b51905018600a8ff906ca01842508707002a03cc7a8886723620cd4197900f03ee086c35380e1117a400404c83b104fa0f6c22d84bf08ee113c1e1845508860584297836d052e2f0c51b81070fda20b491486f484fb1aac35383f90c0a421c2c18247074d0896232929c82c3128438383a707520ba40e380b881e70054079906b02c20ca410e8215041a07dc1b2806109421c1c26983b104ea1cfc0ed801901ee09f41b68383070202e425c935305c616a47a7839f27fe15fc25193a3044a0dcc14b42e386ca03cc39f801900c2128438381610652076c13e8381070602e407b9353002a12e41b6906b043a08341d8821504ea134c10d81f70a5e15142fe8dcf052e25449068349062e11dc1718a5705aa2ebc5298fbf13e50c5e5e1866f06ca1cfc00c801507020e0c25c8707093e169c1cf8bc4852f1acc5198d7d052d09f61d38247069d03ce0308161041a403c10e8015062e364c1b28707049a0e9c1d7836d0492085426981f7094237341ea8cab01e610fc21e84331a6218247a78571044a)) (q (ReplayFast.packedGroup 6 0x62404f832d0daa00fc18083c4823713146e3811a860304cc19592e7038104ce260821b041a18cc1898deb05563cb417382fd048e0b2c66b8133083e0d3c73d8102855b086c106831300c21b441a2835506a2172409a9365116909f66f58313068a1724319806100320c5486287bd0b264db20dacdeb0da20c4c39f81db062a3d5495983890a5a10d40f6868e83130cb404f803f0daa038610d820d00c206240d5832b021a197416580e126ca46e20d5c63305ce0b2c0948fdd257a0d3c3518ea10356373466b862a8313052c10d820d0c66018411d8247049241cc136832b021a197416580e126ca06240da92b684db41cc6f586eb0556384c1738559222204b40bb414b862601849d3939f02620ab411d810d09c244da04fc03f065a027c0a5816b8da20c4c7738f4300c24efc100826d060209f49df86d1061e02243118b9502d601148fe4301847618cc315862d1e5a132426084c5199a070c109813720cd052e04f832d1dce1bac1898f43007e18cc36a8061277e09b40a582010d463e5413e830106220fec1fc91fc8603384c12a917b23fa10fc21e884082971bac0a586a30602188c13e830f8dd618cc23c8f0f22f601147098ecc86034f7c18b8f2c829716e49ef8da1277e09b416f8f950d5e460422c8349069a052c13ec4c10d1609f20a5c41902960c44709824b2811052e18791fd060207544b78e3522f6052c939841712bd10669ef86d50abe384c8bd89f3140a26c41b8844c84030c4c1aa8e8704010e2e11d81068603111c1258742813f0cb47738f43062600fc31980611f3a043402f82e7013e0b2c11b81f506020c5e2628a3086031bac3198f2d1b7a1d643a042e7803a022404e92d526c61d02165c09f08310ab67ce831300c24e9c9cf9365046e027c5ca427d8d120962136cd811b9a4a7c254834e80bf017c04f854f0d4a4c942328463004a08dc0fa826d020e0d3c775812d1c46093a083d0f9256615a202fc513270500fe083832d0626018401f86cf047e45440098351035e170c357805f1f52146c307866d0711017e0308013047e1b3c2e18cef06260d441b69151035e14bc36a8f9d24f24d9410088b500be482c77791a9080a183c35986470cd63a743a590531f761fea100c31306a201847a18e790979057e72085890f6500fe01f8061065a041c0af82cb06260804106838b0487116c2e6902884030184196810702be0b2c368803f0a5e0c4c7a18ee7277e16e437585cd0d5e40a451882010b02146428b824325663d52100c76f0b4a04dc7b4415f865a3e74083852f0626018410086d1274e4e7c098815f26ca08dc6478eef0049080601f866f020e1b5403082ad013a02a41808201168e1d6c9258fb10809080610082ad014e02ac2c7809d0112041c518852f097e09f43a042ad80c20cb4083803f040228cc51886b30a5e0ab40fb82e7168e492c20291f306e227ca173cf9d099a0b9c04c84bf07b6452c22142e7841a3e745d88025065604a480c42ad80c20cb4083803f040228c47ce866f0a5e0c4c7a18ee7058204343758275004a0b9c92582ad062e1016299853d16e10c5e3258cbb19d230dc13f89b085cf1bb42668099109508061968f9d020e14bc030831705ce07dc1008019003a0224055936511da14ec208929d213608a4124840503720fa43d984ed11cd101625f8dd8840300fc173820d065a0c5c3598f9d020e138c100845b116908060fb80610a5e0c4c08681291d4a40640bb913b0372492c124834f06da47cc10042e7865a00fc7ce806106263d0c08682c105ce0274054936525a60c049cb8eeb04b10b0611b8251014302841608e79237207d2173c45b0049057e189810d0a9a0cc201fc2e700c20cb4083815f05960c4c01f820d04360d142e486a90a5e28c424581870c6e036c18a846c807f0184196810702be0b2c29783131e863b9c9df86ed0b720b9c51883150226013401f826f080a08ec12a43158032003407b8135227e340c8978f5485cf0cb40af811085971b5408f896910fa4bac4bf92630ca212ba0afc2cb05ce0cac0af831514610b2e173820d065a3e74083852f1bd61bb416580db1fee0bc445a42e7865a3e740308f431dce043437680db044a03cc11b825504a201cc213422584764a84128415f865a3e74083852f0ade0834112832b021a0b9c0428087011202a40558ff70c423b5c0af42e79f3a0b9c71c4225841a3e746f586ed0596036c7fb820d09c6089445a42cb825215340bb86a3049203cc1a782d3059618aa2b7c32d00c23e741898f431dce043437680db1fee153c352855788be4a72222c077088a490a2a7c4e5046e49640fa454d82523f7412481768a7714cc47844bd86aa12a6775824e81c7038c9d8440587f61012083c32d0626018408386cf047e45440098351035e170c9b28ea11e4e3a747ca411186264f7c22f8331041a0b7c35486a31e7e3cc47828111256d041e0308107071727cc50289b114720dc435991bc820f1acc03086d7020e14ec50588111aee0e2c4088d7710321c7425e84a88a77041c030832d0dae14ec40c871d10261f8c7bd87cb03ee0f3c77386ed0a9a283c2a58a0c8a9b1b5c4088d77071620446bb88190e3a498c254410780c20cb408386d70a76204c3f1831327be117c19881f7041a17542d582de8a7720446bb8a4b0a7628222a5d39523ce) (ReplayFast.packedGroup 6 0x1bac89a40a1807e3ba4196939906261b2c06980a11f3a0cd408691350dca05bc6828f9f03e90286050832d01a602b401f86cb06263ba407080f70311034e01f80d30659028601f80ad014203dc51840a1815a0cb49cc803f0d96450431b80db01c23e74050810d065617ec009820081c3156c8fa40db807e034e365936f1bd502b619681bd007d0286171829680bf0fa496a404d917611e201fc32d27320c4c050863d00be02b4069803f041a086c026830f065a0c4c197821b0da207e2026c63d04fd00fe19686d106263d0c10082370476070c01f81f90b720132069c32d06264e64030821d266241fc95d80d308aa16fc2e081610226084c18a40ad865a017c36880a12732052c0f481b502d5017e050832d2732000c02f90f71489017e050832d2732000c056805f043a0cac97380e127be2e9a02fc0ad0142018419683130006036c086810f00be28ea06dc0ad0006119a056c0a10c7a0cb41899399000601847a18455041a086c099840105ce0b2c05681ab0476091c124826c815b18f42af811b07862e9a050c32d0626000c05680db0142083410e824314750286088832d01b61b440568ee704021bb411b823b007e16e408381f90142013602688c8820f036c088832d0da2080411d80030626018451d84dd0122041c7aa80f1113d00fe01f832c81b7000c056811101b6086c1958a3b065206ca06dc111015a19bc19683132732000c0308ee70dda08d422d80db021a043c160802504ea4d9445588cf11ba243c63a890c81b72f0c33780db148a06cc02684328367044c40b930f264a15c42278a5322c2295a088c0ad00c20cb49cc80031e8607dc10e827c81b725e42af8d68818f4efc2dc86d10c6e044c18a80f106a63a841c481b3013249ac063843112f502b631b8061065a4e641898003022202b4233810d021e036c7fb801305e22ec445a8225051e1114522428f8c6e10041e68250815b044431b832d06264e640018061043a0ec42de935107be02b435293771475044619693991e86083411a811108be0b7c35486a325a6143a0c4c5b9277e062213fd0f505ce1bb45ca802505960f2c1e0932884fb27fc5088a4d14b226f48f58a56846b000c51d41f58dd24cdc96a842483d308741d885bd26a20f7c1f3920d0662190435588bd07ce178a0edc2d3020d075604e8078837b1b2c37f86e081ef0cb418980610d9644d419a86eb03b61cfc6f5835506a603dc1c5415d8ad206c409740fb89ba1bac81381070a223d52071c237047609f2050c313277e070a04fc32d062608041aa832b03b500fe086827c802708dc11d80f28007000c9cc832c800700fc00183970025000e01f809f0b661bb46c3803f043a4cc4071809f0b661bac37683131e86018402683df000604340b080a10eb2143487b8099010e0572050c3df009a03ec05086a925a60bda0b0c10d02624e7c0de823704f9028602686d501f605848d4840501421a942a7808501123afc29d856b095615c46e24161820a0f3c07d86b30daa1b5c40988110f9a35dc1ff80a109aa13d2050c04d25a64c94012846f081608dc050824e81f71acc92486d7102235dc51c89f3140a498c8bf8baa800700fc10e809f1e86013499880e30b661bac3768061022603dc078800320fe112487b92b705d6084c0ea8107130d000e01f821d013e3d0c026811301e24cc40308003256e3a8477991788007018436a803f043a027c7a1804d0626044c07b80e3277e09d479d83df266216cc37586ed0b9e0c74357928d0d6235e42af89790dae204440e8d770f620e64992856907fe11a4237840b0afa16a44758c0f135a1d5c07d846100661cc4001415d8daa23b42ac8cb919ce30d413f885281c70e5c01f40ad809a1abc9069267059608dc93c84bd03ea139c213828f01c5027e01f821d00c242140004045900a311a01fc03f008a004c19686cf047e237a022c03f065a027c0b080451fd2131431e831300c202b41568301062216e49df824302b901160b0803f0c7a027c19681e9055a084c11a86d1062601840228f4305fa0c0410d903b077e4a22022c5b9277e0c44121831521fe011408943018da20c4c17e903b19f50ab631e831309823ff415682e706010ab6260800f07c601c499c82ad088d0c063a086d10626026423e83db05fa4efc68c8113048603c496c42fd9e8643d445a423580160b9a0f4c32d0626027c0b0939f046e090c5184161807e18f404f832d0daa01840b0852f03d21c0c262902d0602072c7ce838701320cea0f4c52f00c205548d48f9d098201dc7958f9f28120f6c0eb874503d1058601f809f21ee145401f863d013e0cb47ce8161070e08d419d82fd09a508d604c80d509a505861968f9d013e0c4c35986d7046a204c5208a31147a07dc3f885af1e8604340b0823704021a943519325248207d2187c20d00c24e9c9cf813104760924716817321ea09f2180c6d50a5e25a443e897f023e2d5471785a106e2196412f85711c290ab61fb83c884fb1b4418980611f3a4e9c098936525662e5468c8025078e14b20e1d02907961e920c4c5cd2191027e0c4809f007e0cb436a8301036b0ab41238d810476086c189820d068a1724354863300c20c3c1958113036a070c13e430f855a091c839823b04360c4c10683450d5218cc6f581330556070c1098f5905ce44440d890668603))) (q (q (ReplayFast.packedGroup 6 0x1b3c0988549276e0b0217bcdab17f211ea105c5c305f906ce105874e81b726946f288130fe2270406d89d104be2ccc8f689d30c8e06ba06dc17f036618dc22f82f706da036c95b86a901f23cfa188cde510261acc0fe83251afa39b2187c23f22a10b066bd82c08603117c6e3880305be003c943404b8096089a17ec6cf047e3a7430342f78d9e170c13f82de85eb0c649dd42f189c20eca152c08701060a920f5d3e503d62c72162c2292421035e11f8d411cd622dc16280d685cf071c2fa42e3812e0f8c61942d9a52e07ac1a842c5826a4542161c23f0a9204c493b8d7b09161cf416242c19bfa14a420380b880bf192c29a401d8016007402f42ad816602d433c429b87124e5a14ad2d326a602e213fc01f063208dc90f427d88ba405a05fc0bf1d9d09d67db825484db117c31b811684cb117401240679846019c5f542258c963dcc2478523105107d60f48d3283c31c1413e41b39c0a11c441240cd800603320cec5091a261e7c3238224819b06cc13281e104da033435c86d9103a1ec4408878f1aee204c3cc8e4303ee32741828279000218dc30880f504ea06742849119004e07d20cec9fd10ca067213ac6b90db220446bb89ed04ea4d5a136c1e104ca09e40d98f5f1cd220743d887990f0a09b406680010c2203d44f489d710ba0e541c98be90f2a3b0472f80cb05b2065432a81fb1c3d09b606689d883c3099413c80cd0366000430886b30db2204c408881d0f3235dc3c787b104fe09b44e08d7127d20dbc979830d07ea0e541c9805703c20ad40658e1f13a61954878426d80022ae49848ac704da05f49e4427f819a1acc36c88111aee00045568aab06e2236c3ca85710c8e33d45594265819a06cc00086b30db2204440e8d770f1e1ec4132918514d2269c13f885113760676002819c84ff29d454282758b8609b2132c1b3019a1acc36c881d0f62204c000826504ea2b1c06680f513a646f44d242758f32270c2848ac11d3e2972132caad156e2aac99a8a5a83eb27cc5118d7127d24bcc092826501d61d220d9c1b3146206cc35986d9102235dc0fa42479b8e11e404b83e883eb033400081f513c2090e8788471213107d60668a0683671acc0d941b5898a1c0c31b8661219906ce38180cd000218dc26281b305e61a4432380490db220446bb8a0521e2277a024cfe9098a1c0c31b845f104e371c23c8049012a0a6c14a8691279637e40c18cd6836706cc13f89b2836703340d980008313170c31b829708be116c0938fc526fe09ac01281891d3a12cc79a41b383ea05fe22f90a2819b000c73481b3019a0d9c40c86451d9606d40bf8a42836b0d9c32282f5036a24120bfc1b3019a0d9c73488190c8a3b2c409878502fe21fc123417f86ce191417a84c502fd06ce00182431482090c4e880cd1cd2204c3c289e71bb621fc73640cd848603340018e69102235dc35982c304ea0de40d989b91ee626ea066c003019a0a3a0d9ce6910261e648c289d1271226fa066c63d098a0334323913c819b131431e82431cd2204c06689d1230a26e20d7c4c503663fa431e81af1a461d0422b82ec852f025c1f188028487090c147c38f006909fe8c289ca84fb0d9c41342438c6e3ab4121424793a627a446a8dda8487090c69882470b860b0c1368275935246144e0426d9cd2204c3cc8cb32632191c12d8f9483eb07d44e442479a620b0c2e7826d1c86461471982471f9226a2136c9cf13823f244e942438c6e3fa412142478c6e26ec4298243898a44f432380f116fa497a078c1c701e108d67f190ad19aa418c33181cf1955088612d8220844b20c487842218c8e4cb210ec5c31911086e8758371161d084e12d90ea833b390c18292511e8e48bc1ba90991b8219540ce916b267508363198f14840308fc90a41b58c8e4bba0b0cefb1eda0582087c1cd0a92043c84681b500da04620fcc2fb20bd07d68c289b083d349347179185127d070e2a98220831300340c441b5804240da05bc635016d046e2e3811a83671c1c95a41af8e0a2c1a0d5c7070745027604e90888313029c94540afa00a02ba05bc0b7183505fe8568647120905d63838549225505be299927482d71a8c7ee82f682c7135c97b41618da213fc2889040829704640bd40a185f60282099c5a70a0e16a208dc3192809044e086824e822304c42a4817e821f07342a4813102e904361d28165069d041e1d2834f039a071c77c92ab027503ee12d8bca81ef017498c40f1839e335a071c49b094e3d3a070c45f1a264f7425380b50201036e22f8d1327ba0dcc24d874081a712ac70340c78a820d8a050c63b0545027e7488e3d04c901860f38ef4807f0edc3e18450802f135c511400788be3dc2001c03f00061b34030832d062608fc1a89365007e1b3411f898d0401000e01f800320061b1c6cd86eb065a0c4c11f91511bd603c40b1921e800700fc030832d06261b3c11f8351046a000c7ce8fdd04024d9410684e3000d000e11a8061007e0cb43678313047e0d448a881af06da000c7d4921f0bda03e400b86a90b56170c00c86ed0dd615b42b48e79089e15c43dd8a570df2192c52c403f81420cb4069803f273e0434071403f81b60cb418980d3007e0284364809f04764e646f48ee900c2086c08984e1018e43d206dc03f01a60cb418980a10d92027c11d80611f1a3b9c07d8a30815b) (ReplayFast.packedGroup 6 0x100c12c410f80320e0c64180a7039a21fc1c087070c6e04d40f940a780320e0c0e68707070222ec2d485a70a92127c2b140198e0e3ffc78b810f0032349c0e68eed0dda0bec17480a7031604b4641813503e633341d94135997a129c2d340a78006021400d80870016020c9a8822706b635ac45240198006005c00d80190112029c09d92b705bd043e7ff86d11fde043c0d581c7026a0d3c9cb8af30476127405c41358356071c3838fef021e04d41d38459190504d60d581791fde043c7ff83a1040e08ec09a84bf246d04d609a81790356071c3838fff1e2e3fbc08783a1040e08ec1ab83190416168428f824f22160b2a127c23b02f23ffc91b420b9ffe05e47f7810f03560e84103823b0a8a48da103c4591d4d06ae3838f171fde0c5c0878fff07520e9437682e9031604dc66680b9093e06aa0c5c34f256e4fe40094179826207342a48da702f1043e0c582c1021d062e77d86d10e0e3c5c001838f022a062c35686ab063240cc6728c3b253e0ada0c5c003022a1c1c78b8efb0da20e3c7aa83510316360415b41eb84be40d46d9405586e2015487591850f2a2fa438d80cb032a0ae4328911a82e3367479481710ce107a66d590d083cb2abc0fe8a6c83ab002c0ea41c193fe28bc82b8a1081ff1abc0f380ff1201063e1578cde82cf1d0c595402d82ce46a401640e18c6e03820abcec9016e3ed20a9c1fd1db905263838eb8823f334c083c5bd0c82038207ccbd102ae03e40a4815317a503e60ab83591799036e7c0840f260e304a064c40f081a029476a40a181723a9c0d2939680eb319c629402da59a2dd2014c31315d20fbc56d4017805a036c00b841306721c1c05083991dc20324014807100ea4f0c12681150132319446a822312e634e48058dd10cde189c0f2402999860cdc12b825517da3edc66c8e910eba1c940148299184d03261cc80c880c74a64031401781b600b417e906b020e09dc0c783250d66157c4bc8cbf0dae0454408811f0de6235411190e121ce34d41b685711f720d3c69280f90bd215a400b89c925ee27ca0c7c7070c7610ac17d844b04ad041e835855f12f204545828c6081b700b406d824927860c5206dc02d062a2b8c835838b038103261c5906b02aa15741d18e45040d00b608a80c9062a0ce40168381070601d405c80db049a0bec177836d20d63b7c1d681e918ca34cc14e897303ea10e40f58d6a81b70db483583ad18ca1e54323923303ea0ff49d140c986721c1c8358f1701b63192016c3150672041c127838304ea320c1cd839f05f20bec17782d5070212e41b6906b005a319481788d512e607d48f0918504162742016c47f08262c146268bcf18be310c17e802d25f2254c18886cf241100b607c834b0276208c6209303189601f40c78c51005a0ad40644275820e095a127c70720d60e3c1a78f1701f2093c13a82e701b72c14817897303d2461406d89c885cf0cdc6268c5718821d84628424f8e0e3c5c1a782e7049d041e19c8315022a041a08fcc61023e37bc49f4311960a267c4ae8999128a261426b83070d4236ca083c107047e41ac1d68ff906da31940fac2230f29041e3838f17020e07d41dd4107847e14bc1dd86b30dae206438e810705aa0bec63288d504461a02083cfff04760b9c05c87071e2e0a7408389c914660c444d843bba0d60eb65828c6485fb1a9417e42b7866e345466c8c65056e324218ac3ad20d616da127c24f02760a6e00f800d044d09de83592d08447235432886f280db08649e1864305de088c5968315049e0bd40364223a20e08dc11d82770b7a15dc1118f9680df01bc14d43158da20c521d9c49f0b4d0b1635b85370dae20443e888190fd20fbc87086510a0a0b142f94389a07202e2178c31b05e101b6036838887634604983923b08e90e2e871838a875b41ac2af438b897e504432083e11949097678f91a704ba0eb4748435587160d521d1cff9069909769dc91a704ba0dfa1ccc6cf209608fc2dd8fa8872f004c8df80f2869b44241a6438b86c6472a1c4d21700490e1e31d916f210a4594947890103510d8e10f8362869b18ec8b782fb0e0a45a47b3849b069a19e481e929504760bac086923686c708fc6a088b7258e44821aac2fb0e0a10ac8b48f670936485c10f86d1224222dc8b28135252a0d4a1a6c5bd15e90cee6f288130fe21e648d0864b0ae2186219ac5bb242e4ae2198c3ab004a44841f39006864b1b3c2dd9195047e2c74252833105d2320c33a8325231e06a2198c23f0b761b3c8ca8cef163a129482f9121077606a42ee877f18750cbe2de8d12865b1b2c37086e9203a41bc2dd823f209233bc1dd9120865701040b48e7c86530f7c1f388b6858b0db41624281981a20141408c4e864b0e0c09b834e862f18cc17d82e70e0e3ffc66b8e608627470c56941ed8c660bec38286d10e86149c7a984cf0cca335c1c181370bea4e5c1a78313260607b218ac31b25890c4e09b81a7272e3d5a128c6330172335c24a81f283671ba437683ae81cb0c640d940939d3a47fa035c06b01260392083c7071e2e3ffc00181010172320c11d8107003e00341138250820315ec22b8100853b18dc0528459096a1d020edc319046e079c7e8829c82bb08fc0ed80f902ba1b2c17ec6a90d5a3ea20edc23f22a20d3c20f81db0ea5043e0e680030256043a160c23f229e)) (q (ReplayFast.packedGroup 6 0xd476d8a451cd2204c3f88799001226cc31e879513ea1b7c30c9367139502b65188059006a3b6c5228cf50c8e22cc07640099462016401a8edb148a39a4004881103c235dc4fa86df140e11dc46d4009815a28f452085af00b200d476d8a450c7a429c0fb80e70012025c87940e7815a28f45188059006a3b6c52286b31f5a0f3c73488111aee20643f488130fe216bc0738a3f1e3e196407d822911f6185a073c01f0b5e18f4120811b04b63c4c30b844f0c8e11d494e84c1096e13740774009946200d4441800900b23b6c5228e69102235dc40987f10f321acc31e84e301f628fc0738ced0dde1c1450381130ae21b7c37b4113946215a4987817d066627d49528307139503ee53f8d3a81cf28c401a888300121b3c27240ad9462016401a8edb148a220c73488111aee035c52080ad147e358c2dd921704220f9c2718c8881af0a4c2de937f04d63d241f384e2815b016401a8edb148a3fec382865901d900d652180ad148a039c51f8651232603ec51e80d7006903ee07d89b30c8a039c51f8a43015a291435a86d910321c748c884ab00b228c43938271079e371c52040fb815a29140738a3f0d6a1b644088d77148642c4873819f0ca2206438e87e910261fc419b91d7140e09740018a411396004c07ad1851479039e07a80ad148a290c02c8003139603ec51e91851366191407384df148103ee320936b21c641bc1b1833481eb03d49b590e3064903d600189cb015a291451e9185230626cc0fb82ef20bd039e32280f481af02b45228a4300b228c416a82db1366047c66982191d12290407d8a3e815b02b451e8a4320d6039c5188fed20d6281c8fa800313961b2c4fa845b060e035c0fb90650f5a28fc16a830f047e4e14288832b02b9035e83586df13ea281c00189cb1462044c3b18ec102fa096c9e58a410c96097c06b89b282271e7c3cc88310f56498c1c98a3f05aa417a06bca311fda1b2c37086e920d6281c02c82a71d12025c16a90590d761af451f8a251fa6462c06b40e794623fb452186ad06060c6c004855713ea1b7c94e8a41089e115c32585af22ce3f8451f825f047e1d4c4d98675042e1cda056ca4326d602b435583291f3102b602c8641065a28fc32886bb22de000c4e58f77140e1b2c4fa86df21ca41640fb82d505b642144d982d91d11016602c80a78006272a02cc0e7147e01644d98027144a1b044fa83070dd600a451e9135148a37c4279872680b30c7402c838f04f20daa02cc0e7147e28c4503836700b226cc4fa8fed015a29148c28e69147a204c00980a70fe2290c9dc8a4081cf1bb40738a0706ce0164081c9f5020628f48358a4522464992081c9b3230a404c52240f59462117c785864701db1b7c3ca40e78dd61bb451880e7136644d411f80270d9e1de407a80ed0312290207ad2d525a63a4c2178fa681db1bac89a8a451cd2039c4d98cd3147a1bac9a38a430dda204c40c871d00bd039e1c7827900060daa02cc365139500fe36386cd0abd00a6321800319a6159410c8ee1210a36c4834803f005244d43378003070a045402c822301ea34f202cc38501ea31aa014c1152622009c91d908504f2173c2af89791aae32e46368059005220e408188d50de639bc01b889f00fe077c845820501ce0edc38a403f84324c446698ee120d2009c91d86431b620f9c1e793210d461aac84282110aca000c37081130a5e051c00082d919b232bc694807f03be00fc50f8a2d07de294201fc0010dba20643f488130b5604bc35b87f10f9a016426b84f5100e00dc076831f007e0fc44e8412f8b5621dc5158a2902d6192435a934a825b0fbc6944113804e3b8469981470a6614f4509410f9dc241a401393210d461b843bc410d80b2020401f410391aa2c143798bcb1cdd03ce3e08e8c816f393442281f70f320a843d58dec814f0d541d14093a05e0334582407389324152035c6a90d56040a022c281008900b66ae84211ac9004e8528e4526a2000c009801722ca0cc49a880030026005c8b286d120d60064007802303b601ac28581ee8027004c31a916e802701cc9a8801920d60d3419286870c6a16f41cb801301e604a40968381016e4a84089909b074a04340c28901025e00b2039c6350b7a4d441c393b705ea0c94079406b804a22dc91e4019800600641b6838300e6029c00b8f8d00d60bec17c8c83012604d2035c10f000601cc0538017022a3e3400c838307020db40358367094202e409980938da2024a035c00300e6029c00b86d100320e0c1c0806b017204ec049c5c3047e024a09dc01906da01cc0538003002e043c7c68135822a04ce63281f5160901ae0018073014e005c08a86d100320e0c1c08707039e22ec2d381330af2076c0c382f100d5043e053801907060e040878367046a128483d410f800601cc0538017022a00641c181ed041a05840c382f10da20e04383825109a2073c09981db00d701ac16540a7a6a2029c09a8fe9021d04d61b3881e821f00641c08637015602240438ed703e5029e041800b010e006c00182ef044e35ac429407380320e0443f81cd00e6022405382fb021e18dc0f9410f815602240438ef6814f02ac044808703664d6c0f94073839a21fc00c838307021c1c053810f036607cc09a85a90b4e1524253858f109e01cc0bf8ed71f6a096209ac1f3093602e403984d106e6) (ReplayFast.packedGroup 6 0x25c208dc1a7023501ce12486ed20de08f4081800300e60e7406c83671c6a4dd43768d9d0126318c60c885708f101ce12582490dda41bc11e83671b0238d49ba86eb0206000c6ce83a5049e024c022847d01ba01cc2d28242849f092c12486ed20de0d9c6c08e350dd6040c0018d9d0e7216a40498045048724cc6304241922a042c4df40998132009c74442358146029426782ff02cd085e32c8a908427000c4e940d584fe089a034c6d5042614c41098009042e16bc73490a71026206438e80d5080a017c03486451511035636a89790a5e44e426285711ce603545f44217842600240dc804f080a192c36a89790f2a47841b682d51dda0352109c5330426289c9298a2a842714bc00483e1282212fc8719181088508467f389d083773a5c0dd420d8d321b620edc1db2161082e19b8ec4840f476418286bf10521e1440384eb1bb507d61bc91b4837706840dd41f3a1c60cd20d8c197260904be0d8812e83db0b4c1ee41e1882614fa092c6c5024903ce35c83750e35035e4ed8a19037a002451080f3005208649be8cd3030a09e473488111aee206438e8a1f142a035c0b083d914261e5492f91930cfe15cc06782b109621f1c3e2871705c20dc446288c30f8103ce73488190e3a061450f831d01e6004c0f0936907b219043ca91930cfe0db416a84ab1dda3a4c00b8161142907860fb926513dd03ce40c871d10261e140c28a1f01e607843a8936881e7061450f8e691026206440887990e3a35dc0f08f0d143e07b43ca813b1a6e0dec4688b4b279e03cc8c841ed943e191c32883d911c2084c5a541e1964229dc16d91d7279e191c8ca8b3081e7033c24280f2837b06f400441db8b5a1944414882b105a1f8c3ef871d0f96202420a867e83b30dd491541998db2204c40c87730e3a01766b6805d23ad03be1bc80ee807307f42d7830704be397c6ee8f650f121e0c01c87770fda1e5c84b92ad0c2e186c76080c1057e12340cc8e3683a30bbc1b38b0b001107068678680835b24e40858a668357000c489419d8aa200220c5cf8d0011062637f8008830f15446ce4185809e00220c0c64509bd05e6066816f803200220a6c64b13a1044e39c8fb30bc9037e14886f307de2472061c0c30bbd03565a3837102dd013e06f8d53098a013c7eb8112809f013c8e584c502f218ec381814d01aa17c495d8098829b013c06f8703098a354c0bc863b239611e424f8e84809f037c6a98571098a3fa40bc863b0e06053423c88d31c960ef4600849f0bb6013c3d3919920e63a1416a82ed191200040e0414d898a18ec38182990d29037e381863b0302167434a80df02f20a2c00182fb029a436a0c0c63b0e0644e42cc8fe91c51037e00180df039a1c0c2f890da81bf1314381931d0302061406f91cb02f20ab40e8418585f6060638193111ece1ce412c417f815202ac33c41798e06209c0ec800305e60bec1b54007800e272206ac0d5256105560aa8c6082d7067c1bf41658c9641420aeca2f07de28820acc6b5030217ba0abc0230022089a07ec1651d563a6407e90ee82770dc43ca4135834a4c7a099c37520b104be28c92f0823b1bf4801411b894e02e2089c63b224a06b437e84a720063a12087c98f1775040e001811481cf117c31b837901ce191c67a862d0ae2096c6f18e75263103d6842845f02ad03be12f864b06ba3f843cf869710623dca076c32f0c8e039a053c30706e21aec32c85b51f823f844148799100e1d8c26a8eb280d716bc85b86991fc10026004805980d628f40668a4500b2191c0768a43014e05644d940a7801201ac51e80cd148a03b4521863d14623dac02c864713c20a3c5038375014e090c5208c1705aa0e4c3d58799271227d2076c0590c8e28c4328864b147e14845204059801201ac51e80cd148a016450389e101da290441a89b313ea1afc1bc8b7a80b301ac51e80ed148216bc00489e121e220a441580a70f3226cc0778369004e272c4fa8a25060a1fac952817d00b103be00489e121e2029c4d986bf00d628f40768a4106ea42dc12d80031396377c82c81f705aa3a22076c0091462278407389f4814f20a43c2806b147a00244f09129014d039e35f83790dea20a43cc93190a06395a035c00913c21afc518806b01ce291441a89b313ea0de407686f510521e6498c8e572712096c0be93cb148103b60358a310c8e0cbc520864b22d2290a073c00913c2435c0738a4301da191c3ca40eda2d201aa073c00913c21afc51890b51bc63dcc37a857108d62902035c00913c228c4503806b148a00042de819d13e901ae503806b0dd6000c087836a80d700244f0800313960dd432086bf14623fb476d8a43006a039c51f80050ca220a44158ddf20b21e143c981f705aa0b6c6ed8f47210a177c4d98105023a19bc0358e891cba34f2073c64100122784669906f136607dc056c2db1d61016600489e10d8a28c426a869b09b2136c79f856d1482113c30a87f30fee1e1c3c987b10f3e00244f0830506ce281c4fa836f224e4fa46ed8f0d06820e540ff81fb238a09ca01ad2172242227a004c0091366016401a8edb148a18f473486b3102235dc05685710dee1b7c9b3870513963fec07a40ad815a29040738659147e016401a8edb148a00244d989f504be03b450390eb014d03b600480350c7a4d9c08189ca81cf02b45208a3100b2)))) (q (q (q (ReplayFast.packedGroup 6 0x2aa09ad12126d1021e873819f279e464415882dd090a021c1bf412d8d7619442d687e50fd23dec0c785ee814b19442d683371cd2056487393cf22b61e5440c818f0fd21c7472888092322120c06780a4811f080c00440878f42021a045c1f7025a1dd43ff805d026a096c142828905ae0b7404781f7025a20ac35986d910261e1419083270d3a0c24018808a811f004c0fb812d0ffe19fc3239195025a1ffc35986d910261e1472f91911649022e00986b30db220643f4808b0c6a0cdc255867d011e1cbc3958e51045e17bc82d919511b230e407e925e826b33640fb812d0eea1ffc02e88e10c8e1a0416b861103ee04b441583370d661b6440987851cbe0c8418482670eda1e8c61c816b24bd04b63c38815041a0c8202ac379157500ce0198054824300cc1bb411b80661c32087c033153503f601987c081e300cc70640d980661f6206ac033057503060198486815700cc64540a980663f32052c0331c91026e019870e812700cc38540898066026a043c0330e7502160198710810300cc118407f80661dea03ecc3f02e624a203dc57902e901c60db84ab23dd018e9fa800880c31afc84e4039806600e202dc6b90db100ce0198813000621643cc8f0d10c9010e8e480088083496c00440339cd200cc42f81bd114100ce0018859006621b4020885100f601fc021805b1d6a449a02dc2db113207f40c2888880870104428800310b20c14450808100f601fc14181f703fa22248428895050e1dc43ee861b0b5616d42ef888f0dd2400a020c87b006621b443280410c72010c004807d00fe3d6c3cf883124c6223c2e188a11f1a488c43a86bd06c2191c0f486288097012400440439132012444040418082010a022d0fd0011010e03e808100fe219444a8899008618fc3ce87ed1e361874444888f20de4c8c0fb8ddd10b101060208894808700cc03e807f10ca3d6c4364041810201fc79b87f70f3e01f40208f5b10c9010645080331182235c7868215115d00ce00488a11b3a154400a88591b3a155441b810b10ca3cf4786402f80062ae200dc2fb0036002400c84c5269218cc382869101e20e942d38e09109d006e0a18527008a00bc02180330036002c9a4822703f100ce0a18045005e010c2938033008207e2021cd2d0e72358a020c041047e1b3c0ab822701aa22dc2e3915120c21aba019c045005e0bec382814300661a343478c3b0096498421b92028067011417d802f0e0a050c334804b0d2a03740198ff9246d00ce01781430a4e018c17d838f008609242209043006500be022808505f61c140a1825904ae4e1411c823d2692012c7a986950cce17fc2fc8f9b00c245541d28c7710ae068c017814f24ce202a017c1a30342071c17d81430ac2157402d843b09ee413c7ba90d91ac6024c5e78c5b18a631640178c5c80c3050c7478e531e52016c61f404b83661ca461d404585f6021c12b867105d601841a38143008a08dc12c8527010a1c1403891690d1a1a3c02581b31296053a038c0870ce20bec17587050cf2126c87440618a4e0bec8aa83a500e20aac60b82ad1889011633882eb0a4e0bec382823500c245540388045055a305a030c0890e0a08d433882eb0a4e0bec0d280611ea605fc131406184ae0d0c1a481a5046e0bac12c863b02ae089c80a80610016028495490af2299021e7fc808681130bec79483a50556305c25d9294810f0bec3828143010e3ecc05180a501ba059a043c1432086149c03182fb071e00ce6788c2719b212243be872d006632ba042c2fb028645048098de90a4e1b243388085236e021c0448123190902260a1904300c602248058a8e8113284c0a191b720860324031808914f2085c1bc80a91a5630f468640a9914e19ec1f68cf1184e336464281210f690226821900a810f410c06480630112021c8058a6e8113410c8058a70810f410c031900b025a29b2042d013228219c49a48d9d05f61c1411a84410d2a457c0d98c3b07aa32aa031cc7f00c501e60438089015202ac9b9407381120992038c083010e02141ad900b114901161d281d30712005a021c24b0e0a011403882ab0d1e1d0c1d381a505a20364124804306fa0d1c039884f01721294295801680e7417c0bf407180e2011438283a7026a01cc26581d480e7036416781a520f604d2038c0450492010c1be8c1705a2126c03980d900e20282039c07110ae31145b3801680e3045441c8c64808b1c141248043071e48741d782ab182e126c1b381f91b4e360471a92950c2233c461387f919b1010e0228103000609246ce8043239e01ca021c0710496011411e804300121c1c0e3838d074d01c62048045047a010c081824b000609246ce83a503660ebc837870701260e349608154808b011408180031b3a01ca022d16d1ade010c081824b000609246ce93d3048a0e9c8aa80a305a21c1c47c804500f24f0c6ce8071019a2624699407194a601c40d6824280e332b408786511962336c13d8cf2808b01c40f740438206000c1248d9d0dda0114060824501fa010c2f2807281fb028c1248079278601ca060c6ed0206000c6ce81e300e7024c632404582060d9c6c0824b0006092411e80730c021bb483783671c6a36741c78093181a011407e83a51896314c6288c6103be03043b381e11266184479782a303d903f61b393751b3a036408d80fd0a56) (ReplayFast.packedGroup 6 0x13c51c80551cd220446bb89f324c602f2045c009009e28e4078808b2109004e0098a050012055402789df147203cc1ba82db27fa26c405eccd3146901c640e87b110261e649488e77017a49c2031c0031392018c359884d13e5018e0388a3b00c6001400480130006272450289b101b628e402791311bce28cc4ef80e31445036e03180050012488c51a86bb0026281432882db0266277c365922080e3018c00280091476488c2a8801318f228e45028a350d7619444f98371244e01c49fb406380c6000c4e48a3b0d66150c36d88130f9a036c08590cb1be607dc34f84f507ae4da451940db946a018c51d80090d66000c2a186db10321c744e4810b219637c40fb869f0e3e0f3c1eb8a33009e19048038a390a9628da031c0091f1a018c511853900260024209814301ee036c51a83ef1a4903de6cd80638012151c51180f10216015443c81bd00c6277a02ac0131409010e0ed80548027002407b80fd0dda004c07880ef008628ec73488111aee206438e88130fe21e14359838f232e47843258f73238215c4067819f095612145fd8741089e3cdc30a88a90d3a383c19040fd80261c1c0218a3b208a03de07b804f147103de077804302d628ea009c013003228da077ceaf001101267568008808741ac009c013009228ea009c01300860552009c1550d66004c00189b11392277c18290950f3620ac4f980ef263207d412d864711c228da009c049147605540248013175e013c5d34013947203dc027801313c103de001804915be2b840668add0006013c4e54049809236740048547144501266ce80090aaa03c44ef891f23ee0c143c1878f009227ca078c0031391011e31d93c3098241b487183e10b7a011c23e40ab866e03345048337019a1ae407880030db2204440e8d7701562732078c00906ea4ff435c8be91e4615c40db8d53066e033452540378d661e546f792650e36195c01b827b1019031606280f081af154c00440ad971e2eca047c65114a902162a4800880931af41bc8dd6800b00140248a1a80c70dd418283230f0a1eac0318394800b023c00240178006005a031c3750f221eac4148dc11fca04941c9909921e20af40658573023501260568049000a035c4f78085030a2864031891b02e216b41bc83050d76500c09187910e4223d43c28799279a20c42ba91271d82136c7e081fb057219649c7408581ae27bc1bc830500921aec50f8651007a0184414882b0f0a1e643f88793224e36cc7608341067a0cfc01b80eb03be08b40cb81b1271e1d1c2da83e5010a0ee49e640d781ae03f44ed40d78312001202ac5ad0ca23f043c587af27ee20ac41680cb025a1f7c3b288090f924d12024c0f700aa287c024800501ae2f1c0fe8303060e2bac365815e81ef000c0248aaf037a001202ac049000a000c8a08aaf00aa0c1c5754055800a45040018279030a28640f28aaf0b5a1aec08b8320809303dc0248a190b5a000c35d800502a6287c32891dd1586015455d84971f820c34509882909ae201a0a9c5ad00061aec00280631236006c5619129060a045e3c487830e321f94274815281ef0dd41c7820a80931aec0c28a1f0ca207640c28a1f000603dc3908831007a2aec0c28a1f01ee1c84418803d00922c8207bc005015a012407b891b022e05c60c58a12822f0c1419b851d1fc903de031800480930c140028185143e012480086a30bbe07dc19087831aee00f44f740ad80062712024c0050092287c3768eda8093000c08b80ad01ee02b45578049015a2b0c8a982db0c8a297a07bc63713a102b607b80490dd202b40b880fd15f505c602480ad0c7a287c31b8b4d0c9616bc3228a81060a1afc89487890f061fb46bb87190c2a475426a844f0ae2159c5a440ad800a1bb40568edb143d02b632280ad0c6e2a342d78117040e29b208bc6e901f902b637481fd05b602b43d68aeb01fb44d400240e383fa203a024c64501c6001400a86ed009213f44e840498dda0124002901301c6190450c84fd161a2a348ee8b8281ef190450c40e380921bb40718a1f002a0014809801b02e2246a071c67b0c22001480983d907e5016e0678260809341ac002c003138a28840028009009228648c28e6910321c7440989ad143a191402f90fd143d01265108005001228740278e6910321c7450f91e10c961e5492f82b123821214067887101fa3a32009d2a31c8500160048a21000a486c00c8a21000a004c90d8003143e286402489c5140227bc05290eb0276088450d40499442001450c8003135a46144e24013800a28840098009135a012450a40139cd2204c0018633143209e40049145159e131422f83ab022d001600283370b9e035c0c28a1f000a000c02d80131585016e55d8a211cd220446bb813b24c6191c8ca8ad0800b0614510800300b6276c35c8a1f0db2204c408881d0f3235dc07b80050155016e510800300b6204c40887851aee00244ed80e30c6a16f40ba906f01c228520bac1f722062712071c52f0b7a18d4061817f1ec2344c9bf8175168e038c9ed820f26d105fe2778ace80b7288402d89da82eb4d442718f4881ef2aec07b81f482d7000c0b3c9b113924614519401da6ba00720b1c5a12166169a0a5c7450295055e776801682ab0334519414f8d82058a055d0f12132124c1ba83050f621e343908393072a449c6e080cb032a)) (q (ReplayFast.packedGroup 6 0x39403b800905c612fc2a984791f7a01ca02fc0a50172002425f8e6910261e1402583230d3a36cc00787e30ba60f3c71f8e6910321c74409800f0c8a27cc22f89fb00be27f2052c00f0c8a173c05c8009003a0b8c025831d019a39a44088d7710321c7440988d5014a017c35986f31cde022c10e8eaf09aa430c8c1831f01ca1c64271821b13e502e60048c79001d022e25f827c80a309ac9d9404b800639a4409804b13a2003c40c871d0c8a011402f89d2808b0114007404b801e0144025801280a3000c42d800313a60144066800f01ca39a44088d77011602e400689c908be138c2b3821d0ae2270405288db159502e6734808b10321c743228025012e272422f855708f21aa425592e51a25022e22d89c880b70034322845f09c6018c02680950529014600180cd0182033400780031cd2206402889d306ce0602028c3670c8a0bbc15280030e0a455400d8383070206ac88881c9227a191c66b890513a1003e00480511772003a028c0bd1cd2204c3c287e30006014402d902309e6299202dc0bd001e01440668aa700322a62028c0bd01b6014402d8a7c80a302f40668e6910321c7406d805101721a0c16a867f10261f8c7f38aa303ee417a028c00f017a033473488130fc60e3c2e785e71ef6014404540b981c6016e02d80cd1cd2204c3c28e5f03fe02f46d980db0f321f8c40883370b9e1acc05c80e901aa022a074c6b31cd2204c3f888110b5e192c90992f7247215c426a844f0ace004a071c0db001e02f473488130fe21f8c1c78a7d1fce231c9c091e081ab08fc661809f1e3a3b0407580d481b705e4007405b801e033400180bd014a298c11f8cc314ba016c060c16f13a1016e0668e6910321c7440987f1066e0e3c8e088c700b6478205ec00f019a39a44098009228a02f4060800300320532060ce691026451410940bd9cd2204c8a28213001e000c0668e6910321c74340867f019e204c8a280090fe21f8c1c7801913a2084474d9314817316c41da92f6801f0024001836b019a39a440987850fc6173c05c81f7018207f400992e701b6117c05e83cf0ba616ac34e937f01c20b7c19186cf001e07c4766820112e5036e001836b018202e40fe92e7018f26ac4d489b91376192c09d40c1817207dc001836b019a39a440c871d10261f8c2e780c72046174c4e885ab1bf603044e9816708be344c9bf80e105be191c6c086cf001e07c43408ecd05aa094c88b40c78172000c1b58e6910261fc42e783cf0ba203044e892e700f503061b58167017b18dc1808dc70d52362479840b9800639a440987850fc63f9c2ea85d90b561a741e7832113a20c04009407f856601fa037c12b005f02f400481cd0586000c0e581c50a9239a4409878502621b440378af31612128c2b880c106a649dc181823b228602e48cd83f700160414191802e8183152409881cd038a01bc8498b08817b00240e680cd015606dc57f8af1059102ee4de87a914ad023e8f4800880bb042c4e04039807207aa028c5b51cd2206438e8337179619249ca805103be0564067805c81172a8455380a5153901761308768805f39a44088d77116e22c446d88ac800f001429e807503ee001c35986dd10261e1472f9163122d001e00a8075000600bc02e8009000e052202ec0710006274c4e889c1090226fa017c075002a08640174053821603a4865402f817601d40fb80710006022c05d8015000201d40fb800300a61acc02e802f15590176865910302162522029c6b300e202ec36e88130ee6206438e800100ea07dc00a805d011e000c5f680530182374c1ba933b247e3bcc05e40c194b6478c49640bd99e206a436e88130ee6206438e805d27ce0e443ca864701823ccc2348d2e81771b54038800100ea07dc00a8005018e05040f086b30331023e03a81f700e2000c002824d04923ecc9a68cc30176037491f80570a7a022c6788d2f193e345425681930722043c3a6408b93a61acc88190cb0216253a040c21900eb0054842801526d21acc002853d0dae20446bb807100ea279c527808f03ea27ea03ac00300e200549b480050a7a020435986d7102235dc40c871d10261fc433780010c96004c33f84fb09560b540048707002a4da400186d5217646841b685711dda058c08a84dd00ea03ec379408193a629544f492a714a101ee4e989a51382097c98b4071830a0052017c01301da00ba00ac0cd002a0014000853d15e2209470285710c8e33d40094015800a0054038807b019a14f46f288130f0a40bc6ed89e280f705540668081001201ec0dc4081811602040668dff13ed0206038808b0d72055406680ef0ae202f488186db1032204438e878f1496002438381cd00f6169c51384ab0aea15cc8c8816509f219fc15986470de233d48d78a9d03ba0b7404040bd8116055407780cd13ee32cc32381af0011022e06689e280e3005406689cc80c715f40c1820880ab397c1838070806f0dc401b90ea80670b6c3d64013802628ec00493f500c6247a009c063123e02f43088013011628cc0789185136201540198a39014a28d411f8cc30fde43ac4f94033801221e407886b3036a28d401989f2817b00240458a331cd2204c07891851362191440c871d0fc61acc51b8fad204a017c1e78005038628e2045c01300aa00240278a39011628dc325813b13e5022e04589b10012) (ReplayFast.packedGroup 6 0x3fc2b34001800202ea024c0011499011e000807c808b00044944041800226f201dc00102b900de0008a52805f000451d402980022c12013c001028d00960008bc28047000444e401580022962009c0011421004600089fe801f00044ea400d800228ba005c00113d5001e52b80018016004477080050002150c73488190fd2204c3e68785030a334c13c8007001e042c0298013023e0c8c543869f061613d401d83d1040a1d5404980a911263c7c4454001801600447708e69102235dc40c871d000a061466986430002001c024891f023e14f44918925001a029c48b4011808a000600586d500023b8410c802900e206149be801100da1c2408893208023002c0008ee11cd220446bb88190e3a001c002853d00e200a40c28cd30c860124009811f001a00445148a2b014e27c2008c0130a7a135c3378009001609e403b82c5149e42ec32591e1238234d416a81bf002900360058279141a21a40908a0e800300040068041001500360008611000e003c006867b1cd2282401789f6801b00043088007001e292c504803713ed000600680010022011c011800500de0292011c00f0a7a292c504917f13ed004633d800f110a282473f8010802b167c62a40118d66002c13c879517d23c8c38d8493032a0092006c1d1001700240098e6910261e1400a800b0c6a16f40618007001a15c4011801100aa07dc03240238046008405740118016005402786350b7a030c9a888bf03e60382006c015001616f41af925e80170054003800b00aa07dc9328e4313ad002e00a804f066e002c00689fb13fa0e3c73488111aee206438e86b323c2484c7b991c1056212140cf837f019e1e8c4318088801b39a44098785002a013c0038e5f1b6607dc9e19369000a14f4275801300ee05840068a4f058a28aa006c3070e460cec4db400b802a013c00380c70026017c005800d0022087c09a93c302c20014034802680bf00540278007018e017c002853d00ce4da4013c077004e01d419d8a0c80cf00540278e691026031c3c2800703ee083c9328067064201e401383031f0d017e00a93c300be0e2a03cce6910321c7426e84e303e6224443788531672226a03bce69102235dc40c87e910261fc45288a5508a603ec26e8a2c804f01d45058869004d01d673488190e3a2ce416d91e1149d015e2b4801280ab4f0c03a402f90261e1402a401580120054003800f1bde27da00ac02f008a001c00781051bca26d440987850fe2005403b8a09039a1c1c00c89f71492397c12f81f72366015c52381f9149501de0078007005e26d47f589f6802b003c4f18015015601ce03b855325b900be00480450a7a0014039800f25da02ac01789e300ee14bc001812b029609bc034402f808a14cc007802f144d01ce29e8005008a01cc03b852f001e1b54056802f02f501ce29e8005008a4bb4055853d000a14cc0078a272336278a022c007001e24843598ff4800f000c00789cd0006001c6698185008a16f407089c8808b000c003818513a6086473488190e3a00a43758cd30c8627440e082d50542096c5e589ce800f000c02289d1000e39a44088d7710321c743f488130fe20cdc35989c9134a002402789d30c9647849098f732382475c16a82d705ba15c40cf836d090a401412e807309ee215406c4073800607cc0ab8aca808b001c00185bd139200247b0832f26fe013c14e81f327b5001e00385bd000627241978e4526fe0b347da8074800f000c4e880011cd2204c3f88009008a1c1c4e9805700f607342d58cd1000d01c6770808080cf397c4fe4065a24e397c4eb405f89ba1b440f385790a8a024426e8d0280af39a44088d7710321c748cb80d32381012e2bc92ab0a8a168c7a781ba808f003c5244045808e01c2013ce6910321c7419b808727f90096065807e801f003c73488130fc600948128004801f012c066918303f607fc73488130fc6009400283d30026009c18e87990f0a0cdc0078279008a36cc0048e6f033628ac02f8a4f047e330c02b8233013e1d7c78e80eb0135017e0258e69102216b40a7404593f6009e025815b004e050c02284ab004a00140258e6910321efc4098785001e09e429e83d7107e10a4216801303fe07ec032845f00be043418581090645017e68d847318410116012800f0b9e004c322845b08be091a013c0250b9e009c009845b04d9009e00780450c8a01e400484c7004a033436a80e500be019c13488bb00e6191401381370b020aa40468a931b3e025c3dc834480e71b5401283c480cf00140b6829f012e410c04c847312f2157c278405f801e191425a82e500be0a349b9845f0025017e0078645096a362400782e501ca191403c801308be016c67a8f310ad63f0c6c586ad22650096734881300960094082860d03ee017c0078645018201cc0338079052e117c02884e32649019e03980cd004a017c03b85cf00960c74007806f0286104c13c806900120b8c2a9922d02324284033846f24dd01ce73488130096009408287851b6627ca012c05f017a033402f80730106003c04a80b9012e191407280a1004a022c00440a180ee04a40b981770aa6427c0eb8d8f0142130a060c2f3201902f697680088173017c066919b014b01a400485531a6501ce039805f019a173c037807700be050c209800f04f201a406b806680e7017c066800f0c8a))) (q (q (ReplayFast.packedGroup 5 0xbe2a88000805b155400040298dfe0002013c6c90001009636380008047001c501401d8dc2000200dc19d000100660038384802f06f400040119f1a0002003c009000200440034015803e0a6c1154005a4764c1c68580051a1d001e00180070027045463240079772000c00381cd0052005c1208013001f0de400740138006001c0e6802920261bcc00988d504461aec00b8241039e1bd4416871d0d020b543f08229246d001e0018001202636742a380110de6005c120800f002a0de44898007194e00f441587932806271a00ac0010022005c00a8d5300060904809822320020184352817d00ad005e0018011107236742a38016802b0c1c0008d9d0a8e004c80985710006004429786f30d76042c06f891d0a02135c3e987d5100e20bc2d690d5205e013c46a4013800604140c38073005100462aa8d9c801f017448b400d8abe1bfc2af803f0dc10016211800480170fbc00240078006006a000c009005e00047578019002a008c0248013001a001c00880e706e2002c0218036801700bc0068007000219140048023003a0044073800b1d5e004c007830700a2117c2908f03024e191c12d805b24d24a742b886ad016244ca006c023001a0042011c019002a00046698024801b00040138019002a192c0248009005e3abc009837100d6096c322800f044a1af400693ef016d006600490fd0003000c0048001002a18f47a68bb906d500060078001009201040fe802f0012008c003801101ce002c00c80330025008e3258001009216bc020800f004600e4008400f8006003a000c009005e013c00a80250c8241bc2dd80551f3200b48719217257248a401a844f000200441bc800a8003001c00090b8806b00bc3208009009e0054012916f0b76030c01d906f00aa014c8d186a525a600d40318f99005a438c90b92b90006012c2b39325008e028c11e92030e8246ac6c485970b321644163836b1dda011490380f8808f0a54026887301a2011a02ac04f01e9014e05a810080973bec7c2856d025e15aa01dc5bb21c619046698f9920de485c8b7802d1b560bdc97a8ec3013a1e02016c57900a50096004802f0c8219ec01b802d0096009408380070cde00ec02a83b11ab901562da8efb089e1aec8b983e4807700dc2da8005005e00241f5803b25563bec2bc84dd23f21524292844f120612ac20d841d0b463c1c603403b807600da012c647065e0092025c08f005b00240178641005a0f8425f899100964f0c10c838a805b00bc320867b000a485c02a8293259600943378d21005a0374089405580aa176c070802507e5015684280250cde040c63780030051014e26e8f750d9a) (ReplayFast.packedGroup 3 0xbc00580230062037c5f38d0d005638240038e4f192d00c60018033005a04544a981391c12001a011c00b007a00ec0198011005a00bc0018c7d18f6037c704800712a5002e019802d000600f4120803b002200bc0188cc30046002c6424023806600b4017802318f900c682180031ade09241258c11053e25ca011d0431a1a307c7048031000e325c0a28191017d002e37980df001617ac0a29225004500f60018033005a004a01dc003006600b408a8c65001f003c120400d80660044016802f001900e60088008806700cc004402980520022003c0071de1000608e8000806f37a40004035800e29aa019cdb70001)) (q (ReplayFast.packedGroup 2 0x63405a80b31d32423c869800d003a009412286770822330c47e80351a2e2f9462b8d0d192a124415e802b02a20312006c0390066001400d800b82d246da003c003000e003c68a4005800a0022003c00300250016006803b002200cc016802f000e032420783d5000a2f92003c033005a000c01e803b0022) (q (ReplayFast.packedGroup 1 0x6140028033000600dc013800b027e04f400a80b305e62fca003c033001a021400c8006801b00cc0068009805a0022006c029000a04f4010801f027e) (ReplayFast.packedGroup 0 0x17006600040178058800300cc00480070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28825 : (runProg 6 (evenMask 217) (s28825,get4 s28825 0) p28825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h63 h64 h78 h84 h92 h93 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R (R (R (R Z6562 u28 28) u52 52) u92 92) u116 116)
  have u125 := (R (R (R (R Z6564 u28 28) u52 52) u92 92) u116 116)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s28825 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z885 u20 20),(R (R Z4979 u14 14) u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1802,Z6874,Z1802,Z1802⟩,Z2658⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4095 u14 14) u48 48) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z5235,Z1088,Z1088⟩,⟨(R u7 Z1981 7),(R (R Z7253 u28 28) u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z4654 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1232,Z5438,Z1232,Z1232⟩,⟨Z2210,Z7723,Z2210,Z2210⟩,(R u126 Z3303 126)⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z4872,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1584,Z5696,Z1584,Z1584⟩,Z2434,Z3550⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,(R (R Z5000 u14 14) u78 78),Z908,Z908⟩,⟨Z1829,(R (R Z6995 u28 28) u92 92),Z1829,Z1829⟩,Z2751⟩,⟨⟨(R u71 Z320 71),(R (R Z4115 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1124,Z5303,Z1124,Z1124⟩,⟨(R u71 Z2019 71),(R (R Z7452 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z499,(R (R Z4745 u14 14) u78 78),Z499,Z499⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5509 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2235,(R (R Z7747 u28 28) u92 92),Z2235,Z2235⟩,Z3339⟩,⟨⟨(R u71 Z733 71),Z4898,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1646,Z5812,Z1646,Z1646⟩,(R Z2501 u110 110),Z3609⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4002,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,(R (R (R Z5038 u14 14) u48 48) u78 78),Z958,Z958⟩,⟨Z1862,(R (R Z7058 u28 28) u92 92),Z1862,Z1862⟩,(R u126 (R u102 Z2815 102) 126)⟩,⟨⟨(R u7 Z337 7),(R Z4371 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R Z5337 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z2068 102),(R (R Z7594 u28 28) u92 92),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u57 Z3032 57)⟩,⟨⟨Z545,Z4793,Z545,Z545⟩,⟨(R Z1365 u28 28),(R Z5573 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u42 Z2258 42),Z7799,(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3430⟩,⟨⟨(R Z783 u48 48),(R (R (R Z4938 u14 14) u78 78) u93 93),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u65 Z1695 65),Z5857,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2542 121),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4064 u14 14) u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1038,Z5199,Z1038,Z1038⟩,⟨Z1909,(R (R Z7133 u28 28) u92 92),Z1909,Z1909⟩,Z2852⟩,⟨⟨(R u71 Z369 71),(R Z4486 u48 48),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1203 u20 20),(R Z5395 u45 45),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2125 121),(R (R Z7665 u52 52) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R Z3119 u92 92) u116 116) u122 122)⟩,⟨⟨Z574,Z4829,Z574,Z574⟩,⟨(R (R Z1471 u30 30) u61 61),Z5639,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2294 u106 106),(R (R Z7844 u52 52) u116 116),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3501⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4959 u14 14) u48 48) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1750 102),(R (R Z6827 u52 52) u116 116),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R (R Z2610 u116 116) u122 122),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3837,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z890 u20 20),(R (R Z4985 u14 14) u78 78),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1813,(R (R Z6881 u52 52) u116 116),Z1813,Z1813⟩,(R Z2662 u116 116)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4099 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5249,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R (R Z7263 u52 52) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2914⟩,⟨⟨(R u42 Z450 42),Z4683,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u57 Z1244 57),(R Z5446 u45 45),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2217,(R (R Z7732 u52 52) u116 116),Z2217,Z2217⟩,(R Z3315 u127 127)⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4883 u48 48),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5702,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R Z2450 u127 127),Z3568⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R (R Z5024 u14 14) u78 78),Z917,Z917⟩,⟨(R Z1839 u52 52),(R (R Z7000 u28 28) u92 92),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R Z2766 u125 125)⟩,⟨⟨(R u71 Z325 71),(R Z4221 u45 45),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1128,Z5310,Z1128,Z1128⟩,⟨Z2024,Z7518,Z2024,Z2024⟩,(R u121 Z2961 121)⟩,⟨⟨Z522,(R (R Z4749 u14 14) u78 78),Z522,Z522⟩,⟨Z1322,(R Z5518 u93 93),Z1322,Z1322⟩,⟨Z2239,(R (R (R (R Z7752 u28 28) u52 52) u92 92) u116 116),Z2239,Z2239⟩,Z3353⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4923 u14 14) u78 78) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1655 u92 92),(R Z5824 u45 45),(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R Z2506 u110 110),Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4030,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z999 84),(R (R Z5043 u14 14) u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1868 u116 116),Z7084,(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z2826⟩,⟨⟨(R u7 Z341 7),(R (R Z4394 u48 48) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),Z5346,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z2072 102),(R (R Z7625 u52 52) u116 116),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u121 Z3047 121)⟩,⟨⟨Z550,Z4800,Z550,Z550⟩,⟨Z1385,(R Z5590 u45 45),Z1385,Z1385⟩,⟨Z2275,(R (R Z7810 u52 52) u116 116),Z2275,Z2275⟩,Z3446⟩,⟨⟨Z801,(R (R (R Z4944 u14 14) u45 45) u78 78),Z801,Z801⟩,⟨(R u65 Z1703 65),Z6727,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2550 121),Z3696⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4069 u14 14) u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1053,(R Z5208 u93 93),Z1053,Z1053⟩,⟨(R u102 Z1951 102),Z7141,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2858⟩,⟨⟨(R u1 Z389 1),(R Z4590 u45 45),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1213 84),Z5410,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u46 (R u42 Z2141 42) 46),(R (R Z7687 u52 52) u116 116),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,(R u126 Z3201 126)⟩,⟨⟨Z581,Z4836,Z581,Z581⟩,⟨(R u126 Z1544 126),(R Z5673 u48 48),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7851 u52 52) u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3519⟩,⟨⟨(R u65 Z847 65),(R (R Z4963 u14 14) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1762 u106 106),(R (R Z6843 u28 28) u92 92),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2629,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R (R Z4989 u14 14) u78 78),Z897,Z897⟩,⟨Z1817,(R (R Z6957 u52 52) u116 116),Z1817,Z1817⟩,Z2719⟩,⟨⟨(R Z270 u38 38),(R (R Z4104 u14 14) u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1107,Z5281,Z1107,Z1107⟩,⟨(R u7 Z1996 7),(R (R (R (R Z7360 u28 28) u52 52) u92 92) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2928⟩,⟨⟨(R Z487 u78 78),(R (R Z4734 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u57 Z1251 57),Z5475,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2222,(R (R Z7737 u28 28) u92 92),Z2222,Z2222⟩,Z3321⟩,⟨⟨(R u7 Z710 7),(R Z4887 u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,(R Z5798 u48 48),Z1614,Z1614⟩,Z2485,Z3574⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),(R (R (R (R Z5029 u14 14) u45 45) u48 48) u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1846,Z7027,Z1846,Z1846⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z329 71),Z4264,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),Z5318,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z7530 u28 28) u92 92),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,Z3018⟩,⟨⟨Z529,Z4775,Z529,Z529⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5527 u93 93),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u42 Z2244 42),(R (R Z7763 u28 28) u92 92),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3378⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4929 u14 14) u45 45) u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),(R Z5839 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2515 57),Z3619⟩⟩,⟨⟨⟨Z88,(R (R Z4055 u14 14) u78 78),Z88,Z88⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R Z5048 u14 14) u78 78),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z7108 u28 28) u92 92),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,(R u63 Z2830 63)⟩,⟨⟨(R u71 Z361 71),Z4421,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z5358,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2076,Z7639,Z2076,Z2076⟩,(R u121 Z3060 121)⟩,⟨⟨Z557,Z4811,Z557,Z557⟩,⟨(R Z1389 u92 92),Z5621,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2285,(R (R Z7821 u52 52) u116 116),Z2285,Z2285⟩,Z3471⟩,⟨⟨(R Z805 u78 78),(R (R Z4948 u14 14) u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u42 Z1714 42),Z6744,(R u42 Z1714 42),(R u42 Z1714 42)⟩,Z2570,Z3716⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4073 u14 14) u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1072,Z5217,Z1072,Z1072⟩,⟨(R u102 Z1962 102),(R (R Z7192 u28 28) u92 92),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R Z2873 u127 127)⟩,⟨⟨(R u65 Z415 65),Z4604,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1220 84),(R Z5425 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u42 Z2151 42),(R (R (R (R Z7695 u28 28) u52 52) u92 92) u116 116),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u63 Z3231 63)⟩,⟨⟨Z590,Z4843,Z590,Z590⟩,⟨(R u63 Z1557 63),Z5677,(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2401,Z3527⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4970 u14 14) u78 78) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1782,Z6856,Z1782,Z1782⟩,(R Z2637 u52 52),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z903 84),(R (R Z4996 u14 14) u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1822,(R (R Z6980 u52 52) u116 116),Z1822,Z1822⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R Z294 u78 78),(R (R Z4111 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1114,(R Z5295 u48 48),Z1114,Z1114⟩,⟨(R u71 Z2012 71),(R (R Z7448 u28 28) u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2941 57)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4738 u14 14) u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 Z1276 121),(R Z5490 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2228,(R (R Z7741 u28 28) u92 92),Z2228,Z2228⟩,Z3327⟩,⟨⟨(R u7 Z719 7),Z4892,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5803,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2489,Z3591⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3976 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z947 84),(R (R (R Z5033 u14 14) u45 45) u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1853,Z7038,Z1853,Z1853⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 Z333 71),(R Z4342 u48 48),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),(R Z5327 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2061,(R (R Z7562 u52 52) u116 116),Z2061,Z2061⟩,(R u57 Z3022 57)⟩,⟨⟨Z540,Z4782,Z540,Z540⟩,⟨Z1355,(R (R Z5566 u48 48) u93 93),Z1355,Z1355⟩,⟨Z2251,(R (R (R (R Z7768 u28 28) u52 52) u92 92) u116 116),Z2251,Z2251⟩,Z3386⟩,⟨⟨Z764,(R (R Z4933 u14 14) u78 78),Z764,Z764⟩,⟨(R u1 Z1677 1),(R Z5847 u48 48),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u57 Z2525 57),Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4059 u14 14) u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R Z5054 u14 14) u78 78),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u102 Z1900 102),(R (R Z7129 u28 28) u92 92),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u63 Z2836 63)⟩,⟨⟨(R u71 Z365 71),Z4449,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1191,Z5387,Z1191,Z1191⟩,⟨(R u57 Z2097 57),(R (R (R (R Z7650 u28 28) u52 52) u92 92) u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z569 u28 28),(R Z4820 u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1393,(R Z5629 u45 45),Z1393,Z1393⟩,⟨(R Z2289 u106 106),(R (R Z7830 u52 52) u116 116),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3491⟩,⟨⟨Z809,(R (R Z4953 u14 14) u78 78),Z809,Z809⟩,⟨(R u42 Z1732 42),Z6761,(R u42 Z1732 42),(R u42 Z1732 42)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3754⟩⟩,⟨⟨⟨Z189,(R (R (R Z4089 u14 14) u45 45) u78 78),Z189,Z189⟩,⟨Z1076,(R Z5226 u93 93),Z1076,Z1076⟩,⟨(R (R u102 Z1974 102) u110 110),Z7244,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R Z2877 u127 127)⟩,⟨⟨(R u65 Z424 65),(R Z4638 u45 45),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1225 84),(R Z5429 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2196,Z7714,Z2196,Z2196⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z597 u92 92),Z4847,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u63 Z1566 63),(R Z5689 u48 48),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2428,Z3534⟩,⟨⟨Z871,(R (R (R Z4974 u14 14) u78 78) u93 93),Z871,Z871⟩,⟨Z1794,Z6864,Z1794,Z1794⟩,Z2652,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z886 u20 20),(R (R Z4982 u14 14) u78 78),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1803,(R (R Z6876 u52 52) u116 116),Z1803,Z1803⟩,Z2659⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4096 u14 14) u48 48) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1097 u30 30),Z5241,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1984 7),(R (R Z7254 u28 28) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z436,(R Z4662 u48 48),Z436,Z436⟩,⟨Z1235,Z5439,Z1235,Z1235⟩,⟨Z2212,(R (R Z7725 u52 52) u116 116),Z2212,Z2212⟩,(R u126 Z3304 126)⟩,⟨⟨Z638,Z4873,Z638,Z638⟩,⟨Z1585,Z5698,Z1585,Z1585⟩,Z2438,Z3563⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z909,(R (R (R Z5021 u14 14) u45 45) u78 78),Z909,Z909⟩,⟨Z1831,(R (R Z6997 u28 28) u92 92),Z1831,Z1831⟩,Z2757⟩,⟨⟨(R u71 Z321 71),(R (R Z4116 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1125,Z5304,Z1125,Z1125⟩,⟨(R u71 Z2021 71),(R (R Z7484 u52 52) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2955 121)⟩,⟨⟨Z503,(R (R Z4746 u14 14) u78 78),Z503,Z503⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5515 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2236,(R (R Z7749 u28 28) u92 92),Z2236,Z2236⟩,Z3341⟩,⟨⟨(R u71 Z736 71),Z4899,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1652,(R (R Z5818 u45 45) u48 48),Z1652,Z1652⟩,(R Z2502 u110 110),Z3610⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4014,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z961,(R (R (R Z5039 u14 14) u48 48) u78 78),Z961,Z961⟩,⟨(R Z1865 u116 116),(R (R Z7072 u28 28) u92 92),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z338 7),(R Z4373 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),Z5340,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z2069 102),(R (R (R (R Z7595 u28 28) u52 52) u92 92) u116 116),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u57 Z3033 57)⟩,⟨⟨Z546,Z4796,Z546,Z546⟩,⟨Z1378,(R Z5577 u93 93),Z1378,Z1378⟩,⟨Z2262,(R (R Z7801 u52 52) u116 116),Z2262,Z2262⟩,Z3437⟩,⟨⟨Z790,(R (R Z4939 u14 14) u78 78),Z790,Z790⟩,⟨(R u65 Z1698 65),Z5864,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2544 121),Z3670⟩⟩,⟨⟨⟨Z141,(R (R (R Z4065 u14 14) u78 78) u93 93),Z141,Z141⟩,⟨Z1044,Z5203,Z1044,Z1044⟩,⟨Z1911,(R (R Z7134 u28 28) u92 92),Z1911,Z1911⟩,Z2854⟩,⟨⟨(R u71 Z370 71),Z4492,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1205 u20 20),(R Z5397 u48 48),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2126 121),(R (R Z7671 u52 52) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3120 u92 92) u122 122)⟩,⟨⟨Z576,Z4832,Z576,Z576⟩,⟨(R (R Z1472 u30 30) u61 61),Z5640,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2332,(R (R Z7846 u52 52) u116 116),Z2332,Z2332⟩,Z3505⟩,⟨⟨(R u65 Z840 65),(R (R Z4960 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1751 102),Z6835,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R Z2611 u122 122),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3839,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z891 84),(R (R Z4986 u14 14) u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1814,(R (R Z6883 u52 52) u116 116),Z1814,Z1814⟩,(R Z2663 u116 116)⟩,⟨⟨Z247,(R (R Z4101 u14 14) u78 78),Z247,Z247⟩,⟨Z1103,(R Z5251 u48 48),Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R (R Z7276 u52 52) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2925 u116 116)⟩,⟨⟨(R u42 Z456 42),Z4711,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u57 Z1245 57),(R Z5447 u48 48),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2219,(R (R Z7733 u28 28) u92 92),Z2219,Z2219⟩,Z3317⟩,⟨⟨(R Z651 u93 93),(R Z4884 u48 48),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1604 u127 127),Z5703,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R Z2451 u127 127),Z3569⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z932,(R (R Z5025 u14 14) u78 78),Z932,Z932⟩,⟨Z1840,(R (R Z7007 u52 52) u116 116),Z1840,Z1840⟩,(R Z2767 u125 125)⟩,⟨⟨(R u71 Z326 71),Z4248,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,(R Z5313 u93 93),Z1129,Z1129⟩,⟨Z2030,(R (R Z7520 u52 52) u116 116),Z2030,Z2030⟩,(R u121 Z2962 121)⟩,⟨⟨Z523,Z4768,Z523,Z523⟩,⟨Z1331,(R Z5519 u93 93),Z1331,Z1331⟩,⟨Z2240,(R (R Z7753 u28 28) u92 92),Z2240,Z2240⟩,Z3372⟩,⟨⟨(R u71 Z745 71),(R (R Z4924 u14 14) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1656,(R Z5828 u45 45),Z1656,Z1656⟩,Z2507,Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4036,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1002 84),(R (R Z5044 u14 14) u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1869 u116 116),(R (R Z7085 u28 28) u92 92),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u63 Z2827 63)⟩,⟨⟨(R u7 Z342 7),(R Z4407 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z5347,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2073,(R (R Z7628 u52 52) u116 116),Z2073,Z2073⟩,(R u121 Z3048 121)⟩,⟨⟨Z551,Z4801,Z551,Z551⟩,⟨Z1386,Z5593,Z1386,Z1386⟩,⟨Z2276,(R (R Z7813 u52 52) u116 116),Z2276,Z2276⟩,Z3447⟩,⟨⟨Z802,(R (R (R Z4945 u14 14) u48 48) u78 78),Z802,Z802⟩,⟨(R u65 Z1704 65),Z6731,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2551 121),Z3707⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4070 u14 14) u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1056,Z5209,Z1056,Z1056⟩,⟨(R u102 Z1953 102),(R (R Z7143 u52 52) u116 116),(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z2863⟩,⟨⟨(R u1 Z392 1),(R Z4594 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1215 84),(R Z5419 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R (R Z7690 u28 28) u92 92),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,(R u126 Z3203 126)⟩,⟨⟨Z583,Z4840,Z583,Z583⟩,⟨(R (R Z1547 u78 78) u93 93),Z5674,(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7852 u52 52) u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3521⟩,⟨⟨(R u65 Z849 65),(R (R Z4964 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R (R Z6844 u28 28) u92 92),Z1765,Z1765⟩,Z2632,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,(R (R Z4993 u14 14) u78 78),Z899,Z899⟩,⟨Z1818,(R (R Z6961 u28 28) u92 92),Z1818,Z1818⟩,Z2735⟩,⟨⟨(R u102 Z286 102),(R (R Z4105 u14 14) u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1108,Z5283,Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R (R Z7434 u28 28) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2929 u116 116)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4735 u14 14) u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1265 121),Z5476,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2223,(R (R Z7738 u28 28) u92 92),Z2223,Z2223⟩,Z3323⟩,⟨⟨(R u7 Z713 7),Z4889,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5799 u48 48),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2486,Z3575⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3895,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5030 u14 14) u45 45) u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1848,(R (R Z7029 u52 52) u116 116),Z1848,Z1848⟩,(R u126 Z2800 126)⟩,⟨⟨(R u71 Z330 71),(R Z4286 u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R Z5319 u45 45),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z2057 102),(R (R Z7537 u52 52) u116 116),(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z531,(R Z4777 u48 48),Z531,Z531⟩,⟨(R Z1339 u122 122),(R Z5530 u93 93),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u42 Z2245 42),(R (R (R (R Z7764 u28 28) u52 52) u92 92) u116 116),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3382⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4930 u14 14) u48 48) u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),(R Z5841 u48 48),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2516 57),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4056 u14 14) u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5049 u14 14) u78 78),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1894 u38 38),(R (R Z7118 u28 28) u92 92),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2832⟩,⟨⟨(R u71 Z362 71),Z4422,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),Z5361,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2081,(R (R Z7641 u52 52) u116 116),Z2081,Z2081⟩,(R Z3069 u127 127)⟩,⟨⟨Z559,(R Z4813 u93 93),Z559,Z559⟩,⟨(R Z1390 u92 92),Z5622,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2286,Z7823,Z2286,Z2286⟩,Z3472⟩,⟨⟨(R Z806 u78 78),(R (R Z4949 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1715,Z6749,Z1715,Z1715⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3718⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4074 u14 14) u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1073 u93 93),Z5218,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u102 Z1963 102),Z7198,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2874⟩,⟨⟨(R u65 Z418 65),Z4614,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1221 84),(R Z5426 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R Z7696 u28 28) u92 92),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z593 u92 92),Z4844,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1559,Z5678,Z1559,Z1559⟩,(R u63 Z2418 63),Z3528⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z4971 u14 14) u45 45) u78 78) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1787,Z6858,Z1787,Z1787⟩,(R Z2638 u52 52),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z904 84),(R (R Z4997 u14 14) u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1823,Z6988,Z1823,Z1823⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u7 Z317 7),(R (R Z4112 u14 14) u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1116,(R Z5296 u48 48),Z1116,Z1116⟩,⟨(R u71 Z2013 71),(R (R Z7449 u28 28) u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4739 u14 14) u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 Z1277 121),(R Z5491 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,(R (R Z7742 u28 28) u92 92),Z2230,Z2230⟩,Z3333⟩,⟨⟨(R u7 Z720 7),Z4894,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1634,Z5807,Z1634,Z1634⟩,Z2497,Z3593⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3986,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R (R (R Z5034 u14 14) u45 45) u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1855,(R (R Z7043 u28 28) u92 92),Z1855,Z1855⟩,(R u126 Z2809 126)⟩,⟨⟨Z334,Z4346,Z334,Z334⟩,⟨(R u7 Z1146 7),(R Z5328 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2062,(R (R Z7566 u52 52) u116 116),Z2062,Z2062⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z541,(R Z4785 u93 93),Z541,Z541⟩,⟨Z1358,(R (R Z5568 u48 48) u93 93),Z1358,Z1358⟩,⟨Z2252,(R (R Z7780 u52 52) u116 116),Z2252,Z2252⟩,Z3388⟩,⟨⟨Z775,(R (R Z4934 u14 14) u78 78),Z775,Z775⟩,⟨(R u65 Z1689 65),(R Z5850 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2535 121),Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4060 u14 14) u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z5193,Z1023,Z1023⟩,⟨(R u102 Z1902 102),(R (R Z7130 u28 28) u92 92),(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z2837⟩,⟨⟨(R u71 Z366 71),Z4450,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,Z5388,Z1197,Z1197⟩,⟨(R u57 Z2099 57),(R (R Z7651 u28 28) u92 92),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z570 u28 28),(R Z4822 u93 93),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1461,(R Z5634 u48 48),Z1461,Z1461⟩,⟨(R Z2290 u106 106),Z7831,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3495⟩,⟨⟨(R Z810 u78 78),(R (R Z4954 u14 14) u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u102 Z1739 102),(R (R Z6783 u28 28) u92 92),(R u102 Z1739 102),(R u102 Z1739 102)⟩,Z2596,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4091 u14 14) u45 45) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R (R Z5228 u48 48) u93 93),Z1077,Z1077⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z7248 u28 28) u92 92),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z2878⟩,⟨⟨(R u65 Z427 65),(R Z4649 u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1226 84),Z5431,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2198,Z7715,Z2198,Z2198⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R Z598 u92 92),(R Z4869 u48 48),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u63 Z1568 63),(R Z5690 u48 48),(R u63 Z1568 63),(R u63 Z1568 63)⟩,Z2429,Z3545⟩,⟨⟨Z873,(R (R (R Z4975 u14 14) u78 78) u93 93),Z873,Z873⟩,⟨Z1796,Z6865,Z1796,Z1796⟩,Z2655,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),(R (R (R Z4983 u14 14) u45 45) u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1805,(R (R Z6879 u52 52) u116 116),Z1805,Z1805⟩,(R Z2660 u116 116)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4097 u14 14) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5242,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R (R (R (R Z7255 u28 28) u52 52) u92 92) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2912⟩,⟨⟨Z440,(R Z4666 u48 48),Z440,Z440⟩,⟨(R u57 Z1239 57),Z5441,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2213,Z7727,Z2213,Z2213⟩,(R u126 Z3305 126)⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4874,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5699,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,Z2440,Z3564⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z910,(R (R (R Z5022 u14 14) u48 48) u78 78),Z910,Z910⟩,⟨Z1833,(R (R Z6998 u28 28) u92 92),Z1833,Z1833⟩,Z2758⟩,⟨⟨(R u71 Z322 71),(R Z4200 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1126,Z5305,Z1126,Z1126⟩,⟨(R u71 Z2022 71),Z7508,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2956 121)⟩,⟨⟨Z512,(R (R Z4747 u14 14) u78 78),Z512,Z512⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5516 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2237,(R (R Z7750 u28 28) u92 92),Z2237,Z2237⟩,Z3351⟩,⟨⟨(R u71 Z739 71),(R (R Z4921 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1653 u92 92),(R (R Z5819 u45 45) u48 48),(R Z1653 u92 92),(R Z1653 u92 92)⟩,(R Z2503 u110 110),Z3611⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4022 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R (R (R Z5040 u14 14) u48 48) u78 78),Z969,Z969⟩,⟨Z1866,Z7078,Z1866,Z1866⟩,(R u126 (R u102 Z2818 102) 126)⟩,⟨⟨(R u7 Z339 7),(R Z4375 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),Z5343,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z2070 102),(R (R Z7610 u52 52) u116 116),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u57 Z3034 57)⟩,⟨⟨Z547,Z4797,Z547,Z547⟩,⟨Z1379,(R Z5581 u93 93),Z1379,Z1379⟩,⟨Z2273,(R (R Z7806 u52 52) u116 116),Z2273,Z2273⟩,Z3443⟩,⟨⟨Z791,(R (R Z4940 u14 14) u78 78),Z791,Z791⟩,⟨(R u65 Z1700 65),Z5866,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2547 121),Z3689⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4067 u14 14) u78 78) u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1046,Z5205,Z1046,Z1046⟩,⟨Z1914,(R (R (R (R Z7135 u28 28) u52 52) u92 92) u116 116),Z1914,Z1914⟩,Z2855⟩,⟨⟨Z386,Z4500,Z386,Z386⟩,⟨(R u84 Z1209 84),Z5405,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2128 121),(R (R Z7680 u52 52) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R Z3121 u92 92) u116 116) u122 122)⟩,⟨⟨Z577,Z4833,Z577,Z577⟩,⟨(R u126 Z1539 126),Z5643,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2336,(R (R Z7848 u52 52) u116 116),Z2336,Z2336⟩,Z3506⟩,⟨⟨(R u65 Z843 65),(R (R Z4961 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,(R (R Z6839 u28 28) u92 92),Z1754,Z1754⟩,(R (R Z2612 u116 116) u122 122),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z892 84),(R (R Z4987 u14 14) u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1815,(R (R Z6899 u52 52) u116 116),Z1815,Z1815⟩,(R Z2664 u116 116)⟩,⟨⟨(R Z268 u14 14),(R (R Z4102 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1104,Z5254,Z1104,Z1104⟩,⟨(R u7 Z1993 7),(R (R Z7288 u52 52) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2926 u116 116)⟩,⟨⟨Z469,Z4716,Z469,Z469⟩,⟨(R u57 Z1248 57),Z5450,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2220,(R (R Z7734 u28 28) u92 92),Z2220,Z2220⟩,Z3318⟩,⟨⟨Z705,(R Z4885 u48 48),Z705,Z705⟩,⟨(R (R Z1605 u93 93) u127 127),Z5705,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R Z2452 u127 127),Z3570⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,(R (R Z5026 u14 14) u78 78),Z935,Z935⟩,⟨(R Z1844 u52 52),Z7018,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R Z2769 u125 125)⟩,⟨⟨(R u71 Z327 71),(R Z4260 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),Z5314,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2036,(R (R Z7527 u28 28) u92 92),Z2036,Z2036⟩,(R u121 Z2963 121)⟩,⟨⟨Z525,Z4769,Z525,Z525⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z5523 u93 93),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z2241,(R (R (R (R Z7757 u28 28) u52 52) u92 92) u116 116),Z2241,Z2241⟩,Z3373⟩,⟨⟨(R u71 Z746 71),(R (R Z4925 u14 14) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1657 u92 92),(R Z5832 u45 45),(R Z1657 u92 92),(R Z1657 u92 92)⟩,(R u57 Z2509 57),Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4038,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1008 84),(R (R Z5045 u14 14) u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1870 u116 116),(R (R Z7097 u28 28) u92 92),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2828⟩,⟨⟨(R u7 Z343 7),(R Z4409 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z5354,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2074,(R (R Z7630 u52 52) u116 116),Z2074,Z2074⟩,(R u121 Z3058 121)⟩,⟨⟨Z553,Z4804,Z553,Z553⟩,⟨Z1387,Z5594,Z1387,Z1387⟩,⟨Z2277,(R (R Z7815 u52 52) u116 116),Z2277,Z2277⟩,Z3469⟩,⟨⟨Z803,(R (R Z4946 u14 14) u78 78),Z803,Z803⟩,⟨Z1706,Z6733,Z1706,Z1706⟩,Z2556,Z3708⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4071 u14 14) u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1062,Z5210,Z1062,Z1062⟩,⟨(R u102 Z1954 102),(R (R Z7168 u52 52) u116 116),(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z2864⟩,⟨⟨(R u1 Z395 1),(R Z4596 u48 48),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1217,(R Z5422 u93 93),Z1217,Z1217⟩,⟨(R u46 (R u42 Z2147 42) 46),(R (R Z7692 u28 28) u92 92),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,(R u126 Z3208 126)⟩,⟨⟨Z585,(R Z4841 u45 45),Z585,Z585⟩,⟨Z1553,Z5675,Z1553,Z1553⟩,(R (R Z2346 u110 110) u125 125),Z3522⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4966 u14 14) u78 78) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1771,(R (R (R (R Z6846 u28 28) u52 52) u92 92) u116 116),Z1771,Z1771⟩,(R Z2634 u52 52),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z901 84),(R (R (R Z4994 u14 14) u45 45) u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1819,(R (R Z6972 u28 28) u92 92),Z1819,Z1819⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u102 Z289 102),(R (R Z4107 u14 14) u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1110,(R Z5290 u45 45),Z1110,Z1110⟩,⟨(R u71 Z2007 71),(R (R Z7444 u28 28) u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z2930 u116 116)⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R (R Z4736 u14 14) u78 78),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R u121 Z1270 121),Z5479,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,(R (R (R (R Z7739 u28 28) u52 52) u92 92) u116 116),Z2224,Z2224⟩,Z3325⟩,⟨⟨(R u7 Z714 7),Z4890,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5800 u48 48),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2487,Z3579⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3974 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z942 u20 20),(R (R (R Z5031 u14 14) u45 45) u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1849,(R (R Z7032 u52 52) u116 116),Z1849,Z1849⟩,(R u126 Z2803 126)⟩,⟨⟨(R u71 Z331 71),Z4322,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z5321,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z2058 102),Z7548,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u57 Z3020 57)⟩,⟨⟨Z535,Z4778,Z535,Z535⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z5555 u93 93),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R u42 Z2246 42),(R (R Z7765 u28 28) u92 92),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3384⟩,⟨⟨Z754,(R (R Z4931 u14 14) u78 78),Z754,Z754⟩,⟨(R u1 Z1668 1),(R Z5843 u48 48),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u57 Z2518 57),Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4057 u14 14) u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R Z5051 u14 14) u78 78),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u102 Z1898 102),Z7124,(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R u63 Z2833 63)⟩,⟨⟨(R u71 Z363 71),(R Z4442 u48 48),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R Z5383 u48 48),Z1182,Z1182⟩,⟨Z2083,(R (R Z7645 u28 28) u92 92),Z2083,Z2083⟩,Z3071⟩,⟨⟨Z561,(R Z4814 u93 93),Z561,Z561⟩,⟨(R Z1391 u92 92),Z5623,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2287,(R (R Z7825 u52 52) u116 116),Z2287,Z2287⟩,Z3488⟩,⟨⟨(R Z807 u78 78),(R (R Z4950 u14 14) u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u42 Z1720 42),(R (R Z6754 u28 28) u92 92),(R u42 Z1720 42),(R u42 Z1720 42)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3722⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4087 u14 14) u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1074 u93 93),(R Z5222 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R (R u102 Z1971 102) u110 110),Z7199,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R Z2875 u127 127)⟩,⟨⟨(R u65 Z421 65),(R (R Z4622 u45 45) u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1223,(R Z5427 u93 93),Z1223,Z1223⟩,⟨(R (R u42 Z2160 42) u58 58),Z7701,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z595 u92 92),Z4845,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u63 Z1560 63),(R (R Z5680 u45 45) u48 48),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u63 Z2420 63),Z3530⟩,⟨⟨Z859,(R (R (R (R Z4972 u14 14) u48 48) u78 78) u93 93),Z859,Z859⟩,⟨Z1791,Z6859,Z1791,Z1791⟩,Z2639,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z905 84),(R (R Z4998 u14 14) u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1825,(R (R Z6990 u52 52) u116 116),Z1825,Z1825⟩,(R Z2745 u61 61)⟩,⟨⟨(R u71 Z318 71),(R (R Z4113 u14 14) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1119,Z5299,Z1119,Z1119⟩,⟨(R u71 Z2016 71),(R (R Z7450 u28 28) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2946 57)⟩,⟨⟨Z493,(R (R Z4742 u14 14) u78 78),Z493,Z493⟩,⟨Z1288,(R Z5492 u48 48),Z1288,Z1288⟩,⟨Z2232,(R (R Z7743 u28 28) u92 92),Z2232,Z2232⟩,Z3335⟩,⟨⟨(R u7 Z723 7),Z4895,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1635,Z5809,Z1635,Z1635⟩,Z2498,Z3594⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3990,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z950 84),(R (R (R Z5036 u14 14) u48 48) u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1857,Z7049,Z1857,Z1857⟩,(R u126 (R u102 Z2812 102) 126)⟩,⟨⟨(R u7 Z335 7),Z4350,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5331 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2064,(R (R Z7590 u28 28) u92 92),Z2064,Z2064⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z543,Z4786,Z543,Z543⟩,⟨(R Z1363 u28 28),(R (R Z5569 u48 48) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u42 Z2256 42),(R (R Z7796 u52 52) u116 116),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3425⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z4935 u14 14) u78 78),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u65 Z1692 65),Z5854,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2538 121),Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4061 u14 14) u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1027,(R Z5194 u93 93),Z1027,Z1027⟩,⟨(R u102 Z1903 102),(R (R Z7131 u28 28) u92 92),(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z2838⟩,⟨⟨(R u71 Z367 71),Z4464,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1198,(R Z5391 u45 45),Z1198,Z1198⟩,⟨(R u121 Z2121 121),(R (R Z7658 u52 52) u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z571 u28 28),(R Z4824 u93 93),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5635 u48 48),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2291 u106 106),(R (R Z7832 u52 52) u116 116),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3498⟩,⟨⟨(R u1 Z814 1),(R (R Z4957 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,Z6789,Z1741,Z1741⟩,(R (R Z2607 u116 116) u122 122),Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4093 u14 14) u48 48) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R Z5231 u93 93),Z1079,Z1079⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z7250 u28 28) u92 92),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,Z2888⟩,⟨⟨(R u65 Z428 65),(R Z4650 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1227 84),Z5434,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2202,(R (R Z7716 u52 52) u116 116),Z2202,Z2202⟩,(R u126 Z3301 126)⟩,⟨⟨Z599,Z4870,Z599,Z599⟩,⟨(R u63 Z1569 63),(R Z5691 u48 48),(R u63 Z1569 63),(R u63 Z1569 63)⟩,Z2431,Z3546⟩,⟨⟨Z882,(R (R (R Z4976 u14 14) u78 78) u93 93),Z882,Z882⟩,⟨Z1797,(R (R Z6867 u52 52) u116 116),Z1797,Z1797⟩,Z2656,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z888 u20 20),(R (R (R Z4984 u14 14) u48 48) u78 78),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1808,Z6880,Z1808,Z1808⟩,(R Z2661 u116 116)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4098 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5244,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),(R (R Z7256 u28 28) u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2913⟩,⟨⟨(R u42 Z444 42),(R Z4668 u48 48),(R u42 Z444 42),(R u42 Z444 42)⟩,⟨(R u57 Z1242 57),Z5445,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2216,(R (R Z7728 u52 52) u116 116),Z2216,Z2216⟩,(R u126 Z3306 126)⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4876 u45 45) u48 48),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5700,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R Z2448 u127 127),Z3566⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨Z915,(R (R Z5023 u14 14) u78 78),Z915,Z915⟩,⟨Z1836,(R (R (R (R Z6999 u28 28) u52 52) u92 92) u116 116),Z1836,Z1836⟩,Z2761⟩,⟨⟨(R u71 Z324 71),Z4217,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1127,Z5307,Z1127,Z1127⟩,⟨(R u71 Z2023 71),(R (R Z7510 u52 52) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z515,(R (R Z4748 u14 14) u78 78),Z515,Z515⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5517 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2238,(R (R Z7751 u28 28) u92 92),Z2238,Z2238⟩,Z3352⟩,⟨⟨(R u71 Z740 71),(R (R Z4922 u14 14) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1654 u92 92),(R (R Z5821 u45 45) u48 48),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R Z2504 u110 110),Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4028,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),(R (R Z5042 u14 14) u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1867 u116 116),Z7083,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2825⟩,⟨⟨(R u7 Z340 7),(R (R Z4389 u45 45) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R Z5344 u45 45),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z2071 102),(R (R Z7616 u52 52) u116 116),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u121 Z3046 121)⟩,⟨⟨Z548,(R Z4799 u93 93),Z548,Z548⟩,⟨Z1384,Z5589,Z1384,Z1384⟩,⟨Z2274,Z7808,Z2274,Z2274⟩,Z3445⟩,⟨⟨Z794,(R (R Z4943 u14 14) u78 78),Z794,Z794⟩,⟨(R u65 Z1701 65),Z5869,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2548 121),Z3694⟩⟩,⟨⟨⟨Z163,(R (R (R Z4068 u14 14) u78 78) u93 93),Z163,Z163⟩,⟨Z1049,Z5206,Z1049,Z1049⟩,⟨Z1923,(R (R Z7136 u28 28) u92 92),Z1923,Z1923⟩,Z2857⟩,⟨⟨Z387,Z4504,Z387,Z387⟩,⟨Z1212,Z5409,Z1212,Z1212⟩,⟨(R Z2131 u106 106),(R (R Z7683 u52 52) u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R (R (R Z3123 u92 92) u116 116) u122 122)⟩,⟨⟨Z579,Z4835,Z579,Z579⟩,⟨(R u126 Z1541 126),(R Z5672 u45 45),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7849 u52 52) u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3517⟩,⟨⟨(R u65 Z845 65),(R (R Z4962 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1757 102),(R (R Z6841 u28 28) u92 92),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2613,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z894 84),(R (R Z4988 u14 14) u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1816,Z6955,Z1816,Z1816⟩,Z2665⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4103 u14 14) u78 78),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1105,Z5280,Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R (R Z7358 u28 28) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2927 u116 116)⟩,⟨⟨Z480,Z4724,Z480,Z480⟩,⟨(R u57 Z1250 57),Z5452,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2221,(R (R Z7736 u28 28) u92 92),Z2221,Z2221⟩,Z3319⟩,⟨⟨(R u7 Z707 7),(R Z4886 u48 48),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,(R Z5796 u48 48),Z1606,Z1606⟩,(R Z2453 u127 127),Z3572⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),(R (R Z5027 u14 14) u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1845,(R (R Z7020 u52 52) u116 116),Z1845,Z1845⟩,(R Z2770 u125 125)⟩,⟨⟨(R u71 Z328 71),Z4263,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z5315,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2049,(R (R (R (R Z7529 u28 28) u52 52) u92 92) u116 116),Z2049,Z2049⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z526,Z4772,Z526,Z526⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R Z5525 u48 48) u93 93),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z2242,(R (R (R (R Z7761 u28 28) u52 52) u92 92) u116 116),Z2242,Z2242⟩,Z3375⟩,⟨⟨(R u71 Z748 71),(R (R Z4928 u14 14) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1658 u92 92),(R Z5835 u45 45),(R Z1658 u92 92),(R Z1658 u92 92)⟩,(R u57 Z2512 57),Z3617⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5047 u14 14) u78 78),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1871,Z7107,Z1871,Z1871⟩,Z2829⟩,⟨⟨(R u7 Z344 7),(R Z4416 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R Z5355 u45 45),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2075,(R (R Z7632 u52 52) u116 116),Z2075,Z2075⟩,(R u121 Z3059 121)⟩,⟨⟨Z555,Z4810,Z555,Z555⟩,⟨(R Z1388 u92 92),Z5620,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2278,(R (R Z7817 u52 52) u116 116),Z2278,Z2278⟩,Z3470⟩,⟨⟨Z804,(R (R Z4947 u14 14) u78 78),Z804,Z804⟩,⟨Z1712,(R (R Z6738 u28 28) u92 92),Z1712,Z1712⟩,Z2560,Z3713⟩⟩,⟨⟨⟨Z182,(R (R Z4072 u14 14) u78 78),Z182,Z182⟩,⟨(R Z1070 u93 93),Z5213,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z1957 102),(R (R Z7172 u52 52) u116 116),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R Z2872 u127 127)⟩,⟨⟨(R u1 Z398 1),Z4602,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),(R (R Z5423 u45 45) u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z7693 u28 28) u92 92),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z587,(R Z4842 u48 48),Z587,Z587⟩,⟨Z1554,Z5676,Z1554,Z1554⟩,(R Z2347 u125 125),Z3524⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4967 u14 14) u78 78) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1773,(R (R Z6847 u28 28) u92 92),Z1773,Z1773⟩,(R Z2635 u52 52),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z902 84),(R (R (R Z4995 u14 14) u48 48) u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1820,Z6978,Z1820,Z1820⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u102 Z292 102),(R (R Z4108 u14 14) u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1113,(R Z5292 u48 48),Z1113,Z1113⟩,⟨(R u71 Z2010 71),(R (R Z7446 u28 28) u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4737 u14 14) u78 78) u93 93),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1271 121),(R Z5488 u48 48),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2226,(R (R Z7740 u28 28) u92 92),Z2226,Z2226⟩,Z3326⟩,⟨⟨(R u7 Z716 7),Z4891,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5802,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2488,Z3589⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3975 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z945 84),(R (R (R Z5032 u14 14) u45 45) u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1851,(R (R Z7036 u52 52) u116 116),Z1851,Z1851⟩,(R u126 (R u102 Z2806 102) 126)⟩,⟨⟨(R u71 Z332 71),Z4334,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5324,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z2059 102),Z7557,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u57 Z3021 57)⟩,⟨⟨Z538,Z4780,Z538,Z538⟩,⟨Z1341,(R Z5556 u93 93),Z1341,Z1341⟩,⟨Z2250,(R (R (R (R Z7766 u28 28) u52 52) u92 92) u116 116),Z2250,Z2250⟩,Z3385⟩,⟨⟨Z758,(R (R Z4932 u14 14) u78 78),Z758,Z758⟩,⟨(R u1 Z1672 1),(R Z5844 u48 48),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2524 57),Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4058 u14 14) u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R Z5052 u14 14) u78 78),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u102 Z1899 102),(R (R Z7128 u28 28) u92 92),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u63 Z2834 63)⟩,⟨⟨(R u71 Z364 71),(R Z4443 u48 48),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1186,Z5384,Z1186,Z1186⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z7648 u28 28) u92 92),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z564,(R Z4817 u93 93),Z564,Z564⟩,⟨(R Z1392 u92 92),(R Z5628 u45 45),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2288,(R (R Z7828 u52 52) u116 116),Z2288,Z2288⟩,Z3489⟩,⟨⟨(R Z808 u78 78),(R (R (R Z4952 u14 14) u78 78) u93 93),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u42 Z1726 42),Z6760,(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R (R Z2585 u54 54) u58 58),Z3752⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4088 u14 14) u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1075 u93 93),(R Z5223 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z7217 u28 28) u92 92),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R Z2876 u127 127)⟩,⟨⟨(R u65 Z422 65),(R Z4636 u45 45),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1224,(R Z5428 u93 93),Z1224,Z1224⟩,⟨Z2189,Z7708,Z2189,Z2189⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z596 u92 92),Z4846,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1565,(R Z5684 u45 45),Z1565,Z1565⟩,(R (R Z2423 u45 45) u48 48),Z3531⟩,⟨⟨Z864,(R (R (R Z4973 u14 14) u78 78) u93 93),Z864,Z864⟩,⟨Z1793,(R (R Z6861 u52 52) u116 116),Z1793,Z1793⟩,Z2651,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z906 84),(R (R Z4999 u14 14) u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1827,(R (R Z6994 u28 28) u92 92),Z1827,Z1827⟩,Z2746⟩,⟨⟨(R u71 Z319 71),(R (R Z4114 u14 14) u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1123,Z5301,Z1123,Z1123⟩,⟨(R u71 Z2018 71),(R (R (R (R Z7451 u28 28) u52 52) u92 92) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2947 57)⟩,⟨⟨Z496,(R (R (R Z4743 u14 14) u45 45) u78 78),Z496,Z496⟩,⟨Z1296,Z5500,Z1296,Z1296⟩,⟨Z2233,(R (R (R (R Z7746 u28 28) u52 52) u92 92) u116 116),Z2233,Z2233⟩,Z3337⟩,⟨⟨(R u7 Z725 7),Z4896,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,Z5811,Z1640,Z1640⟩,Z2499,Z3596⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3998,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5037 u14 14) u48 48) u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1859,(R (R Z7051 u52 52) u116 116),Z1859,Z1859⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z336 7),Z4362,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R (R Z5333 u48 48) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z2067 102),(R (R Z7593 u28 28) u92 92),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z544,Z4790,Z544,Z544⟩,⟨(R Z1364 u28 28),(R Z5572 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u42 Z2257 42),Z7798,(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3427⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z4937 u14 14) u78 78),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u65 Z1694 65),Z5855,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2541 121),Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4063 u14 14) u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,Z5196,Z1032,Z1032⟩,⟨(R u102 Z1905 102),(R (R Z7132 u28 28) u92 92),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u63 Z2839 63)⟩,⟨⟨(R u71 Z368 71),(R Z4482 u45 45),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1202,(R Z5394 u45 45),Z1202,Z1202⟩,⟨(R u121 Z2123 121),Z7659,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨Z573,Z4826,Z573,Z573⟩,⟨(R (R Z1470 u30 30) u61 61),Z5638,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2292 u106 106),(R (R Z7835 u52 52) u116 116),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3500⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4958 u14 14) u45 45) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1744 102),Z6802,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R (R Z2608 u116 116) u122 122),Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4094 u14 14) u48 48) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5232 u93 93),Z1082,Z1082⟩,⟨Z1977,(R (R Z7252 u28 28) u92 92),Z1977,Z1977⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z430 65),(R Z4651 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1228,Z5437,Z1228,Z1228⟩,⟨Z2207,Z7719,Z2207,Z2207⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z620 u14 14),Z4871,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1574,Z5694,Z1574,Z1574⟩,Z2432,Z3548⟩,⟨⟨Z884,(R (R (R Z4977 u14 14) u78 78) u93 93),Z884,Z884⟩,⟨Z1799,(R (R Z6872 u52 52) u116 116),Z1799,Z1799⟩,Z2657,Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28825 ok28825)
