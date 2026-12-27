import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s42802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 111063023157322) (lf 57349)) (node (lf 15100813471) (lf 1035922479409578028) (lf 15100813471) (lf 15100813471)) (node (lf 125908377182403) (lf 9150593984532266614870) (lf 125908377182403) (lf 125908377182403)) (node (lf 1621361844068098150) (lf 1103478677137915946) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 614411) (lf 3441023) (lf 614411) (lf 614411)) (node (lf 11879637129) (lf 1116991672091082804) (lf 11879637129) (lf 11879637129)) (node (lf 16040714443) (lf 1130491476527284232) (lf 16040714443) (lf 16040714443)) (node (lf 16175194289) (lf 138001863344196) (lf 16175194289) (lf 16175194289))) (node (node (lf 1220629) (lf 123154363039840) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 117656200593466) (lf 7449468971) (lf 7449468971)) (node (lf 135254830145746) (lf 1130500273425743892) (lf 135254830145746) (lf 135254830145746)) (node (lf 2056411) (lf 999873890375745544) (lf 2056411) (lf 2056411))) (node (node (lf 101715094462601) (lf 9150593950447406153752) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642742935) (lf 15301689444) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008928926440472734) (lf 1130494776672829472) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293463) (lf 999881586957139990) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204359) (lf 3293535) (lf 1044939574134636606) (lf 1204359)) (node (lf 15235063971) (lf 954862082686664756) (lf 15235063971) (lf 15235063971)) (node (lf 1613961) (lf 8412724223781565628506) (lf 1613961) (lf 1613961)) (node (lf 16712081641) (lf 138001058758704) (lf 16712081641) (lf 16712081641))) (node (node (lf 253963) (lf 12080021515) (lf 253963) (lf 253963)) (node (lf 1044936280432230564) (lf 136351656640566) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5839167571) (lf 1103492968507588616) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 134703731114058) (lf 2007267) (lf 2007267))) (node (node (lf 117110136316053) (lf 8264952076524132401176) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695672337) (lf 126452293746746) (lf 62125695672337) (lf 62125695672337)) (node (lf 12691900407449987498068) (lf 1130488178931875862) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 17249018097) (lf 666609716570521612) (lf 17249018097) (lf 17249018097))) (node (node (lf 10404369013426501148682) (lf 7822230229749414133804) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16711622809) (lf 9150611993433217990732) (lf 16711622809) (lf 16711622809)) (node (lf 6913040483) (lf 1130525562998865952) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 8560145022098342395936) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 1071984262045827160) (lf 4630683653)) (node (lf 12148121765) (lf 8265060178308352278580) (lf 12148121765) (lf 12148121765)) (node (lf 120410282221763) (lf 1026943868799320160) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 1130534360165761072) (lf 1957999) (lf 1957999))) (node (node (lf 1695903) (lf 14228185172) (lf 1695903) (lf 1695903)) (node (lf 95669055742114) (lf 9150611981338590085174) (lf 95669055742114) (lf 95669055742114)) (node (lf 8043744303020015894674) (lf 1103472078054785036) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007253) (lf 1130534363252768862) (lf 2007253) (lf 2007253))) (node (node (lf 100615582834835) (lf 117657945423896) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959857203) (lf 13691240524) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956382669815962) (lf 1103492969447112726) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3416479) (lf 8191029990041315360788) (lf 3416479) (lf 3416479))) (node (node (lf 120957017735308) (lf 112161729380396) (lf 120957017735308) (lf 120957017735308)) (node (lf 69823216672815) (lf 963886876946251860) (lf 69823216672815) (lf 69823216672815)) (node (lf 1603338648727093284) (lf 137999715713060) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3391797) (lf 101166210547750) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122439) (lf 3424627) (lf 1122439) (lf 1122439)) (node (lf 10847144912192639614982) (lf 8486484157588052852788) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130305886871693) (lf 1117019159479009382) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436235982) (lf 1130511271360757822) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1187977) (lf 1032203) (lf 1187977) (lf 1187977)) (node (lf 130303739125901) (lf 1032250) (lf 130303739125901) (lf 130303739125901)) (node (lf 1098999269653250196) (lf 1130514566540247052) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577781975) (lf 8559964864919107715080) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 8855392002071987912728) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098979476296319140) (lf 136353804124246) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825364451407) (lf 138001058578458) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293453) (lf 738672808166719510) (lf 3293453) (lf 3293453))) (node (node (lf 12819112095) (lf 954857687458938924) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 1080980466318524500) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 138001058676774) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211591) (lf 8560289140584953397286) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548869) (lf 3424599) (lf 1044957171689521246) (lf 548869)) (node (lf 15100813457) (lf 1080958476085968940) (lf 15100813457) (lf 15100813457)) (node (lf 14295801989) (lf 8855464093750886432854) (lf 14295801989) (lf 14295801989)) (node (lf 136905372803303) (lf 1130507971483648042) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81000834017446539126980612) (lf 810731504870522904) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637733513) (lf 1035927976698921014) (lf 15637733513) (lf 15637733513)) (node (lf 1974479) (lf 1130494775062216712) (lf 1974479) (lf 1974479)) (node (lf 16175145137) (lf 1103512763743715396) (lf 16175145137) (lf 16175145137))) (node (node (lf 46732801122309) (lf 136348502573176) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702699) (lf 1080983764853276730) (lf 11879702699) (lf 11879702699)) (node (lf 135254830145686) (lf 1130507970007253012) (lf 135254830145686) (lf 135254830145686)) (node (lf 2105589) (lf 5534689831825006821388) (lf 2105589) (lf 2105589))) (node (node (lf 101715631349897) (lf 8855464059666025971736) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361651925158) (lf 15435907174) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556818520) (lf 134702523744288) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195163) (lf 1044917583902081046) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3408225) (lf 1044942872669519940) (lf 1597587)) (node (lf 12013887651) (lf 1116991671687921716) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 9150612001129799385178) (lf 1663051) (lf 1663051)) (node (lf 61030076801067) (lf 1130511270421233712) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 385055) (lf 12214255623) (lf 385055) (lf 385055)) (node (lf 1044936280432214152) (lf 954863183674900534) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 6107619411) (lf 1103503963624030216) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 1130531063375659082) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283269) (lf 9150395792063801491480) (lf 117110136283269) (lf 117110136283269)) (node (lf 11216124826914795126800) (lf 1117024657037197370) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1794139) (lf 1130494776001740822) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 6051207673089068548108) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 9150395803058917769260) (lf 14698111123) (lf 14698111123)) (node (lf 4228341787) (lf 1035940072937799756) (lf 4228341787) (lf 4228341787)) (node (lf 7181459523) (lf 1103473179177041956) (lf 7181459523) (lf 7181459523)) (node (lf 3309863) (lf 828753601907441700) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3457387) (lf 10000375941) (lf 10000375941)) (node (lf 15369412773) (lf 8265096207105371308084) (lf 15369412773) (lf 15369412773)) (node (lf 119860593524939) (lf 1117015861346893920) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129856929839) (lf 16443179078) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1140957193) (lf 15301640199) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 1080963974583681078) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 1130496974353940492) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 6051162634893771505672) (lf 8121147495) (lf 8121147495))) (node (node (lf 118209782161559) (lf 126454038577176) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148170899) (lf 125358553464916) (lf 12148170899) (lf 12148170899)) (node (lf 1810651) (lf 1103503964563554326) (lf 1810651) (lf 1810651)) (node (lf 3547567) (lf 101165002588180) (lf 3547567) (lf 3547567))) (node (node (lf 2214846491) (lf 123156845821996) (lf 2214846491) (lf 2214846491)) (node (lf 11732696719070564040734) (lf 1008922871877861460) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 9003074083391570215076) (lf 137999715860516) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424567) (lf 855775193363628070) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9739988966106397196292) (lf 3408249) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503515811) (lf 8486511179185817124916) (lf 15503515811) (lf 15503515811)) (node (lf 8707854107422429315212) (lf 1117019159881777254) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080995317645164718) (lf 1130514569895690302) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1204243) (lf 1117009264881107028) (lf 1204243) (lf 1204243)) (node (lf 792728653582860428) (lf 981901273039798330) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775721031) (lf 1103512759985618956) (lf 52232775721031) (lf 52232775721031)) (node (lf 1693419988264484952) (lf 720650713075810312) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 48929945346057) (lf 8265105198911463276568) (lf 48929945346057) (lf 48929945346057)) (node (lf 1499191) (lf 126458467762266) (lf 1499191) (lf 1499191)) (node (lf 105785658223678075989245982) (lf 134700509741082) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244303) (lf 8191102048734865047574) (lf 3244303) (lf 3244303))) (node (node (lf 14966579355) (lf 9150548925446248644652) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 1080980467258097748) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365787996386) (lf 1130511269750145062) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3342663) (lf 8781505956480817807402) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3277145) (lf 8781532989073698357310) (lf 286739)) (node (lf 2885984291) (lf 1080958477025542188) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 8855473100950141190230) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712016103) (lf 134701583630378) (lf 16712016103) (lf 16712016103))) (node (node (lf 11610988677) (lf 954846692946640920) (lf 11610988677) (lf 11610988677)) (node (lf 12416491657) (lf 116560447045686) (lf 12416491657) (lf 12416491657)) (node (lf 16175079629) (lf 134702523547656) (lf 16175079629) (lf 16175079629)) (node (lf 974931) (lf 16442392646) (lf 974931) (lf 974931))) (node (node (lf 10268876947) (lf 8043555118842196099096) (lf 10268876947) (lf 10268876947)) (node (lf 11745452199) (lf 1080987063388209210) (lf 11745452199) (lf 11745452199)) (node (lf 48934106603545) (lf 1130514567077117972) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007261) (lf 6124985642184786214924) (lf 2007261) (lf 2007261))) (node (node (lf 828746454143238280) (lf 9150620972045170425880) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653868811560468630) (lf 16107044970) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321437) (lf 1103489671583268896) (lf 15101321437) (lf 15101321437)) (node (lf 3326235) (lf 8560145018799807512602) (lf 3326235) (lf 3326235)))) (node (node (node (lf 872488965) (lf 3375461) (lf 127550328864838) (lf 872488965)) (node (lf 55528894341157) (lf 119858847760436) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979639883) (lf 1035947769519194202) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630361895557480490) (lf 1130514568956166192) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187975) (lf 100064014286859) (lf 1187975) (lf 1187975)) (node (lf 58827831894059) (lf 9150548930943806783542) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698586323) (lf 1103512759717183496) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 138003608223832) (lf 2056403) (lf 2056403))) (node (node (lf 47832446984211) (lf 9150404799263056248856) (lf 47832446984211) (lf 47832446984211)) (node (lf 16174686383) (lf 117661435084876) (lf 16174686383) (lf 16174686383)) (node (lf 1558297154224275482) (lf 134702523662358) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227907) (lf 828753600296828940) (lf 3227907) (lf 3227907))) (node (node (lf 10403094669) (lf 819749698637578284) (lf 10403094669) (lf 10403094669)) (node (lf 34638576050203) (lf 1080976069211586636) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 1103478676735262756) (lf 15504007363) (lf 15504007363)) (node (lf 3244331) (lf 8781505953182282924068) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3309935) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 9150539922645040398388) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 1035953267077333092) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833871) (lf 16443179096) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288473609) (lf 15436144742) (lf 3288473609) (lf 3288473609)) (node (lf 3020251173) (lf 14362001466) (lf 3020251173) (lf 3020251173)) (node (lf 1531270608053633044) (lf 138001058463756) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800663) (lf 5903624711100845686792) (lf 8523800663) (lf 8523800663))) (node (node (lf 118209782210711) (lf 10201579544) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482805) (lf 136353669906516) (lf 1482805) (lf 1482805)) (node (lf 1810645) (lf 1130534358420930582) (lf 1810645) (lf 1810645)) (node (lf 3227913) (lf 828750302432985110) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 131952938975276) (lf 2080595991) (lf 2080595991)) (node (lf 12819284126) (lf 8486529211176512684116) (lf 12819284126) (lf 12819284126)) (node (lf 61029942616135) (lf 1130531060825522212) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244351) (lf 909818389160575014) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1188963496839159814) (lf 3506553) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 127005875298467) (lf 8855464075059188760628) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731147) (lf 1103458883646619656) (lf 7449731147) (lf 7449731147)) (node (lf 202317723713640) (lf 1130525565012131902) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 10134659219) (lf 1035945568885194763) (lf 10134659219) (lf 10134659219)) (node (lf 1062946280693858444) (lf 116555346772026) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 47834326425623) (lf 1103469879568367636) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956300009) (lf 6493992579054663139336) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 48930482233353) (lf 8855401009271242670104) (lf 48930482233353) (lf 48930482233353)) (node (lf 11437512784544503578646) (lf 14630764634) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025162959) (lf 1103503964831989786) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178773) (lf 101165136805910) (lf 3178773) (lf 3178773))) (node (node (lf 8191210140627843104918) (lf 8486484153190006341676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042021381) (lf 8486484176279750525014) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108016365787996326) (lf 134701315194918) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3342667) (lf 1044931877553242160) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1106053) (lf 3473755) (lf 1071961172301365310) (lf 1106053)) (node (lf 3422904355) (lf 7896026217641687826484) (lf 3422904355) (lf 3422904355)) (node (lf 12027736550504384708614) (lf 117656200757334) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145189) (lf 1130531061228175402) (lf 16175145189) (lf 16175145189))) (node (node (lf 139271) (lf 83571944439832) (lf 139271) (lf 139271)) (node (lf 15637881009) (lf 125356540198966) (lf 15637881009) (lf 15637881009)) (node (lf 1974417) (lf 1103489669972656136) (lf 1974417) (lf 1974417)) (node (lf 679987) (lf 134705744511046) (lf 679987) (lf 679987))) (node (node (lf 117110136283283) (lf 774702707247513624) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 125351439925306) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769429) (lf 1130531059751780372) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884563640414) (lf 7010429357724455305228) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 50031738740763) (lf 83571340296216) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622839) (lf 16107159664) (lf 16711622839) (lf 16711622839)) (node (lf 15101304993) (lf 1103492970118201376) (lf 15101304993) (lf 15101304993)) (node (lf 3277089) (lf 101165807894560) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409392645) (lf 3506533) (lf 1044946171204403274) (lf 1409392645)) (node (lf 12148056227) (lf 12080463924) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385855918090) (lf 9150666044325327929434) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676941) (lf 1130525564072607792) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302663) (lf 126452897726522) (lf 1302663) (lf 1302663)) (node (lf 90068884532267570048622602) (lf 8412724203990356328502) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14430134467) (lf 1130485979237498892) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 138004682096728) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546404981246148614) (lf 1116976278525132824) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16174686353) (lf 126457528238156) (lf 16174686353) (lf 16174686353)) (node (lf 9224371956933029675210) (lf 1103489670912180246) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293443) (lf 1044912086343942156) (lf 3293443) (lf 3293443))) (node (node (lf 14832377997) (lf 94565114003500) (lf 14832377997) (lf 14832377997)) (node (lf 434221) (lf 8486466160781729382484) (lf 434221) (lf 434221)) (node (lf 1603338648727339076) (lf 1103486373316771876) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3211569) (lf 855785095410728998) (lf 3211569) (lf 3211569)))) (node (node (node (lf 73735) (lf 3457393) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 8412679166894570913844) (lf 56628540137507) (lf 56628540137507)) (node (lf 182524098150412) (lf 9150666049822886068324) (lf 182524098150412) (lf 182524098150412)) (node (lf 69826438291535) (lf 138004280049768) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11879456909) (lf 16107044871) (lf 11879456909) (lf 11879456909)) (node (lf 26941055082509) (lf 15435874362) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098999269653364932) (lf 1130511268005314572) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986667575) (lf 828744803935240200) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551489900678) (lf 8265096191712208519192) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1387137825643986964) (lf 125358687682646) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701915) (lf 1130496975293464602) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178765) (lf 8560009908611962896406) (lf 3178765) (lf 3178765))) (node (node (lf 6375596055) (lf 918828890439909420) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 1035944469642133588) (lf 1597507) (lf 1597507)) (node (lf 61029808365607) (lf 1130496976098770982) (lf 61029808365607) (lf 61029808365607)) (node (lf 3195205) (lf 8781559997477323096102) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253513) (lf 3416479) (lf 1253513) (lf 1253513)) (node (lf 12416508069) (lf 9150620987438333214772) (lf 12416508069) (lf 12416508069)) (node (lf 1695947) (lf 1103464381204840456) (lf 1695947) (lf 1695947)) (node (lf 16175194349) (lf 1130534361105285182) (lf 16175194349) (lf 16175194349))) (node (node (lf 10403111059) (lf 1117012563415990362) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 981902372551442490) (lf 4228259887) (lf 4228259887)) (node (lf 103367511405016791359471638) (lf 1103473178103300116) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9445854497302812360888) (lf 101164197281800) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 84122774184073) (lf 981868290106933272) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091751) (lf 131956428636256) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008928926708973774) (lf 1130534358689366042) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162391) (lf 855766398478565398) (lf 3162391) (lf 3162391))) (node (node (lf 10625756950164884619280) (lf 8486511174787770613804) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13758931139) (lf 8412724221582542372950) (lf 13758931139) (lf 13758931139)) (node (lf 66527500755045) (lf 1103509463195516966) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457357) (lf 12348751942) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 90117) (lf 3490133) (lf 122058139484248) (lf 90117)) (node (lf 123705863954585) (lf 8855473077860397006892) (lf 123705863954585) (lf 123705863954585)) (node (lf 14295867589) (lf 1008923972731666518) (lf 14295867589) (lf 14295867589)) (node (lf 132506789404901) (lf 1130500274902138922) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 15637815463) (lf 12214288438) (lf 15637815463) (lf 15637815463)) (node (lf 16040845519) (lf 1103472077786349576) (lf 16040845519) (lf 16040845519)) (node (lf 16175177961) (lf 1130525565414785092) (lf 16175177961) (lf 16175177961))) (node (node (lf 46730922074131) (lf 1080990361923141643) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243495) (lf 1026940568519524410) (lf 4228243495) (lf 4228243495)) (node (lf 122060220809366) (lf 134702523645972) (lf 122060220809366) (lf 122060220809366)) (node (lf 2105595) (lf 999873890375893000) (lf 2105595) (lf 2105595))) (node (node (lf 88520954912905) (lf 1008889887871205400) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802505322647) (lf 131956697071716) (lf 135802505322647) (lf 135802505322647)) (node (lf 1004422578034032798) (lf 1130496975696117792) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326231) (lf 1044917583901933590) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335431) (lf 3318163) (lf 1071961172301512766) (lf 1335431)) (node (lf 11476983971) (lf 1008905279020417076) (lf 11476983971) (lf 11476983971)) (node (lf 15637979273) (lf 8486511200076538052698) (lf 15637979273) (lf 15637979273)) (node (lf 16712081641) (lf 1103486374122078256) (lf 16712081641) (lf 16712081641))) (node (node (lf 385035) (lf 963869285364187188) (lf 385035) (lf 385035)) (node (lf 1044931881714614408) (lf 12214845494) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 6107603027) (lf 1130514566271811592) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 138002265997386) (lf 2007251) (lf 2007251))) (node (node (lf 12147925125) (lf 8412526029114077249560) (lf 12147925125) (lf 12147925125)) (node (lf 1369121227842879504) (lf 131948912394298) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12691792317210438565912) (lf 1103469879702585366) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 17249018081) (lf 8191020978444014092300) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590957989897410068490) (lf 8264952087519248678956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1116994424628740248) (lf 1035940071595622476) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7181475939) (lf 1103509462792863776) (lf 7181475939) (lf 7181475939)) (node (lf 3211559) (lf 999887084515426336) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3359083) (lf 8781695136252470034526) (lf 4630814725)) (node (lf 11611185285) (lf 8486421107193269551156) (lf 11611185285) (lf 11611185285)) (node (lf 120410416439491) (lf 1035951068054077536) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856929895) (lf 134702926594110) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695919) (lf 14362402902) (lf 1695919) (lf 1695919)) (node (lf 11678351531) (lf 8855473083357955145782) (lf 11678351531) (lf 11678351531)) (node (lf 1744981) (lf 1130493675819008012) (lf 1744981) (lf 1744981)) (node (lf 2007221) (lf 1103512766159634536) (lf 2007221) (lf 2007221))) (node (node (lf 118207768879251) (lf 119856968712216) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959873587) (lf 117661971955796) (lf 3959873587) (lf 3959873587)) (node (lf 15101305051) (lf 1130514567211335702) (lf 15101305051) (lf 15101305051)) (node (lf 3449251) (lf 828750302298767380) (lf 3449251) (lf 3449251))) (node (node (lf 120956615032972) (lf 116559775957036) (lf 120956615032972) (lf 120956615032972)) (node (lf 69823216672799) (lf 9150566961834990714964) (lf 69823216672799) (lf 69823216672799)) (node (lf 9003074085041039229124) (lf 1103492970386636836) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3506485) (lf 999900283486847014) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1237127) (lf 3506547) (lf 1237127) (lf 1237127)) (node (lf 10847144912193109417990) (lf 8855419039062914973748) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15906480325) (lf 126452293779558) (lf 15906480325) (lf 15906480325)) (node (lf 131957436235950) (lf 134702925660222) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 11879587985) (lf 1117004866834595916) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 1008918473160097850) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 134699570364428) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 8781325793804024987656) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945346069) (lf 9150539907251877609496) (lf 48929945346069) (lf 48929945346069)) (node (lf 1098979476296319124) (lf 14362329174) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 69825364418639) (lf 1103486372645683226) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326221) (lf 828753600967917590) (lf 3326221) (lf 3326221))) (node (node (lf 14966595743) (lf 8043744281021662281772) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 1117009263874359380) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 1103486373450989606) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227975) (lf 8781650069469870669862) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3490135) (lf 1071984267011932264) (lf 155659)) (node (lf 1008894837821472912) (lf 1116987273641803820) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15369543813) (lf 9150611998930776129622) (lf 15369543813) (lf 15369543813)) (node (lf 16175145191) (lf 1130511270018580522) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887797121270329483274) (lf 819738704125280280) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12416589989) (lf 100062672142390) (lf 12416589989) (lf 12416589989)) (node (lf 1843405) (lf 1130496974085505032) (lf 1843405) (lf 1843405)) (node (lf 17248952497) (lf 1130534361507938372) (lf 17248952497) (lf 17248952497))) (node (node (lf 10182836929063844724740) (lf 94568200896536) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879702695) (lf 119855223881786) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568553951382) (lf 1103489670777962516) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105581) (lf 5682263784414951669772) (lf 2105581) (lf 2105581))) (node (node (lf 6789122479188201341064) (lf 9150611964845915668504) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653869361651925142) (lf 131956831289446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457315872) (lf 138001058627616) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244315) (lf 1071939182068957206) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3440993) (lf 1044946171204288582) (lf 1597603)) (node (lf 15235113123) (lf 112162266251316) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 1026940570264436826) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076604459) (lf 134701986136112) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647199) (lf 12214919222) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 9150539923744552026166) (lf 1400875) (lf 1400875)) (node (lf 5839151171) (lf 1130525561388253192) (lf 5839151171) (lf 5839151171)) (node (lf 2023635) (lf 1103512764146368586) (lf 2023635) (lf 2023635))) (node (node (lf 7822230218758660702340) (lf 100065759117336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1369155862660497424) (lf 131949851967546) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 52232909905995) (lf 1130496975025029142) (lf 52232909905995) (lf 52232909905995)) (node (lf 3187075) (lf 6272568601973985820684) (lf 3187075) (lf 3187075))) (node (node (lf 119857371898002) (lf 810742499382820908) (lf 119857371898002) (lf 119857371898002)) (node (lf 3959840811) (lf 1080976068272013388) (lf 3959840811) (lf 3959840811)) (node (lf 15504023779) (lf 1130494776941264932) (lf 15504023779) (lf 15504023779)) (node (lf 3326247) (lf 765702102512386084) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3211631) (lf 11074117765) (lf 11074117765)) (node (lf 15369281669) (lf 8412670159695316156468) (lf 15369281669) (lf 15369281669)) (node (lf 119860459299010) (lf 1035953265735155812) (lf 119860459299010) (lf 119860459299010)) (node (lf 69826572574823) (lf 16845832262) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731789) (lf 15301927012) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 1116992771602710582) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531272257522516036) (lf 1103478675124649996) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121147479) (lf 6272523563778688778248) (lf 8121147479) (lf 8121147479))) (node (node (lf 100615985488019) (lf 10201415704) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388643) (lf 126458065109076) (lf 12282388643) (lf 12282388643)) (node (lf 15101305045) (lf 1130525562327777302) (lf 15101305045) (lf 15101305045)) (node (lf 3383707) (lf 855765298966937620) (lf 3383707) (lf 3383707))) (node (node (lf 2214846487) (lf 125355869110316) (lf 2214846487) (lf 2214846487)) (node (lf 96114251522628260181950494) (lf 8855446078252865290324) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9003074085041038983332) (lf 1103503965503078436) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522871) (lf 855775194571587622) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9739988966106397196292) (lf 3424633) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 9150593965840568942644) (lf 12282355879) (lf 12282355879)) (node (lf 1695823) (lf 1117024657037197418) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 134702925807678) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1543675923) (lf 981902375571374166) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693907620) (lf 1008922871206674490) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232775720983) (lf 1130534357749841932) (lf 52232775720983) (lf 52232775720983)) (node (lf 206716307161192) (lf 8560009900915381501960) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143619751945) (lf 8412679151501408124952) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307581975) (lf 14630600794) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195735) (lf 137999044624410) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260687) (lf 6494019608349008805910) (lf 3260687) (lf 3260687))) (node (node (lf 12819095703) (lf 963864886713696300) (lf 12819095703) (lf 12819095703)) (node (lf 1017928978064244931) (lf 1117009264277127252) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 9076870068535266394278) (lf 134701315047462) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162443) (lf 101166881636400) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548883) (lf 3342681) (lf 104459510792254) (lf 548883)) (node (lf 2886000675) (lf 1116987274044571692) (lf 2886000675) (lf 2886000675)) (node (lf 56630687948871) (lf 9150621006130030886998) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908967) (lf 138000118513706) (lf 1908967) (lf 1908967))) (node (node (lf 13758734477) (lf 963853892201398296) (lf 13758734477) (lf 13758734477)) (node (lf 15637880997) (lf 117659958689846) (lf 15637880997) (lf 15637880997)) (node (lf 16174915729) (lf 138001058430984) (lf 16174915729) (lf 16174915729)) (node (lf 974899) (lf 16845045830) (lf 974899) (lf 974899))) (node (node (lf 99516071190675) (lf 8264916047727113371672) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 1117015860944044090) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769431) (lf 134700107235348) (lf 66526963769431) (lf 66526963769431)) (node (lf 1941725) (lf 6272559594774731063308) (lf 1941725) (lf 1941725))) (node (node (lf 828750302635278472) (lf 1035911485635477528) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416639157) (lf 16643981418) (lf 12416639157) (lf 12416639157)) (node (lf 17248821471) (lf 1130511269347491872) (lf 17248821471) (lf 17248821471)) (node (lf 3178785) (lf 1044919782925336602) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409359877) (lf 3391845) (lf 130849266401350) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 123157382692916) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979607107) (lf 1080983764853407834) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177957) (lf 134701986283568) (lf 16175177957) (lf 16175177957))) (node (node (lf 1302673) (lf 475147) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 963870384271835190) (lf 58827831861283) (lf 58827831861283)) (node (lf 14295916739) (lf 1130534357481406472) (lf 14295916739) (lf 14295916739)) (node (lf 2056371) (lf 134705744511064) (lf 2056371) (lf 2056371))) (node (node (lf 47832447049751) (lf 10201022488) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879686289) (lf 119860458373196) (lf 11879686289) (lf 11879686289)) (node (lf 1558295504352788506) (lf 138001058545686) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3252619) (lf 765688908372852748) (lf 3252619) (lf 3252619))) (node (node (lf 14832328845) (lf 11543199788) (lf 14832328845) (lf 14832328845)) (node (lf 11584834533905444192282) (lf 1117004866230616140) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15504007331) (lf 1130500274499485732) (lf 15504007331) (lf 15504007331)) (node (lf 3260715) (lf 1044925280483475492) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 3375473) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436549) (lf 954862085505450036) (lf 125906229436549) (lf 125906229436549)) (node (lf 182524098199620) (lf 1080989262411546724) (lf 182524098199620) (lf 182524098199620)) (node (lf 61030076833839) (lf 134705074077790) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288604689) (lf 15435874315) (lf 3288604689) (lf 3288604689)) (node (lf 24741897609229) (lf 14630469690) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522401300) (lf 1103486371706159116) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523800631) (lf 828743704423596040) (lf 8523800631) (lf 8523800631))) (node (node (lf 6715326495144419672198) (lf 918817893981454360) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557187621) (lf 14228111444) (lf 3557187621) (lf 3557187621)) (node (lf 1810637) (lf 1130491477735243802) (lf 1810637) (lf 1810637)) (node (lf 3260681) (lf 7010483406417541988374) (lf 3260681) (lf 3260681))) (node (node (lf 4228112411) (lf 136350985551916) (lf 4228112411) (lf 4228112411)) (node (lf 12819218590) (lf 8855464092651374805076) (lf 12819218590) (lf 12819218590)) (node (lf 61029942616103) (lf 1103512761596231716) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277119) (lf 91265371258918) (lf 3277119) (lf 3277119)))) (node (node (node (lf 10268778629) (lf 3539321) (lf 10268778629) (lf 10268778629)) (node (lf 127005875364007) (lf 9150611980239078457396) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989319) (lf 1130480481410842632) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792662138928) (lf 1103509464806129726) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10403094675) (lf 1117010364392734806) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 1080980466318344250) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 1130491477332590612) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956299961) (lf 828753600028393480) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10330573015638421454868) (lf 9150548914451132366872) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11437512780695877238806) (lf 125359358771296) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025162911) (lf 1130525562596212762) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195157) (lf 999900282413105174) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 981879283881033772) (lf 1318945) (lf 1318945)) (node (lf 11953868503918561476612) (lf 981902373625217110) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1108016365720846502) (lf 137999850078246) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375437) (lf 104465953390654) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 909831584239665214) (lf 1204357)) (node (lf 11208532131) (lf 8486322028001467220020) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504854511622) (lf 9150666042126304673878) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16712016101) (lf 1103512761998884906) (lf 16712016101) (lf 16712016101))) (node (node (lf 253969) (lf 94561892663303) (lf 253969) (lf 253969)) (node (lf 15637815433) (lf 126456051843126) (lf 15637815433) (lf 15637815433)) (node (lf 16175079569) (lf 1130511267736879112) (lf 16175079569) (lf 16175079569)) (node (lf 1666396739890462770) (lf 138004279394374) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10268876933) (lf 98966247473176) (lf 10268876933) (lf 10268876933)) (node (lf 16040583343) (lf 1117018059967332410) (lf 16040583343) (lf 16040583343)) (node (lf 53332287332377) (lf 1103512760522489876) (lf 53332287332377) (lf 53332287332377)) (node (lf 1720444884563640382) (lf 7231790286609372577804) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 50031738707987) (lf 9150666008041444212760) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416622745) (lf 16644030584) (lf 12416622745) (lf 12416622745)) (node (lf 17248821409) (lf 1130514567882424352) (lf 17248821409) (lf 17248821409)) (node (lf 3326241) (lf 1044936279357980704) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2483134469) (lf 3359079) (lf 1071967769371279434) (lf 2483134469)) (node (lf 15369281699) (lf 131953475846196) (lf 15369281699) (lf 15369281699)) (node (lf 99740291233317385788735498) (lf 1080983765792981082) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 1103509463866605616) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433735) (lf 7114014727) (lf 1433735) (lf 1433735)) (node (lf 90068884532267569981440010) (lf 8486529194683838267446) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134419) (lf 1130488178260787212) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 1103509466953613406) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84023517546408279848181766) (lf 83571339903000) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1080961229026328720) (lf 13691076684) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9224371956933029675162) (lf 1130511268676403222) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 5903633724897170210836) (lf 3318163) (lf 3318163))) (node (node (lf 14832279693) (lf 1080958476085575724) (lf 14832279693) (lf 14832279693)) (node (lf 1564735) (lf 963886875604074580) (lf 1564735) (lf 1564735)) (node (lf 1603338648727339044) (lf 1130507971080994852) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244337) (lf 882806693175001126) (lf 3244337) (lf 3244337)))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 9150548929844295155764) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980293) (lf 1080989263351119972) (lf 13758980293) (lf 13758980293)) (node (lf 110620845065368920025317422) (lf 134706147819630) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187981) (lf 16107233392) (lf 1187981) (lf 1187981)) (node (lf 97318390292645) (lf 868410) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098999269653364884) (lf 134699570216972) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130791) (lf 7010438362724686807048) (lf 16712130791) (lf 16712130791))) (node (node (lf 7896026205551422750854) (lf 8412670144302153367576) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973740197) (lf 126458199326806) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332690001999) (lf 1103478676064174106) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195149) (lf 8781370837496880168982) (lf 3195149) (lf 3195149))) (node (node (lf 6375858207) (lf 7896161321232462676012) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 8855473099850629562452) (lf 4765294659) (lf 4765294659)) (node (lf 56631493189671) (lf 1103478676869480486) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227973) (lf 999890383050309670) (lf 3227973) (lf 3227973)))) (node (node (node (lf 106507) (lf 3359103) (lf 106507) (lf 106507)) (node (lf 11208532105) (lf 1035926878798266420) (lf 11208532105) (lf 11208532105)) (node (lf 1827023) (lf 1130485978969063432) (lf 1827023) (lf 1827023)) (node (lf 16175194345) (lf 134703328313412) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013723795) (lf 119855223881735) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 1008923970718318650) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038389123694614) (lf 1130494775867523092) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058410315284664) (lf 855758701897170952) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715094462613) (lf 8412724187497681911832) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091735) (lf 136354475212896) (lf 105015777091735) (lf 105015777091735)) (node (lf 8265145767599913156766) (lf 1103472079396962336) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211543) (lf 8191210135125922136086) (lf 3211543) (lf 3211543))) (node (node (lf 1297089471455674384) (lf 9150593961442522431532) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14295802051) (lf 8486511197877514797142) (lf 14295802051) (lf 14295802051)) (node (lf 66528037642343) (lf 1130531060959739942) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490125) (lf 122058139484230) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 127555697705048) (lf 155653)) (node (lf 10805780625) (lf 9150620983040286703660) (lf 10805780625) (lf 10805780625)) (node (lf 15369609413) (lf 8486529212276024311894) (lf 15369609413) (lf 15369609413)) (node (lf 15638257893) (lf 134702523826218) (lf 15638257893) (lf 15638257893))) (node (node (lf 9887652990688889487364) (lf 3506559) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416508041) (lf 963870381587251254) (lf 12416508041) (lf 12416508041)) (node (lf 1695949) (lf 1130493675550572552) (lf 1695949) (lf 1695949)) (node (lf 16175177905) (lf 1103509465208782916) (lf 16175177905) (lf 16175177905))) (node (node (lf 46730922074117) (lf 126452897923174) (lf 46730922074117) (lf 46730922074117)) (node (lf 7449468967) (lf 1035947767908483130) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568553951382) (lf 138001058529300) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056429) (lf 1044909887320686600) (lf 2056429) (lf 2056429))) (node (node (lf 101715631349909) (lf 8486529178191163850776) (lf 101715631349909) (lf 101715631349909)) (node (lf 135801968320663) (lf 136354743648356) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843297) (lf 1103478676466827296) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 1071939182068809750) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597575) (lf 3342687) (lf 8560289153779092930622) (lf 1597575)) (node (lf 12013854883) (lf 1035926877187293236) (lf 12013854883) (lf 12013854883)) (node (lf 1908873) (lf 9150593986731289870426) (lf 1908873) (lf 1908873)) (node (lf 1974505) (lf 1130507971886301232) (lf 1974505) (lf 1974505))) (node (node (lf 647179) (lf 1116991672695062580) (lf 647179) (lf 647179)) (node (lf 1044936279761125512) (lf 918834386655871030) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5704933443) (lf 134699301928968) (lf 5704933443) (lf 5704933443)) (node (lf 2007219) (lf 1130525565817438282) (lf 2007219) (lf 2007219))) (node (node (lf 14295408773) (lf 8486313005409049673752) (lf 14295408773) (lf 14295408773)) (node (lf 1369155862660497452) (lf 136347495776314) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 12691900403601495457816) (lf 1130491477466808342) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 17248952545) (lf 8559955859918876213260) (lf 17248952545) (lf 17248952545))) (node (node (lf 10671579283) (lf 8486313016404165951532) (lf 10671579283) (lf 10671579283)) (node (lf 4228341811) (lf 8855473095452583051340) (lf 4228341811) (lf 4228341811)) (node (lf 6778806307) (lf 1130531060557086752) (lf 6778806307) (lf 6778806307)) (node (lf 3227943) (lf 1044923081460219936) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3391851) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 8855355988668131672116) (lf 15369347237) (lf 15369347237)) (node (lf 981897982156300482) (lf 1117015860944126048) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 69826572574827) (lf 138001461477438) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 927837191354318982) (lf 14630838362) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11544125602) (lf 1035927978309894198) (lf 11544125602) (lf 11544125602)) (node (lf 48933972369477) (lf 1130494775330652172) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 1130534363923857512) (lf 2023543) (lf 2023543))) (node (node (lf 100615985504407) (lf 123155503644696) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282405043) (lf 119860995244116) (lf 12282405043) (lf 12282405043)) (node (lf 14832853205) (lf 134700241453078) (lf 14832853205) (lf 14832853205)) (node (lf 3482023) (lf 720657310145576980) (lf 3482023) (lf 3482023))) (node (node (lf 120957017686156) (lf 117659287601196) (lf 120957017686156) (lf 120957017686156)) (node (lf 11732412989545260630046) (lf 8412724220483030745172) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9003074085041039229092) (lf 1130514568150859812) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359031) (lf 1044936279760633894) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 981883683269722164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758931085) (lf 9150666050922397696102) (lf 13758931085) (lf 13758931085)) (node (lf 1080995317645164718) (lf 138001460543550) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1319057) (lf 963886877550231636) (lf 1319057) (lf 1319057)) (node (lf 130304007577741) (lf 1035940071326974010) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106587207) (lf 1130525561656688652) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 828750301493461000) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619768329) (lf 954846692342661144) (lf 18143619768329) (lf 18143619768329)) (node (lf 1098977826827436180) (lf 123159932829786) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 105784551419033653416149022) (lf 1130507970409906202) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162383) (lf 747680006213517334) (lf 3162383) (lf 3162383))) (node (node (lf 10671579287) (lf 8265105209906579554348) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 116556689129556) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526567) (lf 1130507971215212582) (lf 131407143526567) (lf 131407143526567)) (node (lf 3260743) (lf 792726998811541546) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3178841) (lf 882809986475393086) (lf 286731)) (node (lf 1335331) (lf 94566456573996) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 1026938371241181270) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175145191) (lf 138000118366250) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887797121270128132100) (lf 83571943882776) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879620745) (lf 100064014319670) (lf 11879620745) (lf 11879620745)) (node (lf 1974477) (lf 1103478674856214536) (lf 1974477) (lf 1974477)) (node (lf 9445818464107210014896) (lf 134703730999366) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10182981044251920580612) (lf 7822194189957278826520) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819243183) (lf 1026943867054456890) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348821) (lf 134700107087892) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105565) (lf 5903624713299868942348) (lf 2105565) (lf 2105565))) (node (node (lf 720660063086346376) (lf 1026904286380720152) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9076626847213796245654) (lf 136354877866086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556818464) (lf 1103486373048336416) (lf 193520556818464) (lf 193520556818464)) (node (lf 3277083) (lf 8560289131788860375062) (lf 3277083) (lf 3277083)))) (node (node (node (lf 873787397950718084) (lf 3490145) (lf 1071967769371164742) (lf 873787397950718084)) (node (lf 8338730055520019054755) (lf 116560312827956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 1035947768177016922) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098570) (lf 138000521019440) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647215) (lf 12214255627) (lf 647215) (lf 647215)) (node (lf 58827026571307) (lf 8043744286519220420662) (lf 58827026571307) (lf 58827026571307)) (node (lf 5839151123) (lf 1103509461182251016) (lf 5839151123) (lf 5839151123)) (node (lf 2023603) (lf 1130534361910591562) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 7822239225953552613400) (lf 1237015) (lf 1237015)) (node (lf 11879702701) (lf 136347898544186) (lf 11879702701) (lf 11879702701)) (node (lf 52232909840411) (lf 1103478675795738646) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 6493929530858903093260) (lf 3195139) (lf 3195139))) (node (node (lf 10805797013) (lf 100067101294636) (lf 10805797013) (lf 10805797013)) (node (lf 3959775259) (lf 112158642618444) (lf 3959775259) (lf 3959775259)) (node (lf 15369789635) (lf 1103475378200330276) (lf 15369789635) (lf 15369789635)) (node (lf 3162411) (lf 792723700276658212) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 8486457135990288580660) (lf 99517413499013) (lf 99517413499013)) (node (lf 119860593516738) (lf 8855473108646722584676) (lf 119860593516738) (lf 119860593516738)) (node (lf 69826572574799) (lf 134703731900490) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288473613) (lf 15301640203) (lf 3288473613) (lf 3288473613)) (node (lf 3288703019) (lf 13690830906) (lf 3288703019) (lf 3288703019)) (node (lf 1531272257522515988) (lf 1130500272888872972) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121147447) (lf 6493884492663606050824) (lf 8121147447) (lf 8121147447))) (node (node (lf 118208171532435) (lf 131951596797976) (lf 118208171532435) (lf 118208171532435)) (node (lf 12282388627) (lf 14227947604) (lf 12282388627) (lf 12282388627)) (node (lf 1843421) (lf 1103509462121775126) (lf 1843421) (lf 1843421)) (node (lf 3178761) (lf 999880487445512212) (lf 3178761) (lf 3178761))) (node (node (lf 4228128799) (lf 126455380754476) (lf 4228128799) (lf 4228128799)) (node (lf 105015575691422) (lf 9150593983432754987092) (lf 105015575691422) (lf 105015575691422)) (node (lf 1892455) (lf 1130525563267301412) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 8560145025396877279270) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188959098322862084) (lf 3449251) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503581351) (lf 1008905281033994292) (lf 15503581351) (lf 15503581351)) (node (lf 5302214727) (lf 136347898544234) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 138001460691006) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 1008923973335646294) (lf 1812111379) (lf 1812111379)) (node (lf 1062946280693907596) (lf 1026937269984591930) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48934106488855) (lf 1103464382010146836) (lf 48934106488855) (lf 48934106488855)) (node (lf 206716307161176) (lf 8781370829800298774536) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48930482233365) (lf 8486466127796380549144) (lf 48930482233365) (lf 48930482233365)) (node (lf 11437260579116744491030) (lf 131956025983066) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123710025195727) (lf 1130514567479771162) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293455) (lf 792716003695263766) (lf 3293455) (lf 3293455))) (node (node (lf 14966579351) (lf 8265123224305089069100) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 8265123247394833252438) (lf 1613893) (lf 1613893)) (node (lf 1071984270166999206) (lf 137999849930790) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3195211) (lf 855780692129726512) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548899) (lf 3391835) (lf 999903577189695550) (lf 548899)) (node (lf 3422871587) (lf 100067638165556) (lf 3422871587) (lf 3422871587)) (node (lf 12027664488512300269574) (lf 1035945570495938646) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803301) (lf 1130525563669954602) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 918828891648401540) (lf 1008889888475185176) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15637717129) (lf 119858981978166) (lf 15637717129) (lf 15637717129)) (node (lf 1974497) (lf 1103486371437723656) (lf 1974497) (lf 1974497)) (node (lf 811091) (lf 134705073340486) (lf 811091) (lf 811091))) (node (node (lf 12147925139) (lf 774702705905336344) (lf 12147925139) (lf 12147925139)) (node (lf 16040452267) (lf 123153758814266) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348761) (lf 1130525562193559572) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153058959936815324) (lf 6493920523659648335884) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 828750302635262088) (lf 1080947480969691160) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 101717107974297) (lf 1032298) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321377) (lf 134700912394272) (lf 15101321377) (lf 15101321377)) (node (lf 3211553) (lf 828753601639006240) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483101701) (lf 3424613) (lf 1044957166320730182) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 125356405981236) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 1117012562409242714) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177933) (lf 138000521166896) (lf 16175177933) (lf 16175177933))) (node (node (lf 1433745) (lf 117656804573242) (lf 1433745) (lf 1433745)) (node (lf 90067113590792198824411146) (lf 8486484158687564480566) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 1103463281961631756) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 138004279394392) (lf 1859795) (lf 1859795))) (node (node (lf 84022336846697872777953286) (lf 1008889885857628184) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686381) (lf 123158993305676) (lf 16174686381) (lf 16174686381)) (node (lf 122610245066955) (lf 1103486372377247766) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 792710506137124876) (lf 3260675) (lf 3260675))) (node (node (lf 10805747853) (lf 963864884029112364) (lf 10805747853) (lf 10805747853)) (node (lf 483381) (lf 8265105231896812109908) (lf 483381) (lf 483381)) (node (lf 1035953273856082082) (lf 134702523777060) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309867) (lf 828755801064947750) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7231862348606289805445) (lf 3408241) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 8043744285419708792884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 182524098199564) (lf 1117018059967381604) (lf 182524098199564) (lf 182524098199564)) (node (lf 69826438324303) (lf 138003608961118) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9731940489) (lf 868359) (lf 9731940489) (lf 9731940489)) (node (lf 3020251149) (lf 15033172026) (lf 3020251149) (lf 3020251149)) (node (lf 117112149942421) (lf 1130507969470382092) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 666607517547266056) (lf 7986798679) (lf 7986798679))) (node (node (lf 7895918115861830975622) (lf 918817895323631640) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 29140480991253) (lf 119861129461846) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826911) (lf 1130493676758532122) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 720658409657204758) (lf 3293449) (lf 3293449))) (node (node (lf 6375596059) (lf 11543756844) (lf 6375596059) (lf 6375596059)) (node (lf 105015575691422) (lf 9150611997831264501844) (lf 105015575691422) (lf 105015575691422)) (node (lf 57731273252903) (lf 1130534359360454692) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 999890383050162214) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (node (lf 8486322024707295297670) (lf 1035926877456089140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 1103463281693196296) (lf 7449731143) (lf 7449731143)) (node (lf 202317723713584) (lf 1130531062570352702) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12013707411) (lf 117656804900950) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 1117009263874179130) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151174) (lf 1103472078591655956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956185273) (lf 6494019600652427411464) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330573011789929414664) (lf 963853891597418520) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544503480342) (lf 126458870415456) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610245099727) (lf 1103509462390210586) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227925) (lf 1044936278686892054) (lf 3227925) (lf 3227925))) (node (node (lf 53328528744465) (lf 9150566939844758159404) (lf 53328528744465) (lf 53328528744465)) (node (lf 11953940561512599404548) (lf 9150566962934502342742) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1908841) (lf 1103503965637296166) (lf 1908841) (lf 1908841)) (node (lf 3391821) (lf 1044939579503476798) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3211615) (lf 8560199081786545356862) (lf 1335429)) (node (lf 11476967587) (lf 8855256909476329340980) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 1080981566769725526) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016101) (lf 1130534359763107882) (lf 16712016101) (lf 16712016101))) (node (node (lf 385041) (lf 11543830572) (lf 385041) (lf 385041)) (node (lf 15637880969) (lf 12214681654) (lf 15637880969) (lf 15637880969)) (node (lf 1080987069697327248) (lf 134699301781512) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 2023669) (lf 134706147213382) (lf 2023669) (lf 2023669))) (node (node (lf 12147957909) (lf 7822230218754297856024) (lf 12147957909) (lf 12147957909)) (node (lf 8781505959783715651750) (lf 126450951569466) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426865689) (lf 1130534358286712852) (lf 66526426865689) (lf 66526426865689)) (node (lf 1720444884563509310) (lf 666609715362562060) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10404224882845061103626) (lf 1116976278928293912) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 16711622837) (lf 963882477557563468) (lf 16711622837) (lf 16711622837)) (node (lf 1153045214564941984) (lf 134700912541728) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195173) (lf 855771896036704288) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3457383) (lf 8781695125257353756746) (lf 4630618117)) (node (lf 99517413499043) (lf 136351522422836) (lf 99517413499043) (lf 99517413499043)) (node (lf 113813212455107) (lf 1117012562812010586) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906480301) (lf 1130531061630828592) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695879) (lf 9060728890) (lf 1695879) (lf 1695879)) (node (lf 96218878664867) (lf 1026920777712959542) (lf 96218878664867) (lf 96218878664867)) (node (lf 14698569923) (lf 1103469879031496716) (lf 14698569923) (lf 14698569923)) (node (lf 2040053) (lf 1130531064717836382) (lf 2040053) (lf 2040053))) (node (node (lf 84023517546408279781031942) (lf 112160387203096) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466419) (lf 131955086458956) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 134700241305622) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326211) (lf 828744804740546580) (lf 3326211) (lf 3326211))) (node (node (lf 87971266199692) (lf 1116987273641410604) (lf 87971266199692) (lf 87971266199692)) (node (lf 34638576148527) (lf 8855401042256591503444) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134550210374361710628) (lf 1103489671851704356) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3260721) (lf 101166210400294) (lf 3260721) (lf 3260721)))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 10846928735012479320070) (lf 963869284760207412) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13758980237) (lf 1117018060370149476) (lf 13758980237) (lf 13758980237)) (node (lf 132507192058063) (lf 138004682702958) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805715081) (lf 16644104312) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292621) (lf 16107044922) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098995421161226388) (lf 137998105100300) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130775) (lf 675614716802023432) (lf 16712130775) (lf 16712130775))) (node (node (lf 1253401) (lf 8486457120597125791768) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 14362165334) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825498701911) (lf 1130500273828397082) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244301) (lf 6272631657866327261206) (lf 3244301) (lf 3244301))) (node (node (lf 10805829787) (lf 8265096202707324796972) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 9150621005030519259220) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 1130500274633703462) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342661) (lf 1044926379995103270) (lf 3342661) (lf 3342661)))) (node (node (node (lf 221195) (lf 3383707) (lf 221195) (lf 221195)) (node (lf 15637733541) (lf 9150666023434607001652) (lf 15637733541) (lf 15637733541)) (node (lf 1958095) (lf 1130488177992351752) (lf 1958095) (lf 1958095)) (node (lf 132507192074417) (lf 1103492972534120516) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161207443) (lf 119855828156506) (lf 14161207443) (lf 14161207443)) (node (lf 3154468903) (lf 1026938369496236090) (lf 3154468903) (lf 3154468903)) (node (lf 122609976631447) (lf 1130496974890811412) (lf 122609976631447) (lf 122609976631447)) (node (lf 1121531563521933496) (lf 8191210127429340741640) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88520954929289) (lf 8486511163792654336024) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107859607) (lf 15033417824) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008928926708973726) (lf 1130493677161185312) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227927) (lf 8560145016600784257046) (lf 3227927) (lf 3227927))) (node (node (lf 10625756950164884619280) (lf 8486529189186280128556) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15369543875) (lf 1008923971389489238) (lf 15369543875) (lf 15369543875)) (node (lf 66528037642341) (lf 1103512761730449446) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375445) (lf 127555697705030) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 286725) (lf 3408215) (lf 130854232637528) (lf 286725)) (node (lf 15100813465) (lf 1035922480751755308) (lf 15100813465) (lf 15100813465)) (node (lf 15369674949) (lf 1026938369899003990) (lf 15369674949) (lf 15369674949)) (node (lf 15638257893) (lf 138001058709546) (lf 15638257893) (lf 15638257893))) (node (node (lf 9887797105876965343236) (lf 136348502523915) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15637880999) (lf 981884780365168694) (lf 15637880999) (lf 15637880999)) (node (lf 1843407) (lf 1103473177297993736) (lf 1843407) (lf 1843407)) (node (lf 17248952553) (lf 1130531062973005892) (lf 17248952553) (lf 17248952553))) (node (node (lf 46732801155093) (lf 126452293746699) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 119853881704506) (lf 7449600047) (lf 7449600047)) (node (lf 135254360342678) (lf 1103486372243030036) (lf 135254360342678) (lf 135254360342678)) (node (lf 2056413) (lf 1071931485487562760) (lf 2056413) (lf 2056413))) (node (node (lf 101715094446217) (lf 1026904285038542872) (lf 101715094446217) (lf 101715094446217)) (node (lf 7010591510958326464662) (lf 15301853284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690018337) (lf 1130500274231050272) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162395) (lf 999881586957287446) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3375457) (lf 8781695118660283990078) (lf 1335443)) (node (lf 15235080355) (lf 1080962874132086836) (lf 15235080355) (lf 15235080355)) (node (lf 15570862216) (lf 1026940568922259546) (lf 15570862216) (lf 15570862216)) (node (lf 2040041) (lf 1103489672657010736) (lf 2040041) (lf 2040041))) (node (node (lf 253959) (lf 98965107228724) (lf 253959) (lf 253959)) (node (lf 1044936280432230536) (lf 7896161326730020814902) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5704933395) (lf 137997836812296) (lf 5704933395) (lf 5704933395)) (node (lf 2056439) (lf 1103509465611436106) (lf 2056439) (lf 2056439))) (node (node (lf 14295670933) (lf 8855247886883911794712) (lf 14295670933) (lf 14295670933)) (node (lf 11216124826914795126800) (lf 8456585274) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12691900407449987498008) (lf 1130493676490096662) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 141303889133792) (lf 8781316788803793485836) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 14698143899) (lf 8855247897879028072492) (lf 14698143899) (lf 14698143899)) (node (lf 4228341803) (lf 9150621000632472748108) (lf 4228341803) (lf 4228341803)) (node (lf 7181492323) (lf 1130534359092019232) (lf 7181492323) (lf 7181492323)) (node (lf 3260711) (lf 1071944679627096096) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3441003) (lf 10000343173) (lf 10000343173)) (node (lf 12148056197) (lf 7896161325630509187124) (lf 12148056197) (lf 12148056197)) (node (lf 113263389532354) (lf 9150666047623862812768) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129856929871) (lf 134703329247300) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1187857) (lf 15033491552) (lf 1187857) (lf 1187857)) (node (lf 11678343330) (lf 1116992771199942710) (lf 11678343330) (lf 11678343330)) (node (lf 48933972369429) (lf 1103475376589717516) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523817079) (lf 5460866824533992112136) (lf 8523817079) (lf 8523817079))) (node (node (lf 118208171548823) (lf 125354526933016) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170915) (lf 123159530176596) (lf 12148170915) (lf 12148170915)) (node (lf 14832853197) (lf 137998776336406) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 828753600833699860) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 119858310889516) (lf 1302559) (lf 1302559)) (node (lf 11732696719070832476190) (lf 8486511196778003169364) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 9003056068993060733092) (lf 134701180977188) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408183) (lf 1071957877524906022) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 12282290339) (lf 8412724202890844700724) (lf 12282290339) (lf 12282290339)) (node (lf 15906480269) (lf 1080990362862747750) (lf 15906480269) (lf 15906480269)) (node (lf 131957436039342) (lf 1103492972131467326) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1450129) (lf 1008922873824018516) (lf 1450129) (lf 1450129)) (node (lf 130303739076749) (lf 112157300195386) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106587159) (lf 1103509461450686476) (lf 48934106587159) (lf 48934106587159)) (node (lf 2039929) (lf 7010483398720960593928) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233367) (lf 8043744270026546003992) (lf 48930482233367) (lf 48930482233367)) (node (lf 1098979476296204436) (lf 125358956118106) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 105785658228184424664121374) (lf 1130511268944838682) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211535) (lf 747680007421476886) (lf 3211535) (lf 3211535))) (node (node (lf 12819095707) (lf 8486466138791496826924) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 9150666041026793046100) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 1103489671985922086) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293511) (lf 855777393594843178) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548875) (lf 3227993) (lf 8191237178713918963774) (lf 548875)) (node (lf 2617548835) (lf 9150666019036560490540) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 1035945569153761366) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712016103) (lf 1130514568553513002) (lf 16712016103) (lf 16712016103))) (node (node (lf 11611021453) (lf 10201653272) (lf 11611021453) (lf 11611021453)) (node (lf 15637815461) (lf 112162400469046) (lf 15637815461) (lf 15637815461)) (node (lf 1679505) (lf 1130500272620437512) (lf 1679505) (lf 1679505)) (node (lf 974947) (lf 138002265882694) (lf 974947) (lf 974947))) (node (node (lf 10182981059645284720644) (lf 7895981166252251250712) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16040468655) (lf 123152416636986) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882133) (lf 137998641971220) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007277) (lf 6051198665889813790732) (lf 2007277) (lf 2007277))) (node (node (lf 828750302635278484) (lf 8855473066865280729112) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9076653869361651826838) (lf 15436071014) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520556769312) (lf 1130507970812559392) (lf 193520556769312) (lf 193520556769312)) (node (lf 3293467) (lf 828753601236353050) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1089541) (lf 3514795) (lf 122052099637318) (lf 1089541)) (node (lf 1351717) (lf 117659824472116) (lf 1351717) (lf 1351717)) (node (lf 58829174300739) (lf 8855473103149164445786) (lf 58829174300739) (lf 58829174300739)) (node (lf 1630363545429098538) (lf 1103492971191943216) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81605370723245044590002182) (lf 1035927978913873974) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831877675) (lf 8486466144289054965814) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430150867) (lf 1130531058946473992) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 134705073340504) (lf 2056419) (lf 2056419))) (node (node (lf 47832447000599) (lf 7896026202248525037592) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849709) (lf 116561923440716) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558297154224275530) (lf 1130500273559961622) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3219847) (lf 738667310608580620) (lf 3219847) (lf 3219847))) (node (node (lf 10805797005) (lf 9150404810258172526636) (lf 10805797005) (lf 10805797005)) (node (lf 34638576115755) (lf 9150666036628746534988) (lf 34638576115755) (lf 34638576115755)) (node (lf 15369789603) (lf 1130496975964553252) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 855774095059959844) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 8855392017465150701620) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 9150621013826612281444) (lf 1679437) (lf 1679437)) (node (lf 69826438324327) (lf 138002266783818) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214731785) (lf 15435874311) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131661) (lf 14227767354) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544182333624451366932) (lf 134702523580428) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523800679) (lf 5534689829625983565832) (lf 8523800679) (lf 8523800679))) (node (node (lf 118209782145171) (lf 136349643374616) (lf 118209782145171) (lf 118209782145171)) (node (lf 819754100241744018) (lf 131955623329876) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14832804045) (lf 1130531059885998102) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 999880487445659668) (lf 3211529) (lf 3211529))) (node (node (lf 6375612447) (lf 11543593004) (lf 6375612447) (lf 6375612447)) (node (lf 12819284142) (lf 1008922873220038740) (lf 12819284142) (lf 12819284142)) (node (lf 57731273482311) (lf 1103509463061299236) (lf 57731273482311) (lf 57731273482311)) (node (lf 3211583) (lf 8781505954281794551846) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1188963496369373188) (lf 3473785) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15503646887) (lf 8486529193584326639668) (lf 15503646887) (lf 15503646887)) (node (lf 6375989323) (lf 1117024657439916144) (lf 6375989323) (lf 6375989323)) (node (lf 62129856913457) (lf 1103503967247908926) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1812127763) (lf 1035945571099918422) (lf 1812127763) (lf 1812127763)) (node (lf 1062944631225090188) (lf 1035944469373550650) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232641470487) (lf 1130485979774369812) (lf 52232641470487) (lf 52232641470487)) (node (lf 206716307046488) (lf 6272631650169745866760) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 48929945329673) (lf 963853890255241240) (lf 48929945329673) (lf 48929945329673)) (node (lf 11437512784544503578662) (lf 136354072559706) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025195679) (lf 137999044771866) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326223) (lf 855785094336987158) (lf 3326223) (lf 3326223))) (node (node (lf 14966841503) (lf 8412697176895033917484) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 8412697199984778100822) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108013067185963174) (lf 1130514568285077542) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3244363) (lf 8781505959779352690736) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 1044939574134489150) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 7822239241346715402292) (lf 6644097059) (lf 6644097059)) (node (lf 12027736546106338197510) (lf 1117010363385987158) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145189) (lf 1103509463463952426) (lf 16175145189) (lf 16175145189))) (node (node (lf 139275) (lf 1116976279532273688) (lf 139275) (lf 139275)) (node (lf 12416589961) (lf 123157516910646) (lf 12416589961) (lf 12416589961)) (node (lf 1843345) (lf 1130507969201946632) (lf 1843345) (lf 1843345)) (node (lf 811059) (lf 138003608223814) (lf 811059) (lf 811059))) (node (node (lf 14295408787) (lf 9150359763266782461976) (lf 14295408787) (lf 14295408787)) (node (lf 12819226791) (lf 1035953265466703930) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882073) (lf 1103509461987557396) (lf 66526426882073) (lf 66526426882073)) (node (lf 69826438225983) (lf 828743704692031500) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 1116976278525526040) (lf 1269787) (lf 1269787)) (node (lf 12416639129) (lf 136355548954736) (lf 12416639129) (lf 12416639129)) (node (lf 141302345490593) (lf 137999447277600) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244321) (lf 855785095008075808) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630585349) (lf 3457381) (lf 1071978764487606342) (lf 4630585349)) (node (lf 11611185315) (lf 126455917625396) (lf 11611185315) (lf 11611185315)) (node (lf 99740291179273090748661770) (lf 119855224012890) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177901) (lf 1103503966308384816) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695889) (lf 119855827861562) (lf 1695889) (lf 1695889)) (node (lf 90068884478223274941366282) (lf 981884782781349942) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698602707) (lf 1130484879725854732) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 134706147213400) (lf 1859763) (lf 1859763))) (node (node (lf 84023517438318590189256710) (lf 1026904284635545624) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030833297) (lf 125358016593996) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245001371) (lf 1130507970141470742) (lf 122610245001371) (lf 122610245001371)) (node (lf 3285391) (lf 8781505939988143390732) (lf 3285391) (lf 3285391))) (node (node (lf 14832378005) (lf 981879282807029804) (lf 14832378005) (lf 14832378005)) (node (lf 483373) (lf 8412679184486756958292) (lf 483373) (lf 483373)) (node (lf 57731139018789) (lf 138001058660388) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178801) (lf 828759099599880230) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1105927) (lf 3441009) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 8265105214304626065460) (lf 1368103) (lf 1368103)) (node (lf 1495237412451287052) (lf 125352782151780) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438324271) (lf 134705745166440) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10805715085) (lf 868363) (lf 10805715085) (lf 10805715085)) (node (lf 3288703013) (lf 15301640250) (lf 3288703013) (lf 3288703013)) (node (lf 121510330671253) (lf 1103489670241091596) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798647) (lf 5903633718300100444168) (lf 7986798647) (lf 7986798647))) (node (node (lf 7896026202252887867526) (lf 7896161310237346398232) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3557072917) (lf 123159664394326) (lf 3557072917) (lf 3557072917)) (node (lf 53332690034775) (lf 1130494776270176282) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326217) (lf 8191075027137100775446) (lf 3326217) (lf 3326217))) (node (node (lf 4228112407) (lf 9150503889449974857772) (lf 4228112407) (lf 4228112407)) (node (lf 105015575691422) (lf 1026937271729553492) (lf 105015575691422) (lf 105015575691422)) (node (lf 61029808365639) (lf 1103475378334548006) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178821) (lf 8560199068592405823526) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1187977) (lf 3219847) (lf 1187977) (lf 1187977)) (node (lf 11879637157) (lf 8855473082258443518004) (lf 11879637157) (lf 11879637157)) (node (lf 7449862223) (lf 1130484879457419272) (lf 7449862223) (lf 7449862223)) (node (lf 202317723664432) (lf 1103512763341062206) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 14161191059) (lf 1035947770123173978) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 116556688949306) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151126) (lf 1130493676355878932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315284712) (lf 855785093397463048) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88520954929301) (lf 8265123213309972791320) (lf 88520954929301) (lf 88520954929301)) (node (lf 101717107957911) (lf 15033253984) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245099679) (lf 1130531060154433562) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326229) (lf 855766397270605846) (lf 3326229) (lf 3326229))) (node (node (lf 1297054836638023696) (lf 981879285223211052) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 11953940565910645915652) (lf 981902374967394390) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129454243941) (lf 1130525563401519142) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440973) (lf 1071961177267748926) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 999903577189843006) (lf 1597573)) (node (lf 12013838499) (lf 12080070708) (lf 12013838499) (lf 12013838499)) (node (lf 1908933) (lf 1117010363788755030) (lf 1908933) (lf 1908933)) (node (lf 1908965) (lf 134702523875376) (lf 1908965) (lf 1908965))) (node (node (lf 647185) (lf 12080701492) (lf 647185) (lf 647185)) (node (lf 828759099600830600) (lf 131953610063926) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1728595) (lf 137997836664840) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 138004682096710) (lf 2056437) (lf 2056437))) (node (node (lf 14295441557) (lf 7896017195049270280216) (lf 14295441557) (lf 14295441557)) (node (lf 1450033) (lf 1080990361923141690) (lf 1450033) (lf 1450033)) (node (lf 66526963769369) (lf 1103466581167652886) (lf 66526963769369) (lf 66526963769369)) (node (lf 1720444884026638398) (lf 7453151215494289850380) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10404368998033136959498) (lf 98967589650476) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136901614280857) (lf 9150548943038434689100) (lf 136901614280857) (lf 136901614280857)) (node (lf 1859683) (lf 137999447425056) (lf 1859683) (lf 1859683)) (node (lf 3227941) (lf 8191210140623480274976) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 1044957166320730200) (lf 2483200005)) (node (lf 125905692565667) (lf 12080627764) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416455883) (lf 9150612004428334268512) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080994217999302828) (lf 1103512762401538096) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1433759) (lf 14227767303) (lf 1433759) (lf 1433759)) (node (lf 95669055742114) (lf 8855464076158700388406) (lf 95669055742114) (lf 95669055742114)) (node (lf 14698569875) (lf 1130491476795719692) (lf 14698569875) (lf 14698569875)) (node (lf 2007269) (lf 1103512765488545886) (lf 2007269) (lf 2007269))) (node (node (lf 87421443301523) (lf 116558433779736) (lf 87421443301523) (lf 87421443301523)) (node (lf 3691421747) (lf 136353133035596) (lf 3691421747) (lf 3691421747)) (node (lf 9224362949183415074970) (lf 137998776188950) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3350935) (lf 675621313871790100) (lf 3350935) (lf 3350935))) (node (node (lf 120957017735316) (lf 94566456180780) (lf 120957017735316) (lf 120957017735316)) (node (lf 69823216705591) (lf 9150548947436481200212) (lf 69823216705591) (lf 69823216705591)) (node (lf 1603336999258325028) (lf 134701180829732) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309873) (lf 909828290939273254) (lf 3309873) (lf 3309873)))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 8265123228703135580212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 1080990361923174502) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058031) (lf 1103489673596534846) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456905) (lf 1106046) (lf 11879456905) (lf 11879456905)) (node (lf 95119232770189) (lf 16643981370) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002017000365523092) (lf 1103492968776024076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 8191029983444245594120) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619768341) (lf 954846691000483864) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973625493) (lf 131955757547606) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364451415) (lf 134702523695130) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 6493992586751244533782) (lf 3260685) (lf 3260685))) (node (node (lf 10805829783) (lf 9150539918246993887276) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 1035944470984310868) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798918) (lf 134702523793446) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162439) (lf 1071947978161979430) (lf 3162439) (lf 3162439)))) (node (node (node (lf 352267) (lf 3408255) (lf 352267) (lf 352267)) (node (lf 12416589991) (lf 1080962875072053300) (lf 12416589991) (lf 12416589991)) (node (lf 14966972619) (lf 1103469878763061256) (lf 14966972619) (lf 14966972619)) (node (lf 17248952559) (lf 134703328460868) (lf 17248952559) (lf 17248952559))) (node (node (lf 7748434236364146507923) (lf 1117015861950873696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243499) (lf 1117010363385823290) (lf 4228243499) (lf 4228243499)) (node (lf 135804653068439) (lf 1103478675661520916) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153058410180968632) (lf 8781505937789120135176) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 101715631349911) (lf 8855446045267516456984) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015642841239) (lf 126459138850916) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008928926708908190) (lf 1103473178908606496) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277079) (lf 82469278236694) (lf 3277079) (lf 3277079))) (node (node (lf 10805829785) (lf 9150611975841031946284) (lf 10805829785) (lf 10805829785)) (node (lf 117111747289283) (lf 8855446079352376918102) (lf 117111747289283) (lf 117111747289283)) (node (lf 1621357445551800420) (lf 1130534359494672422) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3391829) (lf 130854232637510) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p42802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x282c42c90bca177074409a505b879e0da486a80a705c639048778cb301a2016482d8da705be387417a83d3062e06d46ff8d1d015200cc3d0872b0e9a01a472e816106f6354282dd05b21de32ca82dc3d3062e37fc1e790d5014e0b8c72082df1c3a084c17a836920b642ea877c2911cb943ae43a87a0a1ab33ac05390e921ba369c065807b0e0a43ac70e82ef21e207bc0f581e71d8235446bc90d502ca43ba86ac05b10b242dc86a80af05fa09dc6ff50f1814e436c87450ef851a32ca876c8770f1143ae67580a721d243746d380cb216e0c3403d82c90e020b6c1638dd5004e00ac01d90d31af202143ac872b0f0e0f4c06081ef03d611347608d511d5a03bc296819ea1d31c1417682f10626438a873c0b3016a0f4a872c2f121c7087416350c983c21c048648582a1c321d43ef50df8f1221dc3b350dd83c2436e18683d2814f029c72e50d581de016c86a49e381a607dc05789bd0f25029e85f8e1d13c643646d380a71c820f3c1b4837b06f235446ff805b04260bf4145829704ba375465987a1006a033c0b2872b0e9a01a286cc1e107a5029e85f8e1d014e0b2c6ea89e31b4e0a44659805901a642dc17a807f07a607bc0f581e71d8235446bc885902ca435e07780af21ab1d943b387690e561cbc39987930f121df40fc819f0aae04da869c1e70e95278e4f183cea19703c40a950b18e661d4403849e3a17e3874053830d1c820b2c6ea82cf19d60c5c6ff821305e60da41bd8d51052232cc82d8da7035e06d44f1505b80ba09743d0872b0e9a034485b905b02ca0014034505b80ba059409a905384ba27d63bf884f0f4d278e6bc80ef03a2017468e82911966058401980d1135704d403487418ef20f4643a874c875721dc3b940a7879e0f4438083ab13ee26ac1e98317079e029c85f8e1d0d661a9c1dd8d51071a1d041cc83970da227d4488871b20a6413a4d5c7010d621a9c0f781eb1d82354474f850b09e6278a1d5c3cf07a242fc70e90b121960f4c18b83cf141a26fc05383ab13961acc3538d51071a1d041cc8393072e12a450989ab12321b2c827834120b6219c868c87d10b9432e35886a703de07ac7608d511d3e142c27989eaa18f117422450b1a162431c05387011aa2432c76083d301860c4c2c18e1d09c61d0686880e901de1d02865cd51218e029c380855f219614b46bc81ab217e03a470e90d180b60f3c1e9836905e60c5c09e8dff219f1e04109825d219b1cec3d450cb8abe155486387010d621a9c75690bf0a1638744da83ad1af206ac014844d2193030c1e950c78e0e1c0406081ef03ce07847608d790a5a3ab4224845d0381431643f884590f22112861c7a9015e1cec3b650c18e0242d285fc313058542f68368ec0a1730dec1e740a7838e029c1e950b7838e1c040e481cb216d02a6109825c814f071c05480a70e02030c18b8313217237fc70e8ec10426160c27183cf06d209743d387370efe42f46bc81ab01d203e40798d511a3a04e40b18eb8a17b074485dc3d11aa10eae1d583cea1731c040ec81d5216f35446bc90b581f206aa505c323015e275e3db89bd90ea1d9242cc4731d3d1d163a288588bbf414c37443ab8776177c1d547418e9635e21d5c701216a275c30d860513be282c50989f5137a281425186cf0b4e1c6c43f8741108a217c31783ab0d35275e38287030e021abc353869f0b861bdc20283fd141627d44eb844b085a3ab22efc3d10bbd42d638386b10d3e101c26c474b8e0206aa2efd0b31bfe3ae435886af0d4e0eec6a885df1d8a17ac283874b09da3a7a3a5c9e70baa3a7a2efcd511d721ac435385f520ae28343028a070b4e1b2437588670e9620ec2ef84ed0a0e27aa82bc6c720ad42ce1bc8e5ca1630f3c1e8c37b1cb90f3e1e880bf079d42be18d866b01820f4a3e5c6c10806153c26c47498e921f2a856c6c10df5089611282270d7542ae35e860f0ded42a626690a790061bb43a3c74710e14286850887aa14b05241c650a38d8e1c723e0c8790f81427e361909ea1431d2c43386eca13f0d141b1509d81861602304c6bd0e42182284dc6c70dd94266369871c8f8b21f43e250978d8212bc2a8811f09b54256097837090c3218434d480190da2002304c6090ded424e35e86210ded1d0e3a187c906e142463fe880590fa2012847c6d90a2a04bc27b42bf86260afa846c3110581422e38c867110f621f442950898b1220ae435886d1055421e35f85c30e261362842c4a109951bfe39186fe8003001c00082f704be420e19390818f4221d43db507f8fca41f6427877ea0f7078c2bf5079817a00b210fc21f04421aea83bc47f08993d3e24180c4898303dc2604f4d88f641da7a0cf4f1e8213b47a6507783c615ea83ac6db0df941ce294906d20dd41c635e86fe8a130c3c33445038a121aac28145938b36166438a45918b26164438a506f994614b465550698d8609242e5457d87c241a22bcc57d018215e2836c1e30b2a41ae23d857ea0d3116c833c479088941962a98714a0c70c54161506184460afa82fc6eb0b764176434883390f220ca299c42d0a65416e2d1869aa0b3121c24b80c4a0af1bac82ac71b20a7219c828c87d10f5413e36585170dd941368268bcb0a1e2ffa826c5130a322ef2825c6cd0dd9412625984b5005919263238649015d411e111831104e941162ab84a90a5d) (q (ReplayFast.packedGroup 6 0x19bc3158c5e887307ac031870108f641b406283131b05026604c82fb219244dc21c914ca2a3097c8a7c20d058d453603c804503d6018c38286b30d621abc353869f084a10842e1850102b205541b4837b004e03c413182a106c6376416f8254a26f385418982c32172109416f82a0a193432487cd0b91ca9432604c82fb08721cdc85c8de08e6f084c12f4439813e02643d4873b0fce10e485c8e4a8873105c20d83db09d2108474040979cb2029c6ee90c921f2025c063873703d643dc7018439226d44f61ef84168873011410981eb21823574182913d0f461ea4397873b08721f9c71c914b88f644e402e8701226a38c48a4c58309c638b42ee914587be107289ec30500ba097c2e984251c7944de6ee81eb21ee380c10990c11aba031c04b830500ba1c0464780cf1b0e42e4836829f1c72012c21c872f0f46451221cd1390f5e1fb489b91351c6218ac29682b708720b242278094a26b1c048634737a1f2026c86480a71cb23774182805d1a5e44d487b8e03042644f464780cf1b0e06bc8788d5d04ba03bc3d387370efe04d40b081b51a0144f672c80a7219244d487b90f9018e38840228ddd1c061c1435786a70d3e0a7414885eb1c7a36cc2e282eb0ba644f404a5147855e2c7a89ec46508ba38a471885b70c56312a89acd2f21f2031c04d80972192029c89c8e591bba0c1405f80c103de079c0f08e391aba361c07780cf191e450489a82911c7a174c89e51418d661a9c1c683cea27b011402e87051b66083c12f87a30f521cbc39d872d0fce44f401583d9058e005c1758043012a1194714513d8e0211347188e2d22170f7c279841ca1f3029c89c8e591bba0c1402e90f9017e071c0f581e703c2357403e80af0ed21ccc3d28e21226a38f42e9825f041a084c1638e02a1f3432472c8ddd014e450487b8e0321f2442c89e50f984260c1402e90f9228b097c87dc5dd1c5943e68608d5d22720c1402e87010f4a1ccc3b480af21f2075487d51438bba105a8a0c07d00fe3574701874b062644fe01382c6a27b44e4182805d015e1da439987a521e244f289ac293053a44d289ec05d04ba02a41068e0306260b1a885d0f9221644ee0d78d86a19343241e750f98392072c6ae90c11a5d432672c8ddd21d242fc7018213199a029c89c830500ba1abc353836904ba1e94399876921f217cc86450f980f6071c0f080af0196361a864cddd21d242fc7018213060a01741b4825d0f4e1cdc3bf87a50e661da4666807b22721c0435986b10d4e432405780cb0192361c647906d21f238e41c68d2f05220a746d98e3d05a6174c71a850509d6279a89cc4751c5943e6666807b0e0241b471c8477015e0324647817d0e0241b486080630e0e1ac435381c301e243e289bc47708f238c471690fd8c560f7c296843aa1931c0486490c11aba07540e490fb9c7243568368d86a193071c1b48ddd00ba34bc88581cb03b21d2c6c38e3901d203cc8648d0109c604e40b18e349cb30c5c72c81c707a5282650190fd1411396605390fb21aa0c5c86c8e58a1fb193c5084e59862e416c1e783d306d20e040f781e71c420c0403f8cd1059e033472a8d3308ee016c05787650e561edc193866f21fa0a2472c51359b0e36cc64791031a5d43ee86a90e9217e43ea899c77d026944c607480ef21a63562897c069000a04d288bd117015d44b6042832322571d6c894c8770f71449623c80c4a1ab435413c90d5062e42cc05390ef038e07bc0f581e703c20f3c1b4827b1a6644947105127a23a02ba892d10d21f9446688c80aea24721943be512197322e443278b8aa23f182c346511d8efa446e4328768a1fb324c02d82fb01a2362c6b090fd02ca03bc88cc76b20fa04d288bc76d06521efe39d87bea22b07440ea8d4aa227002420b511185f6282c02d910f80be34fa886c07d00fe356286ac31721aa0f4a883d10722120b2c885cd5d03a234ba884cd5903a234aa883cd2703a23552882cdb70596381a86bc8750ef1435618b90b3014e071c0f781eb03ce078487d807f060243546d98d271aaa35f46e680d308ee435c0b28db7050a321286ac0a7062e42cc87d830100fe07840f581ef038e43546c38d2f1c7211dc8819105191d435e02d90d6a20b0a14710510380b600d40678165220301a487fc0af137b26f43a650d5814e0c5c85990fb042207840f381eb03de071c060870505d60b2c82d90d4a1fb34cc72a805b08ee02ba86ac7011a66016c86a90c71c9d43ee82d8e068f1b213c3c650d5860201fc38084710c5627cc15b87af0e5e1d9c05780d31aa614b46d050b384460b1a053d0b3014d42de2e6841ca0b70de41e740a7a0b6029c38290d5038e42dc6d390dd05d643de18983d2a1ab37fc87b8e41061a43ec1e980a721aa0b7470e82fd00fe01740f78ec110b202bc3b487330f4a43ca87dd0f71c8243746d380cf1966436c0f583cf0d661a9c14b838ca1ef416c6ea8dff041e029c382831f05d60c4c163802721a635e403e90f721ea034c86c8da6a1f314040aa50f786260b1c01190e708d6216406281ef1d8143d617b805d015e1da439983cf0f4a0da412e505ba1aa029c16f82e31c3a390403f82f520b6071c0f781eb03c23b046a88da710b2016c06980af0ed21ccc3d290b31bfe43ce05490f186d20f3a859d0b3079d43be18b83d287a30f443d050bd8e02) (ReplayFast.packedGroup 6 0x1e948988c8b053a0a4470c8daf0ba6083c12f513180ba072c05787690e661e943b2872b0e9a440c0b28daf00d20a4c0038e190ba6097a884c0a7012e02640408471137e46448cc919d2346467c85f913100ba0bec72c87050e061abc35381e121b2030c1e78369072e44240d781ad199233f416c8daf05260a4434685eb1c32322c33785d302c2263a884c0810e0244246ac80af0ece1da439787330f121df40cf813d0a5a138c2c18e14a34742fc06380d301a203346c18c8b199207840c48045012a4686245820aa33f42fc8d081cb2212467c6c151a180ba0bec87a9117041e19bc6d782931c31467e85f81e70e9603cc67e805d05f606bc1e78cc906d200e404287590eb61cac39787a10f72098c19386430c9628328ced199232226fc02e80a708e2020404c809705f61c1416490e9233a0bac14982911c32322c33780d1222e072c88481af1b0546768749199232226fc05384710102025c72c87050e061c0435786a706260b1c86c8027041a434c8cd90f501a60344640829d0d1a17ac6d2866f0ba630bc62f842d01262e928cdc1cb03a2354a8ccd191137e029c23880810132025c72c91991a560c4c16390d9004e083469290d301a634840e490f4a333020417d8705055618ac1098d4f053a0a4c63d8d2705d60344165916f056e283432591978f5e465689483269a9f1c1438186af0d4e1a342f58d4f232719bc2e98c5ea323396404c9140a31f13ac5f9518d8596330a4dfce59137e37828c5c03300d126fe0538e59012e02644df8dd90c561c148c5829305d636ac16589cea3171c1438186af0d4e1a342f58dfb231319bc890517183960a741498c89220636aa4dfcd2900b611c404082fb06260b0c16382c9004e08dc8698dab1aae074486c91411b02034c8818c89222e0a743378dfa8133396405381eb013226fc18983d706f6392c2ee8de0984f37bc2ee8e8e937f02640f590c1014e025c17d8e590e0244348b88c2722ee26fc6f7918513e6190c89a84790afa33142248de9059e00f42278327225602228c1c8770eb527ce72c8097230a029c6f685d11bf6460c4f95185819a45ee89a8cc493e7029c72c87011bda11d421c809705f6461419387b70e5645ec4f99187a26a43a28c2c2cb1b560a4c6f051838c9644d48748cc5059e28324dfc0a71cb207ac8608099184e45dc8b8910d137d46061498e4e937f029c2ee821300ba025c17d8e8f230243cc328c0a70bba025c38086510c9e44d48748cdd13ee26fc066819921e9460605385dd012e0b3c89a8cdca2ff0da40544c2783d6430404c8e59014e309c8bbcd570bba35aa613c0a722e207ac04c80971cb20eec8bb90c1221a18ac8bf8ded0bae174421c8dfb0c5611c417d8c27059a0eb48bd8b270e56192c3db8324984f1c143808c27045e0b2c17589f2a2ff1c1438187010a5a30dc3258c3322fb1894346517b8eca1eb415b82b9042206646d580af052a03446445177814e45c40f590c1221a025c1669176984f1c143818701186e192c619868d0c46186461a8c270b76428c8bcd051106145de109805d0c560bec879c2b70f5e1cbc3d190f2a2eb16ec868c69b21a220c28b9c3ad160d45c604c80a71cb237642ee8e0ca2df01fc02e82130e6e45b615b916b8f4645a643b87aea237446c3d2516780ba1cda8a3d14718bd45966f78ca30e6e03448415163839202bc04391598eca21d43ac5137809a0252864cb210c8a2c72743c707008a011c0e1409981323ad485c91368e7700c48b0806d04be1d3400a872b0fbe105a04cc1eb2182026487490bf221a396435386af0be6029c04b82fb0e024324743873b08f211242469159059e457e5008a03940e191450151598872331466e8c730e6e11d48b04e8780f23a1a864c70101a603440668cbf18e641b486440999cb21a9c35785f303d6430404b80a701324564886915f0e7644d623c91348e770bec380913d0e76034c0688c8118fa328c839862b185944f623884751d1d1cee21c87010e7637b46b58e8f0e6e18ac3d28b1d185a1ccc0cc915a8e77458c39b87a922c21cec65187e72279458e3808d571bde18ac1ef8b1d185a105c0cc873f8fd202bc39f876ea2c31e843d4872b0e761d343f38dc8a2bf39648ac8439014e025c17d8dd91c1a322c23a80d101b6457c06191351c1e0f7c20b87df0fce1cac39d874d0f5201b4003825ea2bf07ac8608d59221a018c1eb80c506d211ec1318e150f4a07548aec73322b71da4057515983d60c4c16183d705be0dec14f5113815e1d943b4872b0e661d343f18dc9a22601b204cce590d4e1abc2f980a7012e01e404c8e871b91455e05784170ed2455643287e2a26f0c4c7034eb583d60f4a740c2df0585372603c81eb012e396405387050e061094210868d1b9219bc70c831305860f5c16f837b0541372635387030d3e1bdc38386b109b21c1435785c3131e31345ed8c650a3a384c75a8e8106260b0c2db82df1b913a1e21c86a70d5e17cc17d87070e0a1c0c358869f084a108434684d90dee3a1c337898f226e2f6c63287b70a3a1cac6f987a10e6d3a1e21c8e9b1d0e37ec23a83db0e6e105c8a9c7a910461f9a89bcc5f163e0abc193443980ba017c6f6409981aa396435386af0be6029c04b80d3013244dc21c514d88fe160a89bc7050e061c04212847b20da1a3489a8da51b36))) (q (ReplayFast.packedGroup 6 0xa2c14b8299073231f46bb85c502ca261c48a8997066a17f44ca5191a3620f4c0f78d7303d634840e390dd1aa609dc14091912166355463e80a71ab2443423b83012205471e56d91c71aca273c8e6832d066a1acc35391cb04de0e2414c91c91aed472e33191211af1471e56d86b30d4e43048e3827f0722472c8e6ca9d077e2e528e5d1c7053239d48e4c6af0d3e0a2c38282990b8a09fc35389cf17020cd45c885f70bde2e228e3d0c10d661a9c1c58adb153a2e541df8e44a38b0edc56d51c3a36247060f383d2a37f1b442ae871ca37b39a42388e78a377079c1eb51b9858a0b0c01380bf0e9546de01b806ca36b17e482f50c183ca43028d9c031006633540d88d08a3630c6c8d7c30d012d46b618d83d2a357119404a506f863611f433d866690f721f443d90a28ee71dcc43b874e941b35643158d6c93ef41bc63e49d98e0228344fb89eb13b213cc2168e8ea3531c048364eb59d6a0e328d3c6af0d4e45928d2c47d0189467e21c8dd91c1a098c12e85d5041e386414a8daea33b001c036519b890615fa8ccc31f012e46461e7826f215d463618f809706360f4c060866b0cce18348c6826f079d43d602d919305ea445c87a91911955464e02d8c8b2323059403850f588e611bc64f90f51d1d463635786a70bdd462e2398deca30f07ac8c2c37b07ad45c607990d299ef33dc0af8d26a2cb19ac333915f8c1a17ba8a3c06303d60dec0a95131a33634840e48d24a20f21d43d649f393e6463466450f5a21234fc01890f382ca01a274dc701089244242278031010d374643287a49a9f34ac67e8c8b1937058409a4a0981a2033463949f385b20b3c6d749038f2e213643287508e6701748c5472f8b0a07ea395c16503ed194602d80af223a04f2190c0e901de441a04cc7010e5d025e72c80a70e021abc353809705f6026419086511bde34a48c2805b0be637b423a9141109a376403f83cf06d21cac6c081e121b2030c226802921a6355c0e880ef015e1da4399877d027a1cbe27184f30b0637da395c07f08ea016c17d87050e06072c8b8868d1bf619bc2e89147222d194604c8e592282017439783210132029c04b82fb1cb21c1438186af0d4e468c328829305221a342f5872b1a86328c754866f0ba6263c0b28d9b21b20c4c707914722c91cae14882930e761cac8c3915e8e571cec4268d4f05f61cac33790c9055e386239dc5d30bba3a6a395d1a300ba319c481898f228e19546458e0d1a5644c40b08d8319fa1cec0da8cc88ca31cbc19080971cb2029c38287030d5e1a9c328868d0bd61cac6e28dd1109a19bc2e982eb1b5e451c8af472b8d5e1a7c38285c505461cac42682eb13e619bc3218e190596457a4f9ca0905960b647068cc91c32177406a8045189a02542db845f1c15213638091988e57083c02e82fb0e0a309c754884d04be457c33787a105d61cac18987b721b20c9c0698d9a909b0b2416590bf1c1d194614e8321014e025c17d86511b8a37046a784750bba32146e0805d226a1cec6614651814e025c190805d05f6396410786511946309c89e8e8f01a22132328c20f014e025c04c89f31cb21cbc3808c9b0bba11e4884844d00f60b64014865121a645da64dc0971a9e083c02e80a705f6097c3d0872b0e9a326c64f803500d205a47494d4f81a2033489a8c729937029c23a87a10e561d6404b870122c244d423c857d18e6112464d807b05b200f4227808893e7017417d8d2718f634fc10780d108ea1774426d16104bd1cbe1908099014e025c17d8e590d661a9c1e7838d21ea1cbc6948d4f052634fc69385dd059645ba397ce59012e026419090f5055601fc35386b3079e0e341b480a70e0a1c04357805b232217cc39790f3109a0a4c86c82eb1b56030c165844d140200a44f99107a1a6355a879c7050e061a34879472f9cb21a9c35780a7012e0c841e783690d6602641c690f500b617cc155807f05f6084c05487a30e5e1ebc15b82cb059e464c426829d0526330c6e08c85035e11d406891072339464e38287030d1a44828c8c07f05f61c1438186af0d4e37bc10980a90f461cbc3d782b705963714149868d0bd6464c75450f5814e467c8c88e0f1bde0c4c16390d907a608346cd81c703de079c0698ea51ada11dc03e90f4a323029c35786a70be646441898dd91c1a17745c451918e021ac435383d3018207bc226850b00560b1c8c88dd8a33f1c046a18d2b23330c4c16383d30056030422651919c1a38542ee84f3181d4426380844908ba3372879cdfb0cde37b42e88c5e909b01fc04c80a7012e0bec72c884d1a5236048b889bf88ea37b2426c097053a1764149807f0132029c17d8e5921e60b2c693919f0396370423a919c8bb3034c0688c80864346644df91090426029c315919100ba11c4040809705f61c1438183cf06d20e6405487a30f4a1cbc39987af109a0adc165832117262e545c8865b0d8e1a3430c85d90ba6417c5c05199814e44243159199232226fc2388081012e0bec72c919d0396074487982cb059e467c8d282931aaa06bc66151a58e0a1c0c35786a70d1a17ac890cb892242192c5ca519fa33e0a4c6be50f38426017487951a3872e0f3a8cfc7050e061abc353868d0bd6464c6d2519d842643d2884d199232226fc02e80a708e2020404b82fb233a42fc8d191091b06072c05787690e66) (q (ReplayFast.packedGroup 6 0x22c46d08165225e208c3d480a904ba453c70a512f80b21d543c0912ea437487418180a303ba071c05f8059019e032465f81b123ee33cc6c1816101d602a44fa81349163487418180a3038e030405f80591162213c3b587a704ba098c00685cd015e19ac4d8c47710b122c690e8303014643040f386b30d4e095c1c881970cb207740e380c1017e016490f921b244622c44d883350cce2b246d386430c92446e88d826293632a348dc89b1055e360a911c6a704ae077406080bf0d5e1c5c6d392218cd6199c33ec67d0bdd487e05190c103ce1acc353825707221c0454a521d814643040f386b30d4e095c1c881dd03d2071c02c87012366363c73880cf02ca01a43a687510ea621d4432884f0ef21e5c90d813b156e15740fc521b8f321dfc0e3805902ca04ec2ab81f8a43302bc1e4876b242f213c3e952159b060b6c6be5211838e1caa051c0a3032e19640ee81e7218201646928d37019e0c0c908920722da22cc1df88e0a2db43040f38d3703d2352c90581c7017e02bc5058765059221d48dc87b71a560cac157866d22da2b82908d0c103d2352c90581e71a6e0c0c0ee8d25019e065c32c81c7018202fc02c8701241e02bc3b288750eb2484465c8031010e021422782c9089246e46a18d2b0c56484e8748d50a42343040f48d4b2416079c69b830303ba349406781c700b202fc90780af0eca21d43a681b119de00cc0b58068a41f01fc03d8d2b241b47dc65c520b88e634fa051c1dd03ce02fc02c836b2366363c067816500d21d343a7887510ee1d943bc875b2412028c17b82fd1c4a38248dc91f70592021466a520983ce07746c7816503d239c40e3805924123424075813709e63992904c1e703ba363c06781e91ce2071c06080590362335403d80af08de11cc74d8e68a40f38941b58d2ea40b448c3c547b58eda0ad441187b4a40736cc8718e02a3ff47fc6bc42db843a0b6a900c7e3082947fe1d88e1ca3fb113471847db90ca1f6a8fdc3091bb1451e0789146a3f31dbc20d87e98faa1fa28fbc2dd058545668ac80aea3eb1d9c05750df876202bc86f819ca3e7033c0648d81035e33128f8c0ed01d6355c8608d28a3df380c1d88e2485b70b6c16251d182c247426a3c90303ed329e6a38ca6a3db0164064808500d647ae426875ca3d303bc09a51e78952155c29851e58aae31028f1c1e721b5478603f82b4a3bf197435786a70bd1477638291db85e20bbc8ecc309058d475e1da8adaa3ab1db43b080af08de11cc74d8d9a8f9b21e43e651d380b2033c0e581f7026a448c3cb51d182d634928e7c8230ec147361118311058d47263da801722df208c39c516da18203040f486671a961c5c6a849bd937a01aa6cfc0450389351e6a38d2502e231ea6a3c16902ce3202653cd471b3e059465350e98d02199a854c4a30a3a42a23a3c747100520ae415858aa1671b1c375481590f22052435c86d10d5420e3b680ae922b35948608d369017437487447ff901620bc44247ad90f21ffa32cc701238a24548418659218245b47128d3700b61eb46c780d3039645bc05f80c103d239c48e48e09058e42cc015821d1bca11346dd82f71cd202042379117220639143368c970cce0a7473c866f1ce94726069807f05ea472473c86670cda445c8e5c4731cc9472623b91cca2df43048b68d370f5a363c0e5805b1c4a1c1c38081ab004e008401480f3038a4724704916f239639e48e6846b08e2113473451cd85ea01fc06980af222e1d9c722866f10ee39d43d78287056e084c6f251cb88fa465606d80c4a2df389470482f500fe034c38080c3089a39a48e583191bca45bc10985cd056e19843d7866d2329472e7128e0905ea01fc0698e79063a11c488b8e450cde0a1c73a51c9a18234dc0e580d300b61c048dc82c705be024c06182f3062a36ec2248e791cd202042389117220639143378c97238f0a7473a47ada2da430469b805b1c4a1c040ee81ab035e009c01480f319aa342403d80cd007202143ad875910ee21d43b387ad238e0b1c06182f3062a113473c8e6908e202bc83681d91ce1471e66a807b1c4a382417a82b7042608446f28dbb04f239128ccc2c71c1145b686090af0d661a9c3828391071609ac859827905d6273a32cd0831aca42bc32c89151aba420c6b282f9238a0da41358d5700ba45b418a8d792332354c0e680d311ae282c23a8d6aa33335e43808b950e2e41b46b9516d80ba3564886821322da02a232cc915238a196485989cf0e0a0bac13c8d60a15f473456d465995b619646a990af210646640318d57122a35746b291c50d661a9c8e68389072e471c06390590415471e8e6836905f2471a8e1c05d2385471e02e83230f7621943d291c3815209748a78d588cb3420c6ab805d122a35746b282f9238a07340698adb11ae2e541918a0b077e1eec23588650f4a098c8d386591af142be8419199215e077c6a951999aae359435986a71a420e441b59191a39a2a2a857c1c71aae017448a8d5d2106359417c91c50e021acc35380d315b6235c5b58b95239a282c1c8856103da35ca841c915238a46c404b91c31aba46646ab805d05ee0f3c1e990af06d203040f085cd0cce354c131866d01a6420a4cac7a504b924568e291c7236247048e291c7079e47148e390dd1aa646c434f86b30d5e1a9c38283d303d634848c8838d2346) (ReplayFast.packedGroup 6 0x1640fb92030f320ec44278dd90ebe0b0c91cc2c923a9480e077807d2406067291bd0ff00e1466605f820d0426466291ac165019e071c91a81f90f2e21943a89224a46b07cc0518369079e0dac6b280ef025a07c40b281c700b21c042c2857909c604dc3bc88750e9a48960b280cf2437016403852038e021e2c3c4886510ee1df43ca813723e707e427185850af147c601a8068a3ab00c404250f582ca033c17b89aaa1e717343354dc99c3a0b6c6ea42ad8cd63902052c70703e6028c0e0805902ca071c05291e90ef221d43a6877f109e1e9c0b280cf038e030405f8059135601a417b82fd060a001c01a920304c247dc2e6866b1c3902960b280cf0146071c05f89ab05ee0bf46ae91f71ab1028e0e380c1017e1c040f481dd0146372405282ad1bee360487a8dd923720b1c164802b089a37bc040816521e647cc0fb91d30f3247c44278cfb0ebe06c4899c08519890ab606080bf0e0247348ea9133055a11bc23b847310b2199c904d2231d1d44ce03f807b01023324893d1351c1d0ab68e680a51b9207740f381c700b20ab47048d83019e059490480af0ed2449c4328005226548268e680c1017e0c1c17c8e1d23a343a470151279b9207748e68d8302ca033c4de42ad9b9207740f390c1038e016490482ad23a205946c58d8f24220bfc01880af0eca21d43ac8085059e4892156d209014a37240f381c700b20ab400291b3026a0bfc893520983ba019c06785d9019248246c342ad83ba019c156921b03ce0ab491781c724670164880522f85fe0bd471242ad83ce071c06080bf00b20ab490489bd015e0bfc18090e91cf126f602c89bca42332fc0d88cf2a413065c32c81dd018202fc0678cbf226a48246cd42ad832e19640e38059019247b41569100a3ab47346e481dd03d2079c0e380591ce2368470a80cf00fe0bfc8ea80af0eca21d43c99210a3ab47340f48e1500fe37240ee8da102ca030405f870123aa3a942268e9707c211d47418ec1006e44d43338ce50d0247b41678e38814b372405181dd03d2079c0e380c1017e02e402c870106d202946fb8e711b42473406781651c2a395403f82ff04f2373401a8211220601a43a688750fbe1ca48ea8ea5089a3a5c01583d904ea005c2e68131083147562368e96814b372405181dd03ce071c06080bf00b21c0405291f31bca36040b2918b21e643d46ec91b9058e0b24015844d1bde02048ea88770eb6021466291f71bba0be450551d58f2a07da87ac0a321e6462c6e481dd1b0205940f38de523e6071c02c807f05fe4402879c031006633140d88cfa814b37240ee80c1017e473487980a508de11dc23988591c1a199c7478d972212059434080311c5a0b3c8f650f39b9207740f3805923aa1f7c43a874d21ea00d491790f31b1d48be87a803523aa1f7c43a874d239a37240ee8059245e360c879c0cf21e548c61838e1ca45f47543f188650ed207740e3805900ce01fc17f9231015e033c2ec922584fe361a904c62b21d2369a87ad1d50fc621943b481dd03ce071c02c90f504f2489c6dd8d7d00fe0bfc91750f5a3aa1f8c4328769239a07740f381c71c0e43d403f92311b7543d60f38dc9239a381c8ea87e5109e1dfc3f188650ed21f7c43a874d0eb20da40cb865903ba07a486081c7018202fc05c8067043609d413b827d244a393c040862b243e199c33692311b1e482471280cf055a43d2918c05905fe362c917c0cf015d48b68e6866d1c1a38b473282ff245703441955225818202fc35786a70bd2199c06087012447123422451d586d2372406080bf0172016438091d5244a488c10d827904ea393c2e6844d1c9648a61ec8416a447030402c87011b8a11349118dc0a44f473470382791b5d48966e4805903ce0da48ea90b7239a030438092251c1e3834911844ca16f030405f80b90e0239a42268e6500560f6427990b704e9489603f91d51b9207740e380c100b21c0417f91031b3611346cb922387b213cc20a520f89e62c028ead1cd1b92065c32c81dd03ce071c04091d50c5638246c183071c0e09e48818daea3ab0da46e4805923aa483c2e6910b1b8209e4725521f9baa09e472e520f818202fc05c82750cd6086c6ea51d5810247346e481dd03ce071c06080bf241e19ac04091cd00b217348858e651b2e4754706520f9cf2369c70e91d585fe440a6e4c0a3032e19640ee81e903ce43040e380591a52349469b8d4b239a033c9058d2b00fe0bfc05787650ed221d4432874d0fc637241b491d51a8618ac4588d50a3ab030405f80b900b21c042268d3f00560f6413a85cd082d372686081e91a96482c0f38d37014634a48e68d2b05fe077469280cf038e016403f80af0ed6213c3e9876910ca1f8c3b288750e9a22c46a88717079122c606080bf00b219ac2e68dc91a7d028e0ee81e903ce43040e380bf00b2028c4588d251a6e352c06783032416475490780af0ed221943d2921d817e02a412e914f1a55475686081e7116234dc18181dd1a4a033c05186b30d4e095c1c881970cb2016469788ad22d922c60ee80671162475490dc0cf0bb2361a8eac0a303ba07a486081c70182016490e8303135647440b28cf31b4206c465f807b225e1ea441191d4a25f02fc054825d229e360a4d5c059225e208c3d4825d0022001c4d548b1814607740f481c7017e016490e83032436)))) (q (q (ReplayFast.packedGroup 6 0x1ec018921d815e48663b288750e9a01b290ac4770c9202940ef81eb038e02fc05c805900fa02bc3b287690ed621d4432884f0e9a1f8c3d2881f1bd23a6c90c8d811b1e366c6c192150e2e14b416391f10ad2009c897815d09c60da40ab521988ee19240e3805900fa02bc3b488650fc637a474d876b109e207c3b288750eb202940f580bf243a1c5c90c852d1c1e0b0c8fb82c923aa338290ec07d017e382416191f70592475466a5219814a077c0e385670b0e384c05180bf0e0e47dc0e052138e2e14b4906c3a9161542f63808e091c1e1c5c2968c309d37030405f80590e02113401583d9058e37648a18e0c9bd311dc32481c700b201f4057876b109e1f4c3b488650f4a1d9443a8759014a07ac0608701217a1124226844f07c244d46f4920d1d3537a603e8de9198a00dc043520d80b2482e2ee8736a17b071c38091cf217a39a28e7c71707620f1a1e4c7010792363a546c62b160d192605281df03d60ef405180bf0e02033c06880c91aa6363c6d08da71b0e32fc8fb91351b060f266cd83b10c5614b458340a5877a029405181c7017e01646908d291a9601f41e4920b151a34ac8e78d51060a192486180d10192483469751cf814a028c69083bd1a96030405f8a8d1a5634a4161920b079201f40e380590cd6199c2e6917321860bdc19a8d2ea187430c12f4a8d814a0ef46a5920b1a520f240518d2100fa071c06080bf00b20bf45468d510cd6199c2e6825f0f52208c3b680af22e703443408d2e951b029469482fd077a352c90580a31a421c045468d43217b14b4653c62b22e52a361e480a31a4201f40e380c100b21c042268d3f07b20f842ee8d3b006e105c3f087e310ee21943968769002e02bc07680cf019233bc69281b519710ef605281ed1a520f240f78d370606030405f8059077a097c2e6866b1aa219262ee8d3e879302fc1068213058e34aa1dec059014a07b40f78d370146348469481e31a4a033c1de807d06061acc3538391038e030405f87a90f42208c43a876d0f6e0f24903832b215e19b432486671aa10f260f680a503c6349406780a31a4201f469481ef1a6e0c0c0e380590f52208c3b680af0f4a21943e887b10ec2030405f86af0d4e0f24695821307620f1c15d8655244235421e4c0a303da348403e81e31a4a033c05f82c323ee0b248ea8cb8877b01f418181c7018202fc380921d0f521e843d2882310ea21943b687b70fa202bc1e283b11a560b1c161802b059211341918d431a5e11c490940a58d661a9c09680a5077a49041dd8391151a0dac1e483bb025a028c85e81f12486329a8e1c03500d9468e23a8d96994f38e48e78a82951b02941de924106d604b435986a707760e441e4830300b203448e18ca7217a2a3476050bd86d648f41e44a8d80fa0c0c85e8e1507622a3491f8a8aa17b071c06080bf0e020b1c161802b0592113450584711d49329e02c830306d603448e183c900fa028c0e380bf194e468c85e871708ee486285ed0bd23fe48ae16482c2a387030405f866b0cce1734336924f04c50f2618180a3038e030405f923b23861e843d2887510ca1edc3e883c90e2e35e4333866d248a48ac6ae5245818202fc8745243a2822a8c2ac8201152d468e38091a3150d490605192451aca02941de9199025a02fc925924100b2490c9238e790cfa481c06892508cfb030405f86670cd61abc353867ca48f39140518d6500fa466409681c7017e0164380830508ee494c903925504be1ea4411876d0fce02bc92380c91cd2335429691f716d618ac70452558ba60a6473a5253860a016406880af0eca1da443a88650f6e1e94195825f0cda190c2e69120a4a30bdc06080bf0cd6199c2e6866d04be493e840832aa48b02fc05280a321b249146a9524d858e360a925c1e303de363a924c00900d9491e0608701089a39941ec84f308e6107242fc87910be1a6a921d199038e0164921825d0f52208c3c091e902d239b2921c0c1017e0bdc17e83051c4a382473c9243058549161de80a5018202fc86c83cf06d2329c17b82fd060a361c6c18da7217e490e19a8666994f016409681c700ce329a920ce7121b2368291fc1c7018202fc91f82630f52208c3b680af0caa469c760523f818202fc2e6864f0cd63b028e7c07d060602fc02c83b11c2a0b1c16191f7041a0b24672825d019200c404291cf0f5148f61b58303025a071c02c806703c6329e65391e90efe213c3d3912ea47735cc0f18d52932b21944ca51a38aaa04b435386b1151a157c2828a84877b02946c081e31bee02fc09690d91bca1acc35383910146355c0608701077a3764163802b089a37bc29691418e022a545b883bf15a50ef60528d8103c637dc05f812d21b237940518d570e021a9c35883b115c22b4c2af850b15a10c862968b70814b0ef40f780a51bee0c840b280cf025a071c02c914100e21d343a8887510ca1de43cb8137234607f2858d0b10f75468e38085570aba468c4bc40a5a1e202928f8c05923e10ef60b280a3077a48f491d8d64a47b071c1de923d02ca033c18189aaa47b0ef405181651aae48ee07791d2a46b0ec41e243bd83e604b405181f1246a0ef46f2475f909a1eea1dec75f198a028c6ab8165019e071c05f805903ee480c3cc83bd0762213c6ec87bd058647dc16483231bb91d7e0518d5700fa059406781c7017e) (q (ReplayFast.packedGroup 6 0x216605291cd1cb20ef419080a3221a071c02c88590c9a02bc88887691aa6360c43283b115c22b6c3f1862b216d44460f18321014a39648e683bd10b2028c88681c700b202bc3b288750f6e444438b8e151caa09e48908dcca223028c05291cd221a39641de81c700b202bc3b5884f0fa6077c1e391111a560ec46905111814602948e6910d1cb20ef40e38059015e1dac42787d3078e1d9443a87b70e9a077c19088592222381c9138279006a0c8c03489f302c206d467e5111814602948e6910d038e0ec432c82af2221216605180a5239a44340e380591b4e38740f18ec110b202bc3b288750f6e487c890c2cb064542de32680c100b21c0438b864f216e078c6cd844d2452365a85bc0c100b21c04752844d24523a5a326d1a308ee11d40f18e968653071c8e580af0ed221943f190b706d23994279865086430c8405280c1017e199c72c8329224247341de80a3221a071c02c87010e0a464c3268d791c3a47fc4588ad315b60bb45058431226a3ab2326c0a3014a473488681c700b219328c9c0a3014a473488681c700b239e4326ca0b0c8f191c3268b94a243030405f8667014a47348908e791c1219bc1658e7504fa36ea890c0c1017e199c05291cd0146464c56d90af23fe09bc8905193818202fc33380a5239a464c57086451c3a0b2c90f5193818202fc33380a3014a47348ff82af0cde38641438e068653029406080bf0642199c72c91cd01461c041948b9916da2b745c882af1c3a3564704871703360efc70a81ed1a5636be0b291d2865302948e680c1017e0c843338e59077a028c0e38059221a445c5cc8add172219548ff8e78864302948e687030e0a0c841948e590d1a0ef46d7827d05d544f60b291e8a16344f474f846d1d5936be33680a3014a473488681c700b236bc0b281711d36384c8c982cb21613a6e73881ed1a6d36be3368e9b1b5d464e45889cf222e275432a8d789d37016401a875100d136be05291cd0146071c02c8e9b03da464c6938dbb1aaa36bc1d89202a32709f40524e9b84fa3732194c32106523a6c16590b1232546663b280aea163029485881ed1b9a09e472a5193a4363a6c17a866d0ea31d4443287bb0655462e89a8e68a163059469382791a653a6e05283210cda47340338e1503de07b41de8d2b06561d7c8c943298e0a0294190866d0146473488681c700b242c41769135065238547068e0f03de11b41de911686531c1405291cd21620bb489a83210cda028c88681c700b20bd48c581ef065235ac74d8d6ca317029405191cd221a071c02c8e971d4a3a6e236911686530bd405291cd064219b4051910d00b23a6c1d883290f761ee443288770ea21ebc8ce82b4a163029406080bf0cd60c8433691cd231a0ef474d89b313aa0efc13789ac9d37016473881ed1a6e0c9c0b290b091630ec44d9432181821c04190846f08e64822190c66d014602948e6910d038e01641908e5911610c8605180a5239a44340e38059064222c64eb83bda45e0be47044321814a416c05281eb239a0f3c1b4832105ea381a190c0a3014a473488681c700b202bc3b2876910ea21943a687e30efa22c40b291e91ac1029605181c7018202fc02c83bd014a077c19086670cda3a6c8cc8d571b0237dc8c5807d019e02bc3b288750f6e493c1958ddca49f030405f90e90641466605f8321014a077c1de805923323684067867d1c7249441068213058e38528ccce9b018202fc190866b0b9a02940ef80a3038e016438091991aa6033c921924d058e00ac106844d218602046b6524da21a3564923c2132185490e2398d6aa3333a6c06080bf064219ac2e68667014a077c0e3805900fa466490a9241218611cc6cb524181a21a046c35215817e0834109924ca333030405f83210cd61abc35391990bea17ba8ccc0cf00fa3a6c06080bf0642199c33681c700b219f490a919913af02bc4eb832aa42b02fc2398e2d24a2083410982c71c19466606080bf0642199c33e867b1c793a6e06080bf0642199c05281eb1d360c0c17b82fd1c1237a47124e9b818202fc1908667014a07ac6f282ff05f237646ee8de9866a0b0a190c0a503d60c84324c649060a0c1c6f246499bfe0c0c73c43218c9202940ef81eb077a028c0e380bf00b20c846bc8da71cf23b0442c807d015e1d9443a874d1bd23874163821d238637526f4c0a31af201f40e3805910b202bc3b388770f12030438083b1033a0684002852d1d5a1124227916311c344d467543218c9202940f583bd01460c846fb8e711ae6238470a83b11bd211d474b4de991c2385410980a31ae601f40e380c100b21c0405787670ed221dc43287af0fc60aec3158ea5089a3a5c1ec914291c3028c6b9807d038e030405f80590e020b1c015821d089a3734752803508e24872190c649014a07ac0e380590e0211dc90a8de911c201f4057876910ca1f8c74d83211bca484c6f74321a48207ac05f8701041a466416387170642383a920c477038e016403e81eb21861774732871700fa11dc3808b7124a648f62968e3091c302940f584770146071c05f8d571aca35746ac8717058e238410692529bd3485423b80a3038e01fc6f48d571aba084c929521588ee192405181c70182016438092150cb248f48868a0d015e11343b491771ad60f64432923f8fc6105a91ec0a3038e02fc02c91f71976) (ReplayFast.packedGroup 6 0x464c315871721fa0ca46a551939d8213cc6a8518b8d621a9c28587011ce234dc73c8cd509e644d474d8bf2a2e71ac4353850b0e0238246958e151c3a13cc38b8bf699b3364c35883c903c61a9c0ef850b03c2066c06480d1014a473482d8cb921e20ec419490fd0a5a336471c432991c20ca4893d13519c943f67568ea50e2e48c266cc0a5239a066c06483c903c6416c0f090f10762077c65c80ef1b260274051910d07be14b4760862b19b209dc6e650f19ce23354296918a997334ec89a8cb8a0b73854664852d224d364e35883c903c61a9c0ef850b03c2066c06880a5239a030405f87010cce45cc6c9868123de38e42798af89b27066c06880c1017e199c1e481e301921dbe3408ccd1c7244d491e442b8d02380a1e4c19b019e02941e4905b1b150f260cd80cf019232fc89a8d9b014a47346c1876f1b4e18ac3808d8f07920ec41ee8b071b2610ac2328ae68793066c06780c9197e44d46cd80a5239a360c3b78da70c5603446c3809d014644346c783c9076236840f68d2501de336413b8d7c99b3016401a821123920aea3b7c19b019e030405f92410ccd0ab63b780ae8337066c1568cd9014934ee6a5852d1a85336613f8e4a961348248f9432180b248720cdc0a3014a473488681c700b2474c8fe819b1af235649298301015d066e66c91d3014a47343808321033634ec5838b0903de382473c92571d3718ac7344b098e020c840cd8d3b160e2c2c87e91d301461abc35381f1014e193c3228b051612182c2f44d3b8642066c87e8cd9038e016469d81ef249647e469b4d3b864243f48fe91d3014602948e6910d038e01640f880a71a7602bc18090f101de34aa69dcd3b064343f466c91d3014a473438086a70d6207cc0f081e32326382473c92571a6e142c2798e690c5614b45f9419ba1fa33648fe91d3014602948e6910d038e01640cd8321015e496438086a70d62142c0f89255014d0c8687e8cd9014602948e6910d038e1d9c43b8789033e03bc1908d36833743f466c91fd23a6028c05291cd221a071c02c819b1d3602bc878925983de47ce70483011cf143c605291cd0146071c06080590e0207c405383011b0634ac70a84f30a5a483c707877f089a213c1ec87e508293a6e66c81c70e021d943b4887510ca1e4c3be8d3b0aaa07bc9258e9b02ca47cc9074d3b8ed221943be90fd014a028c0e3805903e2416c6c58d3b02ca43c48f44d3ba1fa03043808d4b0a5a350c226921f07c234ea87eccd923fa474c05180a5239a44340e38059025a07ac74d8e091cf20c04057876710ee1fb492b90fd1cd1495e05180a5239a44348fe81c700b233648e98e791c120c0405780c10e02113490f83e11cc149561808d2b1c2a13cc5f9865717ed494e8e980a301821c04914844d243e0f846b35251889e1122927c16100d549160b08136a41f01640b2813699b3028c05291cd221a47f40e3805923a64824057876b109e207c3b288750f261c0466c9229248a483c70e5245a3a6336491483b1014602948e6910d23fa071c02c91d3241202bc3b388770f121d9443a874d00da00140ce52318d621554353850b0e022c2c580852d09e6350a914c0a5239a028c913c659141a35e2911c62b0875483e707920f1b06488c9098e14a44702948e681c703da1cac695520f838e077c0f18d2b1c2a13cc38b852d0ad1482617f923099b347f48e980a3014a473488681c701820164380844908b644d42278cd91c3a382c183921f015d33668fe91d3014602948e6910d038e016417f80af2412487c7458d6719b21c5c1d88031241e458c0ef8d92a41f155435386b10a16483c69d521f8eca21d43a68059236d482605180a5239a44348fe81c700b20bfc057876510ea1d3490481e3236e3a0a904c0a324071c1c0e051fda3a602948e680a3038e016423a84731af238740538ec11cf2078c0f683b11b4e35448fcc1652405474e92282aca34711347075193a49639c40f08da0a243416c72a4321a0b634ca156c0a50146071c06080bf00b20c846ae82ad1c4a07840f581ef1cb2361c6978e390cd6059407785cd1c5a11cc279813720fe106a156c321018202fc38082ad227239043338e2d08da488c71842ad86420ab471651138c56444615d80110339193617f83b1002600540d1843305750ab605180a5239a44341908e0305fe071c02c80af0ed221943f180c10e02193471e82ad082e0f641ef91fc855b030405f85cd0ba20ab2326c321014a0a1c710432989e61c5c5804321814602948e6910d038e030405f83290cd6199c2e6866d0c9a0be419081df03c6444485b80a3014a473488682f9038e0164057876710ee1e240608d6b1d2e383469f83b101de068c88b852d059e4424747511181821c048888e9708de4822888c0c10e0211cc23692231d490c8632682f9018202fc1948667014a19ac2e683210146473488681c70e02365c85b846d2446366a85bc0592225193619480a5018202fc33585cd0642028c8e6910d038e0164925864d1b06363c6cb8da105ea07ac2398d2510b302bc27991f88c9b0c849258329014a030405f866b0b9a028c8e6910d038e01640ef81e11a6e0ef47328e7109e611cc39f841a86530c8405180a5239a44340e380591cb20ef442c924b1b1e359473c8e091ce2077c3268d37015e03bc3b3832910ee14b43c483ad0345))) (q (ReplayFast.packedGroup 6 0x1d9443a874d132a1c5c1d48b271642190c5958491162a155c2808b00932b01648db8e8a8ac30f242b08e1c879702941e489b103aa01f402c87010fa20f2c8e69209015e15f490f8e0a8fa3028c06380c920b60b1c011912487970f241dd86490e0202944d881d500fa0164057876510ea1d641e5856105860b1c01587d1089524ee01880888fa3113c164808b80b202bc3b288750eb2022c0498cc519ba177485b45618e2e0f2435386af0be638346ec85dd07522c821e5c07d0e02387416182c7059200ac10e844b1baa113c22e8035011233aa052c52d014a47f429685611c1e029417983c91d5a26c40ea807d00b20ec438b83cb061638c40688e83015d0f2e1e4852d1d5a1c5c2b08e0f0762029417980bb1362075403e80a300b237bc109913d015e033c6cd83cb06d20dac69d8e4f02fe24ec0a980f11d4605bc68843cb80b20f2c4ca87d0a27b1c5c1d881d51d071dac1e3c84f0fa60f1a2b0c0a505e60f242968ead1362075403e805906260c247348e310e2e0344057876b109e1f4c1e380a50a5a0c4c1d48e68814b0f242968ead1362075403e80a300b2029470783010ac23a0c73483d706d2472405787690ed62194427877d0f4a1f4c89e9186a393033c06891f91b353a0e70783b10e2e22f406280e7239115861e4852d1d5a029470783011362075403e80590ac202bc06780d11b3638c486e8e6907621c5c8e792291d1e1a248ef8ea90ba22c822b0c3c90a5a3ab40528e0f0602075405180590ed221943be87a50ac239a41eb83691d0637bc89ed13d1cb115863b5884f0fa61582914cb270d5e1a9c59582830c8617a459051cf9d5a1abc35391ce814b0f242968ead1362075403e80a501a2032471891f719c147f68d88e688ac3158475651cf8be6309c590513d8702437469d913d1b35461e18080a31bde158473483d706d23a0a052c059239a0b1c6f7821d060a0292741c05901511ec61418ea88ac3075418091ce879301f405180590e020f242b0918709022a342268e1507c23a0c01b913519ca032487e82f3061e0c6471c8df7059e084c15a806d109a1ec287ec4810e02113401290fd0ccd461e2b0807d00b23a948c382f3061e0c6418d83151c7237dc7388e1501a2084c0e98e9708fa11b486185cd0baa198433d8ebca30f11f42b08ea500fa028c03386670d0219ec71c8e131c2a47f40e991151ce2461c1eb8381054d47f617a866b0b9a3a5c8b1c0d108da42da8aec059082d158603e870103aa14b48b180c305e60c3c18c831b0ac239947348e251bca113406891f307b2457473a85cd0cf619822b0d163062a0c6418782f3018614b40ea83c900fa1c048fe8449226a11341ec92192462123402c86610b9a45742b08deca2bb0164239915d245148c606880c9199948a602c923ea433075403e805920b63834064803108e648728fec31506320c3c17980c300b2383c7188def01a2158433d8ea91d1e47ce06884730baa42da2b0c2130cc2173412f90c30f4a158443287d1078d458e29680a323e611f4333916323a71c048e951f9a1ba38c28f9c52d01461c0423e866723a2474e226802521f94746051847d0cce1a0470991c9018a01948d34e13858e008c70951c99c62383c38280db2347338417682cf116143f638090fd0891384e38282c3058e031410e8e12a33b1054035918b89c605740aa4e9b80b246721e4c3c9231602ec18d8e9b1ce1462e051918b07a639c28c5c3b11d36385401182c68793066403e80590792462c179830f06360c548788e09239638940648031059e4564042518b88fa028c3808667231611242268493231f0094062518b879214b4051916387a639a21e4c52d0e020ec41e48023004a02ec05e82c723453a6e05187050762385418a82c3058e087423e8e9aa0df11f435786a7063641bc1eb866b070217ba87ec49301890f2629683b1079238345468e8e9d37199c06286811c27036c1784a8d862a0b1c0158701090211323b7c5cd21850f261d8852d033201f405180590e0211cc1e480e508fa0ca4707905b0892032401880c5089e021c1799158879311cc296807d00b21c0423e83291c1e360c82d8449019e00c4227916305e60be48e8432988fa1abc35391cd062a45920cdc315058d02966e280af006a4862051c0bf0182028c0cd80d1019202946ae8cbb226a43a491440a58336032406880c1017e1c041e481e103c60ca4884876f197202947098e711d4a3b041d88a8c9c2702943b7819b019203041949109079207843808e13160e2c2c87e87171d3543f63b787011c2602fc060819b01a20ca465c83c903be354487e8af909d63ae2709c0a5017e03040cd80d1065232e43b780c922120f240f181e103be1c0435386b1076234dc73c8e690c5614148c78e6c814b02fc06080a5033603441948cb90ede0f240f181e103be47343808e091a56385470e871721fa2fdc2758e12a1fb0f240f181df0d4e1ac42824cb98cce1a04716476f83360324060832922120f240f181e103be034405291cd017e1a9c3588e651c1a32e41d8876f1d3e43f475287170a0a3a8c2758b00a1fb0ca41e481e3017e0304052819b01a203243b78e9f239a38340f08e651b270ec466cc62b15b51dbe3b7866686530f240f181e103be066c06480a5239a1c0435386b10a16364c66c917323160ec45838af91616) (q (ReplayFast.packedGroup 6 0x1f8c3b388770f5e1e24045864d1b5510ae045842b222b1c04740c47f014637062bf87d189161122215c08b085642c4740830703a6022c03e8059015e1da443287e30fa247347078e0d07be36ae23d8cc38146016438091428fa33a0418381d30116445466187d103a601f46f6830700b202bc6d580bb0ed221943d2876510ea1edc3a6830701460164716915105920b14013820d043a09746e0836906d647c469f815d02a545461838322a26741b46cb4dab85860b243b288750f6e0c1c1918e2c8fa30c1c03e81d300b202bc3b488650f4a1f8c3b288750e9a028c6d58def184e097c131820d002a001c1b4836b058e10740348d430176138c3e84dab80fa0164057876910ca1f8c051870107be44cc6d580c32287160c27184149b571d9443a874d00b20b1c10e91c31b5544ce1ef8059015e1da443287e301461c042ee841d09c6160c06182c719bb08348614cc380fa0164057830905b62c8416182c705920834661876510ea1d6403e8dc119ba00d40424cc380fa0164057876510ea1d646618035226643de02c90f699871d9443a875900fa47546615115860e01f40e98059015e1da443287e31c1e376470680a300b21c041ef85dd083a138c23d85829d03022c2158ead216238748e683bb0c92074c03e8059015e1d943b4887510ca1d343f18e811d3d444627186509d030f7c05180590e02105403684e3006200d42c18ceb1baa030c7404dc98ed221943d2876510ea1d3470e91cd1bfe0eec32480a300b23724184820f23e20b1c12e815d0046009c1b4836b02a63542215c1d300fa01642419115239a0c643338e0d224e44443f188650ed202bc17c842aa22b2c548909127222944f61b589aaa24f43e41948e0ca1f311b487c512185f20c0c6ee51158906074c03e8059015e1da443287e30f4a44447069115062a43ca88ac0591bda383418a9150a2231c0405184830b06138c02c90f907be105287cc3291c1d2c5624183c98d5e1a9c1e3c30f244102961b5865081170f2404580a51d2e0f1c58a88b91ce22cac87c911496573b04595830108ea01f402c821321ef177486148b9962a01f40e983b111712c56064912691733b0418087011d2e11d402c80af0eca21d43ac88b91c7244d423c899519c922e67608e9708ea0c0402c80af0eca21d43a6876910ca1f8c3d28b151d820c0474b84750146016435786a71bee17cc10985dd04ca22e420b841b06d20dac00484e31a9601ac3e8c15d02b10f1e1e4808b1d823a5c23a807d1c2a47346fb83050bba1f441e38e7103a643da3e8c08b1c2a029406887d1061238e287bd0b71d2d02961e4808b1d821abc3538ea5014a033c06880c91b4238e467290dd1ce22c8470a862b07623a5c87b85e91d7a44262e88b1ca1ef0a6472a50f19bee3b0435786a71d2e17cc877c5dd16392c8618491f6814b022c75280a5164239c2595d1211bed2c861e480970797028c86d43c7814643da052c3c901163b04238807d00b2074c18380af0ece21dc3c487af014a473470a862b07624442052c3c901163b04238807d03a6016418380af0ece21dc3d78df7014a385431583b104260aea052c08b1bee0f24760847100fa074c02c8307015e029471c83c71d2e1abc35385dd0be60ea486443c7860e275a052c76510ea1d64045807d061247dc161923919c9022e1e480a3014a022c1e583c71642032487883170ac23962590c08b079202941e583c716020c044d881d500fa016438080af0eca21d43ac8b2b1cb2389459090f0932b0b3c4ca4b2b814a0f2c58ac0a311c30c2c2b043c783aa01f41d88b2b06162c54595830b05fe26c402c80af11c21dac38b83c69d070a0c2f44b2b80ca1c0405184790892123e24780c491c326c417f8059015e1d9443a87591c821c044708b21859e11e44cad25112750f2e04580a5079226541e58b21019243c41868b1496430f24052808b132a0f2c38080c3089a0f6417989b103aa01f402c80af0ed221943f191af07922c0402c8e65228637921e5c701018611341ec82f30d4e1abc2f982ab1362075403e805907760ec418e83cb015e032488488e10e2e2c842ee917a87971a9c35785f307961c5c5908b270c860cc459543cb8ed221943f186a70d5e17cc4d880591bfe3a7c1e5855f0829265605280a3132a158458a499581160f244ca8e8321de26c403e81d516020c0402c80af0ed221943d2920b012e3792877c0971cc93a0e74180a49d170da41eb45618e0215824cac3c90d4e029435785f30116075403e80a30762265438b8b21164e190c595847923a526564ca80c911c126566ff821305fe1c044d88059015e1d943b3887510ee1d343d782b51d0639044ca82cf07c233ac22f844a9d071c04051856188f2039c8c7844c87972c842ea8ec505323972045c0a30796022c8e690ef1c11022e1e483cb160226c40ea807d0ac2022c1798313061239946f28e250bba39e606890b6811715841e483cb1602029405187d10116382e1e9864881171c04163802b0896113c16182c91362075403e808a9603029c73c4561879238746ec830524310f2e05283c91362075403e80590e020f2c06182f3089a0f842b091cd0616382c701803701a248722b0c0a50796030c179856106122c0458ad13524612c061e486a70e02029435785f3089a0f8422489b103aa01f402c86b1015e) (ReplayFast.packedGroup 6 0x15841808d43015e446c8e487668caf01f438080ef09e62fcc5fb86570ca137260cc830b1b920194051915781ce03126e4c199239a01f402c8dc908fa2c24057915708f639c28abc76710ee1fb423e8199239a11ec45c4dc983320c2c8e6808b00fa028c02c847d161202bc3b388770fda37247048b010ac2446c7344dc980fa0164057876710ee1e240458df301161c048d68dc8a29f141c2c151338c563a3a45cc08b00fa3b0470a88b91d4a446e1ef922296572cac70a4ca7994e39a286dc1d303aa39c20ccc0a321b60662874d11b015d0cde17e80a88333022c051819901ce0cdc23590e8866f0664073808b01460cdc738847b21d10cde0cc80e70116028c0ea833721d33a4c732832f9602379438086af0d4e17742f988f7185a2c1461880c50c8a0c246178e09065e0abc4f84e93861e43a219bc1991bca01f402c847908fa39a4732864916020f7c2ee91568333022c051819908d60cdc1e487d18e0211ac051857f0fa242c219bc46b066e26c47608475236d0cde23583c88333066423d81d300fa016405183c90c9202bc3b488650fc60cdc661876510ea1e4c380857f0b0a41b46cb8e9311c305c40fc43378e02028c2c184e300b2238474f41998116028c380819907920cdc6fb8dff0e2e039c58588fd018a0ec48fd433783a601f402c81990792192419b80aea0df385407391c2866f022c05187010d5e1a9c2f991b72266177447b8c2d160a30c41d887170c8a385419b8c2e833311f43248de903a601f402c80af0ed6213c40f808b0d5e1a9c2f9906f1bee37fc0cc8568a0df074c03e8059015e1da443287a50186022c380906f0bba2c1461883b1077e1c5c70a914f04c941be0e9807d00b202bc3b388770f12022c83751d18fc2472643b87eca3870c2406251b78e021abc3538e971d3e17cc38b8c31161630dc47e8643076230ec706833786120cda8d7c059015e1d9443a874d00da001c861433785860cdc06251ad8e2e4832899c76710ee1e240e9808b00fa41be6e48df3876206822b4c7170ad137a6061808b0e021abc3538e971d3e17cc38b8b0b186e30c41d886431c1a37a461d4cc59bb22c8466248e1882a106c1ec83df2286309c75643c799aa2c84704419989d237ca045c0a301160f1c0cc80cf01a2460486d90d48333028c0cc88e121b6025a72cc0af223a04da0ccc3c70332399465cc0a3235923860cc83c71cc906660458701014632e42c184e3078e01f402c819911c241bc5808e5908ea3894736918105f607240b890fd815e1d943b4887510ca1d343f1806b00121052837c7010116028c2c183c700fa1a9c35883190cd6444c2e691a921fa463c283906f1c4a48bc8b18e6891c3066465c83c7011601f402c88e1160211d466191330fc621943b480af0392025c8c0c7010855238665c916511c211b40458701014615fc1e391a706361f4473451658d5e1a9c179916491c3022c38080a31972160c271807d00b22384705c0af0eca1da443a88650e9a1f8c924841491c30f1c04587010392469c18d842ba0da363a0ccc7010116028c65c8583078e01f402c86a70d620664470830b235210ac58090b122260c048c780af2302382c734518f832e07248988d8f230f0e041eb518187be138c02c876910ca4802889d1cd0e02160c35386b11c12382e1eb83810a0d10ae18590e8833332e41e3808b00fa028c02c83c9160211d47058cc30fc621943b480af039206648d48d9b1b1e0c342b04199878e32e41e48b0108ea01f40518e0b00b2022c66187e310ca1da405781990392065c38387010852444c2158e9a998711d438080a30b06138c02c8cc307b20f7c8a18c270835450e380844c9c170bcc7054cc388ea330a864c66d164e192c58fd0c9163d44ce17d83051bb90f1e0458701078e033c8a19132a2f70dac8aec62b1515450e04583c7019e03248a180d121aa3a6c1d880c7014632e48a8913522254546032830b0189450e380906d197d444e38086af0d4e0f242f9906d1b36369c6c0862b21dd435638090d49d371c048368d83164232fa740ce1d164233aa65cc47b011519363c487af0c9910ae041906d03810f1e21583c692070c6487e442b8e023a0404543c781160f1c3b78e8f08560f1c1d887b188622b6a3b7c701014611ac2bf858503a60164236906d1b363a8c0b880710923240c0fe43c788560bfc0e9807d00b202bc3b388770f121ebc1e384910c9a3a3a248c3c708560bfc03e81d300b202bc3b288750f6e0eec04587b11d3e1dbc2488e8e8edf0c64333922d06160c7c65c44918e02022c05187b10afe10ac17f807d03a60164057876710ee1ebc1d88ded04260aec2168e9f0ede19842488acc8edf01643b747b189063a7a1e3c42b05fe01f40e98059015e1d9c43b87890f5e0f1c32691130eca21d43a683b11d360ad43d882cd1c611ec603e81d300b202bc3b488650fc61d9443a874d228645742e887b0a28701649245113878e10ac17f807d03a60164057876710ee1ebc3c4864d1bde36ae61392468c9b0ec417f81d300fa444a1e3c3c70c9a3ab418c91d0878f0f1c21582ff00fa074c02c80af0ed221943d2876710ee1ebc1d8864d1bde38c410982b50e6e0b2c2ea8dc523023aa21e3c3c7061619348e88eac878f022c35786a70c9a3ab424183c68c9b10ac17f807d03a60164057876910ca))))) (q (q (q (ReplayFast.packedGroup 6 0x241635383cb0d5e17cc32486570116028c02c8701012e2414226802907b21d2c6bc8d7322ee11d438b8417120e1f8c4328769015e032489a8cba920b1a9c1e586af0be6192432b808b0cb2028c35986b12162241486088b90722142c1848cc500fe3a043158c271d4a350c38b8e929d031c0405181ab01d2430404580971aa2464c6ff836b0ca233ae06780c919d5241635386af0be6022c0518d791aae35cc65380e70e2e17741848905018922e638387011171329e04592268caf195c06180bd079647342b090c10e02028c0d58027194e1abc3538e82941b01fc3284561811619640518d790ac2283232bc08b08f6030c32c80a30e023a0432b8d6b0356009c1638e0d0c5615847474e818186028c2b08e809d2713cc60a4e818116025c1e586490186196405187010d661a9c74090c103560e4401380e901e60b1c0d080cf01923314675862b1b3606bc6704cc58d4e1abc2f98e1519aa3312740c46b0186022c32c8d791aae35b4506808116420b1c65d820d019243da0d0c46b0116196402c81a100fe02bc3b488650efa353c3158def1a86326c6884d4f80b2354468e8c9b1bfd068623580c300b2019c0d08dd91a5602041b580af223a353a6f4c08b1ad537060eb8d511a86352e3158d2a99370dac64d4ceb9b4e06bc6754cd59c3a17746ec4cc59c3a37646958cc38e2e0dac5624cb989e64912653c6b30d4e09d4616c27f071522e60d5802101e622e406248f78066493a45cc0d901c607123f6c4150edf43843a643cb88fa3a4a053c08b01461c046b280a71c11068604580a30e0235b470780a7a27e06aa04bc1d703b6352c8608d728117029c06780d1011606846c38097063643620d0c3cb01171dbc04580a70192068438087ed19aa2c0489a8ca6916f379458087010d5e1a9c2f98e650bba30b23f6c701011645943b747d182fe0e423b7c08b014e03440d080cf0ede435470191cd235238b23b7c0a30116029c06481a1019e1abc3538e811d360f1c3b78065239a0c2c70a856122ae2cac1418e190bd2174485e476f814e032466280cf1d36068474080a301161dbc8db87010d5e1a9c2ee85f311ee30c438b906e8edf022c0d086af0d4e17cc6f485dd0e0230b46188645091206620d0c47d1d26029c068808b1c4a4504051847d1d26029c06888b91c4a0ec40458701018e22dc06283191bba026c04e81a0814f029c3b7809719721dbe3b78e650fa2022c3809164834301f402c836901521ea4411878f03411dbe66187d10fda11ac051870108da11cc3b78e711b8239a23b7c7ed08e611b4053808b076243e488a876ea1f30aac38087051d4a44d41768ce521b70b3c4db4cc3814e38b43f680a708da11cc71891151c711f463f6808b198626c475c84750fa13ae638086b30d4e2c0470e8ec1239a41b46d38eb902e245044a18e13872e0e226e4d1391c81330e3f689951c1a11cc87c91151c29265654691269173380c18a8e128fdb029c3f6809719721fb666180a7011601f402c90db1b9247341de80af0ece21dc3c488b90fda399486d91f68fdb22e48ea90db00fa016466180a71b9247341de80af0ece21dc3f6876510ea1d64045870122262c0488d8e69226a11e44ca8cd4a22722e486d807d00b2330c0538dc9239a0ef4889511189c6160a45ccdc9239a381c45c8e0c987719bc61d48b9917237248e68e0923aa436c66180a7077a022c0519141239a01f4380836906fa45cc695858301de444245ccdc9239a38248ea8e1d21b601f402c8cc3014e0ef4057876710ee1fb4045870108f646b445c51d5a1b601f402c8cc3014e37248e683bd015e1d9c43b8789063247548fc847d0cd6173485b8e64a3f3022c8fbc07d1be5475618c91cd08fa19ac2e690b71c19372686d91d521b63722889c0af0ece21dc3c4808b1be5436e0e981c92302436a6e4d113014e48bc661808b00fa0164057876710ee1e246e48df31bc937263b488650f4a1d9443a87b708fa01646e48736a2cb0ec45695113998611f419491651c12074c8894cc3814e330c04b8cb91987029c6618e2ca31717ac6184cc3814e38940e9807d00b247dc7208307015e1da443287e30116330c8e6918a998739048d4847b198547de0538e2d014e38940e983292317462c7014a8787620dac54351df8c2617ba8eac64900fa0164057876510ea1d34036807d00b202bc3b388770f12022c002819ea3a7016450551a98d4e1abc2f987011c4a37747208e39231f1c5c2ee8c30a31701f402c80a7245e02bc3b488650fc61d9c43b87890eca21d43a682ab0116028c38091ef116e068c0748013000a03bc20a806b231634ba889c07d00b202bc3b288750f6e37648d78dc98b9a19845fbc66d06552fce71c84f31a5d06663808c3b1866193c61740a7814606645f980a68fa31f4474b4bf388d60c2c2b08e932161029e0cc830b0146029c0e9918f21ba46a486d40a783320c2c05183d3014e066418591cd00ca022c0519157165711ec70686571cca3a5c585c70107621c5c585465788fa3a7a053c19906164734045807d01461c046e483bb07ae0da41c08bf71d26029c5f980ef0cae2cac2c1911309c60c043284bf79b920664051830b07ae0e041b491cd011611f40538bf30cae11ec59546578d4e1ac42aa850b0cad2fce6e4819901460c2c1eb8381239a022c03e80591a56) (q (ReplayFast.packedGroup 6 0x42f2053c48b065a0252051cc7d052e358204cc52d1ca9025e15a80110426068c6f7852d1bed022e04591b101460f4c045c08b01461c0404b8d65035600a445c808b012e24546b28701014606ac0798d0902c2029c2b091b3010202646f291cd077a1ccc91981d9039610ac738473388da399204cc08b012e245404c81d9039606868c08e708133029c04b8e25011624546b28701014606ac0798d0902c21584399874d10ea1de43b282f7010203a402c80af026e11ac23784e30b0639c204bc0a70116028c3808099034201948e683bd12061dfc0e6809708fe15fc5fb90c10b2a354a3bfc7010116028c3ef877f1ad51f7e38080a30fbe1dfc04580a300b21c046ae8d21221a35e40688475015e1da443287e308f2450c1ec841509c613cc2c18d728fbf022c0518059218235748868d7901a211d405787650ed221d4432874d0fc611e48a1802907b20f846b380372339068638080990116028c02c81a1013602ac04b847f0b06450c5fb84e307b20f848608d671ad600dc3f6806c8343029c89087010116028c0d08e2d1ad637b406890c1035603cc67741a1814e026438080a303421dfe0d580290cad068689081a1011601646bc8d5d1aae45dc23a80d1235e4584006825e8343022c051805909022a348a1802907c21d2c6b38d5d1ad6355c6ac803701a201b43a688750f421cdc2e685d50cc219ec6bb4099811619643ef81a1239a329c8608dc10fbe06848e68ca70e02028c0d580f3014e1584860808b0cb2482404c805900ce1dfc74f8d431a22383c019816100fe26f405789b10caa3a94836818d12a11dfe3ef81a1239a329c38080a3035603cc05385612182022c32c920900b2019c04088f10efe02bc237847108623474760816120da06344a1477f811619648e688f100b21d9443a874d0efe18ac47b8cfc8eff1d9443a874d00b223dc68e41a1813237a486081a103ae34fa0d0c0a70fbe02643248de90e02028c0d580f30ac2430467d87df0c92029c04c8de9011619640d082ab0efe11bc23884311d711dfe8dc80810e02028c0d580f301d215848608059015e1da4432877d0efe020467549058592282a3bfc0591a5e340464d8ddc83431c0405181ab01e603a4860877f1a9d02663ef80a70116196404c91cd194e43042b08dc1194e48240d087010146430435386b108f6453a0d0cca70e02028c0d580f301d24304858808b0cb201640d08081015e1da4432877d11e224143159193248a3472482c05919fa32e470a48f19a9635420d0c0591c1e350c6888ea500fe05842798e58815338c4701862b1c8102663ef80a70116192448290c10132025c23d8bf68133029c3ef8649120a1c0405181ab01e603a401386a72182158435881a1229e1f7c32480a7120a43042b08701014606ac01380e901e60684858805911e202bc3b488650efa02643ef80a70c92241486088f10e02028c0d580e90d661a9c1c88561216202a45f991b919d70b248e948f18d621a9c28586af0be602047568d431d4a309c27988f097e738c49038d2f17e6020432840a9920a43042b08701014606ac01380e901e60684858805901523314675807f1b55068606182c703412416858808b0e0235e46b68d57120a1774040808b1cf235723efc08b01461c0423e87df1a1e019418c8d6b035603140798e809a1f029c23e87df1bd2430405185610e0206ac07991211bda2fdc677cd3f19de343a740c7071d051f7e23e80a30e0e1c043ef81ab004203cc7408319018a3a0e07280db03893a0623e87df21822fdc05385610e02028c0d580f32242469c18a80a919f737bc6a18d1119df0dac0b089aa97ef022c05187010d4e1ac48a780968ac3033c068913b246102a61ef846d0102448438080a3035603cc07490c100b202bc3b287670ed221d443b88650e9a1cb43be87a50ac202a404ccd2919f6026492240a98e02028c0d580f301d2430402c8213002e00cc677836b0151158638080a3035603cc8608cfd1a5615846ec47df88fa029c04587011aba35b417c80810fbe0c6433585cd22c624160e6809720da354a3efc3df08da029c0458d5d01a224146b787010146160c271808b00b210543ef88750e9a41b403881711aa524160458d57234e0c546ac821308da020417c80d100b2025c05790c30eca173443a86610f6e2fda1ded22f077a380a2b0c1610e65029e045865901461c041e585611aca2c040d58029014e18ac45cce690caf11e422640a78ac2029c1848e088ac30f2c0518657120a473418588b90ac1241632b808b01461c044828e81089a35ac01481aa9d0324141e586490cae022c32c80a30e0237a486081ab117203a407983091a9e44cc8608e0f1a56075c3bf4d4f80b2354470e8dff03ae0dac8678d4e8eff1c0405181ab01e603a4860808b0cb2016404084710c56376467e8d2b02c20dac09a877f109e1dac05780cf0192360c0d78cc899d7022c04b8701014606ac07980e92182016470e8ec11a9e01fc4d8877f109e1dac67580ae920f0ccc06249058796192432b808b0146016438089050b06138c483844d005600a41ec874b1af2355c8bb8475083a1f9c41187a923b2022c02c87371ab1241e32b8701014624142c184e30796192435386b1120e43042834907a162022c02c8d791aae35b465385dd07be0b6c20e8d550fce083c41187a904bd) (ReplayFast.packedGroup 6 0x120c2bf83c98d5e1a9c212849507911dfe3808ad315c21c1c3818ea50ab2167456a47339c1e38c438291a28ac3026438086af0d4e1c1423e877f20da03943c488b9065e158402283c70fbe06821e3c3b10e0241b489081d30a5a0f1c43b87cf07620394380906d03a62b6c91a842d0e662b340be91a0878f01f41e345618e0241b404c912103a601f40458c8913ee32ac02e856110ee1e8c8bf9140865f0ec404c912103a601f4380870505da23dc19782cf019a26dc44d89b90a5a10c46fb80af04261ed247bc08b0e0227dc86d8c7291730ec4072870120da022c38286b1191e38e429681a105220bac6d989b705a633340228095036a10843e58d011c5238d42648ae88f130394380906d08fa44840e9808b0d5e1a9c3828c8b1c06376470a805d08de14b40d08789008a1f7e148842505d617bc04a848d0cc11e260458c8b00fa332406680af0eca1d9c43a88770eb21e24066807d033e0a4400289f301091dfe23e87010efe37641d88adb15a610b42968acd1bee122c2bf477f813211f4380805d012e15fc3bf83b10e022b6c3ef8ad28eff1c0423e857f0b0a44847018d8301a61dfa3efc42d09162b323bfc1d300fa07ec3cc884f0ed6449c057467d884211a2324c76b015d025e02e80992242074c03e842b240619241d8867d0e7614b46d080d315b610c4057876710ee1e243d78097059637341488e548e771c04569467d8d3e1c0435787051c7214b40d0842105220a7471485c91b6638f42db8b028c93020c89081d300fa380c6c18e1520b6034c8a0846f015e0da43b488650f4a467a215c08b0e02322c4fb9164879317bc33043c78f1206d40518d14865f1c141768701199a339429689b713e60a440d0c6b30d4e0e248a040a381da067204cc6b30d4e1ac405180bf038e02646b28d6d1aae020402e83030cfa489c6bc82db16420b0c2388d5519760b2401d81a1116e032c91d8d530aaa1c5c0ef83911a4235bc282836b09d62aca0d0c08b18fa11442108d668133026404580de81331a9c05180c107921abc2f986b3013237bc7568c270c9203041e48ead0e0e077c0f68ea50e2e473c1d8873b1c1d026605180c107921a9c38386b301320e4419781e30efe1cec35386af0be606841e3829b085637b46ec8dfb076218ac884477f8d4e1abc2f9808b0e0e32cc6ff8d511d3e0a6c1b58ec50baa2a248ff873b96420702197c6b30d4e02641c880a301820f24481829b065d026635380a301820f2435981ed12060a5c1c48099228119261c88d4306d62a6a215c36b11720ec469543c788560ad61d8915c8343022c64583b10fbd029e15a8e148147029c04580a2814f029c155873b078e0b6c6dd803b1bca01741e591bd160239a403e864906120b1c1068e6507be17743bf8d3701de074400b872d10ee1d9c3f080af2216032c0d0477f8d4e022c64b80a706120b1c013802316421c1c3598a868e77029c18482c700462a1435986a711ee0e441e586af0be61cec6f78d431d5a309c6618ea48e77029c18482c700460f2c54586a7053623dc3598391065f1dfc35386af0be61c041978dff1bda37dc6fd852d0ba22ad2197c6b10d4e142c380832f156a2ab439d91931d3d0cbe2968ec10e760cba545ca85120523de0538309058e008c54288f6950f0a5c1c4815302f2070a542c0e7137b11ec06248f78796029c18482c711ee240e35386af0be6022c3808c891966327c4fb918f195523de01380230d661a9c3588297071214040ad48b7a2b202223bfd1410e6714b469d836b1bed029e04580a701bf1ccc64b40a78d4e037c35785f30efe489c35980a707220ec445b8def1a863ab4613836b151122de3bf80df244e1acc35380a707220ec43ef88b70d4e1abc2f988b919b237fa45cc36b1a7e354447890ee916f1a9c35785f315162a243158dff1d3e175414d8ec48fbf022c6448c7b22f632ca3bfc0df244e1acc35380a7072238246ec8d2b06d610ae35786a71c1a17cc66a832f87522a2206fc6b30d4e029c1c880df1aca35646ab8d2106d61a9c3588b151ad6142c6b984f3074e2a1206fc0a701be1acc3538391162a0cbc2158733852e3912215c6b10d4e2c5428583b1228234ec2158def1d1e3a941b584f3150910ae35886a70a1634ec2968df71d2e0dac54284ed1d610cbe35986a70722022c3808c8918f6325c4fb8a8681bf1acc35383911c12383c6ec8d2b06d634ac38086a70d622c54706850b1c2a13cc2968aac814f10ac1e592270fbe1de438086a70d62029c399906d0a01029e3bc80df00c61c1c380877f1cd23994197852d1ce203142bf8e87014e07023bfc6a70d5e17cc06f806307621dfc6f78e8f1d5a177458f87ed866203123bfc3b10d4e1abc2f987010efe15fc14d87ed0c562c7439d8ded0ba237ea3f6c6a70d5e17cc3808dff1d3e3b142ea8b05163a10b42458ae48eff0ec43bf862b164e1c5c878477f8d4e1abc2f98e9f1d8214b414d877e8fbf10ac1e5877908f60a6c3ef8e691d4a3ab41d88717239d1f7e3ef8e711d820ec431590f08fbf1a9c35785f30a5a2cac3bf88b70c562c023bfc70107622c2c5828dff0baa3b123bcc08b0d5e1a9c6448c97194632cc1d8862b0be643bc64f473382fa018c35986a702b20a5c1c445618f1214b40458df3192d10ae0458c8b052e381a15ace1d0d5e1a9c70685f319aa))) (q (ReplayFast.packedGroup 6 0x10ac1d8873b0632120c56d8ad30cce10b42468acc814f025c04580a9012e022c05383cb012e0a040cc41a18a0e15e20ccd1cd1612022c6598c8b0c560ec432688770fc2212c64f847101160f7c0cc866d0d12196c2e88cae833322ec5938b230c96105a054c281192d029e1408ca2813339542968e071616397204bc701014e41b40538097013235946b981991af21c5c6b08d791aba022c63e869f0d5e1c0c3828291015210846aa868d1aee17146b3866f0b6e316a0cccd6108fa022c63e81890f9e1ed2054c08b053a31f2053c0971aae01746b68081013235948908d5d0cb2354c0e680d3014e02a49138d7908e202bc3b288750f6e282c19582c90c86337416240a99aca355c054846d1ad502a606981cd00ba0204057876910ca1f8c05480d3039a01744eb40a989061c0433686670cc202fc2e68583015235aa053c099012e35946ab91211ac235746a980d31ada02040e6805d1ae6490c057876510ea1edc0458c7d065619b40538d79053a19bc6bb40a780ba11f43338661062a1734926409781321c0404b8e69014e41b40cc81f3230239c42968e450116325c34f86af0e0a0a442108e610b920ca46dd8e250116325c38087051c120bac16589ef0b6e471a053c097013239a405381a11c8a022c14e8c9683432c0471286af0d4e1c0c382868d0bd6462473a41998116325c738852d03320a7472241999602389435786a70e061c1434685eb1cea19bc0cc40a79bca022c64b81a1014d0cbe18a866a8343120c38086a70d620f242bf857903da141a054c4e32289029e6c781c900fa39c4237832908fa3894069805d05ee02bc3b488650f4a38244eb82f700ba19b433085cd0e6d025e380809720da158404c808b014e328c7568ea50e2e240c7568e311bde1abc35387030e0a0ea2053c0970ac2026404583c70152029c0d08cab065e0a7472a432f8d5e1a9c38187050d1a17ac8c48ebc834311c489081d30d661abc35387030e0a14b438b81a122820e440ef817f065e01f4045843901ae082c0da858518ee159c0768825033e1f543c844398e0223ec44d8a09016a02bc105876b0b0a213c40f8566814f15840538e15076210e2053c0970d661a9c29681a12282029c0ef8390815338e429680a903410f1e89081d300fa022c35986a7196637fc760806101ba01744d8852d034245040c4829106d20e446ea81df041e082c12e85850f52208c3c78821033e159407484e302a90ea634685eb1d5219bc2e98c66865f0a7434685eb0e0214b438b8199186e190c61840a99c8238e429687170116323c7208ddd0e021abc353829d21f6462a053c0990ac2025c05483a9012e0cbc2b080990e02029c3bc83b10c560f1c583432f8132025c0548561065e029a1d4c08b0e021c146598e1d23fe3b04148852d05d6375415ac2cb136d02a645c8e02812f158404c912103a601f435986a7012e02fc0548def1c623ab46cd805d01a6265475281ed0722350c857836b15062a8c1d886550c8a383c91591168153025c05f80990ac21acc353864703da0e4405482c3056a36045448d24856b0b2435986a70722450489081d300fa0ad406990af08621cbc47b8d2900b6445c32283a915c11cbe47b8dfe856b1acc35383911bba481c54340a98d661a9c1c8912101521cbc6c08d831b4e34941b582b48e5f45040e9807d01a642bc21888f100b602bc3b5884f0fa61cbc3158a891bb11cbe0e98dff1c3a0dac91a4647813215843c48e410fbe38e221cc70115a62b6c296862b1d81025e04c85612242074c03e8701012e37bc7188ead1b3601740698439132a3a94482857f0e5e1e64427876b0f7a02bc323832a920b11ac48249959b36074c03e89b1015e1d9443a879303f6161c75144398116328c030831d1c1e1ccc1d880d5137a1dfa04bc0990ac2025c4ca8789087226fa544c36b150f0ea454149bf9b4e360435786a70be62a246cb4439a242074c03e870101a62a1c6ff89bf08f615fc3978799109e1dac21c80ae950f034c0e9807d0e0201745438471015e1d9443a8793120a1cbc2bf490580ba030c48282c2950f017406981d300fa1c0423d857f0e5e1e64427876b015e11b474f4789813215843c48a8b150e37fc3ef8df695171c0c38087051b4e3684296871703420a743468c3b1b492a1e54387df0d5e1a9c2f98e97151317741d48ad8950f034c02e912103a601f476089b10a5a02bc0d091410ed20da443287a5052209741078dd48f13022c3808cb313ee1e246554995a24237746c38dc91c821f7c71c8995150e38b42ee914b22a626e2543c20d041e0b1416f8db29373017412f499580ba074c03e8701199a032c057876910ca1f8c44d80c32291226e38290e505851f7e38092128f131c5c5b840978132158418e80970e76018490180d513791cee0458cb31b26322a04bc7890762025c39d40a9815247bc56d456181321c142b0831505860b1c011821d05e21f7c06b889b2349240e14e8e4e9137158418a889a8fbf02642b083150fbe226e06091a68fbf1c1418a82c3058e0874178802305920aac4ca912103a601f444d87df011632242ec88f780ba282a44dc08b191e1f7e06a91a48ac3158406087cf817e469a39dcdf70a5a1cea3c4c0971bb115862b087890116328c3da81891c9d1ed623e80dd0792082a3c4ce0f0762022c65187010efe) (q (ReplayFast.packedGroup 6 0x1d64053c8750f0d026614b808b0acd025e01f90b901160a5c63d403f84be393c01f825f1c8900fe0538097035a06bc04081970d661a9c860825f0716196404c872f228210c421680a9239a0ef4699805b03ae02bc13d89f31b6e3414668803f019a22da057c09904be3882054c097032e1acc35390c104be0e2c32c8099014e1cbc0d787070e0a02a433e8288814f097c72280970132097c3268081032e1acc35390c1071619648a08431014e473413d83bd015e0ef47108d8b03ae016c0699105141502be04090c1221e1cca053c097032e1acc35390c104be0e2c32c8099228210c43268081014e02a489082b501be0a5421580bf038e10cc71084391b16438c0698a0b015e2a0c3b482af10ca33f43be86468873025c3838705036219f2219d0c11a4a34bc069916c885743040cb8659056a10e4383869f0e021acc35787050356009c07981c506c6024c12a84050b85097e04c80972182022c12f8ca31cd238c46a182850522448402d8def1b8a0dac107825d0f52208c3b0842b035e3384217c07b019a0b6401d80848857025c04c825f0116328c1428def052237141078e69224243046a1805b06d609743d088750f6e1acc35383911c62065c32c8d9b01a62a0c19182af059246e4707425fa1821a7c35986a70caa0a1414e82910722097c0c481ad06ca1a7c35387030dee0e8a12fd0c1014e02040cb80df122a37946c78e251cea36ec0e582f701a6083c12f874b017e03040f48e712396430c2e685d30cd62c0212fc20f05ee02040cb865901d203cc684803f0856430c12f842f0eb510ae2ea8e6481bf430405386b30d4e0e4404081970cb244848a08431086610b439981d70e7602fc2158d871b0235f41b59215225e1ea4411876d0e7202bc066921101d6037a215c1d722424304053842b03621cda215c42b11361d944f98a0a8ecb33346d98e0305a600ec45b473ba182029c89087330e0206ac07480f30e7636046be8cf306d6083c01f825d0eb7005c8b787a88e771c040d580f303ae448486080a70e6f1cdc06980af14161d94164887523721e4c0fb815f19ee0b2c67e4737814e37746808db3240e083c82986468e6743046928d2f1a4e07340698a0b05920b2c8dc8d2a8cab02040cb86592182022c35986a7192e323c63d872f05f2016c0eb85d90caa46e48e682c90722282c21891408e5f02040d681af2182022c3808c8f18f628246398c7705f2016c0eb80390e5e02143ad88770ece02bc237906d19551cbe04582c9059e46e46454655810243040458c8f0bb231ec640805b03ae195463b80eb02be1cbc0f48cab08de02bc3b2876910ea21943c9877d03fa04d409b83690aae4502397c08b218231ec02d80810e0207dc3cb879910ca213c3be876b026e02bc271846b08de160c65546558116322c6478705036231cc17682cf074e26ca323c0eb02be04d204cc08b013209fc1408c92879300a420843a983d22a1206fc03f002d026604b90c101161acc35383910132037c38081dd0356009c8ec81af032e196486087070d4e1c1435886470c9a0a348ee83cb20da14141e4842108d20ea47568d4319c2371475282d30e2e2762323c2970c8d0a261449140815302a4699464d8116324a323c08b1946159e645862b079632ca04cc08b01be025c86086b30d4e0e44383869f013210e414b828d06c2159c5908309058e009c32381c4856b0ad48a04567812e430435986a707220f2c2b3464780f21c1c34f86b108421364095456781320a5c0cb865921821a9c35885071c9e1c041d4848b0af20f243158e5c8ac303cc0164439808e1c1c6cf43c9998a38321d4d14111e210b4547836b1bb218ac6ff42b5885a34cc0548a8e851310b454740a986d63782053c05b00ba34a204cc1970cb2430404587011912328c6408c7b00ba0c0c04081cd06d60f2c65984710c56322c8dc82db16420c2416382c9190a31cc01380cb007622dc3a5842d03d22adc38b8caa812f022c04b809918fa0a146b04099812e022c0538099012e4734380870501520a2415a828504f60bac727906d07621c047108e550a5a26dc1658db6856b0a241d880a90132025c8e6808b07520ad413c8c92856b022c64787010e0a321417582b4878f01940ef837d02a50ea604590728513025c8e6808b19160a1470340a9812e0a0405441a183be03120ccc02b082102a6045827f1925026604c80970116029e64b82851c89026638180a7012e473404587050132328c707873307622b8456d877f01523ab4322864f15ba447c56c40a9808a473438283190906199c1e4827b05d5026604b80a70152066421c8e8701c247341de87070d3e1c0435986a70e0a1ac48588289050a09ec04c836105d6025423281bf00f2122c26c81a102550a261d881d3239a443435786a705120a1413d85e9078e0ea438282ed1c8227cc458443983a61c0c8e683bd221a1c147018e1d1b0611c406982890d1a386433788d913ad068607881a087530ea431590c88333025c05380a903a647341de910d0e0a0c6423e86670cd619b40cc83b11d0e09bc142827b22820bac1e387b107920ea61d4842b1b0e033465f442b81a6032c66643c981c2123404a43c780be392a1d4c0af0eca21d43ac83a91b66333401d82d301090ea64f991168333380c6c191271c1a034c02f89d68153473404587011916) (ReplayFast.packedGroup 6 0xe6c1b14d3b8d5634de2a884da9a67152c26c4d2f8d8e42a2695c4b70a7534a6322871a9a4f136435a85c28f9712c43e54d2589621362690c4830cd1347606d849c9a2b16e4423c7e3108d344604982f09a1f036c04a4d098dee1aa42e24d018a8a12c426d4cfd8f5a20cc2dc8695099533ee25087ad099533de127836499e7185c2e14cef8dca142a675c6e50715339620384e099c31c9438a4cdd80f2065266cc4af09b5335620685c899a31b0c38a4ccd8f5a33262ae88290b11331620390869987154426c4cbf90d21bb265dc24106c932e609284de996716bc2d6802c995f14642668101038a07cc2c74209841208040624cab824e0d92653c11f09b5328e1248360993f1e9440c42c1843a0b0264dc08100fe323a64bc86b108d324e43586ec991f168c3184c8b824e136a644c3132375321602e87e722aa43348ad800d1371320604084710fb131f61ef8c7b882e31de3b7806c98e7078c07289bc9013016c279880920fe04f261dc037186303440364c278a9a07125fbc037082e2fce3b7806a96570c3c3408b2388fa19922bac575096e14e2590c63d08d12c7e05b80b50ccd1e56042879503f12c560e6806896170e5c0ad4b0983ae0dac09a4b07896e150c2b5853890c30b2c1088860960b077c1054b0383c2082a574c68106752b962a88714956f0c3419d4ab580fe0bfc86f43d187a226e2559c36b015e27d412e4aad86d603ac19b89f502692a36002806e951712bc26c486d85ca21b2544c20f23e22a1e1e8825c94130d141b049f78b2a082a4f9c06b13df47ac043468b83da054a0d0c06303411a1634586850e292766064803100d5275e180915a937f0c340f78a84927707bc49d49b7895e1f2a4d8c3db08292656078815a887307ac03184388f2b460c3ca4383890621d21bfc38306fe1aea49dc31b1e9d24563a6806c920b27d41324735826e1a1e83e87348d071a1c3418714920702d405983d491f70b9c38a48f789e604f2478c5b70469236608a8239005922ee264810c917307bc42048b786d21942458c2cf0062021244dc06d07a20cda43ec03500d921e68668755243521de36186bd074521d618d866890db119c04a48658b42417a431c0390109218617a9197056d217601380fb06c6095242dd0d70ecd2146426806a909f1d3490d484b81b646aa424c74100d5210e1f283e30d75210618d83d4907f1c84838483d8fa61622416c0cd00760b64416483b876a042a41bd0cd0eaa01b241ac15d24350e3e3728388870f0e1c356838e905f098c3d9d153082d0f163d99217078901c602c8070905b01ec896482580ba430a411c05d21d120860409162903f0bdc8f9481b80be4582409c1cb22050cae17c832a90230204911480f8102446a2b4c4770ad12026237910a900701ec8f647fb8396483a3fcc1cb21e91fd603d893a8117022c4fb406d80b201b2037c05900dd01ae02c806a833b01f40ce425d80ba0972044c07b0111023603d808c856f01fc15b419f80fa067a0d1c07d0345106602f8418882f017c20b408580f6021221bc081086d105602f8414883b017c20e441b80be106a130c05d04c1099602e826484c70174131413d80b604f209bc05b026d04e602d81388277016c09d413580b604d221ac0810869021e03d8086857701fc15d443b810210ea15cc07f05710a2635e8288878f05fc1e347f190da21823f5c86d10111f2643687c88fc721b441a47df90f21fd2398c8650e611f76432880e8f3f21943cf477590ca1dd23ecc87523311ca643a87288fab21d43f547d3905e20b23e7c82f10351ed641788028f6320bc3fd47af90b621223d4c85b10791e9642d87f88f43216c41b473d90fa1cf23cec87d10851e6643e883a8f231f54420478f8faa204a3c4c7d50fb91e1e41188508eff208c41f477d909e207a3bcc84f10211db642787988e5b21dc396476b90ee1f623b4c8770f391a6e431869a8e7b217434d40178e7a005a39ac735002d1cc639880168e5b1cb400b47298e52005a034c0cf00b201a219bc05d066d1d9e077805b2175028e0e480a28ecb1b6c855475b8dba42b239dc72121251bfe35e86fe8e731af483a45c58d7e17121b2c6c306c909d603282748def1af437b44db8d82136a29dc7010a7514f6380853c8a7f1c0429f45398e0214e20a9c06302a50566031815882b7018c0ad415780c6055a0aac06302a9170e35f85c28b971afc2e545c78d7e171a2e4c6bf0b91138636084e089bb1b0426e44d98d82136226fc6c109bd0d8e361836286cf1b0c1b343618d860d8237cc6bd0df11bf635e86fc8df71af437d45418e02150204bc429012d1cde0bd91468c131b6c304473380ca411a397c08b19551a7e0458ca28cfb022c64f46598116323a32ac08b191119360458c7a8c8f022c63e45678116325a21cc31b234910ce03181df02fe054a034cd4700d110c60ef806302ee432a051c07d014510ae2338592877b018c0ef817d02a50ad631e82ea85131b7437b425f85f2034c19140dfa2521eba057c1d300ba0dac8f440a98b2a3d32038c0d100e1025e01f91e3007e0f3c01f830d0d661a9c04b8eb481331f543f84097852e025c01f830d07a607bc045870113ee2daa04bc097007e0c341e981ef21ba42e4898808101320b6c59090bf05920a5c0458c7d190227dc6428c7301de00ec0658085033e)))) (q (q (ReplayFast.packedGroup 6 0x540038c7a9f0307cc0c54f738c66170a7b4c76b0e9d3d5e2d085b89da7018c0308ed29e0718ec38a4f01825e3e1a772c10709a52fde1ed8bf691df1d7c19346019e7a1802448c0bd0172018c2c08ee50afd222e1dd83908c0301943008fdb00c63e1c7a78edf11de02ec05c80b11e02082c7d181650732222c1b583d5203d18067a788ef1e060e8476f8063017202c41058f57019e05c444a850d1122018c7c080651ed21b9c05e80b100c2189c90d84271f1a1d5420185d50efe127433686009e073d3c2768edf02d223bc7808399017201947ea80bb11160dac1ea90149e030e844774edf80c601847818edf09da3c027a7c0630a06230a477cf3d00c6140c03290031ff63dcc7e184ed1e861b6c47785d50c4e40227a1c6270df93cf605e80b900c616042bf86dd1dcb12dc2834ed99df2059c76c4ed39e7a3b94769806300c2057c76c4ee580c63cf40308ee49e7b3d0c0b2816b1e793d0e7a181611ea13d3613289f5027922164428fe11faa17447f14885910a40d42e99036910b17542ee9042907b1c7441e8884911b0ed44464ec58a921c52760c4f72122132a75ec5ab0bdd3ae62508eb52122423a75ac1071ab13ac617b88249037206c4dc4ead841e3aa618289b89d4b330c0954ea3882e02b44dc4e9f862e461a74dc0b7016a19aa74bc3e108893a4e29681a29d1f0744077813c9d0f12e41f486ba9d0705dc0aa4e8185fa09922a3c1d7027910fe2a3843f0ae939e66d290589ceb12041f484469ce31ebc40c4e6990d220cc2dc4e658d921ba2730c4af1cbb1b9435d46978d2e0d6272cc5a30b7139561ca909e9c8307846bb46f18ab21bc434a86910c5a431438c46f18ab21bc47204e4f8d8e1ba270ec5ab1c391ec63d888389c971b942804d158b4634543164e45869204641b24e418ab214ba71ec5a310621e743164e398c86169c3164e358c7a024c1764e3187fa102c0164e2d873601e40c843c980360f22714cfb51f7e18ac7e348578fc6215a712c24105d13886120836687a30f440364e1d8c0a170a70cc10109993856828871a8d371a6c707c7b50995383621690449c1301e4703c613084d380e08081c29bff1b842834dfb8a9633626fbc3bf20ad37ce2d185ba9bdf1adc1b24ded885a14ba6f4c4a30999379636c90949bbb128428884cc9bb310b43184dd58e26070263ec03110e711b463e47438e8622023a4c3710e9221ca3f8c03100d647ac3fa46fb8dba1bea115c7f1110108a6114822b0d7537362c080b3093910ee23683df083a474421d4dc981ce1272394c05d041e1ca26e2c47107be177420e4dc18606076c8ad4dbb81b20b7404a4db78d9e1c6a6d9c0e31add36ae0f180c490f721ec4334da7a0ba1baa6d2c0630a05322e2a684af191536862d185be9b3f325c3174d9b8ce6365e3a2886e9b2721a43d684cc9b1f2fcc20a4d8b9e4205a47844d878e4635f2349c78f0ead0dd67c18f850ba63d921b6c36d0d260dd26bec6dd1af9360e2ee841a9b03013c0954d7d8c4e1bda6bcc1d101de067245dc041117535de18980c48ee713243b9806a9ae703ac0778f0a8ee71dcc086446788ce025431b849c9adf07840624d6d80b639626b5c1d1033a481409b4d6780a600b26b2c5b10dc61aea06fc2f50646037c8f04d6185ea084416582b69a9f11d42e884169a9744ac19347cf83ca03e40ad46f18f9e221440c87af0c8a18b4347871885cb0b942ebc0d90129173e15786451fd113d62a9809303890e7e35685d7073e352c1da8a3f09ea0ed4356839f0dbe1b7436d86c50d5628dc5178a15146615341df83430e46081c2ce84db0aaa28b484c84a1147221fc2d3885e89eb1b7c2eb86ad073e352c1da83b7147e1b7436d86c50d3a1a9c1e78a37145e28544cf855d077e0d0c8df887f110222143f587d31a9e13d438a86370c76359a27ac6dd145e1b6c51b86c50d561bc426d8a2d0942143442f84f50b9e40826a7c5511a9e28b26a5c6ad0bae0e7c5708a1f0742358456a87231a9535861dc89b30dbe2a0c19f86dd15a21b6c56c86c50d3a1a9c355855d1ad61c6443f8881110a1fac3e98d611aca1c5437884db159e1284286885f09ea173c8024d658c6e18ec56e8d6515ad35ae3278ada9ac315445678d4f8a1a16226a5c6ad0bae0e7c50f83b913662b8436d8ad90d3a1a9c2a687150c6e2b743258d4a873f0e7c1b14d4b8e461b6c6b08ad88baf1b7436281011a9e35ac57085d715a22b7408f864b159e35b456a87231a9535b66ac855d0ffa414438c4d4b9a9e35ac57085d71a962b743258d61877226cc362869d0d4e15341038d510e2a155431d8d6115ad352e6a58d6b143d175e6a58d6b143e1c846b58ae11a9e040436f86dd0d8a1a7435383b913662a0c568811f0c6e0cfc5678715094215242a68ad315aa155c6ac850d0ffa4144402873d0e32175c27a4d6b9a96353c1db83b502021b7c36e86c50d3a1a9c4cf8a15147e28bc1df811f145a200451987230a9a081c38a859d0c6e18ec2aa8d67947628d46b2c64b1ac317dc8454d4b8d5a352a6aec5a10b753566250850d09991e662f087991061200625088009aa716848ba4d4f8db61ab46a78d4b1aa5355e2ae91bf1aab162c3e988849aa70ed451b48018a1a46fc2668801110135462a6859c9a9f1b6c56c4d4b873e351e08e83629a8709041b04d3f823a) (q (ReplayFast.packedGroup 6 0x295a924c51f0a26247a923c55109c1491648b851513d1490e54f8a9d1c722a6a920c6cd0d962a4a91fc1bf0386035c10546578cae11a291ec0c30af533ce3198cf2a4770f8422352398c8a3f5291ac4af198548ce21686f0a1fb186c87e52218aa248825aac55d16a948c624f84d8a45f366c859522d8c9617ec338522b84f617b2914c6110df1380e0418e028e73184439c522783e606fa40bc3e108951fae3f58816a447054c2855221823e13825f7c55917dd487e37185b30d7548762af85591801469e2a891a6a4330ee44e652178abe2fe290ad05d0dd1484e2d7823b0b89431632791d3218a36da727d0891c9d48468c48500a41f369c72c4e0fa3a6431490448399c1e20e2906c4a117e91e1e3c387e6a4170b4488152098c9e1b3c38c5207877227fa65fc33f10be32fa902c3ef19f9480e1dc89d2a4030ee44e451ff947e47f61dc89d4a3f711e422451f98d3a1a842f4477f8efe1f9a8ded1bd107147de2ae8718a36b168436491b4a3e70cfc36b873ca3df1b8c1c651ed896e392a8f4c5ab23bb1b8c8e351d993a60ee451e51d78772272a3d8c7210f611fb619c87ec8f631b7c31183990df1115e22b87b11cb146de36491b6a3ab143c28c8bf8a3a7169c327862ca3a31e7c11951cf8772270a8e5c3b9139d471e13785eea37b1ed426951bb8d962d8a2dac3e90b69180e2d586030b8946e623c8446a36f17e437551b3987e143460551af87de42128d6c6e10bd12ff62878bfca357475c51c51a98dc217ca8d3d04909b2136c1f081170059468e06083d48ac3136426d83e10ac12fbe2ae8beea3431b1c649519f8052007c0954caf8a3232bc377519d945a0ed45675199876a2b528cbc3b515bd2b4e1da8ad2a327065c0e0518f867e0d628c5c6c72309436e35e90daa3131ad42f45187897200b28c2c1072151460619a82f0a2ff1914338517b81ca07fc0624caf8aa621a443887ad0fa632ba8bbc6e10a013cf62d386c91e7945d626887b5107145ce2fd916fa2ba21ae4358880a2db12ec01651678292140a732c5fb1cc9459635a86a90a011a6634c84cca2c721a4375516190d21bba8aec6cf0c961c628a9d15317c1456636d85e8a2a7192c5ec514f8c8a193c5ed514b8c8a193c53b514989761aea8a3c55f17f5451685384d2a283444c0c9513b817e082a89cc64317bd21ee43d86eca26b1ed44388e4ea267181c2e248838f5e220c38d486b90d642ca898c35720bd44be3258db6a21b077406250bd8c3217122efc5d50bbd3a9612285ca908f211c2dd4e9f8d8e417a749c8690dd13a0e30985ec9cc318642e54dcd80f206326e0c51312ad36ce28c850d14b5360e28c851b12511e56065879491b3091c46c4ab583a62ad242ec0f110b91e662fb879891db17e44764d6b80ba3702470c0cf11c1354623d8dcc901307644044aad83ae2ab2559c303156522de0718b04821b03b4086408980760222436c05d21791bc632286f090230754749480f8d823982233c0db08cd1fd61038d508e9711d46c1472f861a36ca34fc0ef1ad50cae069832a88e311c4408467d88da203a2b4c1db0ad119560f48ea48c9b077c741464783d63a7a2ecc5f71ab9025e06d886c811703243fa4023804602ec163802101721d2c886806300c2193432380ef0cfa009438080bd089a1a7c236809700ca195417b808b0e5e160c27181d1007e43642ec88b707ad395608e8e54a25b177440d512b89060c540625129a2421d1c82751278d96429c890c1071bb943f626c86ab0ded363e87e8003001e363a88fc6b70bdd44760b285f0a237034440d511782d600cc58a511587b61062889c159132a0652887c2cb04bd31ee24083150cc9206e63d881aa217120c884c1ef0afd3a061098e80a20b0ed448d4b178bfa17ec58b510387de368287dc54b09b51b5636a86cb0da231a287cc0d905c60cea87bcbdd07de2e9a401c031100543d6107830304b943c6258853aa1df1aec42190e98b6600b22efc6c70bbe1c62846c2232119411e0f3831323093a9623f85370afd1c962a68725208d3a1e00f83e11d0e0d1475250e58bda17a41c286e102b5198e10d82748cc3198406186628f3316846ae864b0f31438e3b487a29cd3144428a8517179923b636485a11cd21baa473c8ed11ce144c47248ed8a32143c47650df8b4217e479ed0430dd5225644a80630a1a146444988971e7a140a754c5dd1d51436e39187148997128c26550a1a1421c6286ac7a31371433e294857aa197072c0698d6ca1930da464450c383b242fe2798136a10f072c0679086a17b01fc109872ca1771b941c850b98aa23362086c039021942c62288086a15b1ad426f4eb18baa0bdc0698c85083a003c00a8eb0a12b0194849c6e10bdd022e2aa80bd0172018c030802500421ac435387010c9a450c3a5850b09e6022c475509186d61fe2843c1650923124403550758e9a01aa044c2d9011141ce107825ca0df1b2c376506d8426209282dc2fd22cd414e43d90b28f731da43dc50478c6e1c5204bc0610cb202f40328061004a450c04b869e842f12448f84215842e085439e50438e7a219a81bc5ab0b8940d635a86a90a0d3fee36190648be30c0c89e45ed8be21aa42f64fe3801e10727f0c6830d0a0a9a7eac6c70e313e361078eb0905720ac3774f8587be10d2769c0b9016205741058ed298f7) (ReplayFast.packedGroup 6 0x170c9098e30a6bf03948d2535d845e17029adc079029206429accf491df205847b85357817e03043335355829e40d29a9c38b04f20e4298fd317263d4d4613d838ca69f1aac35680fe81ab035404a45758a9215d29a6d0dd007d09de1c382770b8a4d2e35b86a907154d26876874ea68f179c35d534583de0f4a2bad2f50a7e15d40f480c4a687051c0c94401881e100211fc5af047e17129a0c65f058d4cfe405803ea61f02d489d527783ba06aa90ec0510255309690e930f1849491683c802ca31b07840de514989720faa60ac6e524ed1b5636a8c149a5715ac69550bda48a27ea32cd18d0cb13f9608f8d009f5b1b848a44fab8c6642f279ac11b00a93cce380933e9e5f3cbc7f28f3505a63eb2797cf2f05960b647994f2f9e5e0b3c7d5533fa62e397299ec659231a00fa978c11d041545c60d492f09cbb12dc72e4f4583ca055210ec21d05892fd60f280f902a52e7e5fa8b9f182d008e01181c1038a434c079917100a200fc79fc3e100593b567aa8f451daa059479f533b81d604da7aacee91dba05ac7aa4ee982be058477453398c560ada869c02b004e1c040d590d30182450c01f533787ce111299ac38d07124cce0f58154a58f4b1c7f952c981664b22998c6b70d5240d46a383630a0207b408a8152a65f0c6c3354b2d965a284a83cc54920f14b1e38b9006a0f312fc0d49079241b499c29f50798a924bd429d8447035241e25e1d2c7241a2f0a996c1a70a751d26363874921352b861db8ae0a6571b8c98b86baa6530c2c2f5532795c20abc5ca532589624bd2991cfed1f5e0b2c7f35321871a03f435d4b2d98da0abc596531f8dca452298ec5c50d6e16b42d78365263704540165315868e0d24016440188024c5298bc34b262d212e026884aa63305040c65317869a00b282ac6c720a9428636390a0a62b049c48053138aa212c429f81b11a014c4656f83bf15414c3e2ae8bf4a61b2b841da8a3e920339141b28347005923f648088fd0aae23d2973d2eb25cd4c2e37284bb069a1aea885c551209200b408b84da99c3153467050bba21615fc2bc81ed21754c260a2818ca60f07fc0f853058dca4292981c11d06cd4c0672586e512ef1ae41c4496792ce25dc2af896892f325e42ab89749b1f017c6c752ff959e0efc54852fd834e14fa677c15119dd436e2a690da81eb03d407b86baa59b1b1c96652fb816e030410552f983c61602590c55316414bde38681bea5eb152429c52f3841606f2978c4bf0a754bbe37590b30d9630563648c149fab28541df8a1e90d721ac7ea52eba5d6143c975851d12814b962af923892df4b94287851d12dd4bb628b8960a5d72d0c28b893ea5d32f9c4cd851118354b9e5a88b610a22253a4edc9db0a1e147448749db93b6145c48652e59776145c4af52e393be27a42888916935f04bc4d752e18a0e1a2c28052df953a252c0978b5ca5bb18948024c1d8d8e1b2c60e4ac98d8e1b3456452db8f9e06fa96cc5f90bfa29da96ac2ab25a94b5e35584d8a5ab10a4318462d8b4618b2445c6d111152e7e2168b9ea5a72b1437452d1825e3dc2967c3ed084d386618683d48fd7128436c812f0fd613dc0cb8807037e1eb470c52cd8da21b4c55852cb8c4e4102855c6db0e4642aa964c0b70b054b1e25184a9177d0b462fb864305a14b164bd851717f14b0628992c0a587147c4ad52c18a3e25aa95fc513176d4af609390b8a5771b8435d90e98b6243a2930c5b324c14ae62878c029117201482884a90abe13dc38e812d11154ade1f69230a56b145c4c147ff8ffe13da91cc5fd10d648e2959c5590d8e422216bc64505ad21ee363887aa34346fc8d08880a56308e4123802ca55f1b8c13792ad8b6217ba92fc6e524bd46f61f791bd22050b5e2fe82d185ae215441988451be60b4494c4e159c2a1bba65fc6cd197d41763748e15a0ba37ca64fc51d0a1e25a2423c8330f5a37cc42384cc8fd71b6409787eb0a61114e64f845290a7385442952ab8c921df42b252a990fe1eb46ee52a7a40228ca6aacd550e394a9628691ae908f040411783648ce71b7439d42d78b4619cc16682d7108e4a62951c39d1e854a861d08f42a53f0e8437e529da52e28ea94dc6d10da628624b3c5590aba259a5aac55916a9220e44192998b4618ba94bc3b913a14a560bd817f037d4a4e2019220a5230074013812a8fd71fac27b448f890a123a738ce710c594a3e2168452a3af475c51a51cba39628e2946c1bf03824a2e024812aa0ab41543765289885238e2943c0fd02ad4a16072928384164a06060849ca4ff187c93c527d82020d9293dc47f089149e612485c6a4ef12e435d52758c8a48ba939c3ab0fc1094e091825306c949c606b926f809a070a847c4a90aae423a936c3990df949ae2168e38a4d319143698718a4cf11fc2235265816a030c24e526390de1ea42f05227832e489a930c2690bdd497e1cb90a4a4bb1b8c2f746038c66180a92dc6330b95429e36690a70995422684486ec81af06fc0e180d70129496612585ca9b3f367c37552578d92169c8218e64a39f473c51652558da61c6a929c3b913b949465e7851f12c9493e19f86cd06dd493623d85809d73157475c4ac58d8e1b343648ac4a497169c321862e94cb17bc2f4826d0ccd29769258a650aae2972925c55d0ab22952295c52b1e79492692489210a2e))) (q (q (ReplayFast.packedGroup 6 0x24861da892095cb1b045724cfd99fa3a4a9d0c61323594e7e38984d8a06f18ec1279036a73b09149cdc63b0b894e662a7840d09b14c7e98f802ca72f0a84151807907454e5625b933694eb269451282af14e91ee606882f5042200d416583230f7208ca9c9c05901a20bd4324539185f220b23afc75f23e11ffe37281490a0d1c7636887ff0e3946fe25086d1237e157428687fe91f3154447c40d5808a03529c7c04b1a1d429e28c90a69bdb12a46f6462f8c8a18ba9c6c6390b954e2e0248d0ea71303cc07b853a94130e4c504508b8bee192c367908aa70f0c549af53858e2206fa609cc13132214445ee53838606098a4bbc6ab12ed4e0617b85d523c120be2ea8303105d4abe3709261255a00b281ecb8f15b20efc54d502d88ea44b2815c4ed255d3f66064806c9faf153c2704fd19fa23f5c81585dd20793f468168fd10ba23f62816c5d50ba640b23d9c4750f654dfe23a820f0f670f6c3d94d97842611d43d947bd9b2e19da0fdc1fb0eda1ef276cced902e205947b8537d81de04da9bcc0ef033d4dce3cb9155111901a60e5816500d11d7e3af8322a6d7175440d536986061f629b3c3df08da105a91dc47924754d660f6815881bf084416580de935f245c4d789e8a693057c78b47638f121d8a7a1c6df07323d0a971c0dd160941ae0f6906aa47f48fc0ef81be9e8b03e47a251e7808e04aa3c8c5d31d5a1eac3c885fea3c3321420b800f801e0054412478787c2499a32dc7870cb5468623b8588a26716ac89950d590da435289ac70b05d544be31b82eaa23705ec878c0f102ad41de3d69120a08b05240c948658d922192477c0d111de01b212ac05303320952817c5010a0e07b424c80c49fb71c8c1444fa38dba1bf27a0c39d04920d8435686b70df21c2c2e24edf8a264682769c4a10a1e44d42664d1d824e427a584c6b50a7614fc1f4926693b7049c680490d93b6244c28c890c93e7277c4fd851b122d276e28f851d13b920764ed92e28acb15940cf90ed1039242632585fb1bed215e33888570b71241658683bf157123fe18f82a691f3412426c48f78776095c1c443c58976141a1d7d12f22f2176210cc3af04320f148f047af8b461e843d793690b7523d683b850091d7117468e48e98e461bda471c50f26ce426a45ec5dd0ba63ff245ac2f72235134641987ad0b820d5c26847438da61d0c84c48a798e61402452c1dd01ca4492451c1b90e29005e3f48016913300cc07680cf033e4d24035489783b213ac99d489588e626c2449c0e100c207bc4de488d88da0f7c20a488988a227ca443c587039e23823b9c0330ee520a60ec88f68d0f0f6c26483f28bbf1514878458d9f820dac7f940af80ca3a0a02bc6d10e8646fa00cc0bd01721604463806300c2006402b8191015e16342ef889726e618022efc51526b11636031806103223b4c44940af80c601840c880af1126147c9ac40af80c601840c8851326b24dcc8014057803202f405c8581118e0194031888900ae1b1c057909b10ce4144461855d237e3b7c8178fdb1f0e3d0447e830309e2177c07581d702c204d410a8904815f015c46385131185015e4638889003202f405c858100c6018402b80af0aba145428686011dbe225c47488a5031a07cc910858d10521f7c1f6840311c611641dc8802815f015c463801911e618044758d0111ca146c1d0889480af222400c80bd01721604031806100ae23cc1d0889326d63b5202bc8c700ca018c03080570aba1b443008edf205e3f6c7c38f41110e00cc278816101d6225c0c681f3111a23a468088f90b1620a4413881520a2085482291e7237e0f7c34380ae911b13c4368855d0b1620a441387ad20a2085484291bf07b61a1c58448898032018c0308889031a07cc44683a11211223647a88c70a2641bc43887d30b1d222647a88c7017202c40318061113214541058ed48033006445e88a68033040405e80b90b02231c032806300420064444812b02ba230c2ae8edf0c0223fc7ed8f87200606147d180cf039617c42ae887b100223a2444c8c3111223ac44680bd0172160476f8601118e02c4031811f112e14547c3816504163e8a0cec3b50339223646385130da24222444c8c7017a02e42c084b10a8a14ec45a860111463b7c44688a50a26018c7c38ca7035a4df4444488d9dbe180425885450a76231c031888d26f2329c0d68f87112e4df60b28fa2911b3b7c28984b10a8a14ec65380631f0e06b47d18165111922d6463855d1147228c1da88b4a6f7425c4475379918e23fc28a8ca7112d4dde46388dd0c021b7446f85e18aba230a12dc25b0bc14dd623a820f0f6523f603280631fb60dac7c348bd876a22f22efc5dd0bbd23ae46388fd0aba15644755373913215744495371a06a42526cbcd970dd54dbe35b86a90719245601a872912294db619e873ca6d702e4058820a9b27364c3745369a53208bc15582eaa6cf33ec43450ad8c7642b42e448ff89c6239c474850d11fd4d9618a8229058d0e561ca83628f331b3c3cc52af82be4d92590c0931641329e2a88ca69a57184c9574cd58c723352044c0cd01111fd639187f490c7032c43145438a8634aa8b8c54922e108fe31d823e9a4b1514692464d81e21932743c3e71d0d21460b18850a233016c88c4217819e085a3d9c5dd0f663aa29b2c1cb26754d8e13685eaa6c3) (ReplayFast.packedGroup 6 0x131c3cd81070212247435f8975131a24a46cf8992923b1afc35e898b12e6247449489910b42294c4cd85b9106241449da855522ba2672529c5850e2218947428a53038a368c2c38ebb08424ef474c8cad1d4e2bb60378a818ede2232529c499277e082a48ec6bd1302125435e86bf13161e6c4cd84d110aa1af44b9899d1252264432586708f371afc34e86bd0d861a8c6c1879b14b629cc5358495125229f453c8a810b4216e4418905115d91e6e36186bf0a3a247c3cd892291cb043c10286bd0d821b0c472891d148e294428f8a49092a24a45298a4f1cf22932472c8e50d7a1b045e3851f16a12f1e08786c1127d23964728be10d82043c5da8929178e081436086bf178a168435e8bcd0d9244c2472c6c125b623925f0c10f040a1af4360849517c2255c4b18961125225744b28e799cf242ca5f0c10f040a1a8435e86c10d8605bc5f08e971772184c72b8cad050a49741d14e978d7e1b045db86bd177e08146cfc35710c92f860878495040a1afc35e86c112522f845f48bd717be4b0c5f58865077208bc4f086c90d821c3c19682eb0556367c5f24be18d821af45a882050d82043c24a8929169642cc73c90b310ce4144360869d0d4614042aa920917c139e643390510d3a1a8c576d15d0aaa14022dec69d0d4615dc0a8850486ab168436486eb21be21a41aa88330b792ab686885b89253184c57647b39cf203123cdc6c30d7a24a43d986130f351ece36186bd12522bb43cdc8ed12491a1e18282f71c7d08ae10782f71371043e03c815d04562ab4080818d032a465474b828705260a6406d841f0d0e01040874687993236446f38e271cf6033c17b902d222e3a2421c8e5e821f13243438c9d1b7e01bc3a783ab06ae043a343c4c901b60f6c3cd844f08ba0fcc34387d700de43844468ca08f374ec40378c7f190e320c646820f0f66034c658843908fa325424e81cd0b0a07dc291878f0f354ec63a6875321c21de44d8852308d639f62c2849c8d0f1d343a790e10ed61a1c73d888d1cf91a1e264868707e60f747464f698d0e3da40375253a4a629229d7c45f08213a5e0ae820500f232b4019806f0ea61db43a690e102024ec49d793631d32109c44684651d2e3a9a9d7c101275d4ec675d88871b4546565568101232940be2d091f2955b01e4115815d02021a743518207155a40bc283817f1c923244019806f0e9a43844468e4d276211fc47553bd88fe117c74b53b18e224ec274bc7110d7e1b041f08e97082214dc93753b18caa070a9d4c1d7267540be9da8aad8d822d0c10386bd16ae14645b0422b892a08aa479c7110e12080c473c5730b39229e0c6829d031d1d0e96d869d0d46229a115c2050932057403c8625091232b4019806f0e9a435c1158743155a1af436080c5277a239c4794aad838e077c99d8d4c8e870574384870f06621a3418a83190636385c6fc82a71ce62ab40bf8d4c8457057410280790c4a32b4019806f0eaa1efc24484990cda0404384870f031a368c031822b018a0cc471d868d06560c6c739422b820206340a393ae840b08142fa86bf0d7a1b0c3a18aed17f608ac1a093b127510d0635f86bd0d822f72115d02f0bea2bb45fd87090d7a1b04387849506621a3432093b50aaa08ac5a886bd0d86146c0838a6a84571afc35e86c10d86258c49489911316267449c84c70b421b3c38c834104554ed634e86a30a0140be2fa8aed17f64ee49da8499277a4b6c34e86a3018240ba9dfc69d0d46078c0ef8504a77b4b6c24480c4a7734b6c961d2c30412080473cc5711cf14b0e96d87110e1216742b9905897f71afc961851d277212545fd8985277717ec4c453b98a3a14644be85f912f54b0e35f86c1275a12549db85f925862f129dbcbc70a3e25729d8d3b114e617dc53e497d8a3214744be53b58d7e1af43608bdd0d7a1b0c9d88d8314d52fee9d685fd0bf22fea9d9c5190a3a25fa5eecbd517ce17dc5ee53b18d7e1af49d48107133617dc4c54bfb8a3a263a576d2db0d7e1a8434e86c10d4617a42f785070a0209bc18c81ed0906054c00d8029018a01dc213848f08211d0e2fa86a10d3a2fec3a1826d0bdd1d0e35e8743171a1afc5768b7f26b717f45c54aed8d821b0c24a8aed15de0ed45264aed8a322dd23a1c2050e862ae635e86c3147a1af48cb4a4b872e4d6a3a1c6bf0d3a1a8c2fc85fb149614649d885070a0204b40a485550e8612545c147438d7e2ae419f8c41120a1d0a525c6bf0d821b0c52583b515d94ec635f86c314ce125453853ad8d7e1b049d68bd18bf617f45e853ad8d7e1b045e9cbd30bf22f6a9b1c69d0d4611ec2804bfb840a4b6c080869d0d46141c280814708f62fea96dc69d0d46018c28351958e2207125fdd17b0e2246540e242058d7a08145b04bf9866209ac153420582024eb428e87110d7e08145fc807917f606540c6839725b52fee35f93ad0a3a2fe428c8bfb0bfa081c8ea4bfb840e2ffa5fcc96b0bfa25c2102d3ad0a3a14649d88205092a25a2102c2070bea1afc350869d17f2231c2fc81ff040a2fec24493a726c603129d8c5190202125464f8079275f4e140ca818d072e1f3a9d6c6c116854eae28e896aa7531af43618991020e29e29d3c65f26bd4e96020868692f313b42758e9492cf259c4bc8982a7471b8c1c84ff59f8a3dd41b58ff49b3f169c32185fb1b3d)) (q (ReplayFast.packedGroup 6 0x3c7401b8849218507f69fe87671e12077c78680cf03da3c8c0e38ab303fa161c7904ab38ece3c240ef8f0d019e0794785807d03da3c8c8308f11060601740e3879328061f623b3d3fd20c23c441b583030e823c9485f87671e1a033c8488a89156542fe3c090cd20c23c441b587411e4a071c2f890f501a22ace787828f1e291d068308f110e82033c78681df03ba07847848f0b1e320dac9fe8767156641f4003875300dd1d0688e90611e22071c78e85d523c20c0c78c9407217e1d0490d540783c207ac78681651e11447604f911d280b3c8ca01c4731e3944768308f11038e07b40f781e31e12447478c5401815a418478885d508e6098c79181ed03de3c241b58f18a23b447478653f99b163b1a830d3f927fa41849fb53f381a6034478687911d8d418605f8f17050a09e47638f0f28061d543df94071e324fcc78481df1e1a443c12f8f13059241829f9cf17050a501ca008f23280a435c9f98f0d03ba35cc8618f1ca80f501486b8f1d217f071c0f581e703de3c246b990bf1e4550163a693f9280701c49fb476783be077478487671e1550060f781e327e63c329ffd1151e351df63be87e4a7fb3c846c5817103be3c329fdc2871e21106e279841aa7f320bc76353f7a7b63c529facd971e494fce9ed80bf1e2a1d7e7638f1905f2033c8238f0f0ebe0b2416590611e254f6e13f8f169e9b02b404e82f300ca0f7c7a685cd0e6609d43318f13004e3c3c17a80351e2a01b43a690e1082a138c8798f0909e6039c49d8f22a1e707ac0ad4f4d813a21cc01a93e89d1f038c0d04a7185063c522ffcf1b07b617fa3c8c791105f0a1478b47919e421e4478893c71e4a037403084211e3611f478e83db14e23c4c72083151e3231cc0d08f231e1211cc4174a719e224f1c7928f1d0baa1e442108f1b01ba018453880bf27b6416c3d587e9222a13a44fb8f2294e33c4410982fd08fa4d7c63981a103c207747848f231e323c2c275836b21e63a3a3c8c421278e3c947888f2714e24f2c3c84a71a78e3c9433793d88f233c3c538879084cb0a6478b400d83ae016c1b5800d22b619446e8801104c90036005800d1e994fc6179830b061a3c4478c821306d63a3e13289f51d1d4fbe78483811e3108d611a876981c23b1a11ac211045e3c742f18f250b9a031c05b803500da21cc3a78f1f01ce1da478a82cb046a29c41f0845b088d4fb60ae816502a63c229f5c0c701ca03847868ec71e4205c490d53e99e2e09e478753e7a7963c3a9f2c013002a04dc4fa89b88fcf1f943f3907d219a04dc00889b8a7c7073417c87d8a78b01fc17f915a90f321e4585c17f1e2d21e60a48141028a21e40708b0a90f30514031815d06d24f14763819506fa3c4478e809f015a11ac23a8f27018a0c54789821310f209729f0cf1706fa3c426b3c8431acd224e23988931e454f7e2768f20a7bb13a479053db83123c5a9eccf1527af0a5c78b53d5862a1204335432785960c9a3bfc37d1e2d17fe2e88a711a9e1dfc2ff47ef87be19f43f791551a9d4f4e1bc8f16a0db01fc83653d18bba11d48aa8dd1082e005475453cf860a40b29e6cf1b2477116c91d53cb85223c5a1e8c003001a0f4289ecf091b1644f2823c2791e2d1d463a8806c9b2f0a1c78b4bf397e63c3421980f91e16074c1e78f1897e7071c0e481cf039a3c2c7918f1917e63c4418b83cc97e71f3c8238f131e3a2fd40c08ec709c605745f988b91e4d2fce6cb874b00122fca9e4cea91e394f1e14e8f16a78b060478b53c38bba0f6c23a841c83f7097c0e681faa7830b8c425408f811e07129dec51d0a3e2f1248ec637066a24729dacb730a322d229d8d105076e287a9d7ca99077e2b5a996c9ad13660efc4ea52db96a6254428d851d18914b6633182a8a5874c445cd526d952e3d7e1df8ad49e7715dc9044f2d82d205bc0b88f3a8e57033c3954f299e520b4c1658f2c9e533ca41678f5ea42b270c4e4851913a527ce48689f2a4131524996510587720ed44d94937a20a24ca491c937076a248a87bc3db1a9d313e87b8c4ea32b3b0c74c85dd1bf145be02984108fe303243f85131809a1afc36083e1275d066635f86c1003a066288fc4ed09d2352286fcd3d1d2234344bc8108a1a343442e985d51d3943466fe85d11bd5419600984149deb080c2ce4ef1a33228ca764cec9054d2c2e0ca8b0b03193bbe13782a69d9b128428784cc9d970e4c84f4e71880e2a2a297c42d1ce214ba764c24106753a5e19a868c9cf318f48324d838d5a1adc2f44be18dbe49b2529ca5317c23b241658ecc97c30b3c1698ef0979b0a142f74bc78d5a447a538cf0f0b6e3c6a537c26f0bde1adc1c4482f86d620ba529cecb1dde0b6477a46398c72170a4c8c241260524a690a8e58923b090417548e587de39623cdc6a10d3a471a263c5f9131d0d5696c8a6f0bf629c2130d1510bd504e60758138840b083c130410fa1c22032084c2050d7e1a74351810f11ca13243cd810706aa0424280896a82130d544728205021e13243cd810702124ed44ba410991ca0404102810f0992131c3cd81070212294c48e435591ca0404102810f0992131c3cd81070212247435f855513220d54529896a86ab146408384c709920d544948a538d8e13448b149298d7e24a44c243558d7e0d544bd86bf22de12544c4499191ca0404102810f0992) (ReplayFast.packedGroup 6 0x8d403e83851e22177441147ef9e3a11d41c28f110bba037c78481d100fa08d41b488230f1b3c7406f8f0901d200840fe80c7018a11ec23c8f2310123c7a1c2cf1d01be3c240748021004e07f41c2878d018e4fcc78a830b22a24ce4542827508f23c9c791836905063c7c79285d110111e360cb83850f1a037c78481d100fa3c7411a87ef1e4e3c5c14382851e4a3b1c2e890b68fdf01f406f8f0903a208d40cb83850f1a3c740748027063209d41b488108f1b3c7406f8021004e07f4235847508e63c9c791831904ea03141a680ff097e12ec9644385832e037c1c28d970f190e160cb87ef062e212406f8f0903a23c74074802103fa11f49af80c51e1a0e14070874d1d8e435c0b2934693eb106c45c8f229093037c9f987691e2a0a0c3c647ef8fde4fd2417cf1d01be3c2403e81d101d208d4408d3df0ca11fbe0cb80df1e1200840fe85f50f1a0c643f7846b018a039407380e11e1a3c54763875f82ca1d7a3f7c0df032e17d43c683190ed2173406f8f0903a201f478e82351e2e0a1485b8ec68f1b4d3c6c185e90d6a03fa3bec30d06263c5478993f320d9179645c8f188a83037c784802103fa26fc0738f1922a20dac78844ff846a1ccc789807f064111362268f08893730ec78d425d9862001c12e444d889a4fe21e8c3d1104511363c888491e190aee4fa8e8081fb4f6c78840fb8f16374410980f986d6097206fcf1d01f60aec79383191e2203f418a8f13042608d41878f1513721754792831b1e323c5c07c8f0b07624fcc14980df1e1d03f607d82bb1e4e0c64788805d01f23c2c18d8f19062a3c4c1d8830f1e2a4fcc07e80c300fa08d407480290f463744876849b22b50aee15d87a301f6150478a830b1e220c2427f42bb81f23c2c07d85411e2a0c3478c83091e260ec41858f11042603f4061823501d200a48b490ed0576068c315844c8a83150478885e51d8e016407c8f0b01f60c5c78c83111e264fcc07493fd1569179607c8f0b01f6150478883171e320c4478983b127e6037c13d8f0e8ad34fcc2ee8f8d27cd15069fe93f301fa017407c8f0b00fa08d48ad93d11e3913fe7898213279103f607d80b501f23c2c11a8021013607540e481d31e463c3478c893b0f220c5c7938ec71e2240b478e40fb9e3a03ec793802103fa03f406280c70bca3c4407c8f0b046a177423a84ff1e1a07248f044ff818e124e3c8902d1d8d03ee01081fd01fa031407d8f1900524cbc33385cd1e3a13fc78f8493088d13fe01081fd01fa031406385e51e2203e4785823508da47840e48f0d0f22206c76343ad86f63c5a07ecf1d0bca3c4407e913f1e2611ac02e80f91e1601f411a80e909fe3c9c24184811e463c7c0ea86490f1a0eb440844ff842611ac07c8f0b046a3aa42ee87ab20da1fa40ea84ff1e460f7c23f8f1e81fb179478880f91e1603f43b48f2708f611e478e8f230a823c7c2ee852d0ad23b1c06880cf1e2a3c3479084e9217e2fc40a18487116d15a63c881bc89ff11ac20b40fb81f23c2c07480270ad21df43c680fb0906120427f8f2281f71df43c685690ed203e478585e51e22009c07d85cd1e3a500c0e9823501d200a41d8906d0937068c236844d8a52113478f40fb8ad21da407c8f0b0bca3c4402e80fb01fa00840fe80c5093603a401382c7156a3c4a27fcf1f10220ec4a01449ba80a07f465b8cb51e3a126c2368f1e893719a4249849b1cea1aec27f85808efb15a43a980f91e16074c03e82350bca3c4402e87690c9200840fe846b27d603123b4c02103fa031c8d2456981f23c2c2f28f11004207f47938769018e031423d84791e3a3c8c78f852d27ba37143be85688ed33c9c2f28f110ed2177478e476981f23c2c0e985e51e22017411a8027058e3c4c10983b10ed20aec3158f1f20da00a401081fd08d6123c223476980fa08d48b493fd23e917963bf8f1d196a32dc07e80fb004e09d42f28f2701f23c2c11a8769105e3b1c3f793d703aa11ec79147ef804e034478a847908f60a0c78f8f231e4a14b43f79403858e3c4a9ebccb5196e17944178ec71e4e11d42e6807d216d1da601081fd018a1da401081fd018a031c65a8cb701fa03ec01382750bca3c9c23a85cd01f23c2c03e823527ae42da9f4c27d1e1d4f5e01081fd018a07249b2c0e51e194d1e9ef8136870b03940708f0d1d8e059490d4235a80608d479382fb27ed08d6a0182f301d2009c11a848309023c747918f1f268e09d41b483851e1213cc414907f11190e16013940305e64d1c13a8cb7196a03f41c283811e324d949eb5347846a17342408f1f09063c8c78e940305e603a401381fd058e3c4c17f8f1907ae191c1b488091e1108d6a0182f30042009c0fe80c5058e3c4c17a8f15268e08d49f45347867219922f2c5e5268d500e788940186063c6417981fd07a52fce0ed8bf306f63c629fec4751e394f5e17f8f12a6730c3c8d2511d819e05c403550bf8c8209942f650618f5643ac3f4874d082e00240374d7386024ce2559d0cd1d0121260b38f208e830a749a441fd8e823c540fe93d71d8d1d063a08f2503fa3b1c3c88f0d20c23c440e382f701a610847908f1d1e3617541ed91e1280211cc3d58f230fd207b420c84ed1e111d9e1b590f48e8307f49e38ec683fb1d0479281fd1e3207840f581e703de501c7868f091ae63c8c067841f1e36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fcc33d847d05760ea4789874d070a3c4418c826487531e44763806d006e107c78d4385801a43ac82d83370b9a0da42198f0906d621d478c42bb8f223b1c072867b08fa0c540d08f091e3a3c846c584ed24361dbc4468f1f18f60ab62e6923b27fd09962f18664846b0994792413d819e3c3458593f31e2a07f403381a300c6033c7868e8f20b24bea04ecf1d1e124f7c6c58f0927e63c540fe806703463c7404f809b013a04f47918a8500ca3c442ea93e50fce105a09ecd8b1e12019c0d18f1d013e08d409e841b00ca175478842358fca1fa483e8757151a430a0d1cec727e63c5404f800d03fa0c3c18583091e4e3c4478985d320b61eac3f48f1d0e964184271815d02aa362a09ec1fd018e4fcc78a93391e4e031478e84791a9e0f7c78f40fba20e04f407d8f12827b088c18b82c681f718ac5388d6127d10296073933880b73c347638165013e02ac056805b00ca3c440528f1911720da44d540a5813e02ac03280998be23c4202dc1fd00b60c3c542405b9e1a3b1c78a80991e22029402d40df8f2e213488e405b9d8e016c3af40a59e1a3b1c04c8f1103fa016c9e983d681331fe484883690bc9016e18c831b1e22424478c400d80523c7407d8f0b001a11ac239846d1e463c7c29b844509161952006c0fb1e16037c784823501d200840fe82bb1e461944006805b1e4e107424180c501ca0ea40708f0d1e2a3b1c0b290ca80b7003415d8f231e3a016c78885dd070a194406f8f09046a003c0e584931e190036328805b1e223c7406f8f09046a026409e80a51e4e17740068f1906263c4c82d87ab0fd237149e18f1f0afa3c6a09ec0c30ca2016c78882bb1e463c7406f8f0901d2026c9f98f150a820c3c184813d1e4e3c4c3c085dd15650296328805b1e22037c784823501d20c6c18a8f191e26075c1b58a0c8133194402d8f1105763c8c07d8f0b01be3c2411a80e90a6e3c7c040809903463c9c18d8f1903ae02920d1c09901f63c2c15d8f230a6e3c7c294865100b63c4478e80df1e1208d42ee800d08763c6431583131e250266061865105763c8c06f8f0901d2026c9f98f150a820c3c184813d1e4e3c4c3bd91c90cf9016e15d8f2309fe0c4478983191e4e01fc11a830b1e2a4fcc06f8f0900b60c5c78c81d7055a026433e915b2246030c07481fd03463c348888d6d0ff64d241428ec68cfb03ec7858f1d0a5214dc33e8f1e8347037c7848f1d27be1e4476384ff06163c549f980df1e120c5c78c81d706223c4c03f82350345194678e80df27be3c2227fc2bb1e460e1478e80df1e1200840fe8c7308f63c3406281cb01c23b1c0b293df1e3a08d46c74385804207f406389bc85770aec788838527e64fda1c2c0fb1e160e1427f8369004e0aec788831704ea3224789807f0b9a037c78481d91e3a016c11a885889ff0aec7888385062e037c78481d91e3a13cc11a80e909fe194403f91cd1e2513fe78e93f30ed21e3478a87411e4d0e1615d8f111e3a00840fe838509fe031c9f98f1526720c2c793878d0e8317441418f2489ff3c6478e80e901be3c241c2882922460aec78881d909e6016c11a8651278a3c4c188841c870b0aec78880df1e12076478e84f3046a0da49ed8f151e2e4fcc14282791d8e3c3c01a806d0eae13fc19087e90b9a3f8a15dc3851e2a3c743be8f270bba0aec06f8f0903fa1fbc3a0878c85773c7406f8f0901d20c241868f131e320dac15d88288fdf3c743be8f270bba037c78481d909e608d4007477d870a3c5406f8f0903b23c74279823501d207f41878769083a19443a0c36910911076013807f28050e1606f8f0903b23c74279823501d24fcc1c28ec70f223c347588f250efa3c9c20e87411ad91076013841c8efb4fcc06f8f0903b23c7427982350ad317740074385a7e6037c78481d91e3a13cc11a8027001e17747938385083b01fc0cd8f12870b037c784823503b23c7427981a381d2362c6b6400f990a003c20e40fb83463c642b48f1501f600840fe93f30fde03141c28f1101be3c74784877d112603947638f0d1d161fe23bec1a31e3215a478a80fb03fa3a2c03e83851e22037c78481d10ad23c549f9877d0b9a08d441141a38ad23c541c28f1101be3c241b581a28ad315a4793802103fa0c3c3b491570fdf15a479380df1e12074403e8f1d00b608d4235848109060ab478f8f230fd220223bec5691e4e037c78481d100fa3c7402d82351e2a4fcc3f782ad0fd21df424084831e3e3c8c404c3df09e610523bec1fd0ad23c9c78a80fb00421df23f7cf1501f615a4793802103fa11ac3bece9b0189068e07d93f3070a3c4441780df1e1200840fe846b018a03840728ec721223c3207dd3f30ad23c9c1c28f1101be065c9a78f0903a23c7411a80e903fa030c18d83151e323c4c1b583b101f620bc0d184730a523c8c1e285828ad30e1478880df1e12074478e82350bba11d42b487ef1e2a4fcc404836b0efa3c623f7c5691e3a0e1478885dd01be3c241848f1327be4fc22b4cf1d070a3c442ee80df1e1207f43f785690f1a21261b58811879a3c622b4cf1d08ea0e1478885dd01be3c240e8807d00b608d484182ad219a1fa440488111e2a15a47548ec7002a001c20e812f2201204606f8f09070a3c4478b8f1d08ea074411a807d00b6420c86685dd05163ab478748099e3a11d406f8f0903a2) (q (ReplayFast.packedGroup 6 0x2c78880051e320be49fb400580163c449ed800d06d2002c78880091e12107476380051e1a059400180ad000e031c78a82fb05ea3c9c7898f1d0e663d342e68f1f17ee4f32006c00b1e220024784841d1d8e001478681650006001c063800d03fa005478a82f505f23c4c78c82232436003c3a6885b1e1500560738006801f0afc0d58549011d002ea00800380063c740048f09000e107423a847301ca3c9c02d8f228007003c0048f0900060274002c0e5000d000e00a80251e22000c04c8f1500123c2400380c7083a3b1c02c9101005e001401b803522323c6c78783690279000e0048f09000e031c05a841d1d8e07f40508003001601ac3a690d71d1604d2012c009083a3b1c6c5801500123c2400380fd004a072c9b24025804a001a07ec0091e12001c063841d1d8e01fc03e80a11e263c2c86489aa81330024784800701c63c340e58025818e10747638059246d00560048f09000e031c20e8ec71e32075c00a8f1501c63c340b2809927ee005600380c7083a3b1c02c80091e123c640eb813b22b637443ec874d002a3c441b5825c802b00540048f091e32075c20e8ec700b2001c063813b0fb21d3407e8f1b004a00bc01a8f0f027b086c00380b501621074763800d04ea173479f8f1f10423c72012c0091e123c640eb841d1d8e016400380c702761f643a6802481fb10747638037000e031c20e8ec7001a07f403580e501f904ee0038f1926ca1074763800300123c240b28b14802b005478c4025883a3b1c1eb8006802b0054005836900123c24003841d1d8e03946d78f0c802b002478481d7000e031c20e8ec700b21f643c980091e12075c003841d1d8e03943958f0c801f1134004c00701ce3c7478a813b1e220bdc09e84e300121d3487090eb004a26e400a8418801310747638007018e00340fe8009106a054a004c41d1d8e3c5409d8f11027a138c00380c70162003465b8cb50dca003c79184fd083601b490d8f0f006e002410f8d671e35003e17b800708e6003c0e79364801f001c063800e827700340fe813b0efe054a09dcf1d02ba001c063841d1d8e213c09e815d1e2a138c00380c7083a3b1c8708f1704f222347908f0f1e3e47c4156813a827b00340fe815b27c23c74012813d1e2a0bdc20e8ec71e3a00340fe815b02aa21e400380c7103504f600681fd02b604f41d68f18827b001c78e800d03fa056c0aa887902ba0da4063841d1d8e04f4788830315123c3c0ec85d50345076600380c7083a3b1c18180e31e1a07341e841a3851e3c9209ec00d03fa1dfc0ad40fb8a2614645a14007800e3c7204ec1cb1e19002600681fd02ba054c1bb8f16800f00340fe809d0156001c00484e302aa21e40ad409d81f63c44012809d05ee107476393f3103500962ee80248013001c031813d08da002478f413d813a03ec78882f727e6003e0078569004b17541328f26801307f4892809d01f63c4417b841d1d8e4fcc8168f2704ca0c542ea8f1320b61eac87587e90e9a10640048c30800f027407d8f1105ee107476393f303fa3c2400385cd004a3c9c132847d0bea206c2398f2300b616549ef813d1e3224ec9b88580827b0dac9c187a721d641f43a68547000a30c2012c41d1d8e027407d8f1105ee4fcc81640079e12027407d8f1105ee107476393f300b2009479385dd08ea15a4469882510461f64003812f20e90096784809d01f63c4417b841d1d8e4fcc0fe82650baa234c45a8821103e3c7c791805b004a3c4c82d90eb0e9a362c90d4025a70e31ec012848d24cd03ee07d83111e260c64793809d27e610747638d971e4a19bc8238f0f10c2068c31587bb1e3e213491d849a81f701940fe91251e3e3c7403281fd01f626f479140fb88da0204032809d27e61074763813d1e4a099479382fb01f60c8401a93e881f71074763800d03fa0f340ed81d91e323c2407d81530e9a20d209ec09d27e6107476381fd018a11f479385d105f6208409e8f1683470bd4193413d97e60764784409d9e2a027411a40fda7da3c3204ec0fd013a175478e409d883a3b1c09e806300ca3c2404e8f111e3a068c10288af06d63c6478b828b1e1e083c01a806d0e9a438487583a913723c9c05689f4840b04f420e8ec700ca3c44031809d06d20814787828b1e2d068e20e8ec7027a01947888063013a17d45e381a306d21b8c1c6828b1e1e08161028035106d068e09e81a3017607f41ea41a3883a3b1c0328f1100c6027478c8303057504f607e84331e4e107476381fd060a04f406281a31e3a11d440d413d860a1074763846b027a206c78e413d883a3b1c09e809c886707f4052441da7b203843c88f0d00c207f478e841d08663c9c23e80c506320c5418d8f111e263c6482d8dd10f76443c9f344339e3a4f1c792866f279610842ff441d81c24f1c792806103fa17542e88f111e4e0c648d243cd83b2076c9f7413b84f23c3c3aa87bf079a3c6409d8f0906fa107209dc74d079a3c6413c8f0f0eaa1efc86b81d7083a0da409d84ed1e3910763998f1301ca443c78643cd816a07f41bc83cc883700d41ebc0c700d90ea687590e11d5200546a742bb9e12075c89e42659e2e3c949fd8f25046a3c5478b82651e1a4fcc0fe82f7053a0a4c7638f0f006a3c840b88a8923e20da43aa87bf057620441c2c17116290aee18d83151e323c4c166825e84cb) (ReplayFast.packedGroup 6 0xbf632191b710de1d1433842b7a09a311c60d850d17cd084e10982fd056d33160b48fa69977143c9764c9789d62182000c2f701a200044774a6d94da157c52b4c41a42e3102553ce65192e492a498c111037924be1c08748917b402c45e8fc4925b24b455389310a1e24ba553c5110a3a2ac2496c92d154e145c5554c6998d231bc2fb8c5c940b281450785f713fd1e463d3879088671ab421942518c76185c128823f1c6132de35c84b3096a4ac46554cb589d213ac7bb4c9f8d5a1adc2f54657812618f432b4c85a7321ad466a4c658ae633ba630c1671d9d094612885c298931adc35a814f01fd094665982510b95308e03e852d08de4aaa5fbc237048600b2579c4af1a652bbe57985fb15dd2fce623851b17cd1bee1cc86fa97e32d2c3278b4c976b0a141c84b1186060bfc7da4907865a241a585c2451cc12bf69d78b8695f710943464ae98d6e1ab435986b9045247340cd85ea94b329641da8afc956b4b3436c8aca9567309461e4879839221e22a0c6230a8115a60e4856881bf00dc06f40f9860603e2546c6d123ed1e6e309879a94e301fc9c949f783c627da471c02711c5288e2368f84901b18f440642bf8dc20afa506c2c9276127d6073800693230e6c4c84341a75a0d024f6c0311fb127760be92e2937b1b8495648eb88f223aa44bc163112d225627488948dab1b9c36a49ab83ca42d24bec61d1e81256635386af126b17bc33047eb8a221faa490c6e51d0d15d625b8574869b0d349904905890642ea471c01b20f1234e068887290bb006c42e48b982c63ba245ac7011cb91b5636386d4915f146464f4899880e43f2449c34b243d21ee96c82a690f3032c0fc486183a24df242dc1e71aed21660668d4b0109215e092811721d1214e1f7851919f9213e2a8811f19c9212618f8676907b157441e48378c6e2b9241ac6cb0a324222417c64110d520a620484dc904718f4688481f868637921d6c61f0759206e6cd86ea9023120c333480d880a202630f8ea48ff31b8425785008fdf47443ae477d8c961b3c3be47e78d7e3c0a3eec51725a11f3618c82a68f57299423e91ac8f4f1e9c632864f18d51e9e322864b18c11e466348c6f0c8631b23c6c5b3058d1e060dd8cd08eff2f0428e89748efb214c33841fd8c9607f22a7c54f09b113fe27f8f291e551dbe071820a8ed3141c07892e08ec71b7494f475f825e0dca3a5c6330b890ec67da83b11f711d2618b82748e8316841bb473f845e46d234bc6270d2d1cae08e8cdc8d2f161490a467d8686217a328c03d07e61d8c04345ff8a3e426a2f8c42926490fc602f83f08bcb12843658d928b930c6c9a245a5839607e22b7c16d117515a60b588988a8f1adc1a6834b1c623dca2a0c7211d2d148e202938c89ff020c7948f5d05b23daa27ec123022a43a224dc523101a1f748708797082a02ac04f81f8821f11cc2c384e9082a043c29140df81be221a249c0ed0ee5013e027804b038511ae63b888c88a703dc8c3444d9966093c07e443b8dc209bc852814908671ae4283441d984a312220dc56f24110fc687b84750e7d0f5e1cd930287a332cc2e343cd90661f0434b85ba876718dc1219180875b4d849098cb31c6249621d4cdef0b8d0dde1f785b8864f09bc74142bf8b6217a215dc69109990ab61208a08844739a4111851d0a3e2ed2132c479218d09764be93b6846b11fc6d542239cd23004734851b177d087e5f8855d1845086e10d898112c614344b9421b8436327c4ac421b8a323702102c6ab0d720e2a0fec5f70b42215a0ecc42d08a637b20d1c349022a33da09ed1b107a504ee2018fd681fb18ec2e440ad8d521aac662405b815a1b8402d8afb1a76049c09d405b95aa02b402d8b7d0d560284653855109b6049c49040ad815a04f45b980fd15d60edc4ee83b5206e292207ecb7d00b603f4287909b10ce41440d18f5f2131068e5be805b0aaa3d7c0d185490d5614ec0cb8b7d01fa143c84d88670f8a1ab402d813d20aa19040ec85ed04ae493c1b68a23025e34fc49a41d98a1e415484d88690f9a1284362834310be0ecc3148b76834703f40568b7d0dc21b8c0d18bc5184247542af890510f5068e07e86ad0346143c28b8959001e34fc92941a396fa426c433905101fa016c5b2855f1ebe428a09ec0ad0c0a2dca09dc3b514ad02b637080ad10d22d5c36286ed026b143c5a3410b86e213ac84c40ad80b62df436287cd0f5a02745a380ad06860efc07e850f0942028484d874910f6415442f8867026604c42af85a30b4a1f141b78305076a3b3447183f102161dc488380a7056e067c1d940fd8dc22d5a056cb47015a016c37086ad15f6143c2508b0f0b4632fc69f8a22815b1b8404e8b47108a1eb40568afb013212842a48b7d0dc2327c84d8867100a016c36286ab15c624d40978b0f09ee155429c84290c5a12343228b10815b1b8436286ad015a27944b48bed230a42a407e8a56815b2df43708c9f2136016c35680ad0abe259c4f6912914be1eb476680fd820232ea056c4a110ce201436284f7025e24d2050c3bf068604bc28b8748813b0edc56a40998a1e46ba047c36507da4d7202dc6e3152d00be0f78580804b09340948364802b1adc3548388801f18ec1229132801b0c6c6b7400b925625441df89328013079c8c64007861e2ba2002c45d1a1e007c8dc40038006))) (q (ReplayFast.packedGroup 6 0x46c0888e80937b09c492e40218dc639541a285f51d9600841c98a0904de231c1c4838d137a4cca6b6c6c10e0212c444984dd0812100c1fd8d6c93fb27f45c14b178aa217d474149fd9cca17ec76582ad1412231c69589fd076e2c5a745ce8715ad39967328ad6926309bc2fa8d2b00f23bbc49882a49d0f0edc4e54931a1ce0c3486e91e3067643e44988bf69d07477442b8cd89d03369492e4e69970234a45c34e65876a28d21a6c34d2669366e25c8d9a9cc3049c65b90fa9cbb024c2a981c09c830abc4414057825e015a718ccb709b5294e2a68207037e26ac0c74621a04640347e58faf26fe404a27fcf791df605947ce44df89fe05a4529424d89be188425a84b3049a08f40164def83be0562447c88f038537b611e853c83eb07d45054dc5832a06440ff815a9b832fd491f4daf824e3b2a00cc019225536ae00c910c982b006460a44bf803212fa66ac01919a932de00c8cb697ef00645fb49078032241a128c01904a1215e00c885690b7006442d47ed80321fb21e8c01907a1151e00c8546889b00642264235803208d2229c01908a5369600c90e89b37006495d44fd803213f26cbc0192249029600c80a4801b006400647b380321eca6c9c019265532ce00c8cb291f3006447c4d8b80324aba6c3c019274d35de00c93869adf00649af48a5803222921d6c019075935b600c92449acf00648bd4575803215d26a5c0192639345600c8f3298e700648854a8580324c52200c0190801240600c8900937f006498b448f8032123a49dc0192561158600c856091fb00648d348df803243ba46ec0191c61236e00c8e4091b300648e148d1803235da397c0190e5d082600c82089197006463948c780322362461c0191275230600c89be917b006454240c580320312455c01920b100b600c802c8a7b006482444bd8a7a12f48dc489f845e37ca429c11d09e91a5634a837690730fbc429868f0d2220e42dc489da40a3a4a44cc22f07ad0bbe31e809305dd150631b8540912310b468a40d981b20cea447d2770389219600c812326350556078815490ab128433e46218c420d92417c12719561ae426e47f58fea0d9240dc51121091fd635c90fa8e8f23a435590fa8df343ac3a68c30817b17ec05e46218d72137a0dec095037917861208caa8b1b409c7e785d520310e1e312842683fb049c92340bd8d92190c40d40bb99ba3dea05cc58d1ee102be3a38ecc80cb049c26e86b906c5018e0808ecc80c313b47e040198172236c057806500c2018c46880190bea189c30f88dd11961b248da822f053e02c618f87bc8033006405c80af017602c403280611d9202f200cc0af03fa237431386ff003107f60fe861f119602e446d806311a217ec1c38061015e0194117829f063e1b243de43878172236c2fd886483fb02e446d806311a217ec05780bb0162019403080bd054e08bc18f833b048a232c2ec883310aa19da031c0b911b602bc05d80b100ca018c03086130bda2f1c05e8641054e0c7c19d800f0482232c1c388dd03fa47bc4554387a15600667d1801883fb17f4366881a817302e4468860b00ca17b405780610d020a9a05ec0af00ca018415240b98c4a02f4057806500c20a9415383350172019445e40b9913a02e40fe40bd83fa02bc032806300c202f41dd83871156189415282a7066a22742f080b98bf2232c12480b88bc30eec2f046018b42498a05ec641017a07f482b88de817b02bc0fe806500c217d42fc82a5054e232c19a82490179178603280631fe907f646e8721015e188437f93770df102f644e80b98772227a057c8df0bc202bc46380bd0172019403187f5118600642c0855d0c02237476f851321420eec47e864b115607f446847f580c6369481a855511221fd49bb40af8bc202bc41788c283fb0d149d140af83fa178444788dd0d8e1bb443487ad0cda02f405d8063015e230444c85cd0c9619a481988c589e63e2a460c0610bea17f421388cb07da101c84288c09133018c44c8f8909e640c244cc61311a11c6666e8f78815f07f42f0888f11ba1b1c376886720a245740578718911f19b405e80bb00ca42ac46886690c9640cc7ef85d5259502be32080af11a107f62f0882f03fa230a417c0631b4a40d42aa87f51b0e23723fac7f522e623423fac065212a46a42fa882e83fb178403180611a9607f446e850f0a2e23044478207023e06320fec54d0e461fd4855888f11a214444608899119607f484583ed0abe34944624d4b89c615342f080bd017215542c18d4b11ba1c8c85588d122ba21fc41983a1111e14444608d2511320fb44658d618b4217dc2dc4d4b8a1e145c4608fe5111d178646d849511b6231c2f08d4b11b9178646386730bc218026a5c6c71a96230428c8d609a971b1c6a58d61a11215542ae8f4e9a97144c28f937b118534ee28b909a9a4f01449374405880a18e2688c61b080e1bdc385870d1a4d29b632186709347268c28c89a0804300a40108ecb11b2282252fd1cd05d5297652e8a6d14bd33f60d581bc8a6b14d423f9336982b1b9428390350d621ae460a4ce58a96138260acc15263d086e111821a99bb337427984eb2025337680a84ed203d316661f8c5d18b231543788c2899a3132408743f7899201041fb44bf8e021aec25f8cd099ab37fc25c916c99a312f401644c189aa130215dc7ad0575) (q (ReplayFast.packedGroup 6 0x5049a58b7916be0eec0964205801200545e28661040a08ec2e3824b0bf61a64492851d09162fe47418a3914f6290c5308645085a40ec93d83e6924b00545e285c7049617ec5fc8a4c8d332fe4492424b802a00242e3823b040a2f143308bf9147229dc5278a7f124e452c28e848b1d06092c707903b0aaa0f9e22583e71c95171e11d8015040a2f142e385fb12923a0c5b48b8f0d8e46145a545c7840a00244a685c70a3a2d3a2e3c009002a08145e283b9171625341da85f515de148e36486ed10d21eb40838ee50d320fb411785cb0c7626ea11dc01500122f1411d8249048a148c4d085fb1349148e00a823b048a00245e292970bf6486211dc015178a171c11d85fb134e28242fa85230b5a28e45348a4314f648cc53089a50c76238c1d649a5934a0edc51249a7802a2f142fa823b0bf6081412e92190c76172c1f6894916963b943da887121362e3a11dc009040a25845048015134e18ec1d685f50b960fb400485230b8e16b41028bc511c608ec36486ed10d21eb45a784cb16d9269e004929c9343269c1db8a268b8f00542fa8523178a1afc9ce85c708160ff45048d15134217ec4f883b914d228e45218a61246629ea4f8c9c113f2281c4f892331401268600a86bf0bea171438285c708160ff498588dd04ce148c68a844b141200249ce8205178a198411d8fd1252e092a4b0d3b31796147c4b0424b948a28e42168a62847729dc5ed8c67185e462c4c742058292005435f8205049608ec60a4205872e17d403c82a504d608121cac24b047600b2090c34502420e5234cc6ed10d21eb43e0869906b116be2e385cb0d6a4e7a1d4c5f50b8e0ea42d685af0231151e13986668013125400a86330bea484c1d6801b0012101c29e811709b9002600a863300122c2c19a824505d610842fa814ba39a0a8a07fc079072e0aa2004c0150c660eb400d848d184231040048f4501e2052c24c8d0f25e5002600a848d184217d43199213075a00a465c854711c62684080801b1a1e300c0d2800901fe4d3c35a93531f55300e2fa80150a8e18cc1d6802918821b9c6108c030842126424692131972086c47189a104163d5449b4cb990ca3b2a620c0150c660eb40a7c6e50976053c28349a1941a441449b930d146234bc4d04c21802a18cc1d68079072e050408881909807496c21382910c66170c92d84270d524d425fcc24914112f3e00a8bc58bea47a257cc589256629742ae83b515f12f060889318826b2f3c2898bc081f703ec09a8b5697733be47a4816b1f3114be2d3852e976f35b49d58bb692bb2f145dc851712b92f1628e850f12d92d5651b8a67876a2b624e6c9cd076e2b6238ec3b515ad04b62ae84a10e3a20046aa8101025a3e024bdc97b0a32256a00ac01515ae0ed451a82ad1d0d29061fd8c72802b17e400a8ad9076a28dc15683b71399081603c83970dca052482290d9040a141a4bacc411841259625b8f3a9283292453391031481224e02681c4804b00946f645f1891217c2445ccfb10fd1dfe29c87110d751c4e95f8bc48ac30c1c17d8fec82532ffc2b04119825204622ffc58103d214fa193c5511d510086389870d0d19005644980150bea09bc1938021178e197c2ff85f10ae615dc48245ff864e197c2fa91dd0d6a09bc0108cef0be3126406242638cbe031200ac893092a00520c5c77f0a1e145c4b240218cba17b200ac0151126062c01082630be228ca131c26f0dc60d141c9838d04c60e222f8c26f0bea28bc9248974804300540108a3e802b062c00a8a6f11162d644a08b5716ba2d0c28f85ff10d221147568641214218b42aa85f116a9222e537818b002a2fe45b9894516ee2d1c28b8d3b10d2219c4228d2b04de1b8c7568cb90c82222c850862d16ca15542f84bf98bea09bc289897494df0d449864975a136219c8288a8d0c8217b2457c8af1806147c4ba48af8a264ad200ac8af002a0e4c5178a331d4a28fa457c18b115e3a3c89383b51265098e0f583d30cbe0c9a0c5c18b112500560108893031609bc2fa8015115e09bc2e6866d06d23f0475a82c9066a3fac17b826321020c920c5cd2b04de17d41cb807917f23bbc0c58a6e802b28bc5198015147d062e37190dd07a605141c6818b023626fa75ad20123fa09bc00a8e8f876a2b42537c3970dc617d4537493183de0312449c89312613a061fd802c88770e5c21d48939d1e224a4fec5f91715224e44989319d6227f2449c9fd0bfa2d7c49889fd0bfa008451d89fd0bfa224c28b894c912734ac13786e30bfa3a044498cb916da17f4837886711162e62740c5fd129a449c5a749319d0227f44988eb18bf24d6a752c55d1069005637180149973154435c89bf17ff102465c4015a4ba1adc00a838d077604b48df49319d4a24c401089fd0bfa25fc84d886720a22ffc756864116f22a345af4ead8aa209bc37185f50bd63aa635a885790ae136a5ffc9fd0bfa28ec4fe85fd12fe426c43487ad16f225345af8eb5169d25fe7548bff0a2e25fa754c51f0a2625c2752c9fd0bfa2e62498c3970dc617d44988a6e9d372b741da8a3a9d2f053c60a4e8f8dca17d41378d2b23ba0c9c930935522ca00b44088075061e109c02982a29d0715ac8f64119823200b26b6c5170a1e256a449c89307f63492449c6c10e0212c46b68893024a31ca740c397040e09bc2fa8079032a) (ReplayFast.packedGroup 6 0x23e60ab90f1096a43ea451cc090bf23042263c4c71311210625b856b22ed208665d8bbd0a3a25c23c0c009157e17e4561465f8632016a310c5190a1e295a285c64518a111be203823a88b31aac35a8a64869f17d4355832fa4c214f210fcf6f02d23bda02dc47d0ccd0086010805b043e0ca62a88127049a10241fd82411201098e0f3884083e307c4639421f8bea0084373833500b618dc00483b314be08dc29e8d37022e2fdc0f8c3fb11f1016e2468489092a07c402d80210c6e00242fa8335048226441d9891d14c61ccc51382a308420024399832f079e2804310420597de25d20f8c05b004217d431b833504820bc448e86c3239a2ba42f68365065219fc3c0405b8042002437385f5034e126402d41a7866a18dc00782450299016e02d81a7146a17e451b41a78e3a17e453341a5843e2e3a0a6d3970e660baa02dc48900420ecc2fa84950c6e002402d86e1034a098c930865f0cfe11244d3803f148a05348358cd4829b269c0a6405b80b6125407d413f8a32144c5dd4135826a146495c405b8912016c32f8965001200841e78489089200fc2fa86e70c6e0cd452f822f00b608dc1d98495017e0b1c17682050c8219fc09f814d829a1a8c8bb413f8aaa04fc85081a6829b1c5445181b303e20534016834f1b35081600486e10bea46b435a8da5029a142c2aa813f0d8e069e3668aa2827f1bb48448869106626941da89411471016e244865f0012008492085f50dce18dc19a8a5f045e125405f805b0a9211640d3855503c606fc08086ed10d220cc3d69089134a0ed4102405b804218dc19a85f50dce002452f8237017e0b1c17681c7079e122424a84490af200fc53d867f00b60a4413d8e511fd640047e090031ff2228c237938101a63e6202dc0210bea1b9c0048637066a297c11b80bf058e0bb4244844914f619fc24a92410dda21c43e983cf007e15e41d98821054e0e8c542871503664c1c09f8da50bde016c57c930c950b17d434e86a10bdd208601085f50dce002431b833514be122422481c7079e173413c8ff31fd6400477c8ff905f2208253dc5f5066a48ac2fa85ed00120f3c13c81c70b9a3fcc7f58ff92002401c77c8307104126ee0058ff28cbf031432f89ba876702441d94a5f94be4e5a53bca5f0545291619a863705e20bb411b9340822709441278a4502260d924b5c5f912d5271e21689c68287050c6e64713a3aa1c4a1f3c6c907cd298e2fa8a628043008431985f508aa267a531c2491a95087e10f8559228d291635b8347069223746794a43824e32dc69b40219d1600842fc89cc944f09742fc897a944b48ec2134a0195fa17e481e498d97ae14744c6499397be14744c949f9969614744a449d597be1464621497ba77a25ea4d1c551212e1972010c0210aa2267c0938e309277049c0328363118f10241fd8a848cbb1b8425786038ed23362131c4890932259413181a4897b4c9c4ea44b9944a091c11c89f888b317c40d384bd24110c764b284b722e2488a010c49500421164301824906391166010848d0012116446380fb0bea1b844f892610cba197c2ba8d670971231e00486e7118e216410d48c78bea1b84930857510b212e6463802909724b82463c2470bea27e42088291084d21661cd872a8aeb0f5c2b083650246114c3b445618d720d24970445980420c768828a0d1345069637085f5057e48442f485ed088e40d4136857520d5008601086030492267a010c9e7001217d424689a10d9a1bb443887d310d22114419899f079e289c3208459043a00842d885e90bda016c13c92c70b11008612382390bea231c49d89f904f20a2c010831d0be2069406b44598bea002424689a10d9a1bb443487ad10ce1f144198845144e19044cf89f1140212643ef83cf0cda0d841b28123012a17b4846828504fe109c2b08f2f07da4cb44e084591fda3ebc01d885894031b3419e8c9f04ae0dbc745892514024cb2512c36106ce048c54249f18bea1b8493089f10bda09e45124a27934241549968afd077e4bfc4048adb24164a62512c5f5057e360c432836494030efc404809915a127e64328a8506c527c62fa82bf1b0621941b149e795c227524ddc5f50bda09b42f849a783de07ac28149a595c62bac5869103161d268654183b71359267e8828933941a267a492c9251385249e48583b7126524961db8ace90130edc566474b8cbe17b234cc6e1206a17ba2e3c9ad04622a62291c6e11d7912ce31984558492352c3a586b704a50f9e36586cd155d0ea6041842d08a90e5612483d686f327441db8adc84ef36942f5424b817e48f2102ca571d9a2922096c2a906f20a8a00ac249075100260048015080e15442fa85af025a13620a0cd330b5e04b625984b50729002600a8bf9001217ec0968bcf146d002600a8bf9001228ec096c141025a17ec1028015179e092c2fd8b4a849705744ae86d50dda21a43d683b91dca44841f689e7047718ec4044141825a17ec00a8141178a2d2a0a0c12d040a17ec00a85f5178a1b544a4839716b6143c6498881243218ec12283ad01fe050413b8b89077634a45c7412d801200542fa812d179e08ec28e83b9076a148c5c5423b80122d3a096c009077208ec0968b4e8477002400a894d00f2274431d820717820eb2096c009040a307400a904d173217d494b863b273a0eb44a6839700f2)))) (q (q (ReplayFast.packedGroup 6 0x238e5368b5a8ca7101c21385af0522401212dc5a70ca6096a466c9c5077228ba3f7c0c90fdd232630f8940917f1b848c448398a3220e2458c6cb1569222606488b08a47181429140ad8c3602b2260c3e30981215607289f690a300a447140238e0e008a085c6d10215211e02f8e0a905f00a449047ef807a22222b2c1d50ac91dce35a93308ddb00cc428469b806e11aa303c0351629124e0b7849289bb034c9f141fb81a607ea17fc95d1825086617f8218895b05bc3b944a7969a252c83b8b5c894b1b9c1d18015200910f68788dc088030ee44d6438d85de4b5459043738c264012082c0a1002a184c37383a32009040e19f84ad197d0286050839b1caa34fc08e86b70692184c03c88591c5a37140ff90e51b0e1a6a050c6e70076040c08280a1257a27cc49283b70a322b52119cdaf024e32dc4d084dd0d9a0fb44948e8b04921002082c1030076028464589250a3a249a050c103002a0ea4050822f0492385474540a180762824050410380761b8412082ad0c261292050c613094d00ee00a803b07520e343038a4325d500ee11986e7048200ec2f0821a80770ab49208241001e08cc2e680150dd221a443387ad100a178401d8b7316b2251c54c88cd119219d45c08b4915ae04bc8478101020a040c1a18b6706e615246e08f608077173412082ad0bc2005492086e910d2211441988670076028472c8df31936168c15a8043159e2a4449f88bf0dd9028656d894b153a02845ca403b802a0ab492086e910d220cc120835116ba2d0c6f992051662184c046820d00750ad62d1843c8467005411983a9071a0ad4303438d8dc60d141378393213e0e241c681152665181e92086e910d21eb43f78e8b0c0e16ac124927907da100441783b7159e4214568482f938642144e247efa4821ba44338869134224a482e85a307da08bc41787ef076e2b3c21e8ad08fdf270c4e28855136510f6250936d108d0ea68e289ce8467125411942b58dce39849734233855a090400782c906a2173473092eb07521fbc411808d056a0a64013815704650ea692080150dd2219c82883a9028610f42d6cb4f113a2cf221ec43d113a26e221ecb530b5a2a421d4c01524821ba443387c512a610f444e8b1907522af20a1c143170510f65f2843d1551254e5d68953173a2b9c0508aa49383252c28b8b5c93732d042d68a8e934f0fac35585ee913f1b8435b85f28fdf09046a18347011b0bbc411832d058d00ee22782c901263ce401d87ef011908ce92083cf002a4bac11983ed113d26260cd85ec92bf210c480c05108210c0e10481be84673f748108fb32052083c18180430466438c4dc42b58482473413f82b4913f0f3c00a8f891fba40841b58afd12524642404c80913811eae97f8b528e5720bc4638caa87af227c1eb443d887a257a1b3c24700a20d9a376c3430cfa12b625683728d37184c37087aa8b5b1b34374844d90de1d148bf443d95e22eec18ec3bf103d0ac65ae850f1699050e57e8e68823310f4532402188120fec08c853d21f5005601080151d36005415880090bea17ec18e884f089a197411f939d101a08ec2cf85ad07da237408888e30d36081c0a181948d371bb45ba8a9b16962da4366833f0a32128c34d46ed949a29a450d90a714c1197690c8a36889b003c4cf43d184da22aa18ec009002a1b9c1d182b10bea267c122823f001e08ec31d814d065a09d421082a4802b0ac401080090bea00544c4824912820d94080831d04a604541e88b4f07da2b248a2851d12990c7615882490bea25041b28101131200542fd8253022a0f441f6831d13f217ec0048ac50dda21a43d684d316950c762fa82b1128209241b2811504a60f4446e8cb3089a09a411690630bd90ac618e80211202008418e8e9b05621cac00482b11cc2008418e865d0012008418e8b8315922a7c56e8b91129a2d3c5af83430b46413c25090428fbf49f46ee465d8bea129c12083788aeb23e43ee431d8bfa39942fd85fd16fe0ac400485f5063a26441208e61094e17f40048a990bfa2edc004865c894f1b84252d2610ae90c762fe8e8a85630ac40048021153e00242fe8a9905630ac418e802106f2264474d431d863a0ac42fe89911d150ac601082b112020ac42fd85fd16fd0ac601082b11d360ac418e43a79bde1f7218ec5fd1cc90ace13693571022488a158c021063a0de452189610d9a2e0c1588add17222d7c5a7904b0b46128433e8868856309042e686cd004217d437089f124c219040cd82ef15ba25345c88b3d169e0d0c82585a307de21a4433867d0f5a21143e284a7094a134c94c810505620acc1d390d506dd0c7600485fd1d1609042f0897b063a197233acb591d9a2d2232ec6cd0dda219c3e28ad707530d0c4a38b5915fa379218ec5fd0d9a002474582410bc225ec37688710fa621bc3a288690fbe17d437089f124c21974320819b04820bbc5c08b370b1219d42aa831f063a38941d48b668cbb17f45b945e18bc220bc722834708123a022d4c54b0cb912ae96092c486e71f140978de506e6083c18189b90f461cb42d484ab0e791cae1cd82070e55113611f81a311ba11324d2c55522ed065603c854d040e37340ca87cf25292626124894107360d824bacc5b0bf2319a4b8c94d0fba2d7a4a0c6b7068e0d2446e92788baf0b8c2eb4015880e0052480c9fd1705) (q (ReplayFast.packedGroup 6 0xfbc1f6822f071a24f212dc6e70076050c52192e70a3a096c19e8b4884b71b3400a86eb10d22d4c2d18acf25fe19f46fb9053093e26945f84143926e00ec28e919d08de0dcc366801508021254375825b10ce41440a14373867e0dca200c03b0a3e3bc21f3ce7116ad0ca622686ea84b71bac43485a3241e217c1f6825a864b1ba443488331cb20fb46f9822f0b4621142d6838d13a1096e24f8d328163049408b8cb2813328bc51580991459018e4248822807700ec54e825b0162028401d801525a621bc3a28063153d096e01d89a1007602c40508015087a2b1412d8a98859b0fb472c91d683eb100450a40b1807600541f38a9f0dde21bc3a28063a2fe2a8a01dc2cd00c62e4400a86cd0dd221bc3a2803b239602845c4922d172900ee166806317221b3401d80b1067a2e02058c0a11712090400a86e910d220cc6b083ed03fa2d3444e8b3b0162208a01dc063002a1b9c1d18a3900760c945c0403b80c6252c00a86cd0dd221a43e0803b03ea2d340839185113a463c5b58b3b045e259421f8907104507d616680631722252c00a86cd0dd221a4419803b095e07d46fd8af307da35845c486e10ed107d65bb82c91722235c46a80150d9a1ba443887d310de1d142c486710b1e073c33b91a105f607d2166c0630752018c16680a123550b3603186e706522e0419a80150d9a1ba4434883317121684166824110462cec90285b911c62d32166c6e70e7e053205ecb2f085a2d12031c45500c6129c050833d06f2273455380bd097a0b3448489b2894f1b9c1d18015064a018a22ac0630c66186422a86e700c6267c194c619048a003c194814c86e70d0c50f406386e6018c00a899f01421b344e683790dd221bc3a28a6c80c70dcc745806306e61b3400a889d091a20221f3c6e707464b721b9c3731cca02845bf80150d9a1ba44339051170e193c57e8db686e70dcc0508063002a090436682fd04b71ba482e825b12510bf62d186cd0dd222744348833108a39641f6838d167a0bf459c4373802a018c36686e910d220cc6f9822f1cb20fb4422889d0b460e3412cca2b076a2b32031c373124a005403180a106e6096212dc869108a21bc19a891d0c6e189415587330f5e323c1ee8fdd26ea40c212cc6cd16922d2c374886910de20cc3d487451cb2096c12c8a6d169d0966312825886e7018c95e803a820b1ab42b04063933e005403186e707462d2436686e910d220cc6f9822f06e6040e3738b4b05fa05345a740638dce0e8c01d80150aa2401420f8a8a8077041454e810516ba129c2e3801500760f9c08286e910d21eb408180631699171e0818105094e00ec00a83e70dd221a41f38b4d17122d745c085a1094219f456d44a7802a041437788691472040c2534575a0ba168c49484b3845e12961f6838c867b092430f83298c7615d2192c61f2009018e12488c900c60d92129c63320d1041692080150dd221a43d68103020a2a444958a9304a602848908a1484a7041492080150dd221bc3a28a9b04a629b454f4253802a041454981031522128454d8f3d067a49043748625064a0ca454c82490c66094c6a5432990ce0ad443443258c4a1292082c105064906f60ac87cf21e202cc0ef81bc864b490400a86e910de1d1419285c709660ca41929241002a1ba443487ad0206194c124882d16961f7c4a4482da4821ba44378745105a29b44a6482da4821ba4437874510d21eb45368249169e1f7e46487de8ca7005437488690ca62d2c5bf920509162ce2329c0150dd221bc3a28a6d002a1ba44348b4f170648142458b3c86530c9492080150dd221bc3a283290b8f2d6c5368b5e8653171c08184b3064a490400a86e910de1d1443487ad065209244168a6d1696194c5ba482d84922d3c5bc86539ab2232493e4329a482005437483290ca6190c33090408b8f040c259832524820054374861f0652171c30f810324820054374886f0e8a29b4329c01510ce21a45a782b5170512ce19280150dce0e8c802861f09662d6c2e3cb5905fa2d7a259c0150dce0e8c80281030b8e109425945c7927e246c4a684a1067e495c4a444b38fba056487881df17710c9631280150dce40141d184b3064915d6834840b1a9510f60d18250864b1b9c3128015020640141d192410dd221a43d6883306520c941f68e59128e2d6440d8b488653219c4348b4b16fe0ad45ad4325802a18943739005074640a492086e910de1ea412d82590c4a109c2468297052203547f88fb3105a3ce212cc3510cda0b241208335123a3ecc7f8873300860c947ee87bb04b24742119c61924b5040e08180150465040e081810507ce0054374886910662a7454c8e5907da07f4374886910662a646f9822f10de1d143738a150b8e2a6c5368a9f029b18dc19a86250299040e00a81030467187c3294103820a00542ba8921020608cc4908015020a15d44cf81038aa20f9c37488691066219c373843d06520e8c4a0810307da39643ee8946820739942a886e910ce21bc3a28869108a20cc6f985a31cb2326c0218103119e48c48f948cf923604bc5368f750c4a28ea081ca371292233c081494196b62d6451785a71cb24adc8f949218aea0ea45ae894b0aa21b9c194843d07461f72471c3ed03f915d608283e7002a1ba443787450dce398447c83a3200a3dc431292df12e2238c2ba8a6d1291) (ReplayFast.packedGroup 6 0xec4c889a080c7026422a80628133040c00281130131040e0c680628133018c00280150dde21a442288331532267c2d180991cb102be117838c80c702bc1278062815f02bc002810302272a5c28c8a908207001454b8015000a267c031803b0dde21c43e9886f0e8a057437388a9115a044c0d38a9e815f10f4031c005007600545478a99152e20e4548909715264904289825a800b00141d480050d9a00ec00a810317220bf410380af0aea13d451c81010dd60cfc434886f0f821d140318358815f00145ca810317221b3400a80af0dd621bc3a2800f245a2e22057c005007602bc84b8b4d16762e044c883ef000a1b3400a8a390dd621a441983258d2a134217ec005002a040c5c8803b015e425c5a68b770a321b34374886f0e8a057446a88d710e21f4c089c6710b1e162433b91a105f6073c4f140af800a1b3401d801516ba044c5bb820705fa13d4080811f0dd602bc5a642fd800a2d740898b770076005417e8401169a2e542068ed285fb001459d8b5d02262ddc366803b002a2e0411e8b4d0a1e2272089c00502062e4446b88d50d9a00ec0ae80150a261ba443788710e8a1f4c089418da52600ea089c58f0b1219c40e786770ab60bec4f14103892a0014081848d1675040e36680050dce005401d8103212e2d345bb8519113a2e0408981a6820700145ae8495000a00545bb8b950a2615747274005820600ec1ca80048207040c01d80050d9a0054375886910660f5c745410380762644002c005002a1b343758e9b089a4c3205ec5a3241e02662598df2800b123404c803b020602f417e82070a9a047461381bf01aa06344d58005160d0bf605e82fd0d9a00548ff832925390bf624a8102817b00ec4c88103013200ec00a80bd05f9068e2b584b722ee0c9205ec6cd092a003c375886910ce02f4422905114562d0459e8b39064a38e4934833f0a562cca05ec49510d221bc43388450e8a0c9405e837322fe28ec5b681a317150dce5b88b9924d62e3a192cb071d364a245aa42fd820616a416486cd002a0bf459b8a2b165e2d04375920f0b460cfc434886f10be1d14262849522fe0c9217ec103007616a400a86cd092a05345c38329170505366d388e505f9040e0a68103013200ec84b8251924a146404e414d80762644081803b0132425c37386cd002a0eb43758251001e219c05e851914660dcc5ba40bd90d2211484b80bd02990eb636693b50dd6168c434883305fa14641bb8b3485fb168c82f822f241e0fb41d641a38b4e128c8f941038076040c1ca899f020600ec17e811d03450dce2d391f309462d92128c63b0d7e1c042a4885104a21c5217ec6cd002a1ba44338103013200ec17e837307ce129c251873d0b4e003c5aa44a795a628c21f3c85105690946128872685fb425c8ce414d9696474c5a941038076040c1f384a70207267c01d80150b52399436686e7125241741f6822f1c12040c0a682fc8b5300ec84b80988aeb081c42944bd8b46417c117920f07da1bac434884507190f9e00a83e71d15129e4c8803a834f185c0d34455901a267a21ec84f0075103e3108a470a262922206c101032908f608f81948287168c2dc92b70e79044629b81e9229900866728021047a1fd204cc09900761b3400a86eb10d21eb40a1840d0221018e1178062881b1534103845502020474766843c822310042a6820708aa047408882b5239d10062a68207194e047c0e281bf248e1f3c207840d031a14f406a88a7047d050e04c854d0076081c00a86cd0dd621a441988150286100422a86cd0dd621a442287ad1066040408e86751d9a168c72c8df307de2cc425988cc8803005401d80990d9a1bac4348833102a050c5a486cd0dd621a44198df31cb20fb42a68207080211560df87cf1b991006117811d239e0eb603c8400828715341038ca7023e340424f81c5037e491c0cb83ed1cb22d9c2998465166d027604e89c8813302640a183ad049f0e5401d41a3849e068c67b86b7068e237407e43ad802a03ec4cf919d075a10f67478a2e875b18ec36686e910d21eb484284a107da38741d684a1146e0dcc79e43ad8c76387419f83b51e7a2b6215ac63b075902660a18099002a1b3407d86e910d22d1c5ab8b730942168c33e8ad481331b340a18099002a03ec374886710d210f44cf8e8b124a0ad456883b7138910f63748869108a15d40498b4916b212846574099802a050c07d803b01320f9c5a48b59106a15745c343e78d9a1ba4434883307ad026600a8e650d9a1ba443487ad106637cc04c8357076a0f9c56744019c0e040a1f3c6e910d21eb444e8ecd1661050e366803b002a050c8b142cd896248342ef425b9d26050e91083ed1fca20cc40a8e592526213c59b8b7316b238345b3403b8286252c0a1803b0a3a2d3412d803b0a3e154425784d907da050c5bb85a91ce22e244768b8084b700ec28b8b5d0287096c0a1892a84b700ec28e8517028600545498a91134648d456283ed080e483c54c414384b6050c493425b8076147412d81431249096e0a1825b12160ee4521891a84b7096c01d851f0a2e050c166854b1ce227141dc8a43145d0b362a883e684b700ec28f85170286005412d8a430d9a1bac4348833119a0b34579425b96ae4af495341438286005412d8a43127e254436690b310d22114200833d128d10062d1920f20be))) (q (ReplayFast.packedGroup 6 0x4640d1806500560b141248029000a12640c683f9226e02341e78fe91e6e0b544e9418d823201940d1800512760f3c124802b058a00a424683cf081a02348088fe9031a0652014c005127600a415f858f068e17b41b08d4704f6086c0ab81fe8493019400285c7258507fe10f8619132d068e3128064811b27341d4864f15c2284a032c11900ca00ac04681a303fe0f3c04e8ff6832b2f8c0ca8af4847b1f7c8a7915283ff019400292c312fa00ac04681a303fd0236120808c83ff2bf481e932d06f20b441d441a380ca046430983f9068e0d9a0c6c3ef101102761bc83a90c862732032c119052a019404e818d0346096c6a141a3852a019404e819b88420dca0c6c0290056237449d8005079e4b0c3c8902703fe06340cd840c813b00a4015806511ba0f9449d81190346163c9d08d4306c2351c1b1821b0a15019649d829500ca046404e836104920d9c11e835d25450fa62e985d11f910dce93287af10f50d9e2d883730bd10d7635586a907d50a560028119079e189c30985f2847b00143c892c300560f3c04e90111a860d8462782c5031a10341178fe9075e2cb204ec6b90479019608c83e900ca068c313809d00ee47ec221849c813b11e46e4926510f501961f0806507d210a4002802b02320f3c36192c324fe0a541a38791013a40448138241189e15d47d890c50b6e31521a3c3e10bda163c1b0827b1c0d0a561f083e9023249fc00292c300ca10a401583cf0d86184c3c8809d03ff350c4c886ad2046158410d409d800a4b0c3c88b010e4e0f3c162818d0c7e3fa438a8b2d0a9202741d486f116dd068e3089158833717dc4e64119879e066c08c803f034618d433f8ffa8347068c33086110db6198425c847d0b6229920d1c3cf0232001433092c30346066c1fc84b88347068c41a8d468347019425c85b1229219f208cc19b091a12e40028441005212043338661163e4d5c18c81ff0346184436d811883470f3c961872703463fea0ffc1ab0aa611846ea92f1111d068e35989590ace0a541b0419b8346171c0d184bf034625f41e7819b007e24ec31381ff06ce10441e483e307ca0d1c33082410d861b6c2f788df06320d743338b1f26ae204497d913725ea33f21a3c1a30c4e0d8435686fc83ff189c41a836106c6091c08a81ff0b5a1aac32f893483ff369433041bd816a02dc33441a383462644400807910b218940ff89f50f9a35ba0d1c1bd1a8609041a381a3066a24749a087330c4a0a820d1ca43037a350c35c83490d5a4b8410d8e2102021fd41f6800517264b0c310867716c22e6c0d18b50837b06f421081bd1002066c3128a43107a09ec427821b0ee6452425c484f84a6290c25c83cf109200149619013201a40847e585d5189d21262d889a6907b0d8441ac6b90d6e16b61f584b8837b20041e7819b007e189452186c3084e0d9c4fa867f0cf20a9c1548715063209242a4887b0822179c00288430ac24b0c0de821b043e16b2416c30f06752006932805a8feb11f43fa450b845e040440d44bf9a8e096e35692a28337066c25c83e1090201e41c387f48337096c25c802b033624746a186ad1cea1204330861314c9096e25c83e100ca120473a84290d8620041b083630492040425f850b04b6171c39c92650cd1096e362822f0c82086c12d481b9d1624941d491bd10111f9e3f38b628a171b0c73a84810972200425f86a70dc2198433f850b0cf23b12285c4810891096e002850b25861c6c206887f04b60ea225fc01f005612fc224480189720f8424086c30d661fd433c867f0e2a152422447f5893a499403b8e070cd11f9e54983bf15a11f7e5f4913917c91f064fa82a68f5f039c19d47a9a6ae029239fcfaf201a16dc81046cd97a62f9a08cc5b102311a5642e81568aeb15d4634421f843e3fca2e7c9971272266c48b85cf133919f610d8ff28cef2f9c6238c1b100231ba33ac5f71335194e7cb81671edd18864c08973133a22c441e4619a0363f9c31590228be74b0c3c88ff68b8f188c41f45b9817e02cc19d45ad8af2259c80f45a9987e2004605458f8c26360a2bac9750bf617f4628455ba3ca30aa295c6b70d5a477a285cc6d17662fac8de8c5c89a314744c144c5a36a264a25ec6430a1512ce2298d8b0dc20acc15f445597e6266a21ec97b236a097220ecc25083a2acc2ab8c1e831b0634507440d93fe0edc58d44018dc236942f943e79f5a366c01643d783c6466a1d6c22d003217ca1cac5b30bda08b418a805a86e71aac1f543599f8205a47b143298652174c2ea8ffe86533ef42e88fc685fb3e9478281651f110b367d48f3105a63ed2157ce3d1be5096e422862c849f11ec2ce423d8d6e0faa0d3cbbf025e2aaa0d1c6d11a5221fc3d6881a832b0abc4ef418d876e2ca20a6c0e50939050631386fe82271b6c1ce922882071c042a487e68133187c203814080c712c416683e10a7d00ee6b28da51b2500160028a9d013200140fa80630916040c0078005029a018c01d8015158a1bac43488450346044c921414d892a018a089ca8f085a2a5204cc24f020500ee04c8063000a00ec00a92410dd621a43d6819502022a447668a928207005401d800502062a6408985a31132417a081c0150076001404c8103153207d425e81138d8e2a8a081c1f515322a3c55186c70299026601d8063212e08f2031c063000a) (q (ReplayFast.packedGroup 6 0x8cc3938103002a1bbc43487ad0c7600141f6840b0c3e4e6c11f82c51966476c0d981bb18920cf2119c2bf0c2e08cc31d8335084229da07ec0911e6902e605c80fc85670df415440fd800a1b9c15982bf01fa4b9c19b823a81fb0afc11d8005040e102c07e8cb308422f0207ec0fd057d0ace15f823b057e0acc00a86ef10d21eb400283ed08160cdc30f939b1966214419ec0290cc200548208fb3047a132c269908506ae295219bc40b0c3e4e6c9aa8cb28237046c44942d584de148a162c6bf0b8a1abc38a42bf8052267a07ec61f273502c62a880fd016242b2159c6330d7e33843578faa855f07bc2c142ad83d2031214ac51909a109de37286bb0a0e0dec01f426d8e2a0714103872684b702cc94042538d7608b429e41ff83fe42f2109c33722d6084a128cba1185210b462a40d796262bd42868afe809f013c06b404b8096175a123d1b317a909065fe8bc88473305c622850d17c507fe0ff851f0a26243a0ffc9130a2e27920d1c48b20cd04562a98656811b223c046927080af4bf49264029822a00a402b86df2545015e08a8029055a015a0cac69713f502e6203861f0b5d02765ea851b187d015e05c809d055a015a050c02d08a603c4282409d813a2fe4002409d814202742468057022a34740ca413d827a00fa0cac05700120d143618195045e08e40d18e551d96040440d8e8b13ce249412889cd0752202428e81ff0c9e0fbc448894283ff22d42da8b068347065411780570012395497586d51d161ba443487ad106641746ae8c0f174646bc5ec418da3824d1429d409d80ae045468e80a100ae04540c681a325d61b941a28361045e027412084c506f207fc4e64241891625ea0ffc3af11ee1e6204ec009087a3a0c1bc8e8b139a02741d48809055e0b444e341a796c6143c5a941a39caa015a0caca0900ad06360508057068a04541b0822f0012458441983791d1617644e64123969e143c5af411d957e17ec55d408d809a023208ac39300af00a41ce800501720cf402b4105800a4b0a02bc105092a0414014839d000a02e448e91cd055609045c9839b129e4b0c5c28aa117362b7c5bd86d30686220c02b86410c9e2d841d98b8d113e18343708365022a09da08cd26d16f904160828029073a0cf408c410580520e740028b9700520e740028b9b020a0014014839d0f220f3c9618661023209047d8839d06a22e4c5c68b850d9e17dc441902705320a747f787b91dfd046600280b882270fbc8ba8376820b00a41ce80051736184c08e81050d5a1adc2438a64820b041412083650246184c08e848b0a9a178408c8113082200ac1f183e1031a106c97a853f0ada06c44838e24822704141208365022600a41ce92cd0c260e6c2f0800525860f3c2138285072a17b4432864110921c6c214887f110221143e481950e7e18b44968997182e207c59241959636262c560881f181504663098029073a0414120836509fa048c08e848b073617841e781130d8606542088817098200ac01f86bb031a108400290f10a9a184c96183cf090e068c13685e70412253c08c827b0c31068e2f687a90545065627e8613084e0a1424391fb072a11641f58864823b00a41ce8613020a09041cd85e1000a4b0c1e781130d861c9c10d8e6d20423ebc73c8621034643c40ca811d1ef1068e014839b06ca3d2c1a481571ef205840af8efb1f3a01dc9414195a59a086c00292c3079e040487886771ef2069c2d485b709a62a843fe812f20a234a460b418da39a262208ccac717c6305c0ff8c348227041412086130dc24984089811906c9044e370861300520e6c35c83490a560acc6c14105800a00a41ce8105079e4b0c089839d073617341af8291051609e410e8a4325ce096a089c029073a0014961810505220f3c2b3811306b609e41238239045e0a5430986c304a60f9c2f684bb0b3e19048bb84270aaa0fb438f91790b7d0466014839b024604542598864822700145cd410580520e7400292c3079e184c1cd8a43022609a413f8285211a04641b28349020a055c97382be8233159c361811505aa055c08c82bf084e086c13d81a30b25044e014839b073a290c00292c3079e0a54309852b06ca048c08a8253031a0a8c08982c4823304640ca92cd13390b563708769084e014422942c588421cfa15fd323135e3de214ac005170909ee13d817102ce3b6a13dcee702d23d4a12dcfcb1e963fb477d8fe700661be482d42538c26362a124c82125d1087e5fa81be83ff157c3f541a388c618fa08ecc1f133a04bc5654119932e266c322899c8173068c4e9408d8172223a014c029092a023401483cf000a19840a085f28227068c40e40b9812a02cc0d5408d897200a40898005258604741b08d43043a16c43098363024e02346518d470d2a0f3c05c85ed0b9e09ec10f40b98c824d5c1e892c3079e17bc362819502324b9c7bc80b90b2a33745584119879e194c08c41a3876e2b7a0cac9971272262c4ce8e41122d06362f68b1f105904763098d830cbe2f1a08cc3cf13760f3c8028ff325862bf43f385fd0fba2a7a089c7230225023604683611a8e0d8c11c8247022a184c25984b8811b1b8401486b90232023408241198ad61402046c11d14a5019606191a2805312e403281a30052090419a891d239a0a82014c065034602342e38028811b0ff41294029879e) (ReplayFast.packedGroup 6 0x3ef217ac07904350b967e0801f05ca08ec77982a11f763efc1ee80171f7a11b417a8f3113b21144070874d09c613a43ea8fc3086a11ec0f690ce85eb3efc7de846d05423eec063801f05ca08ec779803700b202040da81b11f2a3e3c067911d01be07243a68fc30fb211ec0f682f301890b967e08f63026e3d8c7df82a11f76005c7de888d0fc21f948c1907d10c23e3c0d681b11f2a3cc401e80cb21610a8600b84211f823bcc7de82a11ec613b491d8fbf01c2223479887e520fa06c40ab42a1a476007c1508f951f7a10847798fc1002e3efc1ac81e503620b947988fc301c211ec17a4359818e007c1508f951f1e07247de8fbf08da108477980cf1f82005c1728fc308f607b406282f31b1e0bd6271858085cb13a49b98886854303c4028817709a504de2768fbc8027438486b8415002604da11dc0f1008e05e4269420d91863f1a02bc7930b49013e02793bb1315013e2fc8674803f047c02b801f1f7e0834692804e841b3eec1ee84c309c62a2c0dd8f31007a11441f987d721c222347de404f802e15e44b38fc2803f013c23c80571a4a1114015801f11f9015e91d84211de6013c0638fbd1f82135c26a84c31f7e08347e1847b093a08ec27180570af108ee00b8ddf1bc222343f4875700e21a147db420d87be005c274810f01c23e540da8f30834700545c6415790c23e3a07bc4ed01c32a044ec404f823e013c7ca84031f82005c6ef8de11f76153c69286ab0d6a12bc07b834d02ae3d8c0708ef3008e10942298fc50dfa3ef42f784ed12da25ac4b940e19f82113c2618037223a1d343a790d70ed60fcc00987fb09d615e47e1404f936e19347b180171f821f2c05481ad1f863e3c275886100521dec48f90ed076a35e200bc0e11f2a005c7798fc102de3d1c0d6820d1f6e03847ca80171de60d640ef82e5090e031c15088d11f6a0bd42ca8fc30b0a3f040b78f470c9a138c218804f1e62032402c815d1bbe37847c7854304763efc41781a2854303847ca82a105cb031c0ae80e11f2a005c7798b0506b108360708f95041a121c39780e11f2a0a862ca80171de60d647e0816f1e8e19349808430841b03847ca80171de60d640ae88b6802f3f042108fbb002e3d1c264820d01c23e542ca8fc30b0a10947e28fbd09d222543f28779002a148200bc0e11f2a08342ca8fc30b323f040ae84211f76011c0d6848b00523e3c7de81d5112a005c3f091e7233e43b4074938920ce13140cf420d82ba10840708f9505423d1c023842500523ef400b91e701e2083442a9170841b03847ca820d08f641ea106cfc51f8203847ca815d1f86140c11190710e421ce40d281bd0651005e0708f95035a3e3c7dd83db00be3f040278f31007a01ec0f892351a4a0834054864d1f863d8c44a80ef002d0a867e080e11f2a058c4ee8f62809f013c0708f95035e06d47a381b902ba3f040b1923f1ec5013e0708f95036a3d1c0dc81af1bbe37842cd842b0b263f04027816f1de6011421282e5054113162968fbe88ab0194397439d92c21152070c4c501c23d1c0b68fc081c30384779842101e205740708ef30052479c2a89235073a055c4bb84d889a700a409544d180be3ef2267c0ef1ec5132e0d68f94898b3f040b38f62858344743a9876d11c103860b88fc0818f3f0406380e701c2036c79880e51f2a3bcc018911d098a1d3c8c18fb7016a22240428fb505920b02262c74f23063edc2178fa88983346468b8714897f0914058438f937e0e3a126c551024e093205dc0bb0e3112e627484b8897700a451c44b9912a1f943bc8526896b011404b8590896711ec49844818e4218cc684436186c229ca231c6c90c0246da230c397000911663738009074501fe03f89d688a732cc31c44438a5215e2220d20714e510f65d38baf22ba2eca20dc01520ad103600a8e9e8817005493a43fd89d213cc7c443f99fa613ac7b243b388e60eca1f5c05f010211b48ad43e785ee41ca1f2c1c5038203cc8f3408d8aa2340469b9247096a02321cec1eb02a90c9e002826f0c1a0c9c92e4205873a081460643e382ce05a47754347868e45721e8c53310321e9494742e7a71e0b9c2c843b7994e1aac37e43b381a20bdc9b543af806621ca1d4d0d721c213cc23990652185013e47d804e873b08142ad41bda5f606f489d866887373b54796839b117205b476b439b9e5a3184768427b84f613fa05dccb501750e562c38968869b1aac1a643939f7a11cc7e1425184a231621becbf705d10d9e1b3919714510de630d8be086e7192c62b40b9a52602e21b3c3b514790d960f88125824a20a21a6c6b50d720d321b1c6271f450d8653e85f714f10d7e4458a8c86931ed42674347a2f235821a2ca6b1b6629421a1cbb307de2faa19ec1bd1059090e36391ba8123452c51c40558122090c03a8409024a015205cd221023e102405c4241a3d627b209fc13f04810a5614a9250866f2fd4282432581e24a3212bc2570bd90c0e80b85dd1f990476004811c80c7151403140ad815a3442157c7010af2122c8fd803f090e0aba162c5f91b3d0ad62a68302847f00a451d423b83aa308a119c7010efd06ce58b89a2829f071c2bd410390660fbc19240b9840e343c61340b1800a02c437185ab0c0a471a058c2bf0172101c05840b9857e001408180b9056a053c07d4103857e08ec15f86e70172))))) (q (q (q (ReplayFast.packedGroup 6 0x3f0c0f780c708f6234446084251f6e3ed418080391f7e18ac7dd8fc50cde3ef487b85d10cb5001e07080cf003e3d1c0198fc303de031c23d88d11f6a3f0488e874f230601ec798808511120b347db8007030501ee3a783ab0e9a441c00f8f47006607bc063847b11a23ed401c8fbf002e212c46184b305923f1c71482f31ae60ae4008883a80cf0cac26e87b6809317fc2bc403980923f0c7e08fbd0072007c7a380671f1e03b400b807d013d00e60248fc300ce3e3c01c8f311f8210a40638ddf1bc23bcc0db80d1019e3edc7ca847908ba3ef40dc80950d0a39f2024c0391e620124049801f1e8e3f0401c8f310092117c7dd84c91fae2492024c7871f7614d423f801f1e8e019c7c780ed00723cc47e080171bbe378445d8771014e01247ca81b9089221445848529033e026c0e881d3095a3d8c7dc8ef306fe0ef2024c01f1e8e3f040338f8f01da005c45d8775009207b4087406780723cc40338fc308ba11e47e081af1f2a111c2c3801f1e8e005c1ec83e11f763ef426484e90935019e29b82648073007c04180391f2a019c7e1807b1f1e309c32a407b80723e540338fc31f82043c0f680490eea05e2024c797014500e67e0801f1e8e005c01c8ef3019227640248f8f092604dc0ab8fba809300e477980171f823ef44ec87530ef21d3c3b5874d21c210a40dd8fc3003e3d1c29b857d01523eec27184c907b626c488a852507ee11d42fc846280733ef47e0801f1e8e005c21084251f763f1426480391ec605f40248fc309d222543f087e507561de408685251f1e00245fa404982fa215201ccfbd07b6007c7a384c900be00e403d8017018e03ac27681d51f86078c02489b1222a02ac194933b0e6a00643bd87831f6a1dac3c7821107ee46d429241d5912e41fc44a4067885206ec7e080170196073c2c381f908421e5c7dd915500cd06ee77980c9036f3efc00f8f471de600cc00b806b0e9a438491d8fc11f76019e44a8fbc800f03842fa8017018e019c4ec88030e9a0b2487088ff1f6e001c7e3923b1f7e3ef41ef8d4e83070a3c7e24137803e3d1c076874d0e9e029c8c1819f018e07540e98fc31f7211fc46d872f026d05e600f8f4701da005c7e081791176027c77940a3818e365c23c801f1e8e1e2c05181831f6e236418683b08307007c7a380ed03921e2c0cf8529018e365c0c18fc7002e034c0fc8fc10b0a15f47dd801f1e8e03b423c80171176161c3b88fc321c215ec2718fbd08ea26c20c1c017061e037c7db4179803e3d1c06784931f7615f42948568821f072400f8f4701da3d8c0878ef3019e1bb4249878b1f76067c0abc5290af9043e00f8f631e8e03b400b84211f7622ec3b890d720563ef206fc0d303ed025600f8f4701da11cc00b84e90aca14a42be8fbb00fb2254024d273117500f601b911c803f037c7dd803d1e6206d47ca81b11f1e072400f8585002e01247798037019e1242024c01f1f7a122c06f8fbb07b63f0402f803d1e6206d47ca81b11f1e072403e8049003e005c0638ddf1bc202540ab809705c636ec2c88fa91f6a3f0c0218211112a043c3f084c30e5a08ec26741578592161400b8ddf1bc23edc06981f90f2e45543cf88951f860b9c2c88fa905c2010c2128fb51f8a084447840df807a3cc40da8f9503623e3c0e4801f01be03862108ef281bf161400b80cf03f21e5c3b6884d01be47c47d440df909611946ef8de127820b7c1738fb71f6a0e4c538403d81c23e3c01e8f9501be3bcc00f8fc10192161400b80c713b21d3c3a991830eda07e444381cd1f863ee423d885b118204de7da88891f6d038601e8083003e15348c9403d81be3bcc01e8fbb003e06b47c781371ec619342718543002e15f47df80e11f7904de00b81d10b2a3f0c7e08c970ef643b49bc85290a5a15f47df40df807a027e2108fba807b007c2c28017007a03240658ef31f2a16547e084251f863f147de8015097100f67e083ed003e15346ef8de1013e3d8c06f803d1de608ec0bc8af311f20d3426c403d9f1e00f400f8585002e06dc3f789d9089e3efc3a984790eda21e47ca85950862193437293950a01037e04f8f6307da007c0d68f951f7a0f6c09b844f08a23efc0ab8ef301be3f0c29b91fa82af08ec0bc8af31e8904de01e8017036e194477984c30475027e09b801f02ae1f9404f8fbc82af007c2c2801720fa1db443085a509963e3a04fc3db007a161400b8895083210544468fc30b9a02ac23a8fbf0b2a3f1c7ca8795059227d47db82cf27aa3ed200fc017003e0a847dd82e50306113c22e8f31007a06dc779823b1f823ef47b184ed013e021c3ae875922460ea44308fc30caa3e3a04fc0170306113c172845d1e620a847dd803d036e3bcc7de8fc1003e08ec7b184ed013e032c4d88f950fca06b483e8156836f276406489ee83070b9423c8017018e12740dd8f31030610943448ef31f6e200c164821c83070b9423c801f06b23e540db83f1030600a48cf844687e311e4063849d1bc2377c7f0435986b23f0210ec2d9059e3ea410e8fb486b30a8400f82e508f2031c24e8fbd002e109c41f823b1ec613b40e583590a0619547c788610ef643b49bc852924f50d6600f82f4868b103c1a241bb85ca11e41508fbb1bbe378402481bb036a06c42338f950d061c543428f8f03923f1433f8fb700fa3f1c06982fb07e2) (q (ReplayFast.packedGroup 6 0x340c6828714811f37bc9ac859c80c73b840b88f5880bb01749b4406182960ba2010c02100c600ec04780b900c6018412280b080c300840318005024248841f691ab0d960184732408f96c62d7401d8015092a04745af40638076125400a82b1024604740d3403b81f6008408f8029133e018c09d84bf0075018e031801516ba491c1f68243241d018e28986cb16ee491c1f6806080772dcc2898b5880434bac01d806325d6026401d92eb0916399409380210119018e01486e70956492405883b9048a07fa01dc9c100760b2497581790a96023c2d1800506d2005403186c72166191491c886910ce106c41988450286076c10c862e8043049c010403b811e00ec16b8062807700ec975808f02f2152c0be851712224b9448c417d802a27ac36390b30c8a21a4433841b136a20cc1d2814282f3023c00a811d115d023e2d192eb002a05e44bf8551064e22bc36a90b3081a21a443388330286023c1a9924882f3168c97580150a96125460e86eb20be21a4433883302860d4c11f406392a2145c5b1403ba5d63494203803b13b6296428b8922807734941fd8d0102f2018c07983ed00a212c4360817d0e0200540028e59137e00ec3d0886f25dd05f60bc896f1a4a101c0c7817d1332145c60c418f980e145c4c3417d9a02349403180f307f60fb402884b10d821c0400a8005216626fc01d88691066276c51c83b51eae2c720bcc7cb25d5047622690b28147028c5c28b8d0bee2e5a051c1570052010408381790202154466c818302fa028c3c085fd0239028e2a88cd91d62028c45185fb1809028e2a88cd902ae002408680a28307063c2fe81830f01063e0c7811d025e30120c7c5f90bf604740c1c12f114505f608081570052010408381790012060c0be802908b23d420bec157005201040838179020207cc0b6815f02d605f400481831ee200a422c41838aa2087a0becb8d03063b747b8828502f9060e2a88cd903e63d140df417d9ece17547bf41798d9a2f445ee4157809e263c4c285fd171904fe257876882733bb46628f5a826f28e400a8df2821f2e343c88b851eae20c4828843d021e22445c9410f98720d1c61e410d80520e8a07bc0090dd503b601489368163321405840eb877e4952047c72b127607f4093835b011d03862868ccc81bf1c8c08c401b839a037a009c01b002503562fe8670819716cc4de40c7835e202c35990c10e0a434c8ed86a726a502d62d983ac8157143c2f2409da77a0272051c369074d027e66c870d0511026e01a86f907cd025e1d083b6810b091404240958e761a9c41b4091895e0d92042c6150901020e32585fb245d0206004836680ff245c4d4810713bd01f640684be80f728e4030c015241d012e048886a80830d541b04039827e08e200fc21b1d65005e6358baf0a5e30e2009c0271d2d004605a830f04c1001e0038f9500723efc00f8f47002e3ef42368011002601040be84211f763f0492384c9136210944ab87e11f8a3e8c1d589631176002407483bc80833bcc00f8f470066004c01c8fbf1f7a005c57640139f7a3f042748fc300263ef47e084e91f86138c0038f950022077c9264013800e16547ca40119f7a3d8c03080111ec600e47df8fbd111a007c7a380eb00723efc1ef846d002e031c3f087e5239241f421b8139218621849d483691f863e3c7dc88c3191238a2008cf6300723efc7de80111f761144798801f1e8e03ac01c8fbf08da001c7ca8017035e3e3c7e081d109da22ec009877080233d8c7de80111e62038401c8fbf002e03dc7e040119ec6113c01c8fbf1f7a11b40038f95003e3d1c00b8ddf1bc206bc7c781d100223edc2108ef3006603447e084ed00d6004c3a640118372013404b86850b264a142108190800f00e47df80111f760f74003801f1e8e005c7de8cd11f8100467e08007039e007c7a3858701c200cc160400780723efc003846d1f79001e0088fc7000e3ee40e68fc11f8600e47df8081003e3d1c06380411de600cc067911d00961d3c3a982f91622460c3b68fb7003201ec0f48f311f1e0b74249884b1f7501060088fc7000e3ee47e08fc300723efc00f8f47018e01f4268804105f22c447db8019051a07a47d48f8f01da0a6c2108fc51f7616dc1ee856f07ee1e243bb407d9f86120c7e081f3003e3d1c00b8ddf1bc2032c0698f311f6e011405286810536025c0f68fc5051a063c21084b51f52172c7dd8dc90b6e04ec264895a808300447e380071f723f040e680391f7e02048fa91830fb21e4c03d8f3122b61f6c00b80df1f6e0a6c2108fc500823eea03dc1cd003e3d1c00b886301be0b244fa8fb6809701640254011800e3ee418381cd1f8200e47df8081003e3d1c0088ef300b200cc067804ba1fe4472008c09f09a200e47df80811f82001c7dc81cd060e01ec77980110196034c7988fb705363f1402087d721c243dc7de404180723efc1ee801f1e8e132402083f707e616dc227804b1f51004601c8fbf01020734183807b1de60f7400f8f470992010400b915b23ea32043ba87db22d21e4c1f9844f08a23cc402280d50592037c45d8fb7002236ec6b98fb480f7016406790ff0079001e7e08fc300723efc06381ef08f623447da80071f760f7403d8ef300b2033c01e874d109a1f544618fc700fe11c40e481cb0a523e3c4d58f6280f73f0c063820d000e) (ReplayFast.packedGroup 6 0x4ae35e86610255051e10986bd01162e3400e86bf0d3a1a8c2ba815104b209fc43b93630a12088448381470a0a15dc88493111bc6174c73b42598d7a096470c92c31c8509862ea8e4884b31af4060850904871e4472d4239992205946c4415184720cb419982130d3a1a943519363018a05442de8cef221230b41c842398d7a022c36191d88427022c00e86bf0d7a1a8c10985750472090c6328259067a091212cc333065a1eca122c6c30d7e1af4020869d0d4a2814455830d06160e243d3828b1ba608c45c2424389c61a7435e86a3021a1da40a142398d7a022c36188f326c6241c8ec42138116007435e93630a1204ae3c88ec281b3083c543887c815f03244f7806c81171b0400e86bf0d8600543308ec3047a02bc16d83091b9e04ac109800506d2003c72b8869106621143a08239147208c413f82971bf232b418290730f46460c04580d919cd08e62d082ab0e221c3c361864f0c8618c472c8a7f176210a41f6823108d20b7450842138486193c3218c5a825700543308ec30d7e04ac11c8c4a8257005418482ab0d821984761823d063e1c443878005001e21a44198845171239644728c8f07da04ac214846901b30b7406c40af803a1b0400a86611d8608f418f8e17015e084c6318c5f0d8e1ef2109c6bf042608e625e8c4c84271b0411e80150d86001400788691066239409580150c5200140078869106616ec1178e5907da21141c68a03077229d2095cba908162e92057c0150d7e1b0c095864f0b4e190c62d8a7f000a003c4348833108a0ee472c88e51aba28441f680af176104ae00a86bf0d8628e41218005001e21a40818245042608e412c843f025509665d5864b1759084e00280150d8628e41dc83691c2e0c2c1098df8848b2594095423981ce0312095c6bf048604ac251823884870dcc62942398d8628e43648015000a168400788670e7a0d4c82f412b986e192c619401d847204ac00e86bd052e395c7248007034717540d14239853604ae00e86bd047204ac5c682431bf20cd474c85dd13ea3b0a121c01d0d7a04ac5c6833513ea4342095c01d047204ac1214239851e0a6411c4243802a08fe6e7828b1cad04ae00e812b066208bc11c887705320da40048df9195a3acc34087431d86368c18280cf02e22a2211cc625054908a61c48004825704ac19a86bd0d8600148ec4227866a088636186bd23b104ae00e86a524bd0076140830b04fe0ce400e822704e90076271801d04424d8c3f6401d804e007436086c30256050a113c6a50d464d8c0628cef02a207bc6754221a77e4d0a10fc0cd05b20c8a10ec2871ca108660148e64842300a412c420d9de23994004919d107209620e5cd530ffa0d5c266417d8c3e4e720bcd039207e14b47c941498c26424a090c4e91189046e05d8b5b016b02d42c64113a5f60682042c085057d03f691d804881ef156456a40b587d20c0a058c00f10de1d149164073a04a161c7d0401b80524672009c1cd05f2006c3b681ca801f003c12180f6801f003c00490b30052008c8ff400f81ee1b2400490b3171e34ac07b80090dde003c10c90b3042221045b8820d0d221a3c009854d016a01cc245811280e7153407b86c50292459c3ff8433078a15cc35186b10e2a165c058854d00e6046c07e40b5842215340078219001242cc4208b71041a05e437780f70d8a1a44347863d022605248b390350ae205f420f8497084a03f48b38573029210cc4558273016a3352089c51d131a26644aa83ef085a044c1e8812108ad004e106879b00262fda007c00f0419086600490b316a5084600486ef216610ec14a420d801242cc4f34179892a00243778021041a008c00480f70d9242cc0bc8081140d05e6257860b1bfe05e40a885f0841b002437780f70d921b14859829513aa052416a860b1bfe032c8b384330d461ac425b88bf23360f5c66a80732612109c246895e821f2bdc28e80ec80bb043c02e4067821e019a0ffc10f108d07e6087832083ef043c48a41d5821e1ca20e7c10f1ad5072e08786488377043c8fa41b9821e1f620dbc10f22b506be0878730834f043c412419f821e204a0cbc10f1415050e0a18e50831f120c017417d8dc649742a385e882f309cc3a5415780ca00ba0a5c14b05a60b64700414b9b5a0b3c6d841438212340a09ec1df1aed04ee0ab839d144e02742fb8b8c80730adc3218038824b11ec1564123976e302a090c1971c05047e09c816702e23b8a08ec107168d043e45983b500522282048cad1076a00a4517408180522832025c0231346012c0149235080e0fb41b38e65010223b451b408186ce39944768a668097425c01184af0dba35f438686028047008c11b8090804712bc72586e5095e141c0a88023065a22f2011c4af02a2008c23789b721724af491a83fb023a049408b802d0d821b943c3813d045215541f6837d225e4c4c040810f02424c34533804a823b48d41fd84af024a42e408b811f1bfe1fe40a880b1805a09c40584023895e047408f86e502461c0c35787010eb604ec1ff809311ea4cfc011413b895e1b0440b8276824715441cc811f0dca1b0408e8843101e33642578bff022e1d6c016870b044208a4113838f05d64dbc186815107a504864768e64823f0d2c048411d95161c3437d40fb85fa018e1f1806281631b8400e80cb016a10043058b1e8133))) (q (ReplayFast.packedGroup 6 0x44465859524ca113c0218e271c563234719808119fe06d40578cca810305bc7b44043803e038c00e8043010e36fa021c01f01c6007402180d100da1d3c8c188cb0b2a4994227808901de3a440408cda81df007c071801d010d020604980808087007c071801d010e327200ec01d1932010c641408791961654932844f01c6007c0778c831b7a371c068806d0e9e460c3b593a519ea021c0da8cc081df232c2ca9265089e0bcc07180e701de23ac0498081194a39fc75080d100da1a6c3a684e30faa092c2948a228103165423d81b501f2020497c8a4b000903e635e86bf0d86110436086bd0d8603e2077c44f0d7a007c00886c10e1e1b0c1788cd718e2338c1ed80d100da1d3c3b583f501de03e60ca8231147903be0408005072e333a073c0890ec21efc10f40e3883e007c0088cad1c76373c7398e9901a200d402988cb0b2a4994036844f08ca1d3c67391830111014e6568035002238ec17c8da3039a014c2368ea722624e446734053995a004471d80d103f1007e00f829304f21af434e86a10bde014c5c68661014f43448ca4053803e029c13c869d05261a8402985ef00d2004400a86611d323a9c6568e3b1bf23b0c343846d01a244b206cc31b03de22ac0c740c38baa2e32060cd0d0baa33e2053c4270526007a034c6bf0d820f8422d8410803f01a464880a704fa395c724801f0b9a174472d80a988fa026618c8664803f391c72480111c3e034438886bf0e121b0438786c3003e45bc1f08e4d075e4d9c04c87e9233e1d5c0ae8070803f004470f80d11c8e116c00f8c7d1c99029e0348e470022107c15340a58d7a1e42034c0690022387c6488e5b014a395c61d874d21c243dc72440a5992201a413e80070022387c0688e5b279e3922041c0210f2101a60088069054e1a743528e1f1922001c72480d1006e0bdc1ed8c310c261d343a78e5121c2225472983830712390c0418c7b1c0a226c436836b01d234c40f6815302b60574271814308622c546c440839ca2324401b80111c3e034438886a31c9a11b434d81f909c6071c2768d3122261f3c29f80a880d309f4967401f9c8e1194667401d806e00d46de40178e26091a008c011051e0a0c00b80790532007c0c9801d03d60514073401d803a45041b48d89000e32446da80cf01b20c140528e5a80831a7435287d10711007e00b815d0022007434e86a50d7a1b0414c862500f2184c141828f1922001c6da820f006a01bc3a690eb003e390c70980f91a62193472881430f56143c961401f88aa0da48398661060a396a00bc0170022007418f86bd0d820a6c14c86250c263244728801f04920bfc4a780830315007e38887090e1e05a40b78d310c9a026200bc01105320a6c1478c911b6a00d46488d89003a1c44384870f003e02640538016803f362400e8711020206fc7a2801780d234c2008c0170022010414b801f003a030463f80e31e8a030a071c041052e03040088c7f002e007c00e9385014e030e63c81671949030600b80110082007c00e80c10186029c69181691b39030e3888cf1037e05847a28d228183005c0088041003e0074388816502d603040df8f4519d9030600b80110082007c0b88165003a3514053c7110d821b0c7a28324803f0a5c00e80a7047e368c656801f0b0a00d484382171a9a07247a28d74814f1af44a7805b801221da020c0110d7a005c72b8041014e03046488d890e221c24360870f0d86016c0b581e5064a0262053ce57003a1a8434e8281000e39242ea85ef0d7a1b045c6895d1ca1010635e80171cae004400e80a701860104140800701c609845c640e3802a395a061c0170d7a0302053c0110d7a005c72b801d014e0104060c015129d029e350869d050217ba020cd890e221c243878c9100b605ac0aa80988023038c0608e5702260054008804108fa47e2020c0e30182005c35e81131cae005400880c3171a09840038281192217c400e87110d7e1c2435e870f0d8601040518099036a06b43268ccf1abe34c40e880ef13da1d34053819c80231a8434e87ed018a4544008821282270074388869d0d4a1a8c0f081e303be07741c58e530a76080408240c1802e1af413f810d0182038c34e86a50ede4c3c08981e10721030613f86a10d3a17bc35e80c1002e0804086812b0d7e1af42438495014a241c1228574825704ac19885f081830074101401f8d7a1b0400f40b7995a1fc46734017803a063424380c1016e030c38886bf0d7a1b04351848908f6123c0528d9723f214e41018251171a2f0c20e812b0f2217dc00b420380420054759418d8d3a1a940c68497092a2ae410185b9156e4544709800484072ae40c680790e221c2448382031dea07b42308192831b063448382218d86267a0c6c01d0e221a7435286bd0d4602fc1108397028a395c1c5800903de063420e8e528443001455c4147a58639ba082c6bd000a1072073ce4301171af4082405b847234c200ec08b000a089c00e861300b600742dc86a10d3a039c05293290675016e00e832d0d42016c9d0408b8f3600760a3808b0d7a007414c86610485084e34e86a50d7a0c34187838925861e4473b41518e221c249df88e6828f007404582830532051c9dc86a5000a4c140588e50828f1a74352830d045102c636086bd04ba258496d80b10009020636080811219022e045801d028e) (q (ReplayFast.packedGroup 6 0x2043a690e121d6018c00880b1008338ac6ed8e2707b60102058c22b00a6379c1ed9115112a105c2718df508ea03646fe405d803e00f402f803900ba0142040c011223a30c46c2406f81ca236a024c74d18620122031cdbf1b7a0f6c88a8895082e138c6e5847501b2374a02ec69d0d7a1a8c32386130a0e00845c64051802238ec6e784271d32034401a806d0e9a43849b3923b1d4d00e602f801f00221c44384870f007238ec6e784271d32034401a805d09c6042423584c11d4e0144034405d8072007c2e6803d084e373c0088e3b0e1e04b415187330e920c5c1758e17004e0664247884b059643cc22781e100c602da01cc5cd00be00f400f80110d7a1b0438786c3083e007406980810162086c111834500de1d3487080e7053e0e5c00283b9032a0bc417580db062612cc01c805c81cf0c5c14380e7032603940f080c481cf07ac4978381004e26546e240b1810200f4069869d0d46141c2e680b109c6042401e86bd0f22346c39b8e5a81631a8c05887ff0009020600f803d00be107c2e6801d01a60eec008869d0d46125c04081ef11a212cc1798317053e03bc28380e706f60012077c2f307760084073c70f00220bac2e686bd0f2238fc6e98e1b059623bc3be8a128103017c01e80110e221a7438486bd0d4614042ce81e111560c5c040802101a21e4471f40d38b9a21d202fc05f0077327465286a10d3a1a9435e86a308f211ec2428487194232a42808233007613a45cf405f995a107c00f803d0c2621d465880d3050e3242029c0111c5608ac6f5403d807a007c02986131b9d014e01e80530c2632b2029c03d00a6184c74c4053806a00f42e680110d421a74073841f1c7639cc2f791f901a20be4029831900da017c072874d1d76438411a93671d4d039e703803c80bf076c07c4049802201b488e806f010e36140b781b519fd010e2e680111d6632947198e91083e00d40688e7f00da0f6c3a690e121d6105c23a8eb70bc637c4020c20f1d4500f601e801f0092010433080ee80831c2434e801f00221c44351841f0a02167400e805f0086039c71b8e9505f2044c0e381d703a622ac6a48d710f9e3d1413580408227004471b80d103f211d43308ebe81cf00440ed80e71c4e39ec73f80d105f211cc27481fe80870044711804301a231da073c01103b6039c7198e9101a20be407cc47303f1039e00880cd00da1d3487088951c560be407386611d39033600880d1010e38ac0da84e90193042467f405f8022323464c8c95194a327465482f909d2017c239889503b604248aa81b718ea03340da8c7080931a7401e801f0d7e1af436086a30092499459180ef083e14040648c99192a32946548cb1002e1c5c09a83428193007c20f801d24ca2c8c07c88eb010e01b43a690e10086017418380c901ce0a1c72940f98d461a7428086bd0d7e007c20f801d24ca2c8c35086a50d821b0c11980af01a201b43a690e100ba1e441068004815f004435e8e331c6e008420e4049803e0044387822105e20bac232869d007a198400f80110d4603bc2808049239a020406880af1c7d03be0088cad1c76373c7398ebb1d86034401a82f901cf076c23b81f881c7090404440d399323274641937f190d0326043806d0e9a2134870804301923a546f58477039d032602c8475279e06e40ed8df4815f00447138e2b1b624dfc6ed4087802203440648cca8107004415140818cc2007c34e86bd0d46107c00e850100da1d34870805d0f22008474893cf1be1017674e8eb71d12225475f40498cc21af465280831961010e72f8e631cd62254737403d88f6007c00880e3003a00f47428cad1c76373c068804301ca165424e844f00da1d3c8c1876b0112339c4758ea707ba0fcc38887090e1e3acc26481b50981010e008803d1c7632b400f8dcf01a2038c00e8da300da1d543df82a3002238ec739910f04be385c164908c807b007c071801d008600f4043805d09160204068806d0e9a1d3c42687d5230603bc068844f08f6022402482f9070a36446ca8cbd08ba366434d8a2307d6138c294814e809311ec38886a31cbe398c669845d1cce1a6c27180488103113c00f801d193231fc64a8c9d1906034c17c81cd01ce017c1ed8c7108ba328423683eb00ce06ec0cb91550fb647249b383f505a210da02ec01f003a00f4043808100ba02bc64c8c7f192a3274641805f07b632441438c87041e03e43dd8dd1035e43d43b380e906d231e40bd868a81f30be412f821f05924e2c63840af815e03be6dc83851af502be068806d0e9a43ac0578d8d1b120a1c6bf809b0ece0da4691817b10ed02be068806d0e9a435c0b883851cbe398c1ed8e43050e378c04d82f703ee0da4074887702f634d40cf813110c211b46b18e670a6e07a40d540879b8e32947358e911b3a034417c81cd00da07e43aa847508da1efc75b8ea1221e31ec70840818102329473591171b39020600e86c1015e02040438c98815f1b040438dbc8103034408484e3015e36446ca84ed07b63624691828703da02046bf40af82de1b040438b151cbd021e264801a8103026c0fb836901d2056a02ec01d1a0e33c463a83851a2500f6008801f1c4e38ac6468e331b0a388c6d883db019e00f40e6874d21c243ac70f82871bb6083c87a87671d4601741b48d2d082621dc084817b19fd010e00f80e3003a) (ReplayFast.packedGroup 6 0x34482808a8003004c0008625001a004c00887090e1e1a3424c83150249000600986a10d3a00bc8af86bd0002327464381a30c4a32b2000c013005e00343878043090619b400887110d7e1c2436086c30d4600c424c8495091a049433d82f301fa138c151825505920bb40d8803d11de00cc67c84c10182000201ec011019238ca018c00d00261a8434e802f22be010c01880110d7a1264092867b05e600f47158e3b0346376a018c033006e00c468581b119ad00f606880130cda1d42017c03d00261264006847b00221a74384870f0d4600bc28381ed018a0c648be402f80261254006847b005e022c73586c10d7a1b0c1a28005076a035a01ec013001a11ec00887090e1e1894137826b0cd61a3201cc31b1261003600980110e121c3c8be80130d461a7428080390076125435e800d007a19ec1cb8005009210740a340498d461a7435086a5144a08ca01cc00d0026123401e803900b219b400886bf0d821b0c7578e331cd63a4406882f903b611cc0dc874d008619ec2138eb3079201c41d9806d03fe019c0ae8df1006613cc6ce921d078e33b2021c01100261c24387917c801b004c00683ed070d0036351869d0a021b0400984950912126401c80110e121af438780430092088c312868d1d323aec71d8439001a03446a68da30752161c02b40499cfe107c75940438026122424c803900221c2438785f50d1a10e4006831b0be2079c0248d451d5e3674748816500864892024c5f5084e004c24687110d4614ec40b86c10d3a140424a80390d7a1b0c1a28223076a01246a48d411a46347c69e85870a5a447c5f64049802225e434f8d5b1ae235a4038804387521d3201ec0131ca600f46c484951ca2161c7288e530d3a1a8c724850109d22d5a01ec013007a39440ef80e51ca612541058177028613a4724403d8d3a1a8c2828e531a6200e40098e5102d200ec0c98191036a333c4ec874d21ae325c0d68d5e80731a743518ca9007231e4652850509d6042463a801300761af424a8c91030a31fc2c38461180100e601c8ca50022323400986bd0d821c3c361803b09c6042463a80f12516360463882f119060b6424a89f280771af43608495043500e66488ca902f6329463a810909d2327200fc39110ed007600c82ea802f004471d8dcf0596385a009c01d0bea109c00e801f007200f4009803b002e3a8201dd13108b6010a00bc013194a0044719801f1b8e00d4618874d21c23a4401c801d07be234c6a785cd01523ada009c01f003a00e401e80110076012400b8199002601340678d851196033471b401380221c3c00f805110960bac00e85f501b61afc360801707920664024803b007200f4350869d0d7a034400980351862013c3a9876d00a6017474a90df110e36540d0813d00be121c2f4813a80bf00440bf82a880bb11ec09282b50939014e06d86c10d8648740da815d1b2a181c4438e6309663a52009c0d101b6016401e86c10d8636fc236804f006633d490e81b502ba35ec03880130ea636e43b684b3110e372a028c0170332012401d801f003a00e401e8087009a01446df8cc10062013a028c087033200f401a8c310e9e460c027842f19b5013e2fa80110d7e1af4469846b0b9a0d0413a851101fe013a026c01f003a00e401e85f5002238ac6d8803508d621cc27685cd1a5a0acc13a4017809200ec00f801d007200f400886bf0d7a1b04227848b090a11942478087038e01347158db1006a11ac43984e3056e17dc00b404d810e01346df8cc108da00c40fc88d308d60bec17c85cd09d2374c6dc83831b95013601a8c310e9e460c0448cdb11a617342e8866519d1012601d801f00220124227845b08ca370c71780e319bd012601d801f003a00e401e80110d7e1b0402480db226201347468dc31c5e104401a8c3107b21d343a990e10eda353c755847d093a03142c28209038e23846cc40498076007c00e8039007a021c00880431b8638bc66f887d23d610ba021c7110d7e1b041f080428077007c00e8039007a1c4435f86c1007632841f0913108b6010e03489011a4e22940e2403d8bea1a8434e83190bd200f201dc0430022323401d87110e12012406d884b093a03141648585041231fc2ce81fb03de3252024c0430332327400f8c830022323401c801d0bea1af4360870f05e231c416c842f0eba45549b3888d0b9a138c13a80ff1039010e64e83df0076007c6418011191a00e400e844f08ca31c4044875d22aa353c9b38cb10b9a0262020c0110296332c66082cb198d00f635e86bf00221c3c18882eb002a28140528e3f1ba60b2c70d4039803a17d400f8082803b1a8434e86a50d7a1a8c00e847908fa11ec24382330a0200e4010841d1d763afc30987908073017c00e847b0d3a1a9435186a108f208cc243850108fa02bc06886bd0d821afc00f86c31b8e010c7488ea11d6e3abc01a81a508d608f43c88a5d040a0b14055401d80be00f400f801d1d66371c20f8e7f008600e410e8df0807300d40088e3318621d348708e9107b6213406880590d3a1a8c17b809b26fe07541b48eb701d20e0c757850108e643cc0db89b10266351200ec05f007a007c01c8051083e007402e806300de0124008870f05d64384875808100821af4360822b00a6379c6eb9115112a0b2c2718df50d2e165401089fa810336a482d8dac80c7)))) (q (q (ReplayFast.packedGroup 6 0x251c0a9811f02723e2c0b28f068007101c03b807b000601f62fb802916a901ee24a80291d3501de24a871d00ee17dc533407786a23a6a038c1ad008d01be294858280d314a42bf40678a52112a003c53b000d018e2a4800680bf1514003405d896e001a02dc701000d0166286835e80af40842768f7c80ab015c02c805506e901662e883fc80af04841ba84eb206501561fc84eb0ba640c2029c0290099013e0d48006800300045c2404d80020d9a022c00123b1010e00092028077000429240338002296a010c001167d005e0008b92801f00044f440099f224094296901c800b12c40034001857e01f410c8005001e21c43e98869102a20cc0048033008612c400384af093e0afc2a88017045e000402186b9006608bc65591aa800300140078869108a00cc02184b1000e1ae435a86b10d56000415f85a31bb20aac02a803a802f37cc2e083ed049a04dc1e6810119ca008400b403b8a7a099c01d401781222ddc2ab8016808700140198cc30012003c434883307da00a472c91aa806700cc002400180020842019c001003608440078869106600241bb868f001e21a400483ef020600a403d4001809e001415f863d0dce154c049803309ea070c063848d000100ce15f8015009a001400788690126013c3d680090dce04041e6822f008a010c019848d09161c9a022c04501223b3400d4051820e006a027c005001e21a44228009057e01341da8833009e1b1c05e8ada809f0134002800f10d20afc1da80ed002a2114419800915ee043c08382bb017a2c9a026c005001e21a44198029026e08bc4228a39057e168c00484a51cb1012629c8006808f177c0034045800a011c0228519212e006a023ce55040e3bc2022c00903e620ac2aa916680871c1c38291db21a60702012c12703fa1cac69b808d118e0092020c3490f8500f6390809480030004136403b8002094a01cc0010e4900ce0008e788063000407a402f8002089200fc0010e2900761e7811b0fce046481e85571109006636c875e802f14c4913858a802b00543e58006802b100c0148529133e045402a802b03e1004e0148ef080233ff41fe9008801b038495240078052129a001c02914690006351870f0d821af4384869d0e220004001800700f210948fc800d0002109400191f900221c3c384868d00f2001c35e86c104920bfc05382851cb6387c3378e56801b138c28381090476346c68684c117f60032003c00300020044384870f15f6001c009800300021afc350869d0d7a1b0475980790476394468982850bd6028a009c00300020044384870f15f6001c6a280111c66000c75b80010d7e1a7435e86a31d6619bc748850723f217445c680790306131a006c5d11719001e000829d1ca1000e00080070522000c00b810909c6005400980070002004435f86bd0d821c3c361800d129e086c0b6851114a22f5414e80771b9e00cc6d182310402007403f4017802a006400340158026001c00085f5002e17d400380010d421a745e68003000201e408484e30d7e1af401d80a28007004c00380010006005400bc2851be23acc350869d0d7a3a442f780c2802b001c14e80008007001c000829d0002004438886bd0d821c3c361800d002a0bc400183e5002e086c40e82011aee010200bc0010d861b0403b8007050a479c0788027233e011c34e86a50142230c00f40038e1e004400a82f1001a004c00380010e221afc35087090d7a1b04260800313e6207414284950292281200ac6bd002600344a7800700021afc35086c1050a005c00a802f006233d42db8bd5013a144424a812302921982018c001008a1c4434e87090d7a1b04361919f036a479c11d8027006202842ce821a805f000438887090d821c3c26081b50476368c0b38d4c802f1084000401580021b0468581b5047636440b38d388007004467a8cff05b2000a009c0070002004c0c4805b0002001c0098189002e0a7400a86c10d3a1a8c75985010315005e00380170071006601e8000802f0054003800100260624320805b216621bc3a28017002a001c0008013031200ba00bc6bf0d3a1af436086a3092a140412480d5176d00563208555002e0054435401780221c3c003800100260a4406e81e300320bac0c486c10d86010c22c8049053a005a024c9190a3a2782021c0070073000400981890d860a7422c8eb28027001c0008711002600e40808043001a06fc0188f45053a138c0848eb28087001c000800900f221da01ec29d1d6500e60038001007206040c38dcc8073004c00080070e221c24360870f006221dc14e800904761302018c00700021a7435285c9176a21da009c007002600e436080010e221a7435e86c30d4600341f28031036208ec14e853b0a0a0bd47598eaf0012041201cc001084a0054019cebb1d663a6427481088063344c017c69d0d7a1b0435185010435004e38887090b39001e00380010d3a1af436086c30d463944006821b09c6141c0a180f123cd003603c8000800f0004350869d0d7a109472b8e511c92003400385ef0baa2e3403c8bfa801b000472886bd0d820c64455815100f24b9a000c001001a004c00887090e1e189424c847b00721a32000c0130d421a74017915f0d7a00047318de30c4a068c73940018026189400087110d4600c4512853e8063004c3878011092a1c2434686a5005e) (q (ReplayFast.packedGroup 6 0x17bc591805480bf02742a892d68007000c325864100fa00a454f80bd03e9000e32784bb0c9e192c5c88033000617742e980710b420cfc1b4864f0c961b3c02f871706d62e4403d885f100e13ec03fc0a70121017e00185d300e2193c325807f0f8e21fc367833f0b42017c00d80830122029c5c840838b420cfc36784a10216008c0e5405fa1320dc4007809109de157c556800500be0fb426c407f8006174c03885a1067e0da4327864b0d9e217c5c8807b814e01ea001c0710b420cfc1b4864f0c961b3c0018b91014e123403d902f1062020c00d809d0d5601fa041c741167501fe2a884d907da2ab203dc0910952128400d8077002201ec81884e71f0501ee27884e51f11000e03885a1067e0d4432586cf00f60dbc3e3885f093e000c00d84a10122029c74d40038b9a1544001407b86d2193c85740718772193c325864100e22e0c05e89ca80e302145c8404d8a360132035c0530013002403580150aa2136c355809d250901ae004855109b61aac01780b0801310840044011a2360042033c2850021018604a801080b7022c0084049852e004201fc28b002100f61488010801300440c2800910aa01c2004c3fb002a019c0088015001e002413f802f00220614326803110aa016c595808900a90026008801507f606d401f800f0c9a0614018802f000221540d6817900b602240308489092a4c3c024803d0cd6002499680d30586137c00540618022061400a805b01122154056800f250a00440188661036a1934055863f00c209e402a405b813a02c4942403f8e061a9c02d8067012e00fc9a684230cb100c6021801100d6020c04b808d25f64c3c15f870d0e06027c94280e5002a024c6d581c300524a448cf8031058e0bba018c01101060a2c5fb8e350f1a00c203cc08d0e1a026a029c06b002100ae386832525ed008636884a10aba3b0200ec5a10122251400d84a110be3322008c07d079e00740089003005e401403e807b018e014c05b80c51fe61f9c08c903d15fa15742fb8b988023007400884c3005e01f403d80c7016e03140ab802b01963fca00ec01d002201ec06380ed0986011428d8b56803b01f4063801d00f24504062807b04b602cc05f807d005e007405b8079004221ec72e833a802300bc03f86ab01321c3406380b7014a40140088b430007000c26c40a5805e01fc35580990e1a01f403d80c7003a02dc06280111686005426d84d90006096c6a8899508423e6c8048ed922820e52008c01b005e01fc35580990e1a01f403d80c7018a005426d84d904b635444ca8001002100ae0158d20803b00bc00e4017810e141c281801700b9026e2188dc08093240c581401d816e0314014809900fe026c06480b90e1a1aac15f80a5037a37bc98792fb25f2012407292851b56005404981c3252209d400e4049a61e01244528006814b029403f40d38cc60152029c0b7018a01a4029809900fe026c38586a902fa170c202819a8197032404c80cb0fce40f43d5850d200e3fe42e8900480ab0f3c02a40d19faa28fa02ac11b207a1f9c02a8884819b146c00d405386f2014a01ec03d00a5021604280528197037c02940c99f46014a063c36300a503162e3805281871d1c02940ad815a014a060cd7d00a502f62a0805281732f8402940b78e72014a058c8e900a502be7ed80528157436c02940a9a156014a053c67300a502961cf805281470a2402940a18eca014a04fc60900a5027639d805281371bfc0294099a0e2014a04bc6f700a5025637a8052811b1c8c029408b8de6014a044c6df00a5021e36e805281071b6c02940818e42014a03fc6fd00a501ae1d08052807701ac349803a80fb3d0c029407b8282014a034c61d00a5013608e8a328097014c3078698808f1544878928709b5011628a8511168d010e30880528067188c029402f8c4e014a015c0bf2139009e32280eb01ee49a2011c4a10da21cf2010c1e503ba064a007c029001e012c022400f801e33643868d7c802f078c034400f8dba4a8436e813f00523d0c011804480030004204800f0aa217d4001801708fa215c8ac40178812003c2a8800310ae0004204800f0bea000c36d84210bd217bc520802b005e450c1e5933c801f000c00086db0bea0cba000c409001e0fec0008421000617d463980b9019609a42f6810d0f81003e00183fb084217d463980cb069e08dc1348ca7021a0a92000c00303661024001834f004e17d403d80151b920fec204842100060004014803303e234dc08b826905460ee45fb800e8003009c03d80151b92101c1fd842100060fb4000805f09b600546a8804d008e03cc09485f5005209a41518bf7008900060008015093a036c6e48017002a00842d1928f03b21fdc3f985570fc61e746d08dd9005208bc1558a3305d2010a03dc0030bea11f42f6840904d207c2026c05f0091009e00185f5081207c493082690d4e17b433f867915c9000e014804d00061c8439d86a7005220dc4cf4003800601ec01380150bea0da412d807d012e49340ac8b79173202444a685150aba3c0203dc0271e862a7c3d887210e761a9c41b89a0804f17d4013807b0bee2f8454d407d8ec6027c36e813e80f717d4013840717c22a62013c0030842102420383fb00fa009a03bc00500be136a013c66d06d200549328b23170e2dfc32585f518e6009c04b825b250a) (ReplayFast.packedGroup 5 0x57c6ab40058002001403e80291472002405780d1261a4a6c00a8a1d142e28649548d28802b000400480af005201f40028a3901a24c3494d8015149e291c69488810f920c745104015801202bc014807d000a28e4068930d253600540978ddd0ffa41443e2871b06da190412b914a802b0024057809080130014004802900fa0342008c0010035002603e83cf000205740148015252201f4004801f0022008c018930f25f606f413a92f90235008e000807d002a0024014801f00220574948827b009200f40338823004602843308d5100a9008e89a9265058d007e000802900fa0574051870b003e008c5fa802a80470004043802902ba09ec1e291e6803f00040149291261e06d48ed82c7007e0bb200ac001000a00a451980cd1e95004e054865c801f1444048400b805201f450a812f012100260148933000b001403e83b51505001e03e8aa2800b29bc000801b06a2001c3fe88271bba024405780050a363bc2002c00100363774048835106d237a4057815d000a15542c48ef0800b0174060870d0009001e00086d300360cfc3e28805000e00240578091004604bc6f28019094241dc27b83c30782085427c87850ac6176c0b98175019e069a004c0010036466475c809106a2057474d91ab20a20da4013926900ba018c2aa8004800f000400d83510a22146c04880af1de100160438337000d000603e80130b0a000402992fb002a01ac02f814c800300540128009002615440008555001e0abc2c28443000a13641f6800b015a2bf4050903d261a0d1c00f8029133e18dc74d400b8016003c00985850002110c03b8011079e00ca005c00f0121000600983cf001600bc000400b80160054009800f0fce1574012930c80170f3c007800b02ba011c01d805b04f500ee007800b02ba011c00980150fce14547c3812f15062a8c01283b51fa9002e00983cf001615442c2800f0986407c7cf805b1dfa033c000841f09c2403c0088037006600ea000c5510012025c02b86ab0002136202dc5510012109421092d7012d015e03990208027004c08c80570012003c017809701861aac0088d330002108407d800a80af004c08c854b00ad002e029800a8027003c009809080af0024035805b09b100ce00a800f00ae00cc6a880ba80af154400480970d5613640008056802701c4009405780ae405a038c3cf00e2000420f800f0186405c008805680e30024699805b8d5600bc04b400980b6014c004800f00fa011c00a8061011a020412d8d5124ca108400083d501f6002c05d90251f420e54810405b801e023438684d9000a110c35a807d00a6011c00a806100b60204213806724ca))) (q (q (ReplayFast.packedGroup 4 0x1f1c403817502e6379400c84f709f2033c20981cf109a01b401a80370082463a003c00f128d000e03e80131532000400d802f000a123400a800707de00bc00280030102030403e8091092a016454b401580fa2a3a005c00b146600bc24a8004801700040098a350036002c1f7802f14561234002400b8012014c48d8a3f014e000400d851b0122002c0104013810a01a40024009805e001602980ed0052000400480510009002600a800906d20342004c0130012003e000800f0035002600a801314760da40048031002e019422a887502ba0da46f7801f00163e2200fc15d06d237bc00f812f145d007e7b6866f1f15005e0ae8009002a0da40098def00163de2009c00902ba00541b480af01464bec03c80168013057400a8369000a040400480af01461c34009816d02c637041e78f5280270024051870d015e057400a8369000a04046e0839b00ce012c51f815d02020da43868dc125ee004c0af8a371ef2000c1318f8a80270f3c7ce4009800a004c5198009000201340228a468013000400d8a3f00120242009c01506d20014080815d011a1534009808f0735004e00a836900ea019c01e80b10d521ab424b808d000a04042a6859d037e093c210811103d20494037835d079e013c016822d057a0c5405a8012802b01f450a4009a37e) (ReplayFast.packedGroup 2 0x2040308004800700bc002807f000600bc00280530022144428684951289000e0038003005e002c0078001000a020406086d7067e014c4a884950039003e017800501020304001800b0022003c04840078002000c01780050102004c029800b0182001c4a380910036003e08386d7067e128409790770f0a)) (q (ReplayFast.packedGroup 1 0x22000c003000200140218b8a8003000405380911cca002c00d8003000e2ce45ba800d171d001e00380a08017000c0548b8b013a1a9c01c865c800f) (ReplayFast.packedGroup 0 0x52004c0018043000a1234000400380062d52000c0010cda)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42802 : (runProg 6 (evenMask 217) (s42802,get4 s42802 0) p42802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h69 h78 h84 h93 h96 h99 h100 h104 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s42802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R (R Z7755 u28 28) u108 108),(R u1 Z3 1)⟩,⟨(R u78 Z788 78),(R Z5303 u117 117),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1746,Z5800,Z1746,Z1746⟩,⟨(R (R Z2691 u20 20) u36 36),Z6450,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3883,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5417 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2019 71),Z5972,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u104 Z2914 104),(R Z6616 u108 108),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z440,(R Z4670 u127 127),Z440,Z440⟩,⟨(R u7 Z1145 7),(R (R Z5558 u93 93) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6128,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6866 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z580,Z4887,Z580,Z580⟩,⟨Z1384,(R (R (R Z5639 u32 32) u96 96) u117 117),Z1384,Z1384⟩,⟨(R Z2452 u127 127),Z6300,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3428,(R Z7275 u99 99),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3755,(R Z7792 u108 108),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z5330 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5817,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u100 Z2709 100),(R Z6496 u28 28),(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4263 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1018 84),(R (R Z5441 u32 32) u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u57 Z2086 57),Z6006,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2951 121),(R Z6658 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z482,Z4792,Z482,Z482⟩,⟨Z1198,(R (R Z5580 u93 93) u127 127),Z1198,Z1198⟩,⟨(R Z2263 u36 36),Z6172,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u126 Z3301 126),(R Z6897 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z623 u14 14),Z5198,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u84 Z1440 84),Z5741,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u57 Z2509 57),Z6340,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,Z7459,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R Z7851 u108 108),(R u1 Z44 1)⟩,⟨(R u84 Z901 84),Z5366,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1902,(R Z5842 u127 127),Z1902,Z1902⟩,⟨Z2825,Z6532,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4430 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5497,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2131,Z6046,Z2131,Z2131⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6708,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z522,(R (R Z4829 u32 32) u96 96),Z522,Z522⟩,⟨(R u57 Z1242 57),(R (R (R Z5607 u32 32) u96 96) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2347,Z6210,Z2347,Z2347⟩,⟨Z3331,Z7050,Z3331,Z3331⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z5236 u32 32) u96 96),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1571,(R Z5760 u127 127),Z1571,Z1571⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6376 u99 99),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3564,(R (R Z7593 u28 28) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z941 u20 20),Z5392,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1960,(R Z5864 u117 117),Z1960,Z1960⟩,⟨(R (R Z2872 u117 117) u127 127),Z6572,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1112,(R (R (R (R Z5520 u32 32) u93 93) u96 96) u127 127),Z1112,Z1112⟩,⟨(R Z2188 u108 108),Z6080,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u121 Z3058 121),Z6762,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z548,Z4865,Z548,Z548⟩,⟨(R Z1336 u94 94),(R (R Z5623 u32 32) u96 96),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2415,(R Z6256 u28 28),Z2415,Z2415⟩,⟨Z3378,(R Z7211 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z739 71),(R Z5276 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R Z5783 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R Z6412 u28 28),Z2635,Z2635⟩,⟨Z3644,Z7630,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3719,(R Z7766 u28 28),(R u1 Z7 1)⟩,⟨(R u78 Z799 78),(R Z5307 u117 117),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u100 Z1753 100),Z5804,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2697,Z6460,Z2697,Z2697⟩⟩,⟨⟨Z270,Z3986,Z270,Z270⟩,⟨(R u84 Z1006 84),(R Z5426 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5980,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u104 Z2923 104),Z6626,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨Z460,(R Z4730 u127 127),Z460,Z460⟩,⟨(R u71 Z1158 71),(R Z5563 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2240 u99 99) u108 108),Z6136,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u126 Z3200 126),Z6884,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z589,Z4891,Z589,Z589⟩,⟨Z1389,(R (R (R Z5643 u32 32) u96 96) u117 117),Z1389,Z1389⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6310 u28 28),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3443,(R Z7288 u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R Z7813 u108 108),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z5338 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z5826,Z1871,Z1871⟩,⟨Z2732,Z6504,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4317 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1022 84),(R Z5469 u117 117),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u57 Z2095 57),Z6018,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),Z6668,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z486,Z4797,Z486,Z486⟩,⟨(R Z1206 u32 32),(R Z5584 u93 93),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2295,Z6184,Z2295,Z2295⟩,⟨Z3317,Z6903,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z632 78),Z5206,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u30 Z1450 30),(R Z5746 u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u57 Z2524 57),Z6350,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3505,(R Z7491 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3806,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z905 84),Z5375,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5852 u127 127),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2829,(R (R Z6542 u28 28) u99 99),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4445 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,(R Z5507 u127 127),Z1076,Z1076⟩,⟨Z2151,Z6056,Z2151,Z2151⟩,⟨(R u57 Z3020 57),Z6717,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z529,(R (R Z4833 u32 32) u96 96),Z529,Z529⟩,⟨(R u121 Z1271 121),(R (R Z5611 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6222,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3339,(R (R Z7133 u28 28) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5240 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1578 u32 32),(R Z5770 u117 117),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2611,(R Z6388 u108 108),Z2611,Z2611⟩,⟨Z3575,(R Z7598 u99 99),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3859,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z947 84),Z5398,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1975,(R Z5868 u127 127),Z1975,Z1975⟩,⟨(R Z2876 u127 127),Z6580,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z387,Z4582,Z387,Z387⟩,⟨(R Z1123 u94 94),(R Z5543 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2194,Z6098,Z2194,Z2194⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6789 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z555,Z4869,Z555,Z555⟩,⟨Z1341,(R (R Z5627 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2427,(R Z6266 u99 99),Z2427,Z2427⟩,⟨Z3385,Z7224,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z746 71),Z5283,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z5787 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2660 u99 99),Z6420,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3651,Z7659,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3729,Z7775,(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R Z5311 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,Z5808,Z1763,Z1763⟩,⟨(R u84 Z2701 84),(R Z6478 u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u78 Z290 78),Z4010,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1010 84),(R (R Z5433 u32 32) u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z2070 104),(R Z5990 u28 28),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z2940 57),(R (R Z6638 u99 99) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z467 78),Z4776,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u71 Z1167 71),(R Z5569 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2246,Z6148,Z2246,Z2246⟩,⟨(R u126 Z3205 126),Z6888,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z596 u108 108),Z4896,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1393,(R (R (R Z5647 u32 32) u96 96) u117 117),Z1393,Z1393⟩,⟨(R u104 Z2482 104),Z6318,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3449,Z7368,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R (R Z7828 u99 99) u108 108),(R u1 Z36 1)⟩,⟨Z882,(R (R Z5344 u32 32) u96 96),Z882,Z882⟩,⟨Z1885,(R Z5831 u127 127),Z1885,Z1885⟩,⟨(R (R Z2744 u54 54) u61 61),Z6512,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4367 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1038,Z5479,Z1038,Z1038⟩,⟨(R u121 Z2115 121),Z6026,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2959 121),(R Z6692 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z509,Z4811,Z509,Z509⟩,⟨(R u84 Z1215 84),(R (R Z5599 u32 32) u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6194 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3321,(R Z6961 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z683 78),(R Z5221 u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1461,(R Z5751 u127 127),Z1461,Z1461⟩,⟨(R u121 Z2547 121),Z6358,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3521,Z7538,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z909,Z5380,Z909,Z909⟩,⟨Z1931,(R Z5856 u127 127),Z1931,Z1931⟩,⟨Z2837,(R (R Z6554 u28 28) u108 108),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4450 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u30 Z1081 30),(R (R (R Z5512 u32 32) u93 93) u96 96),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6064 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),Z6733,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z538,(R (R (R Z4837 u32 32) u96 96) u127 127),Z538,Z538⟩,⟨Z1288,(R (R Z5615 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6232,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3353,(R Z7192 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5244 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z5774,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2619,Z6396,Z2619,Z2619⟩,⟨Z3609,(R Z7612 u99 99),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3863,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z958,Z5405,Z958,Z958⟩,⟨(R u7 Z1993 7),Z5954,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6592,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4603,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1128 u94 94),(R (R Z5547 u93 93) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2204,Z6110,Z2204,Z2204⟩,⟨Z3102,Z6795,Z3102,Z3102⟩⟩,⟨⟨Z564,Z4873,Z564,Z564⟩,⟨(R Z1364 u28 28),(R (R (R Z5631 u32 32) u96 96) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2432,Z6282,Z2432,Z2432⟩,⟨Z3412,(R (R Z7253 u28 28) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z754,Z5287,Z754,Z754⟩,⟨Z1732,Z5791,Z1732,Z1732⟩,⟨(R Z2664 u99 99),(R Z6434 u108 108),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3670,(R Z7728 u108 108),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3738,(R Z7781 u99 99),(R u65 Z19 65)⟩,⟨(R u1 Z828 1),Z5318,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1789 u36 36),(R (R Z5813 u117 117) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u84 Z2705 84),Z6488,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4046 u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1014 84),(R (R Z5437 u32 32) u96 96),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5998,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u57 Z2947 57),(R Z6646 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z476,(R Z4783 u127 127),Z476,Z476⟩,⟨(R u71 Z1174 71),(R (R Z5573 u93 93) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2254,Z6164,Z2254,Z2254⟩,⟨(R (R Z3232 u61 61) u64 64),Z6892,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z615,(R (R Z4900 u117 117) u127 127),Z615,Z615⟩,⟨(R u84 Z1429 84),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u104 Z2495 104),Z6326,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3472,(R (R Z7449 u28 28) u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3782,(R Z7838 u108 108),(R u1 Z40 1)⟩,⟨(R u84 Z892 84),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1895,Z5835,Z1895,Z1895⟩,⟨(R u126 Z2815 126),Z6524,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4402 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1047,Z5488,Z1047,Z1047⟩,⟨(R u121 Z2123 121),Z6036,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2963 121),(R Z6700 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z517,(R Z4824 u93 93),Z517,Z517⟩,⟨(R u84 Z1227 84),(R (R Z5603 u32 32) u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2342,Z6202,Z2342,Z2342⟩,⟨Z3325,(R Z7032 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z5231 u93 93) u117 117),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5756,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6366,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3546,(R Z7588 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3829,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z932,Z5384,Z932,Z932⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5860,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2842,(R Z6564 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4457 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1088,(R (R (R Z5516 u32 32) u93 93) u96 96),Z1088,Z1088⟩,⟨(R Z2183 u108 108),Z6072,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u57 Z3034 57),(R Z6754 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z544,Z4861,Z544,Z544⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5619 u32 32) u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2404,Z6248,Z2404,Z2404⟩,⟨Z3372,Z7200,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z723 7),(R Z5267 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R Z5779 u117 117),Z1659,Z1659⟩,⟨Z2626,Z6404,Z2626,Z2626⟩,⟨Z3633,Z7622,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3875,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z998 84),Z5410,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5962,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u104 Z2907 104),Z6600,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u65 Z424 65),Z4642,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1137 7),(R Z5551 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2213,Z6118,Z2213,Z2213⟩,⟨Z3119,(R (R Z6844 u28 28) u108 108),Z3119,Z3119⟩⟩,⟨⟨Z574,(R Z4882 u127 127),Z574,Z574⟩,⟨Z1372,(R (R Z5635 u32 32) u96 96),Z1372,Z1372⟩,⟨(R Z2448 u127 127),Z6292,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3422,(R Z7261 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R Z780 u14 14),Z5293,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u100 Z1739 100),Z5796,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2668,Z6442,Z2668,Z2668⟩,⟨Z3675,(R (R (R Z7750 u28 28) u99 99) u108 108),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,(R (R Z7763 u28 28) u108 108),(R u1 Z4 1)⟩,⟨Z791,Z5304,Z791,Z791⟩,⟨(R u100 Z1749 100),(R Z5801 u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2693,Z6452,Z2693,Z2693⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨(R u84 Z1003 84),(R (R (R Z5418 u32 32) u93 93) u96 96),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2023 71),Z5974,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u104 Z2916 104),Z6620,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨Z444,Z4699,Z444,Z444⟩,⟨(R u7 Z1146 7),(R Z5560 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z6130 u28 28),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u126 Z3195 126),(R Z6878 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z583,(R Z4888 u127 127),Z583,Z583⟩,⟨Z1386,(R (R Z5640 u32 32) u96 96),Z1386,Z1386⟩,⟨(R Z2453 u127 127),Z6304,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3430,(R Z7276 u99 99),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3756,(R Z7793 u108 108),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z5333 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1860 100),Z5818,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u84 Z2710 84),Z6498,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u7 Z309 7),Z4278,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1019 84),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u57 Z2089 57),Z6008,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2952 121),(R Z6660 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z483 78),Z4793,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5581 u93 93) u117 117),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2264 u36 36),Z6174,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u126 Z3302 126),Z6898,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z625,Z5201,Z625,Z625⟩,⟨(R Z1443 u96 96),(R Z5743 u117 117),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u57 Z2512 57),Z6342,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3500,(R Z7483 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,Z7852,(R u1 Z45 1)⟩,⟨(R u84 Z902 84),Z5368,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1908,(R Z5846 u127 127),Z1908,Z1908⟩,⟨Z2826,(R Z6534 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4434 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z5500,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨Z2136,Z6048,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6710,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z523,(R (R Z4830 u32 32) u96 96),Z523,Z523⟩,⟨(R u57 Z1248 57),(R (R Z5608 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2377 126),Z6212,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3333,(R Z7072 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5237 u32 32) u96 96),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1572,Z5766,Z1572,Z1572⟩,⟨Z2607,Z6378,Z2607,Z2607⟩,⟨Z3569,(R Z7594 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3840,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u20 20),Z5394,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 Z1962 104),(R (R Z5865 u117 117) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6574 u99 99),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4546,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,(R Z5535 u93 93),Z1114,Z1114⟩,⟨Z2189,(R Z6086 u108 108),Z2189,Z2189⟩,⟨(R u121 Z3059 121),Z6763,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z550,Z4866,Z550,Z550⟩,⟨(R Z1337 u94 94),(R (R (R Z5624 u32 32) u96 96) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2418,Z6258,Z2418,Z2418⟩,⟨Z3380,(R Z7217 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z740 71),Z5277,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R Z5784 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,Z6414,Z2646,Z2646⟩,⟨Z3645,Z7631,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R Z7768 u28 28),(R u1 Z12 1)⟩,⟨(R Z809 u96 96),(R Z5308 u117 117),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 Z1754 100),Z5805,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u100 Z2698 100),Z6464,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R Z271 u14 14),Z3990,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u84 Z1007 84),(R (R Z5427 u93 93) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5984,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u104 Z2924 104),Z6628,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4771 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u71 Z1161 71),(R (R Z5565 u93 93) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2241 u99 99),Z6138,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 Z3201 126),Z6885,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z593,Z4892,Z593,Z593⟩,⟨Z1390,(R (R Z5644 u32 32) u96 96),Z1390,Z1390⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6312 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3445,(R Z7289 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R Z7821 u99 99),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R (R Z5341 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,(R Z5827 u127 127),Z1876,Z1876⟩,⟨Z2735,(R Z6506 u99 99),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4318 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1023,Z5471,Z1023,Z1023⟩,⟨(R u57 Z2097 57),Z6020,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2956 121),Z6670,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z490,(R (R Z4800 u32 32) u96 96),Z490,Z490⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5585 u93 93) u127 127),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2306,Z6188,Z2306,Z2306⟩,⟨Z3318,Z6905,Z3318,Z3318⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z5207 u127 127),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R u30 Z1452 30),(R Z5747 u117 117),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u121 Z2535 121),Z6352,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3506,(R Z7508 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3820,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z906 84),Z5376,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5853 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2830,(R (R Z6544 u28 28) u99 99),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4446 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,(R Z5508 u127 127),Z1077,Z1077⟩,⟨(R (R Z2157 u46 46) u58 58),Z6058,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),Z6719,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z531,(R (R (R Z4834 u32 32) u96 96) u117 117),Z531,Z531⟩,⟨(R u121 Z1276 121),(R (R Z5612 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2386 126),Z6224,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3341,(R Z7141 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5241 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1579,Z5771,Z1579,Z1579⟩,⟨Z2612,Z6390,Z2612,Z2612⟩,⟨Z3579,(R Z7601 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3860,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z948 84),Z5401,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1977,(R Z5869 u117 117),Z1977,Z1977⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6586 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4590,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1124 u94 94),(R Z5544 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2196,Z6100,Z2196,Z2196⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6791,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z557,Z4870,Z557,Z557⟩,⟨Z1358,(R (R (R Z5628 u32 32) u96 96) u117 117),Z1358,Z1358⟩,⟨Z2428,(R Z6268 u99 99),Z2428,Z2428⟩,⟨Z3386,Z7227,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z748 71),(R Z5284 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1706 u99 99),(R Z5788 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2661,(R Z6422 u99 99),Z2661,Z2661⟩,⟨Z3661,(R (R Z7693 u28 28) u108 108),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3732,(R (R Z7778 u99 99) u108 108),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z5312 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1782,Z5809,Z1782,Z1782⟩,⟨(R u100 (R u84 Z2702 84) 100),(R Z6480 u108 108),(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u78 Z293 78),Z4014,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u84 Z1011 84),(R (R Z5434 u32 32) u96 96),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u104 Z2072 104),(R Z5992 u28 28),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z2941 57),(R (R Z6640 u99 99) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z469,Z4777,Z469,Z469⟩,⟨(R u71 Z1169 71),(R Z5570 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2248,(R Z6154 u108 108),Z2248,Z2248⟩,⟨(R u126 Z3207 126),Z6889,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4897 u127 127),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1422 84),(R (R (R Z5648 u32 32) u96 96) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u104 Z2488 104),Z6320,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3469,(R Z7393 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,(R (R Z7829 u99 99) u108 108),(R u1 Z37 1)⟩,⟨(R Z885 u20 20),(R (R Z5345 u32 32) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1888,(R Z5832 u117 117),Z1888,Z1888⟩,⟨(R u126 Z2809 126),(R Z6518 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4371 u32 32) u93 93) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1041,(R Z5480 u127 127),Z1041,Z1041⟩,⟨(R u121 Z2117 121),Z6028,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2960 121),(R Z6694 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z512,(R (R (R Z4813 u32 32) u93 93) u96 96),Z512,Z512⟩,⟨(R u84 Z1220 84),(R (R Z5600 u32 32) u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6196 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3322,(R Z6978 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z687 78),(R (R (R Z5222 u32 32) u93 93) u96 96),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1473 u61 61),(R Z5752 u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 Z2548 121),Z6360,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3522,(R Z7562 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z910,(R Z5381 u127 127),Z910,Z910⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5857 u117 117),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2838,(R Z6558 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4451 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1082,(R (R (R Z5513 u32 32) u93 93) u96 96),Z1082,Z1082⟩,⟨(R (R Z2162 u46 46) u58 58),Z6066,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),(R Z6738 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z540,(R Z4855 u117 117),Z540,Z540⟩,⟨(R u30 Z1293 30),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6236,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3355,Z7193,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5245 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z5776,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2620,Z6398,Z2620,Z2620⟩,⟨Z3610,(R (R Z7614 u99 99) u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3864,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z961,Z5406,Z961,Z961⟩,⟨(R u7 Z1995 7),Z5956,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6594,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4614,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1129,(R Z5548 u93 93),Z1129,Z1129⟩,⟨Z2207,Z6112,Z2207,Z2207⟩,⟨Z3104,(R Z6808 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R Z569 u28 28),Z4874,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1365 u28 28),(R (R Z5632 u32 32) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2434,Z6284,Z2434,Z2434⟩,⟨Z3413,(R Z7254 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z758,(R Z5288 u117 117),Z758,Z758⟩,⟨(R Z1734 u36 36),(R Z5792 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2665 u99 99),(R Z6436 u108 108),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3671,(R (R Z7737 u28 28) u108 108),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R Z7783 u108 108),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z5322,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u36 36),Z5814,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u100 Z2706 100),Z6490,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4197 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1015 84),(R (R Z5438 u32 32) u96 96),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u104 Z2076 104),Z6000,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6648 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z4786 u32 32) u96 96),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u71 Z1175 71),(R Z5575 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2255,Z6166,Z2255,Z2255⟩,⟨(R (R Z3233 u61 61) u64 64),Z6893,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z618,Z4901,Z618,Z618⟩,⟨(R u84 Z1434 84),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u104 Z2500 104),Z6328,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3475,(R Z7451 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,(R Z7839 u108 108),(R u1 Z41 1)⟩,⟨(R u84 Z894 84),(R (R Z5349 u32 32) u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1897,(R Z5836 u127 127),Z1897,Z1897⟩,⟨(R u126 Z2816 126),Z6526,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4405 u93 93) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1049,Z5494,Z1049,Z1049⟩,⟨(R u121 Z2125 121),Z6040,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2964 121),Z6702,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z518,(R (R Z4825 u93 93) u127 127),Z518,Z518⟩,⟨(R Z1232 u96 96),(R (R (R Z5604 u32 32) u96 96) u117 117),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2344,Z6204,Z2344,Z2344⟩,⟨Z3326,Z7038,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z696 78),(R Z5232 u93 93),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1553,(R Z5757 u117 117),Z1553,Z1553⟩,⟨(R (R Z2582 u54 54) u58 58),Z6368,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3547,(R Z7589 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z5388,Z935,Z935⟩,⟨(R u104 Z1951 104),(R Z5861 u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2848,(R Z6566 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4458 u32 32) u96 96),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1103,(R (R (R (R Z5517 u32 32) u93 93) u96 96) u117 117),Z1103,Z1103⟩,⟨(R Z2185 u108 108),(R Z6074 u99 99),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u121 Z3046 121),Z6755,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z545,Z4862,Z545,Z545⟩,⟨Z1316,(R (R Z5620 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2406,Z6250,Z2406,Z2406⟩,⟨Z3373,Z7201,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z725 7),Z5268,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),Z5780,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2629,Z6406,Z2629,Z2629⟩,⟨Z3635,(R Z7627 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3880,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z999 84),(R Z5411 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5964,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u104 Z2910 104),(R Z6602 u99 99),(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4645 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1139 7),(R Z5552 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2215,Z6120,Z2215,Z2215⟩,⟨(R Z3120 u108 108),(R Z6852 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z575,Z4883,Z575,Z575⟩,⟨Z1373,(R (R Z5636 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2449,Z6294,Z2449,Z2449⟩,⟨Z3424,Z7262,Z3424,Z3424⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z5296,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u100 Z1740 100),Z5797,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2671,Z6444,Z2671,Z2671⟩,⟨Z3677,(R (R Z7751 u28 28) u99 99),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,(R (R Z7764 u28 28) u108 108),(R u1 Z5 1)⟩,⟨(R u78 Z795 78),Z5305,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u100 Z1750 100),Z5802,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u100 Z2695 100),(R Z6454 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R Z268 u14 14),Z3885,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1004 84),(R Z5422 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z5976,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u104 Z2920 104),Z6622,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z455,(R Z4706 u127 127),Z455,Z455⟩,⟨(R u7 Z1148 7),(R Z5561 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2238 u108 108),(R Z6132 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3197 126),(R Z6879 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z584,Z4889,Z584,Z584⟩,⟨Z1387,(R (R Z5641 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2454,Z6306,Z2454,Z2454⟩,⟨Z3433,(R Z7277 u99 99),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3757,Z7794,(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R Z5335 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5821,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u100 (R u84 Z2711 84) 100),Z6500,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨(R u7 Z310 7),Z4306,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1020 84),(R Z5460 u117 117),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u57 Z2091 57),(R Z6014 u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2953 121),Z6664,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z484 78),Z4794,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z5582 u93 93) u117 117),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R Z2266 u36 36),Z6176,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u126 Z3304 126),Z6899,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u78 Z626 78),Z5203,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u30 Z1448 30),Z5744,(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨(R u57 Z2516 57),Z6344,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3501,(R Z7484 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3803,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z903 84),Z5370,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1919 u69 69),(R Z5848 u117 117),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2827,(R Z6536 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4438 u32 32) u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5502 u127 127),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2138,Z6052,Z2138,Z2138⟩,⟨Z3018,Z6712,Z3018,Z3018⟩⟩,⟨⟨Z525,(R (R Z4831 u32 32) u96 96),Z525,Z525⟩,⟨(R u121 Z1265 121),(R (R Z5609 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2380 126),(R Z6218 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3335,(R Z7078 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5238 u32 32) u96 96),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1574 u32 32),Z5768,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2608,Z6380,Z2608,Z2608⟩,⟨Z3572,(R Z7595 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R Z5396 u127 127),Z943,Z943⟩,⟨(R u104 Z1963 104),Z5866,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2874 u117 117),(R Z6576 u99 99),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4554,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1118,(R Z5537 u93 93),Z1118,Z1118⟩,⟨Z2191,Z6092,Z2191,Z2191⟩,⟨(R u121 Z3060 121),(R Z6783 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z551,(R Z4867 u127 127),Z551,Z551⟩,⟨(R Z1339 u94 94),(R (R Z5625 u32 32) u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2423,Z6260,Z2423,Z2423⟩,⟨Z3382,(R Z7220 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z742 71),Z5278,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R (R Z5785 u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2652,Z6416,Z2652,Z2652⟩,⟨Z3647,(R Z7639 u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,(R Z7772 u108 108),(R u1 Z13 1)⟩,⟨Z811,(R (R Z5309 u117 117) u127 127),Z811,Z811⟩,⟨Z1755,(R Z5806 u127 127),Z1755,Z1755⟩,⟨(R u84 Z2699 84),(R Z6468 u99 99),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R Z272 u14 14),(R Z3994 u93 93),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u84 Z1008 84),(R (R Z5430 u93 93) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5986,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z2926,(R Z6630 u99 99),Z2926,Z2926⟩⟩,⟨⟨(R Z462 u14 14),Z4774,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u71 Z1163 71),(R Z5566 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2243,(R Z6142 u99 99),Z2243,Z2243⟩,⟨(R u126 Z3202 126),Z6886,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4893 u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1391,(R (R Z5645 u32 32) u96 96),Z1391,Z1391⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6314,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3446,Z7290,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3762,(R Z7822 u99 99),(R (R u65 Z34 65) u69 69)⟩,⟨Z859,(R (R Z5342 u32 32) u96 96),Z859,Z859⟩,⟨Z1879,(R Z5828 u117 117),Z1879,Z1879⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6508 u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4319 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1027,Z5473,Z1027,Z1027⟩,⟨(R u57 Z2099 57),Z6022,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2957 121),Z6672,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,Z4803,Z493,Z493⟩,⟨(R u84 Z1209 84),(R (R Z5586 u93 93) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2310,Z6190,Z2310,Z2310⟩,⟨Z3319,Z6906,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z5209 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u30 Z1455 30),(R (R Z5749 u117 117) u127 127),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u121 Z2541 121),Z6354,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3517,(R Z7518 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z907,Z5377,Z907,Z907⟩,⟨(R (R Z1923 u69 69) u117 117),Z5854,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2833,(R Z6546 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4447 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 Z1078 30),(R (R (R Z5510 u32 32) u93 93) u96 96),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6060,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z6720,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z532,(R (R Z4835 u32 32) u96 96),Z532,Z532⟩,⟨(R u121 Z1277 121),(R (R (R Z5613 u32 32) u96 96) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6226,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3351,(R Z7155 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5242 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5772,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2613,Z6392,Z2613,Z2613⟩,⟨Z3591,Z7603,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3861,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z950 84),(R Z5402 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1990 7),(R (R Z5871 u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,(R Z6588 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z392 1),Z4594,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1126 u94 94),(R Z5545 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2198,Z6102,Z2198,Z2198⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6792,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z559,Z4871,Z559,Z559⟩,⟨(R Z1362 u28 28),(R (R Z5629 u32 32) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2429,Z6272,Z2429,Z2429⟩,⟨Z3388,(R Z7244 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z749 71),Z5285,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z5789,Z1712,Z1712⟩,⟨(R Z2662 u99 99),(R Z6424 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3663,(R Z7701 u108 108),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3735,(R Z7779 u99 99),(R u1 Z17 1)⟩,⟨(R u1 Z825 1),(R (R Z5314 u32 32) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1787 u36 36),(R Z5810 u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2703,Z6484,Z2703,Z2703⟩⟩,⟨⟨(R Z296 u69 69),Z4022,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1012 84),(R (R Z5435 u32 32) u96 96),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5994,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u57 Z2945 57),(R Z6642 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4780 u117 117),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u71 Z1171 71),(R (R Z5571 u93 93) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2249,Z6160,Z2249,Z2249⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6890,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4898 u117 117),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1423,(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),Z1423,Z1423⟩,⟨(R u104 Z2489 104),(R Z6322 u99 99),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3470,(R Z7413 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,(R Z7830 u99 99),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),(R (R Z5346 u32 32) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1893,(R Z5833 u117 117),Z1893,Z1893⟩,⟨(R u126 Z2812 126),(R Z6520 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4386 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1044,Z5483,Z1044,Z1044⟩,⟨(R u121 Z2119 121),Z6030,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),(R Z6696 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z514,(R Z4819 u93 93),Z514,Z514⟩,⟨(R u84 Z1221 84),(R (R Z5601 u32 32) u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2332,Z6198,Z2332,Z2332⟩,⟨Z3323,(R Z6988 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z689 78),(R Z5226 u93 93),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5754,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2556 u117 117),(R Z6362 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3524,(R Z7568 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z87,Z3827,Z87,Z87⟩,⟨Z915,Z5382,Z915,Z915⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5858 u117 117),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2839,(R Z6560 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4453 u32 32) u96 96) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u30 Z1084 30),(R (R (R Z5514 u32 32) u93 93) u96 96),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2171,Z6068,Z2171,Z2171⟩,⟨(R u57 Z3032 57),(R Z6744 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z541,(R Z4858 u127 127),Z541,Z541⟩,⟨Z1296,(R (R Z5617 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2401,Z6240,Z2401,Z2401⟩,⟨Z3357,(R Z7198 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5777,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2623,Z6400,Z2623,Z2623⟩,⟨Z3613,(R Z7615 u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3866,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z969,(R Z5408 u117 117),Z969,Z969⟩,⟨(R u7 Z1996 7),Z5958,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6596,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4618 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1132 7),(R Z5549 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2210,Z6114,Z2210,Z2210⟩,⟨Z3115,Z6818,Z3115,Z3115⟩⟩,⟨⟨(R Z570 u28 28),(R Z4875 u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1366 u28 28),(R (R Z5633 u32 32) u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2438,Z6286,Z2438,Z2438⟩,⟨Z3415,(R Z7255 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z776,Z5290,Z776,Z776⟩,⟨(R Z1735 u36 36),Z5794,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2666,Z6438,Z2666,Z2666⟩,⟨Z3672,(R Z7739 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3752,Z7785,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z5324,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,(R Z5815 u127 127),Z1791,Z1791⟩,⟨(R u84 Z2707 84),Z6492,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4202 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1016 84),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u104 Z2080 104),(R Z6002 u99 99),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u121 Z2949 121),(R Z6650 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4789,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1177,(R (R Z5577 u93 93) u117 117),Z1177,Z1177⟩,⟨Z2258,Z6168,Z2258,Z2258⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6894 u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4903 u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u84 Z1435 84),(R Z5721 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2503 u108 108),(R Z6334 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3489,(R Z7457 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,Z7842,(R u1 Z42 1)⟩,⟨Z895,(R (R Z5350 u32 32) u96 96),Z895,Z895⟩,⟨Z1898,(R Z5837 u127 127),Z1898,Z1898⟩,⟨(R u126 Z2818 126),Z6528,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4418 u93 93) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1050,(R Z5495 u117 117),Z1050,Z1050⟩,⟨(R u121 Z2126 121),Z6042,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6704,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z519,(R (R Z4827 u32 32) u96 96),Z519,Z519⟩,⟨Z1235,(R (R Z5605 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2345,(R Z6206 u99 99),Z2345,Z2345⟩,⟨Z3327,(R Z7043 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5233 u93 93),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1564,Z5758,Z1564,Z1564⟩,⟨(R Z2584 u58 58),Z6370,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3548,(R (R Z7590 u28 28) u99 99),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),(R Z5389 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1954 104),(R Z5862 u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2857,(R Z6568 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4462 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1105,(R (R (R Z5518 u32 32) u93 93) u96 96),Z1105,Z1105⟩,⟨(R Z2186 u108 108),(R Z6076 u99 99),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u121 Z3047 121),(R Z6760 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z546,Z4863,Z546,Z546⟩,⟨Z1322,(R (R (R Z5621 u32 32) u96 96) u117 117),Z1322,Z1322⟩,⟨Z2407,Z6252,Z2407,Z2407⟩,⟨Z3375,Z7203,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z733 71),Z5270,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),Z5781,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,Z6408,Z2632,Z2632⟩,⟨Z3641,(R Z7628 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1000 84),Z5415,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5968,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2911,Z6606,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z428 65),(R Z4646 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1141 7),(R Z5553 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2228,Z6124,Z2228,Z2228⟩,⟨(R Z3121 u108 108),Z6853,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z577,Z4884,Z577,Z577⟩,⟨Z1375,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1375,Z1375⟩,⟨(R Z2450 u127 127),Z6296,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3425,Z7263,Z3425,Z3425⟩⟩,⟨⟨(R Z783 u32 32),Z5298,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1741 100),(R Z5798 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2677,Z6446,Z2677,Z2677⟩,⟨Z3707,(R (R Z7752 u28 28) u99 99),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3718,(R (R Z7765 u28 28) u108 108),(R u1 Z6 1)⟩,⟨(R u78 Z797 78),(R Z5306 u127 127),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u100 Z1752 100),(R Z5803 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u84 Z2696 84),(R Z6456 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R Z269 u14 14),Z3967,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1005 84),(R Z5423 u93 93),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5978,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u104 Z2921 104),Z6624,(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨Z456,(R Z4707 u127 127),Z456,Z456⟩,⟨(R u7 Z1149 7),(R (R Z5562 u93 93) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2239 u99 99) u108 108),Z6134,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R u126 Z3198 126),(R Z6880 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z586,(R Z4890 u117 117),Z586,Z586⟩,⟨Z1388,(R (R (R Z5642 u32 32) u96 96) u127 127),Z1388,Z1388⟩,⟨Z2461,Z6308,Z2461,Z2461⟩,⟨Z3441,(R Z7287 u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,Z7796,(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R Z5337 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u108 108),(R Z5824 u117 117),(R (R u100 (R Z1868 u99 99) 100) u108 108),(R (R u100 (R Z1868 u99 99) 100) u108 108)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6502,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4310 u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u84 Z1021 84),Z5464,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u57 Z2093 57),(R Z6016 u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2954 121),Z6666,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u78 Z485 78),Z4796,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1205 u20 20),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2267 u36 36),Z6180,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R (R Z3315 u96 96) u127 127),Z6900,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R u78 Z629 78),Z5205,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u30 Z1449 30),Z5745,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u57 Z2518 57),Z6348,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3503,(R Z7485 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3805,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z904 84),Z5373,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5850,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2828,(R Z6538 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z334,(R (R Z4442 u32 32) u96 96),Z334,Z334⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z5504 u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨Z2140,Z6054,Z2140,Z2140⟩,⟨(R u57 Z3019 57),Z6713,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z526,(R (R Z4832 u32 32) u96 96),Z526,Z526⟩,⟨(R u121 Z1270 121),(R (R Z5610 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2382 126),(R Z6220 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3337,(R Z7097 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z705,(R (R Z5239 u32 32) u96 96),Z705,Z705⟩,⟨(R Z1577 u32 32),Z5769,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2610,(R Z6386 u108 108),Z2610,Z2610⟩,⟨Z3574,(R Z7596 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨(R u84 Z945 84),Z5397,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u104 Z1966 104),(R Z5867 u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6578,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4562,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1121,(R (R Z5538 u93 93) u117 117),Z1121,Z1121⟩,⟨Z2193,Z6094,Z2193,Z2193⟩,⟨Z3071,Z6784,Z3071,Z3071⟩⟩,⟨⟨Z553,Z4868,Z553,Z553⟩,⟨(R Z1340 u94 94),(R (R Z5626 u32 32) u96 96),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2425,Z6264,Z2425,Z2425⟩,⟨Z3384,(R Z7223 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z745 71),Z5280,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),Z5786,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,Z6418,Z2657,Z2657⟩,⟨Z3649,(R Z7656 u108 108),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3727,Z7773,(R u1 Z14 1)⟩,⟨(R u1 Z814 1),Z5310,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,(R Z5807 u117 117),Z1758,Z1758⟩,⟨(R u100 Z2700 100),Z6472,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z3998 u32 32) u96 96),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1009 84),(R (R Z5432 u32 32) u96 96),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5988,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u57 Z2939 57),(R Z6632 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4775,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u71 Z1165 71),(R (R Z5568 u93 93) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2245,(R Z6144 u99 99),Z2245,Z2245⟩,⟨(R u126 Z3204 126),Z6887,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z595 u108 108),Z4895,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1392,(R (R (R Z5646 u32 32) u96 96) u127 127),Z1392,Z1392⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6316,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3447,(R Z7322 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R (R Z7827 u99 99) u108 108),Z35⟩,⟨Z864,(R (R Z5343 u32 32) u96 96),Z864,Z864⟩,⟨Z1883,Z5829,Z1883,Z1883⟩,⟨(R (R Z2741 u54 54) u61 61),Z6510,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4350,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1032,Z5476,Z1032,Z1032⟩,⟨(R u121 Z2112 121),Z6024,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2958 121),(R Z6690 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z503,Z4804,Z503,Z503⟩,⟨Z1212,(R (R Z5598 u32 32) u96 96),Z1212,Z1212⟩,⟨(R (R Z2316 u46 46) u61 61),Z6192,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3320,(R Z6955 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u78 Z680 78),Z5220,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1458,Z5750,Z1458,Z1458⟩,⟨(R u121 Z2542 121),Z6356,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,(R Z7535 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z908,Z5379,Z908,Z908⟩,⟨Z1924,Z5855,Z1924,Z1924⟩,⟨Z2836,(R Z6548 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4449 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1079,(R (R (R Z5511 u32 32) u93 93) u96 96),Z1079,Z1079⟩,⟨(R Z2160 u58 58),(R Z6062 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3029 57),Z6731,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z535,(R (R Z4836 u32 32) u96 96),Z535,Z535⟩,⟨(R Z1282 u93 93),(R (R Z5614 u32 32) u96 96),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2391 126),Z6228,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3352,(R Z7167 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5243 u32 32) u96 96) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5773 u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2616,Z6394,Z2616,Z2616⟩,⟨Z3608,Z7604,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3862,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z952 84),Z5403,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1992 7),(R Z5872 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2885,Z6590,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z398 1),Z4602,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1127 u94 94),(R Z5546 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2202,Z6104,Z2202,Z2202⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6794,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z561,(R Z4872 u117 117),Z561,Z561⟩,⟨(R Z1363 u28 28),(R (R Z5630 u32 32) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2431,(R Z6280 u108 108),Z2431,Z2431⟩,⟨Z3390,(R Z7248 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z751 71),Z5286,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,Z5790,Z1729,Z1729⟩,⟨(R Z2663 u99 99),Z6428,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3665,Z7704,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R Z7780 u99 99),(R u1 Z18 1)⟩,⟨(R u1 Z827 1),Z5317,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1788 u36 36),(R Z5812 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2704 100),Z6486,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u7 Z302 7),Z4042,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1013 84),(R (R Z5436 u32 32) u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5996,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u57 Z2946 57),(R Z6644 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z473 78),Z4782,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u71 Z1172 71),(R Z5572 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2252,Z6162,Z2252,Z2252⟩,⟨Z3231,(R Z6891 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z599,(R Z4899 u117 117),Z599,Z599⟩,⟨(R u84 Z1428 84),(R (R Z5650 u32 32) u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2490,(R Z6324 u99 99),Z2490,Z2490⟩,⟨Z3471,(R Z7444 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R Z7831 u99 99),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),(R (R Z5347 u32 32) u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1894,(R (R Z5834 u117 117) u127 127),Z1894,Z1894⟩,⟨(R u126 Z2813 126),Z6522,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4390 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1046,(R Z5487 u127 127),Z1046,Z1046⟩,⟨(R u121 Z2121 121),Z6032,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2962 121),(R Z6698 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z515,(R Z4820 u93 93),Z515,Z515⟩,⟨Z1224,(R (R Z5602 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2336,Z6200,Z2336,Z2336⟩,⟨Z3324,Z7008,Z3324,Z3324⟩⟩,⟨⟨(R u78 Z691 78),(R Z5227 u93 93),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5755,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2576,(R Z6364 u28 28),Z2576,Z2576⟩,⟨Z3545,(R Z7578 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z88,Z3828,Z88,Z88⟩,⟨Z917,Z5383,Z917,Z917⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5859 u117 117) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2840,(R Z6562 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4455 u32 32) u96 96) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u30 Z1087 30),(R (R (R Z5515 u32 32) u93 93) u96 96),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2180,Z6070,Z2180,Z2180⟩,⟨(R u57 Z3033 57),Z6749,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z543,Z4859,Z543,Z543⟩,⟨(R u30 Z1305 30),(R (R Z5618 u32 32) u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2402,Z6244,Z2402,Z2402⟩,⟨Z3359,Z7199,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z722 7),Z5266,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5778 u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2625,Z6402,Z2625,Z2625⟩,⟨Z3632,Z7621,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3868,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z997 84),Z5409,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1997 7),Z5960,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z6598,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4630,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),(R (R Z5550 u93 93) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2212,Z6116,Z2212,Z2212⟩,⟨(R Z3118 u108 108),(R Z6839 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z573,Z4876,Z573,Z573⟩,⟨Z1370,(R (R (R Z5634 u32 32) u96 96) u117 117),Z1370,Z1370⟩,⟨Z2440,Z6288,Z2440,Z2440⟩,⟨Z3420,(R Z7258 u99 99),Z3420,Z3420⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z5291 u127 127),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R Z1736 u36 36),(R Z5795 u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2667,Z6440,Z2667,Z2667⟩,⟨Z3674,(R Z7740 u28 28),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R Z7791 u108 108),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5327 u32 32) u93 93) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5816 u127 127),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u100 (R u84 Z2708 84) 100),(R Z6494 u28 28),(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4262 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1017 84),(R (R Z5440 u32 32) u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2083,(R Z6004 u99 99),Z2083,Z2083⟩,⟨(R u121 Z2950 121),(R Z6652 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u78 Z479 78),Z4790,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1182,(R Z5578 u93 93),Z1182,Z1182⟩,⟨Z2261,Z6170,Z2261,Z2261⟩,⟨(R (R Z3235 u61 61) u64 64),Z6895,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z5195 u32 32) u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1436,Z5723,Z1436,Z1436⟩,⟨Z2507,(R Z6336 u108 108),Z2507,Z2507⟩,⟨Z3491,Z7458,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R Z7849 u108 108),(R u1 Z43 1)⟩,⟨Z897,(R (R (R Z5351 u32 32) u96 96) u127 127),Z897,Z897⟩,⟨Z1899,Z5841,Z1899,Z1899⟩,⟨(R Z2821 u117 117),Z6530,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4429 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1070 u69 69) u93 93),Z5496,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u121 Z2128 121),Z6044,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6706,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z520,(R (R Z4828 u32 32) u96 96),Z520,Z520⟩,⟨(R u57 Z1239 57),(R (R Z5606 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2346,(R Z6208 u99 99),Z2346,Z2346⟩,⟨Z3328,(R Z7049 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5234 u93 93) u127 127),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1566,Z5759,Z1566,Z1566⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6374 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3550,(R Z7591 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),Z5390,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1957,(R Z5863 u117 117),Z1957,Z1957⟩,⟨Z2858,Z6570,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4466 u32 32) u96 96) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1108,(R (R (R Z5519 u32 32) u93 93) u96 96),Z1108,Z1108⟩,⟨Z2187,Z6078,Z2187,Z2187⟩,⟨(R u121 Z3048 121),Z6761,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z547,(R Z4864 u117 117),Z547,Z547⟩,⟨Z1328,(R (R Z5622 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2413,(R Z6254 u28 28),Z2413,Z2413⟩,⟨Z3376,Z7204,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z736 71),Z5275,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R Z5782 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2634,(R Z6410 u28 28),Z2634,Z2634⟩,⟨Z3642,(R Z7629 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3882,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5416 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2018 71),Z5970,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u104 Z2912 104),(R Z6614 u108 108),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z436,Z4666,Z436,Z436⟩,⟨(R u7 Z1143 7),(R Z5557 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2234,Z6126,Z2234,Z2234⟩,⟨(R Z3123 u108 108),Z6855,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z578,Z4886,Z578,Z578⟩,⟨Z1379,(R (R Z5638 u32 32) u96 96),Z1379,Z1379⟩,⟨(R Z2451 u127 127),Z6298,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3427,(R (R Z7274 u99 99) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z785 78),Z5301,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1743,Z5799,Z1743,Z1743⟩,⟨(R (R Z2689 u20 20) u36 36),Z6448,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3708,(R (R Z7753 u28 28) u99 99),Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42802 ok42802)
