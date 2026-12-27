import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s20861 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 918828888695078956) (lf 286725) (lf 286725)) (node (lf 171531867521064) (lf 5903588682303826657288) (lf 171531867521064) (lf 171531867521064)) (lf 1117024664621465768) (lf 1116987274648551468)) (node (node (lf 1433745) (lf 131948912345146) (lf 1433745) (lf 1433745)) (node (lf 48933703852101) (lf 693631310173995020) (lf 48933703852101) (lf 48933703852101)) (lf 1007675) (lf 1117009265149542484)) (node (node (lf 10478020867438799962132) (lf 1035944469373550664) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 62128917192777) (lf 7231844335302459260950) (lf 62128917192777) (lf 62128917192777)) (lf 3162439) (lf 9150449837458353291292)) (node (node (lf 90068884478223274941366282) (lf 8634112170965712289876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1558312547386998810) (lf 1044953874094030918) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3539315) (lf 981877083783888936))) (node (node (node (lf 1409392645) (lf 9150620983040286703660) (lf 1409392645) (lf 1409392645)) (node (lf 12953460897) (lf 7305586267904576503816) (lf 12953460897) (lf 12953460897)) (lf 15906726061) (lf 136348502523962)) (node (node (lf 5436219409) (lf 7822338327135587500096) (lf 5436219409) (lf 5436219409)) (node (lf 129206509461699) (lf 7231799293808627335180) (lf 129206509461699) (lf 129206509461699)) (lf 3195149) (lf 1035951068658057312)) (node (node (lf 53330676293661) (lf 1117012562409111624) (lf 53330676293661) (lf 53330676293661)) (node (lf 6107603027) (lf 7969714100451206758426) (lf 6107603027) (lf 6107603027)) (lf 3244369) (lf 9150503880653881835548)) (node (node (lf 130304007577741) (lf 9150666042126304673878) (lf 130304007577741) (lf 130304007577741)) (lf 15101288663) (lf 3539325) (lf 8855392010868080934952))) (node (node (node (lf 79791760605864921497911300) (lf 119852807815226) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 55531042086981) (lf 7305658325498614562824) (lf 55531042086981) (lf 55531042086981)) (lf 132507057856721) (lf 116553870278667)) (node (node (lf 1243008891726479364) (lf 8634040102376557953088) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 130306155323595) (lf 7674638245168773726220) (lf 130306155323595) (lf 130306155323595)) (lf 3211553) (lf 1117021359777448042)) (node (node (lf 1384581) (lf 8265096220299510841420) (lf 1384581) (lf 1384581)) (node (lf 47834326425623) (lf 7305703377987562766374) (lf 47834326425623) (lf 47834326425623)) (lf 3408225) (lf 774711499716657192)) (node (node (lf 1450033) (lf 1080992560946430052) (lf 1450033) (lf 1450033)) (lf 15101305041) (lf 1053928084040663068) (lf 8855491090059883266088))) (node (node (node (lf 42334217805837) (lf 116554944118842) (lf 42334217805837) (lf 42334217805837)) (node (lf 98531217785703672605851654) (lf 7453367386077380771848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 991349) (lf 136348770959432)) (node (node (lf 32437539397651) (lf 8855491103254022799424) (lf 32437539397651) (lf 32437539397651)) (node (lf 7449747535) (lf 747682203089190932) (lf 7449747535) (lf 7449747535)) (lf 3424567) (lf 8855211860285916020764)) (node (node (lf 11342766217) (lf 9150666036628746534988) (lf 11342766217) (lf 11342766217)) (node (lf 66526963769429) (lf 7674737340853250474026) (lf 66526963769429) (lf 66526963769429)) (lf 3457387) (lf 1080956277062320168)) (node (node (lf 132504104607917) (lf 792724802137096230) (lf 132504104607917) (lf 132504104607917)) (lf 13208400242012121219110) (lf 1053934681110429736) (lf 7822284272944942678060)))) (node (node (node (node (lf 548899) (lf 954857685714108460) (lf 548899) (lf 548899)) (node (lf 11585104750433446215706) (lf 7305541231908302716936) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 58830516477995) (lf 9060286522)) (node (node (lf 1433735) (lf 1117021358502264890) (lf 1433735) (lf 1433735)) (node (lf 12101460473106039095364) (lf 792710503452540940) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 3187075) (lf 1035945571099918422)) (node (node (lf 990879889489084556) (lf 981902372551442504) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 101553901350691461298454544) (lf 7305703369191469744150) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3342663) (lf 981870486714122268)) (node (node (lf 128654538793098) (lf 8265123247394833252438) (lf 128654538793098) (lf 128654538793098)) (node (lf 120960977551514) (lf 127557308366928) (lf 120960977551514) (lf 120960977551514)) (lf 3424633) (lf 1053934678895558696))) (node (node (node (lf 1155205) (lf 918839882200645690) (lf 1155205) (lf 1155205)) (node (lf 5033730115) (lf 5903651732698609958920) (lf 5033730115) (lf 5033730115)) (lf 1080994218401956012) (lf 963875882433953856)) (node (node (lf 14026940557) (lf 9150503900445091135552) (lf 14026940557) (lf 14026940557)) (node (lf 8634058124478226456714) (lf 6272586616372495335436) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3244303) (lf 1117015862219309152)) (node (node (lf 10805813393) (lf 1080987063388209224) (lf 10805813393) (lf 10805813393)) (node (lf 46734814781461) (lf 1044942876024799258) (lf 46734814781461) (lf 46734814781461)) (lf 3473749) (lf 8855392004271011168284)) (node (node (lf 3288719403) (lf 9150621008329054142554) (lf 3288719403) (lf 3288719403)) (lf 1843407) (lf 756690508633669660) (lf 8855401018067335692328))) (node (node (node (lf 756683911430455428) (lf 128649974579258) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 117111747289283) (lf 747672312316477448) (lf 117111747289283) (lf 117111747289283)) (lf 132506990543024) (lf 119856096297032)) (node (node (lf 14362534022) (lf 8855419045659984740416) (lf 14362534022) (lf 14362534022)) (node (lf 121510062301325) (lf 1044942875085275148) (lf 121510062301325) (lf 121510062301325)) (lf 3227943) (lf 7822176177757792567324)) (node (node (lf 88859811084653856798556166) (lf 8855392030659290234956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564384919) (lf 7453367402570055188518) (lf 14564384919) (lf 14564384919)) (lf 3514795) (lf 8264916056523206393896)) (node (node (lf 62126769446953) (lf 9150666050922397696102) (lf 62126769446953) (lf 62126769446953)) (lf 123709890961569) (lf 92368036905000) (lf 94562832302124))) (node (node (node (lf 112710479126669) (lf 981902372551442490) (lf 112710479126669) (lf 112710479126669)) (node (lf 127008023044291) (lf 882780301137838088) (lf 127008023044291) (lf 127008023044291)) (lf 8121147479) (lf 112159246549068)) (node (node (lf 10470252682) (lf 963882476215304264) (lf 10470252682) (lf 10470252682)) (node (lf 14027448523) (lf 882793492458504212) (lf 14027448523) (lf 14027448523)) (lf 3309881) (lf 954848888547131420)) (node (node (lf 128104447402121) (lf 8855401042256591503444) (lf 128104447402121) (lf 128104447402121)) (node (lf 136903762043093) (lf 7674728336952530599984) (lf 136903762043093) (lf 136903762043093)) (lf 3309935) (lf 7822284270745919422504)) (node (node (lf 132503030800529) (lf 936842188833816618) (lf 132503030800529) (lf 132503030800529)) (lf 15571148966) (lf 1116985075625295912) (lf 8633941012189639344172)))) (node (node (node (node (lf 1597573) (lf 963864884968865836) (lf 1597573) (lf 1597573)) (node (lf 4362575917) (lf 720650709317615624) (lf 4362575917) (lf 4362575917)) (lf 130307900137643) (lf 112159514787898)) (node (node (lf 1187857) (lf 963875879145504832) (lf 1187857) (lf 1187857)) (node (lf 99739700883462732043010058) (lf 936825693675880460) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3416479) (lf 1008926172627337306)) (node (node (lf 2214846487) (lf 1053959967663112264) (lf 2214846487) (lf 2214846487)) (node (lf 132506252353681) (lf 7674737329858134196246) (lf 132506252353681) (lf 132506252353681)) (lf 3244363) (lf 1053928081825792028)) (node (node (lf 1351112876781576234) (lf 8634085150467459645526) (lf 1351112876781576234) (lf 1351112876781576234)) (lf 14832853149) (lf 3187075) (lf 8265060171711282511912))) (node (node (node (lf 188423) (lf 1008911876090232890) (lf 188423) (lf 188423)) (node (lf 13624729795) (lf 7674539163777948139528) (lf 13624729795) (lf 13624729795)) (lf 13503521126143666798638) (lf 1053947875249963072)) (node (node (lf 11879587985) (lf 954868680830386240) (lf 11879587985) (lf 11879587985)) (node (lf 44535388921869) (lf 7674539165976971395084) (lf 44535388921869) (lf 44535388921869)) (lf 3227925) (lf 136347495727111)) (node (node (lf 123705863938193) (lf 131948912345160) (lf 123705863938193) (lf 123705863938193)) (node (lf 12544308436063486509076) (lf 1044949473094664218) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3490135) (lf 8855419025868775440412)) (node (node (lf 7449468971) (lf 1053965465221365856) (lf 7449468971) (lf 7449468971)) (lf 1761487) (lf 85771235688476) (lf 1008898682219397160))) (node (node (node (lf 352267) (lf 963882476215304250) (lf 352267) (lf 352267)) (node (lf 112163408068740) (lf 7231916385199915925512) (lf 112163408068740) (lf 112163408068740)) (lf 958547) (lf 123154631229512)) (node (node (lf 14563942537) (lf 8634085138372831739968) (lf 14563942537) (lf 14563942537)) (node (lf 8117504253868195217548) (lf 7969930265536739541004) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3162411) (lf 774704901707366428)) (node (node (lf 1035923583082487942) (lf 1008918473428697164) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1777753) (lf 1044949473899970598) (lf 1777753) (lf 1777753)) (lf 3457381) (lf 92363809046568)) (node (node (lf 91882494649641645491159056) (lf 936823497136144392) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 6913040483) (lf 92368305455144) (lf 1008900880973905964))) (node (node (node (lf 6346382602072256233604) (lf 1008926169741606970) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1035945575865442438) (lf 891787500392595464) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 974935) (lf 963886877818667092)) (node (node (lf 18143888236565) (lf 1035940071326974024) (lf 18143888236565) (lf 18143888236565)) (node (lf 1695947) (lf 891820483057057812) (lf 1695947) (lf 1695947)) (lf 3506491) (lf 1035913683047759900)) (node (node (lf 128104984289417) (lf 1008922871475208276) (lf 128104984289417) (lf 128104984289417)) (node (lf 16711885015) (lf 7674737355146901635140) (lf 16711885015) (lf 16711885015)) (lf 3457393) (lf 864783494143279144)) (node (node (lf 8855234388183685070992) (lf 127556503167044) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 136905372803303) (lf 94567328710700) (lf 963864884029227052)))) (node (node (node (node (lf 1089541) (lf 8486511174787770613804) (lf 1089541) (lf 1089541)) (node (lf 1573038) (lf 5903633718300100444168) (lf 1573038) (lf 1573038)) (lf 129758144315562) (lf 123154631229498)) (node (node (lf 3288473609) (lf 1035933474257174592) (lf 3288473609) (lf 3288473609)) (node (lf 129206509478091) (lf 5682272791614206427148) (lf 129206509478091) (lf 129206509478091)) (lf 3178761) (lf 1117012563415990362)) (node (node (lf 35736342749213) (lf 119853479051336) (lf 35736342749213) (lf 35736342749213)) (node (lf 8855446076609906966672) (lf 6125039693076896153626) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3490125) (lf 8265060165114212745244)) (node (node (lf 11879686315) (lf 1080981565830103126) (lf 11879686315) (lf 11879686315)) (lf 14832804045) (lf 3416479) (lf 9150503887250951602216))) (node (node (node (lf 1237127) (lf 1116998268757737530) (lf 1237127) (lf 1237127)) (node (lf 55531042021443) (lf 7674566185375712411656) (lf 55531042021443) (lf 55531042021443)) (lf 62129856716849) (lf 112155286896651)) (node (node (lf 1812111379) (lf 9150539929242110165056) (lf 1812111379) (lf 1812111379)) (node (lf 1495237412451287052) (lf 7674566187574735667212) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3375389) (lf 1053968765702455398)) (node (node (lf 123708011454609) (lf 1117019159478976584) (lf 123708011454609) (lf 123708011454609)) (node (lf 14765695172) (lf 7674737335355692335136) (lf 14765695172) (lf 14765695172)) (lf 3473755) (lf 1116978477548732444)) (node (node (lf 1450159) (lf 9150621011627589025888) (lf 1450159) (lf 1450159)) (lf 193520556769360) (lf 981870490002604060) (lf 1035920280117870632))) (node (node (node (lf 1400971) (lf 1117004865827602490) (lf 1400971) (lf 1400971)) (node (lf 1630279) (lf 7969786148149640167432) (lf 1630279) (lf 1630279)) (lf 1007715) (lf 128651921014856)) (node (node (lf 14496743560) (lf 1053947873035321408) (lf 14496743560) (lf 14496743560)) (node (lf 8707854109071898083468) (lf 720658405899026452) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3178801) (lf 7822194192156302082076)) (node (node (lf 26940786663433) (lf 1080976068271964236) (lf 26940786663433) (lf 26940786663433)) (node (lf 53332287348809) (lf 7969786166841337839658) (lf 53332287348809) (lf 53332287348809)) (lf 3408231) (lf 1008898681950650408)) (node (node (lf 132503030849705) (lf 792721503602212896) (lf 132503030849705) (lf 132503030849705)) (lf 195720855199842) (lf 1008898684568207400) (lf 1080958476085575724))) (node (node (node (lf 7527046286980775231620) (lf 1117012562409111610) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 40136939708425) (lf 936823496666382344) (lf 40136939708425) (lf 40136939708425)) (lf 2040040) (lf 116557561495636)) (node (node (lf 33537051025429) (lf 963886874261880904) (lf 33537051025429) (lf 33537051025429)) (node (lf 53331750395977) (lf 127557308121108) (lf 53331750395977) (lf 53331750395977)) (lf 3408193) (lf 864776895194464284)) (node (node (lf 32438613270563) (lf 9150593983432754987092) (lf 32438613270563) (lf 32438613270563)) (node (lf 1117015867454570708) (lf 1044949475913236548) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3391859) (lf 9150449844055423057960)) (node (node (lf 170432221462550) (lf 127557845344344) (lf 170432221462550) (lf 170432221462550)) (lf 136355549880550) (lf 981879286095626284) (lf 1035922479140896812))))) (node (node (node (node (node (lf 548869) (lf 8633995055385167888428) (lf 548869) (lf 548869)) (node (lf 33539064422427) (lf 6124949611188743929864) (lf 33539064422427) (lf 33539064422427)) (lf 136355549880488) (lf 1116987274916986924)) (node (node (lf 1695889) (lf 136347495727162) (lf 1695889) (lf 1695889)) (node (lf 44535120437257) (lf 720652908340871180) (lf 44535120437257) (lf 44535120437257)) (lf 208915397509180) (lf 1008923973335646294)) (node (node (lf 10478020867438799962124) (lf 1053958868151468104) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 62128917192721) (lf 7305631311597431685142) (lf 62128917192721) (lf 62128917192721)) (lf 3211591) (lf 918820090991411228)) (node (node (lf 90068884532267569981440010) (lf 9150621005030519259220) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12765696388194831515674) (lf 127556637278278) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3252619) (lf 1008898681950765096))) (node (node (node (lf 9463472261) (lf 9150638997438796218412) (lf 9463472261) (lf 9463472261)) (node (lf 12953452704) (lf 7453160220494521352200) (lf 12953452704) (lf 12953452704)) (lf 16175177933) (lf 136348770959418)) (node (node (lf 9731940489) (lf 8265060184905422045248) (lf 9731940489) (lf 9731940489)) (node (lf 129207314768067) (lf 7305586270103599759372) (lf 129207314768067) (lf 129207314768067)) (lf 3244301) (lf 1053965467436007520)) (node (node (lf 10625612834976808796176) (lf 123152013983816) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6107619411) (lf 1044923084815204378) (lf 6107619411) (lf 6107619411)) (lf 3375445) (lf 7896161312436369653788)) (node (node (lf 15906218125) (lf 9150593986731289870426) (lf 15906218125) (lf 15906218125)) (lf 15101288655) (lf 3383707) (lf 9150539916047970631720))) (node (node (node (lf 9740205152083120300038) (lf 123151745351738) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 55530505150469) (lf 7453232278088559411208) (lf 55530505150469) (lf 55530505150469)) (lf 132506789224625) (lf 116557561364552)) (node (node (lf 1237015) (lf 8855401031261475225664) (lf 1237015) (lf 1237015)) (node (lf 121509793849485) (lf 7453367388276404027404) (lf 121509793849485) (lf 121509793849485)) (lf 3244321) (lf 1117024658043895920)) (node (node (lf 1417349) (lf 954875277900152908) (lf 1417349) (lf 1417349)) (node (lf 12618104419557713788998) (lf 7674638259462424887334) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3440993) (lf 7527046293573482151976)) (node (node (lf 35737416605737) (lf 1117021358502264932) (lf 35737416605737) (lf 35737416605737)) (lf 15101272273) (lf 1080949681536499740) (lf 9150638995239772962856))) (node (node (node (lf 80999653353768227677749252) (lf 1053958868151468090) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 98531217821735768226848774) (lf 7674728314962298044424) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 958565) (lf 954875280517398604)) (node (node (lf 50031738724379) (lf 9150639008433912496192) (lf 50031738724379) (lf 50031738724379)) (node (lf 5302214727) (lf 882790193923571732) (lf 5302214727) (lf 5302214727)) (lf 3178809) (lf 9150359765465805717532)) (node (node (lf 15637749927) (lf 8043744303011894837332) (lf 15637749927) (lf 15637749927)) (node (lf 66526426865737) (lf 1044949474168406058) (lf 66526426865737) (lf 66526426865737)) (lf 3162479) (lf 1116985074618155048)) (node (node (lf 132503030833297) (lf 127554489851942) (lf 132503030833297) (lf 132503030833297)) (lf 13208400238163494748198) (lf 1080956278606266408) (lf 8265006130714777223212)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8634031084182186917932) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362575931) (lf 7453115184498247565320) (lf 4362575931) (lf 4362575931)) (lf 13355992209000575549514) (lf 4832313355)) (node (node (lf 1695879) (lf 1117024657037197370) (lf 1695879) (lf 1695879)) (node (lf 12101460473106039078920) (lf 882782497342128140) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 3195139) (lf 1080981567373705302)) (node (node (lf 120956816408716) (lf 1008923970718318664) (lf 120956816408716) (lf 120956816408716)) (node (lf 132506252353743) (lf 7674638250666331865110) (lf 132506252353743) (lf 132506252353743)) (lf 3408201) (lf 1008892084880998428)) (node (node (lf 1417261) (lf 8855419057754612645974) (lf 1417261) (lf 1417261)) (node (lf 15101305051) (lf 127557845237848) (lf 15101305051) (lf 15101305051)) (lf 3449251) (lf 1080956277062434856))) (node (node (node (lf 13221601413) (lf 954868679756480570) (lf 13221601413) (lf 13221601413)) (node (lf 5033746499) (lf 6125012661583527231496) (lf 5033746499) (lf 5033746499)) (lf 62129856929895) (lf 1008911878707740736)) (node (node (lf 10805715081) (lf 7896161332227578953792) (lf 10805715081) (lf 10805715081)) (node (lf 8634058124478159274122) (lf 7231817308207136849932) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3260687) (lf 128651921014884)) (node (node (lf 12953329821) (lf 1117015860944044104) (lf 12953329821) (lf 12953329821)) (node (lf 48933972254741) (lf 1044943975536443418) (lf 48933972254741) (lf 48933972254741)) (lf 3490133) (lf 9150539909450900865052)) (node (node (lf 3288719399) (lf 9150639022727563657306) (lf 3288719399) (lf 3288719399)) (lf 14698602703) (lf 774704907143184412) (lf 9150548923247225389096))) (node (node (node (lf 1138699) (lf 131948912115770) (lf 1138699) (lf 1138699)) (node (lf 117111747289221) (lf 6494019600652427411464) (lf 117111747289221) (lf 117111747289221)) (lf 132506722107568) (lf 123151745351687)) (node (node (lf 10805764233) (lf 9150566950839874437184) (lf 10805764233) (lf 10805764233)) (node (lf 121509793800333) (lf 7674737324360576057356) (lf 121509793800333) (lf 121509793800333)) (lf 3260711) (lf 756690506016423964)) (node (node (lf 127005338443943) (lf 9150539935839179931724) (lf 127005338443943) (lf 127005338443943)) (node (lf 119311441649815) (lf 7674728331454972461094) (lf 119311441649815) (lf 119311441649815)) (lf 3375461) (lf 774711501595705384)) (node (node (lf 62126769446929) (lf 9150666053121420951658) (lf 62126769446929) (lf 62126769446929)) (lf 123709890896033) (lf 92368305340456) (lf 918828887084318764))) (node (node (node (lf 112711552868493) (lf 1008923970718318650) (lf 112711552868493) (lf 112711552868493)) (node (lf 963883583311200390) (lf 7674737322161552801800) (lf 963883583311200390) (lf 963883583311200390)) (lf 991351) (lf 1053954472319729740)) (node (node (lf 119857237680266) (lf 981896874993221704) (lf 119857237680266) (lf 119857237680266)) (node (lf 14027448519) (lf 891800691847462932) (lf 14027448519) (lf 14027448519)) (lf 3359035) (lf 981870486714007580)) (node (node (lf 11879653513) (lf 9150548947436481200212) (lf 11879653513) (lf 11879653513)) (node (lf 14564384981) (lf 7674737344151785357360) (lf 14564384981) (lf 14564384981)) (lf 3342703) (lf 7896071247040891846696)) (node (node (lf 132504104607889) (lf 882802292242808880) (lf 132504104607889) (lf 132504104607889)) (lf 127558852591782) (lf 1116985075893731368) (lf 9150449846254446313516)))) (node (node (node (node (lf 1597575) (lf 8634040091381441675308) (lf 1597575) (lf 1597575)) (node (lf 4362575901) (lf 882780298318872584) (lf 4362575901) (lf 4362575901)) (lf 15839617226) (lf 116557561364538)) (node (node (lf 1140957193) (lf 981890277923422272) (lf 1140957193) (lf 1140957193)) (node (lf 99740291179273090748661770) (lf 972854491231715340) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3482023) (lf 119856096378970)) (node (node (lf 2080595991) (lf 1080981565829988424) (lf 2080595991) (lf 2080595991)) (node (lf 1080987069898670284) (lf 936831193247776790) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3293515) (lf 1080949679992668188)) (node (node (lf 11068316686594672508940) (lf 8855446079352376918102) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 15101305045) (lf 3219847) (lf 918826689671823400))) (node (node (node (lf 319495) (lf 105559827677242) (lf 319495) (lf 319495)) (node (lf 111063963566275) (lf 693629116787933192) (lf 111063963566275) (lf 111063963566275)) (lf 13503521126143398363182) (lf 1080969472745799744)) (node (node (lf 14027071633) (lf 8486457142587358347328) (lf 14027071633) (lf 14027071633)) (node (lf 42336231399437) (lf 1044919785340747788) (lf 42336231399437) (lf 42336231399437)) (lf 3277077) (lf 136348502524004)) (node (node (lf 123708011454621) (lf 136347495727176) (lf 123708011454621) (lf 123708011454621)) (node (lf 121510599237829) (lf 7231871362397781671968) (lf 121510599237829) (lf 121510599237829)) (lf 3359067) (lf 9150566931048665137180)) (node (node (lf 7449468967) (lf 1080987063388242016) (lf 7449468967) (lf 7449468967)) (lf 123159933796558) (lf 918820095219302428) (lf 8634085125178692206632))) (node (node (node (lf 614411) (lf 981896874993221690) (lf 614411) (lf 614411)) (node (lf 116561454579844) (lf 7305703361494888349704) (lf 116561454579844) (lf 116561454579844)) (lf 1007735) (lf 9060515912)) (node (node (lf 10738647176) (lf 8855446067257749012544) (lf 10738647176) (lf 10738647176)) (node (lf 8707800064226900869260) (lf 1044949472155140108) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3195179) (lf 7084324429206577840156)) (node (node (lf 126455515504774) (lf 9150593979034708475980) (lf 126455515504774) (lf 126455515504774)) (node (lf 53332287348821) (lf 936839989340799014) (lf 53332287348821) (lf 53332287348821)) (lf 3506533) (lf 918826688061063208)) (node (node (lf 106114751783085) (lf 972854493581082636) (lf 106114751783085) (lf 106114751783085)) (lf 7181475939) (lf 954855489039663144) (lf 94564711350316))) (node (node (node (lf 7526974222789667537028) (lf 119853479051322) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8486466157489704943750) (lf 7674755336560062316552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2039929) (lf 981901276328181844)) (node (node (lf 18143888236557) (lf 1053954470104891464) (lf 18143888236557) (lf 18143888236557)) (node (lf 1695943) (lf 936856480001851412) (lf 1695943) (lf 1695943)) (lf 3522875) (lf 1053928081825677340)) (node (node (lf 1044931881915957384) (lf 8486511196778003169364) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15101272277) (lf 7969885260326791331908) (lf 15101272277) (lf 15101272277)) (lf 3482023) (lf 8486367057400671240232)) (node (node (lf 8855301943827497320592) (lf 127556637335622) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 132506789404841) (lf 918828891312324652) (lf 981879282807144492)))) (node (node (node (node (lf 872488965) (lf 8855446056262632734764) (lf 872488965) (lf 872488965)) (node (lf 1581121) (lf 6272568599774962565128) (lf 1581121) (lf 1581121)) (lf 15772237994) (lf 9060515898)) (node (node (lf 5435957257) (lf 1053947873035092032) (lf 5435957257) (lf 5435957257)) (node (lf 120410282221763) (lf 5903633720499123699724) (lf 120410282221763) (lf 120410282221763)) (lf 3227913) (lf 1117012563684425818)) (node (node (lf 53328528793629) (lf 1035947767908483144) (lf 53328528793629) (lf 53328528793629)) (node (lf 1080987069898670224) (lf 7231844337501482516506) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3539277) (lf 918820092602056732)) (node (node (lf 11611234445) (lf 1117010363385938006) (lf 11611234445) (lf 11611234445)) (lf 14832803997) (lf 3441021) (lf 7896161319033439420456))) (node (node (node (lf 1368199) (lf 112155286896698) (lf 1368199) (lf 1368199)) (node (lf 46734412161093) (lf 6272640657369000624136) (lf 46734412161093) (lf 46734412161093)) (lf 202317723713616) (lf 112159514787912)) (node (node (lf 1812127763) (lf 8043744292016778559552) (lf 1812127763) (lf 1812127763)) (node (lf 1495239061920055308) (lf 7231871351402665394188) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3490077) (lf 1080990363466727526)) (node (node (lf 1008911880453062800) (lf 1080992560946430024) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 120960776315076) (lf 7231889380094826070054) (lf 120960776315076) (lf 120960776315076)) (lf 3490139) (lf 9150620974244193681436)) (node (node (lf 11745452199) (lf 9150639026026098540640) (lf 11745452199) (lf 11745452199)) (lf 193520556769312) (lf 1008892087498440732) (lf 1080956277062664232))) (node (node (node (lf 1663115) (lf 963886874261880890) (lf 1663115) (lf 1663115)) (node (lf 47834058006599) (lf 1044931879700398088) (lf 47834058006599) (lf 47834058006599)) (lf 1007699) (lf 128652189450312)) (node (node (lf 14496825480) (lf 1080969471202197568) (lf 14496825480) (lf 14496825480)) (node (lf 1695823) (lf 765694402843820052) (lf 1695823) (lf 1695823)) (lf 3211569) (lf 774704904525938716)) (node (node (lf 2751782921) (lf 1117004865827799116) (lf 2751782921) (lf 2751782921)) (node (lf 66526963769431) (lf 7674728333653995716650) (lf 66526963769431) (lf 66526963769431)) (lf 3457383) (lf 92365688094760)) (node (node (lf 132504104607919) (lf 936836691678330912) (lf 132504104607919) (lf 132504104607919)) (lf 195720855199812) (lf 92368037249064) (lf 1116987273641410604))) (node (node (node (lf 81605370723245044590002182) (lf 123152013983802) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 48933703852103) (lf 1044953869933281288) (lf 48933703852103) (lf 48933703852103)) (lf 2040024) (lf 1053958870366240852)) (node (node (lf 18143888187405) (lf 981901273039798344) (lf 18143888187405) (lf 18143888187405)) (node (lf 62127843418185) (lf 127557845057556) (lf 62127843418185) (lf 62127843418185)) (lf 3522881) (lf 7822284264148849655836)) (node (node (lf 58827831877675) (lf 1053958868151599188) (lf 58827831877675) (lf 58827831877675)) (node (lf 1794139) (lf 1044953873959813188) (lf 1794139) (lf 1794139)) (lf 3424627) (lf 918826688061177896)) (node (node (lf 532521) (lf 630578715964833800) (lf 532521) (lf 532521)) (lf 1117024664621465768) (lf 1008900883859898412) (lf 1053936877918814252))))) (node (node (node (node (node (lf 155659) (lf 9150503889449974857772) (lf 155659) (lf 155659)) (node (lf 1414197357230645290) (lf 6493884492663606050824) (lf 1414197357230645290) (lf 1414197357230645290)) (lf 1925227) (lf 105562444922938)) (node (node (lf 1433739) (lf 1117019159478976570) (lf 1433739) (lf 1433739)) (node (lf 48933166948361) (lf 747674506507747340) (lf 48933166948361) (lf 48933166948361)) (lf 1941725) (lf 1008923973604081750)) (node (node (lf 87971467575436) (lf 1080980466318344264) (lf 87971467575436) (lf 87971467575436)) (node (lf 101553310987325458780586000) (lf 1044926383081701398) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227975) (lf 954848888547246108)) (node (node (lf 95669055742090) (lf 9150639019429028773972) (lf 95669055742090) (lf 95669055742090)) (node (lf 14832853195) (lf 1044949476315889738) (lf 14832853195) (lf 14832853195)) (lf 3375481) (lf 92365688209448))) (node (node (node (lf 1122437) (lf 9150666019036560490540) (lf 1122437) (lf 1122437)) (node (lf 1597507) (lf 7674521149379438624776) (lf 1597507) (lf 1597507)) (lf 16175177901) (lf 105562176553024)) (node (node (lf 10805715085) (lf 918839883811356736) (lf 10805715085) (lf 10805715085)) (node (lf 8043708269824413548682) (lf 7453160222693544607756) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3162383) (lf 1080987065200279648)) (node (node (lf 10625756950164884652048) (lf 1035951066443415624) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5839151123) (lf 1044926383350136858) (lf 5839151123) (lf 5839151123)) (lf 3391829) (lf 954848889621086236)) (node (node (lf 1062946280693907596) (lf 1080983764853358682) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1843419) (lf 9328607239) (lf 8265105207707556298792))) (node (node (node (lf 9731907717) (lf 6711476282) (lf 9731907717) (lf 9731907717)) (node (lf 55531042021381) (lf 7674593206973476683784) (lf 55531042021381) (lf 55531042021381)) (lf 132506990739664) (lf 117656804573256)) (node (node (lf 5838725143) (lf 9150548936441364922432) (lf 5838725143) (lf 5838725143)) (node (lf 121510062301381) (lf 7674728317161321299980) (lf 121510062301381) (lf 121510062301381)) (lf 3162407) (lf 1117024658312331376)) (node (node (lf 11544100996) (lf 8486457149184428113996) (lf 11544100996) (lf 11544100996)) (node (lf 12618104419557713788950) (lf 1044931881713664038) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3473761) (lf 7822194198753371848744)) (node (node (lf 62125695672361) (lf 1117024657037197412) (lf 62125695672361) (lf 62125695672361)) (lf 15101272225) (lf 1116978478555529244) (lf 9150666016837537234984))) (node (node (node (lf 81000833945388945089052676) (lf 1080980466318344250) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 118211393151171) (lf 7969876220142187741192) (lf 118211393151171) (lf 118211393151171)) (lf 958549) (lf 963882479772155980)) (node (node (lf 50031738740763) (lf 9150666030031676768320) (lf 50031738740763) (lf 50031738740763)) (node (lf 7449731147) (lf 891797393312530452) (lf 7449731147) (lf 7449731147)) (lf 3227961) (lf 864776894657544220)) (node (node (lf 97318121824393) (lf 8265105231896812109908) (lf 97318121824393) (lf 97318121824393)) (node (lf 66526963769417) (lf 1044953872214982698) (lf 66526963769417) (lf 66526963769417)) (lf 3244399) (lf 864783492264230952)) (node (node (lf 106114751733905) (lf 891806192560029738) (lf 106114751733905) (lf 106114751733905)) (lf 128108608413863) (lf 1080956277062172683) (lf 864785693166534700)))) (node (node (node (node (lf 1106053) (lf 9150539918246993887276) (lf 1106053) (lf 1106053)) (node (lf 4094124077) (lf 7674476113383164837896) (lf 4094124077) (lf 4094124077)) (lf 13355992209000575549482) (lf 9328721978)) (node (node (lf 1695919) (lf 918839882200711232) (lf 1695919) (lf 1695919)) (node (lf 1663051) (lf 891789696731086860) (lf 1663051) (lf 1663051)) (lf 3293443) (lf 1117010364661170262)) (node (node (lf 120957017759884) (lf 117654455763016) (lf 120957017759884) (lf 120957017759884)) (node (lf 132506252353741) (lf 7305793441184017317910) (lf 132506252353741) (lf 132506252353741)) (lf 3424585) (lf 85768618442780)) (node (node (lf 33538393350187) (lf 9150566962934502342742) (lf 33538393350187) (lf 33538393350187)) (lf 14832853205) (lf 3473785) (lf 1116985074618269736))) (node (node (node (lf 1613957) (lf 963875879145439290) (lf 1613957) (lf 1613957)) (node (lf 13356277955) (lf 6272586614173472079880) (lf 13356277955) (lf 13356277955)) (lf 62129856929871) (lf 105562176782400)) (node (node (lf 11879456905) (lf 8043735284817523802176) (lf 11879456905) (lf 11879456905)) (node (lf 1679437) (lf 7305604284502109274124) (lf 1679437) (lf 1679437)) (lf 3293455) (lf 128652189450340)) (node (node (lf 15100813469) (lf 126450683117640) (lf 15100813469) (lf 15100813469)) (node (lf 12544308436063486623812) (lf 7674755346455666966554) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3359063) (lf 8855401011470265925660)) (node (node (lf 7449485359) (lf 9150666044325327929434) (lf 7449485359) (lf 7449485359)) (lf 1794263) (lf 85771235573788) (lf 8265123222106065813544))) (node (node (node (lf 106507) (lf 136347495497786) (lf 106507) (lf 106507)) (node (lf 116561924366530) (lf 7231889363602151653384) (lf 116561924366530) (lf 116561924366530)) (lf 974965) (lf 123154362794056)) (node (node (lf 14563942551) (lf 1008911876358930496) (lf 14563942551) (lf 14563942551)) (node (lf 130305886822541) (lf 7969885229540465754124) (lf 130305886822541) (lf 130305886822541)) (lf 3309863) (lf 8855193845887406506012)) (node (node (lf 95668787273862) (lf 9150548943038434689100) (lf 95668787273862) (lf 95668787273862)) (node (lf 14430036119) (lf 7674737338654227218470) (lf 14430036119) (lf 14430036119)) (lf 3391845) (lf 9150359772062875484200)) (node (node (lf 91880723694654925561987088) (lf 747672313188892680) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 123709622460577) (lf 864783491727163403) (lf 954857684640153644))) (node (node (node (lf 112710479093893) (lf 117654455763002) (lf 112710479093893) (lf 112710479093893)) (node (lf 1035941177349128326) (lf 7969885227341442498568) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7986798679) (lf 1117004866834595916)) (node (node (lf 14631002250) (lf 1008918473160097864) (lf 14631002250) (lf 14631002250)) (node (lf 1712335) (lf 936836688792256532) (lf 1712335) (lf 1712335)) (lf 3440955) (lf 1008892084880883740)) (node (node (lf 15637815465) (lf 8855419056655101018196) (lf 15637815465) (lf 15637815465)) (node (lf 136904298930391) (lf 1044949474571059248) (lf 136904298930391) (lf 136904298930391)) (lf 3408241) (lf 8043645199630836695080)) (node (node (lf 7084346957107568115856) (lf 936856482484977732) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 127558852591782) (lf 94567328596012) (lf 918828887084433452)))) (node (node (node (node (lf 1597579) (lf 9150548925446248644652) (lf 1597579) (lf 1597579)) (node (lf 4094009373) (lf 891787497707831304) (lf 4094009373) (lf 4094009373)) (lf 15839617194) (lf 117657073008698)) (node (node (lf 2214731789) (lf 1008911876090298432) (lf 2214731789) (lf 2214731789)) (node (lf 99740291233317385855918090) (lf 127552744226828) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3514795) (lf 1053962168901124186)) (node (node (lf 1288047087694594070) (lf 1117010363385823304) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 1008921229322190992) (lf 1044953870872805398) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3440973) (lf 1116978477548503068)) (node (node (lf 1351112876580225036) (lf 9150593984532266614870) (lf 1351112876580225036) (lf 1351112876580225036)) (lf 15101305037) (lf 3375485) (lf 8633995053186144632872))) (node (node (node (lf 581639) (lf 1035933474257109050) (lf 581639) (lf 581639)) (node (lf 1613893) (lf 7231844327605877866504) (lf 1613893) (lf 1613893)) (lf 13503516619794991923246) (lf 112155286896647)) (node (node (lf 14027202705) (lf 8634031095177303195712) (lf 14027202705) (lf 14027202705)) (node (lf 44535388872717) (lf 7231844329804901122060) (lf 44535388872717) (lf 44535388872717)) (lf 3162391) (lf 136347495727115)) (node (node (lf 12953329809) (lf 1053968763756265544) (lf 12953329809) (lf 12953329809)) (node (lf 14765719765) (lf 7305793446681575456800) (lf 14765719765) (lf 14765719765)) (lf 3391835) (lf 9150593952646429409308)) (node (node (lf 11879702699) (lf 1117015860944076896) (lf 11879702699) (lf 11879702699)) (lf 1843297) (lf 954848892238331932) (lf 8855446054063609479208))) (node (node (node (lf 1155211) (lf 112156897542202) (lf 1155211) (lf 1155211)) (node (lf 954875284410613892) (lf 7453277314084833198088) (lf 954875284410613892) (lf 954875284410613892)) (lf 974947) (lf 9328951368)) (node (node (lf 118757994446984) (lf 9150593972437638709312) (lf 118757994446984) (lf 118757994446984)) (node (lf 8707854109071898132620) (lf 1044953870201716748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3457325) (lf 774704902646890524)) (node (node (lf 1384489) (lf 1035940071327170636) (lf 1384489) (lf 1384489)) (node (lf 48934106603593) (lf 1044953871946547238) (lf 48934106603593) (lf 48934106603593)) (lf 3539301) (lf 954855485616898088)) (node (node (lf 132503030849709) (lf 765696606900404250) (lf 132503030849709) (lf 132503030849709)) (lf 7181492323) (lf 963862688294420520) (lf 1035922479140782124))) (node (node (node (lf 7527046280383705464964) (lf 1053962166686400570) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 44535120453701) (lf 7969930263337716285448) (lf 44535120453701) (lf 44535120453701)) (lf 1693419988264583256) (lf 1008922873824018516)) (node (node (lf 33537319477275) (lf 1080976068271767624) (lf 33537319477275) (lf 33537319477275)) (node (lf 1712209) (lf 127556502716436) (lf 1712209) (lf 1712209)) (lf 3350935) (lf 1080949679992553500)) (node (node (lf 1400875) (lf 8634085149367948017748) (lf 1400875) (lf 1400875)) (node (lf 16711885013) (lf 1044943978355015748) (lf 16711885013) (lf 16711885013)) (lf 3506545) (lf 8633941009990616088616)) (node (node (lf 8855301943827363070096) (lf 972891876976427088) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 136904835915945) (lf 954857688331354156) (lf 1008900880974020652)))) (node (node (node (node (lf 1409359877) (lf 9150593961442522431532) (lf 1409359877) (lf 1409359877)) (node (lf 4362477601) (lf 6493929528659879837704) (lf 4362477601) (lf 4362477601)) (lf 16175177963) (lf 9328951354)) (node (node (lf 3288604689) (lf 1080969471201968192) (lf 3288604689) (lf 3288604689)) (node (lf 129206375243971) (lf 6124994649384040972300) (lf 129206375243971) (lf 129206375243971)) (lf 3260681) (lf 123154362826848)) (node (node (lf 53330676293663) (lf 1053962166686400584) (lf 53330676293663) (lf 53330676293663)) (node (lf 1080987069898653840) (lf 7305631313796454940698) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3178833) (lf 8486421093999130017820)) (node (node (lf 11879686285) (lf 9150621006130030886998) (lf 11879686285) (lf 11879686285)) (lf 14832738461) (lf 3473789) (lf 8265096200508301541416))) (node (node (node (lf 1630343) (lf 116553870278714) (lf 1630343) (lf 1630343)) (node (lf 55530505183301) (lf 6494001586253917896712) (lf 55530505183301) (lf 55530505183301)) (lf 202317723713584) (lf 116553870278663)) (node (node (lf 46731190509587) (lf 8265105220901695832128) (lf 46731190509587) (lf 46731190509587)) (node (lf 114912724082885) (lf 7674593209172499939340) (lf 114912724082885) (lf 114912724082885)) (lf 3522847) (lf 1117019160754192486)) (node (node (lf 2886000675) (lf 1117021358502264904) (lf 2886000675) (lf 2886000675)) (node (lf 1761367) (lf 7674611237864660615206) (lf 1761367) (lf 1761367)) (lf 3539291) (lf 9150638988642703196188)) (node (node (lf 1433771) (lf 9150666047623862812768) (lf 1433771) (lf 1433771)) (lf 193520556703776) (lf 1008892087766876188) (lf 1116985074618499112))) (node (node (node (lf 1155085) (lf 981901273039798330) (lf 1155085) (lf 1155085)) (node (lf 56630687899719) (lf 792708308590264328) (lf 56630687899719) (lf 56630687899719)) (lf 811091) (lf 131950455947336)) (node (node (lf 1269787) (lf 1116998268758032448) (lf 1269787) (lf 1269787)) (node (lf 5436465227) (lf 792716001010696212) (lf 5436465227) (lf 5436465227)) (lf 3244337) (lf 8486276978811053899804)) (node (node (lf 3288670217) (lf 9150621000632472748108) (lf 3288670217) (lf 3288670217)) (node (lf 66526426882121) (lf 7969876238833885413418) (lf 66526426882121) (lf 66526426882121)) (lf 3359083) (lf 1035920280117526568)) (node (node (lf 106114751766697) (lf 127554087247904) (lf 106114751766697) (lf 106114751766697)) (lf 1892455) (lf 1035920282332479528) (lf 864785691287486508))) (node (node (node (lf 1187979) (lf 1117015860944044090) (lf 1187979) (lf 1187979)) (node (lf 44535120453641) (lf 972852293685411848) (lf 44535120453641) (lf 44535120453641)) (lf 1007723) (lf 1080980467862077524)) (node (node (lf 33537319477269) (lf 1008922871206674504) (lf 33537319477269) (lf 33537319477269)) (node (lf 62128917192781) (lf 5903651740395191353366) (lf 62128917192781) (lf 62128917192781)) (lf 3547567) (lf 8265006121918684200988)) (node (node (lf 58827831894059) (lf 1080980466318475348) (lf 58827831894059) (lf 58827831894059)) (node (lf 1558312547387064394) (lf 7969930297422576746566) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3473779) (lf 954855485617012776)) (node (node (lf 991297) (lf 5534653800828964536328) (lf 991297) (lf 991297)) (lf 131957033582760) (lf 94567060504620) (lf 1080958476085690412))))) (node (node (node (node (node (lf 548875) (lf 8265096202707324796972) (lf 548875) (lf 548875)) (node (lf 1414197357230645274) (lf 7231754255613330292744) (lf 1414197357230645274) (lf 1414197357230645274)) (lf 61030076604459) (lf 4832313351)) (node (node (lf 1695883) (lf 1080992560946430010) (lf 1695883) (lf 1695883)) (node (lf 48933703852041) (lf 765688905285664780) (lf 48933703852041) (lf 48933703852041)) (lf 1933532) (lf 117656804687958)) (node (node (lf 120957017759898) (lf 1117009263874179144) (lf 120957017759898) (lf 120957017759898)) (node (lf 101553901283135817486237712) (lf 7231916392896497319958) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3293511) (lf 963856087936204828)) (node (node (lf 1053937981860438154) (lf 9150666041026793046100) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14698504347) (lf 1044953874765119568) (lf 14698504347) (lf 14698504347)) (lf 3408249) (lf 1035920280117641256))) (node (node (node (lf 13221568645) (lf 105557948629050) (lf 13221568645) (lf 13221568645)) (node (lf 4765294659) (lf 675614718278418440) (lf 4765294659) (lf 4765294659)) (lf 15906480301) (lf 954868683179196480)) (node (node (lf 11879456909) (lf 8633995066380284166208) (lf 11879456909) (lf 11879456909)) (node (lf 8634004080183119200394) (lf 6125012663782550487052) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3211535) (lf 1117015861950873696)) (node (node (lf 10625756967207516225552) (lf 1053965465221333064) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1744981) (lf 7674728324857902694426) (lf 1744981) (lf 1744981)) (lf 3424597) (lf 8486457122796149047324)) (node (node (lf 1433647) (lf 1117012562409193562) (lf 1433647) (lf 1433647)) (lf 1843415) (lf 756690508365234204) (lf 963862685945610280))) (node (node (node (lf 11342585993) (lf 126450682888250) (lf 11342585993) (lf 11342585993)) (node (lf 97926681079912863791333380) (lf 1044926382142177288) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 132506990739632) (lf 117657073008712)) (node (node (lf 10256777031044682629126) (lf 8265123235300205346880) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 130306155323589) (lf 7969876222341210996748) (lf 130306155323589) (lf 130306155323589)) (lf 3211559) (lf 7084306414808068325404)) (node (node (lf 6912548903) (lf 8634031101774372962380) (lf 6912548903) (lf 6912548903)) (node (lf 14564384967) (lf 7305793449980110340134) (lf 14564384967) (lf 14564384967)) (lf 3490145) (lf 7895981175048344272936)) (node (node (lf 62126769446957) (lf 9150639029324633423974) (lf 62126769446957) (lf 62126769446957)) (lf 15101206689) (lf 1116978478823964700) (lf 864785690750566444))) (node (node (node (lf 95118293082253) (lf 1117009263874179130) (lf 95118293082253) (lf 95118293082253)) (node (lf 127007486173379) (lf 1044942874816839688) (lf 127007486173379) (lf 127007486173379)) (lf 8121147495) (lf 1008918476045942860)) (node (node (lf 50031738707987) (lf 954875276826345544) (lf 50031738707987) (lf 50031738707987)) (node (lf 7449731143) (lf 936833390257324052) (lf 7449731143) (lf 7449731143)) (lf 3277113) (lf 85766739279900)) (node (node (lf 128104984289447) (lf 8634040113371674230868) (lf 128104984289447) (lf 128104984289447)) (node (lf 123709622509781) (lf 7305793455477668479024) (lf 123709622509781) (lf 123709622509781)) (lf 3285391) (lf 7527136365566029725736)) (node (node (lf 132504104607913) (lf 909820591069544490) (lf 132504104607913) (lf 132504104607913)) (lf 15571148998) (lf 1080956278874701864) (lf 8486367059599694495788)))) (node (node (node (node (lf 1138821) (lf 8265105209906579554348) (lf 1138821) (lf 1138821)) (node (lf 4094124061) (lf 693629111150739464) (lf 4094124061) (lf 4094124061)) (lf 13355992207350703931434) (lf 112159246352442)) (node (node (lf 927837190414745734) (lf 954868679756546112) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 58829979623499) (lf 909804095509004300) (lf 58829979623499) (lf 58829979623499)) (lf 3318163) (lf 1008926172358901850)) (node (node (lf 2214846491) (lf 1035945568885194824) (lf 2214846491) (lf 2214846491)) (node (lf 132505178579089) (lf 7674728322658879438870) (lf 132505178579089) (lf 132505178579089)) (lf 3195211) (lf 1035913683047874588)) (node (node (lf 26941055131661) (lf 8486511197877514797142) (lf 26941055131661) (lf 26941055131661)) (lf 14832853197) (lf 3506553) (lf 7822338313941447966760))) (node (node (node (lf 73735) (lf 981890277923356730) (lf 73735) (lf 73735)) (node (lf 13624713411) (lf 6493947543058389352456) (lf 13624713411) (lf 13624713411)) (lf 110620845065368920025317422) (lf 1035933476472012864)) (node (node (lf 14026940553) (lf 8265096213702441074752) (lf 14026940553) (lf 14026940553)) (node (lf 44535388921925) (lf 7453178237092054122508) (lf 44535388921925) (lf 44535388921925)) (lf 3195157) (lf 131950455947364)) (node (node (lf 106113677893777) (lf 128649974808648) (lf 106113677893777) (lf 106113677893777)) (node (lf 12544308436063486623764) (lf 1044946174559731738) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3408215) (lf 9150548916650155622428)) (node (node (lf 3154468903) (lf 1035951066443448416) (lf 3154468903) (lf 3154468903)) (lf 1794255) (lf 85770967253020) (lf 9150566937645734903848))) (node (node (node (lf 221195) (lf 954875276826345530) (lf 221195) (lf 221195)) (node (lf 954875284410613892) (lf 7674611221371986198536) (lf 954875284410613892) (lf 954875284410613892)) (lf 958563) (lf 123151745351691)) (node (node (lf 14563860617) (lf 8486511185782886891584) (lf 14563860617) (lf 14563860617)) (node (lf 8707854109071898132676) (lf 7969903243938975268876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3326247) (lf 9150341751067296202780)) (node (node (lf 126455112851590) (lf 9150566957436944203852) (lf 126455112851590) (lf 126455112851590)) (node (lf 118761685827734) (lf 1044943976341749798) (lf 118761685827734) (lf 118761685827734)) (lf 3424613) (lf 864783491727310888)) (node (node (lf 91882494649641645491191824) (lf 765686711295754248) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1013430876934635680) (lf 92368037019688) (lf 981879282807029804))) (node (node (node (lf 112711552966797) (lf 1117010363385823290) (lf 112711552966797) (lf 112711552966797)) (node (lf 1035945575395639430) (lf 1044943974328483848) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 974951) (lf 1117004867103031372)) (node (node (lf 1286173) (lf 112156897542216) (lf 1286173) (lf 1286173)) (node (lf 13893198023) (lf 936839987327189012) (lf 13893198023) (lf 13893198023)) (lf 3473723) (lf 85768618328092)) (node (node (lf 15637749897) (lf 9150566961834990714964) (lf 15637749897) (lf 15637749897)) (node (lf 15101272279) (lf 1044953872617635888) (lf 15101272279) (lf 15101272279)) (lf 3441009) (lf 8265006128515753967656)) (node (node (lf 8855301943827497320616) (lf 936856482887630916) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 15503769766) (lf 94567060275244) (lf 954857684640268332)))) (node (node (node (node (lf 106661890015364) (lf 9150566939844758159404) (lf 106661890015364) (lf 106661890015364)) (node (lf 1581231) (lf 936823494652624904) (lf 1581231) (lf 1581231)) (lf 129758144315562) (lf 119856096297018)) (node (node (lf 3288473613) (lf 105559827742784) (lf 3288473613) (lf 3288473613)) (node (lf 113813212455107) (lf 76973196083212) (lf 113813212455107) (lf 113813212455107)) (lf 3383707) (lf 1080983766665396314)) (node (node (lf 1318945) (lf 1008926169741606984) (lf 1318945) (lf 1318945)) (node (lf 1080978823360118928) (lf 127553416052758) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3457357) (lf 7896125283639350624284)) (node (node (lf 1351112876781576204) (lf 1053959967663226966) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 15101304989) (lf 3391869) (lf 8855355982071061905448))) (node (node (node (lf 1122439) (lf 1053947873035026490) (lf 1122439) (lf 1122439)) (node (lf 55530505150531) (lf 7305631303900850290696) (lf 55530505150531) (lf 55530505150531)) (lf 1974385) (lf 112159246352456)) (node (node (lf 1543675923) (lf 8855392024062220468288) (lf 1543675923) (lf 1543675923)) (node (lf 1495239061920104516) (lf 7305631306099873546252) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3227927) (lf 136348770959460)) (node (node (lf 15101075617) (lf 1080990361923141704) (lf 15101075617) (lf 15101075617)) (node (lf 14497259716) (lf 7674728328156437577760) (lf 14497259716) (lf 14497259716)) (lf 3440987) (lf 1080949679992897564)) (node (node (lf 11879702695) (lf 8855473106447699329120) (lf 11879702695) (lf 11879702695)) (lf 53332287299617) (lf 963856091493089308) (lf 9150593959243499175976))) (node (node (node (lf 1269899) (lf 1080976068271767610) (lf 1269899) (lf 1269899)) (node (lf 116561924366468) (lf 7674638242969750470664) (lf 116561924366468) (lf 116561924366468)) (lf 974931) (lf 126452897726536)) (node (node (lf 14496825494) (lf 1035933474257403968) (lf 14496825494) (lf 14496825494)) (node (lf 8707854107422429315212) (lf 693636807732150292) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3522861) (lf 7527046286976412385308)) (node (node (lf 3288670247) (lf 1053954470105088076) (lf 3288670247) (lf 3288670247)) (node (lf 66526426882133) (lf 127554489794598) (lf 66526426882133) (lf 66526426882133)) (lf 3359079) (lf 963862685005856808)) (node (node (lf 106114751783081) (lf 747685507328426016) (lf 106114751783081) (lf 106114751783081)) (lf 1603345245797105732) (lf 981877087072370728) (lf 1053936877918699564))) (node (node (node (lf 7527046286980976582794) (lf 1080983764853276730) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 48933166964805) (lf 1044949471886704648) (lf 48933166964805) (lf 48933166964805)) (lf 16712007896) (lf 1008922874092453972)) (node (node (lf 15944730714125) (lf 1117004865827602504) (lf 15944730714125) (lf 15944730714125)) (node (lf 62128917192783) (lf 936859778536783892) (lf 62128917192783) (lf 62128917192783)) (lf 3375425) (lf 1116978477548388380)) (node (node (lf 32438747504683) (lf 8855446078252865290324) (lf 32438747504683) (lf 32438747504683)) (node (lf 16711950553) (lf 7969930296323065118788) (lf 16711950553) (lf 16711950553)) (lf 3359091) (lf 8855301938875533361192)) (node (node (lf 319511) (lf 127557845295192) (lf 319511) (lf 319511)) (lf 136905372803241) (lf 963864887586111532) (lf 94564711465004)))) (node (node (node (node (lf 4630585349) (lf 1116987273641754668) (lf 4630585349) (lf 4630585349)) (node (lf 1441187618913386528) (lf 7231799291609604079624) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 15906726093) (lf 131950724382778)) (node (node (lf 5436088337) (lf 1116998268757803072) (lf 5436088337) (lf 5436088337)) (node (lf 129207314784459) (lf 6272568601973985820684) (lf 129207314784459) (lf 129207314784459)) (lf 3326217) (lf 123154631262304)) (node (node (lf 35736342732817) (lf 1080983764853276744) (lf 35736342732817) (lf 35736342732817)) (node (lf 5839167571) (lf 7674566195271317061658) (lf 5839167571) (lf 5839167571)) (lf 3211601) (lf 8855355975473992138780)) (node (node (lf 15906250925) (lf 9150639020528540401750) (lf 15906250925) (lf 15906250925)) (lf 8265136760400524181660) (lf 3506557) (lf 954855486690852904))) (node (node (node (lf 9740061023700435124228) (lf 117653516124218) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 55531042054213) (lf 7231871349203642138632) (lf 55531042054213) (lf 55531042054213)) (lf 202317723467824) (lf 116557292929096)) (node (node (lf 46731190509573) (lf 963875880085143616) (lf 46731190509573) (lf 46731190509573)) (node (lf 121510062301387) (lf 7231889365801174908940) (lf 121510062301387) (lf 121510062301387)) (lf 3178785) (lf 1080992562758418538)) (node (node (lf 1417385) (lf 1117024657037197384) (lf 1417385) (lf 1417385)) (node (lf 48934106488855) (lf 7231916401692590342182) (lf 48934106488855) (lf 48934106488855)) (lf 3318163) (lf 9150666010240467468316)) (node (node (lf 1433767) (lf 1117019159478976612) (lf 1433767) (lf 1433767)) (lf 1585320401054597152) (lf 85771235917852) (lf 9150620980841263448104))) (node (node (node (lf 24740957921293) (lf 1008922871206674490) (lf 24740957921293) (lf 24740957921293)) (node (lf 98530627489893313900199942) (lf 7305793433487435923464) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 13651140118578578866258) (lf 136348502523976)) (node (node (lf 32437673631771) (lf 9150620994035402981440) (lf 32437673631771) (lf 32437673631771)) (node (lf 5436465223) (lf 891795194289242132) (lf 5436465223) (lf 5436465223)) (lf 3309873) (lf 8633850931400998748188)) (node (node (lf 11879653543) (lf 9150639015030982262860) (lf 11879653543) (lf 11879653543)) (node (lf 53332287332425) (lf 1044942877098541098) (lf 53332287332425) (lf 53332287332425)) (lf 3441003) (lf 1053934678895444008)) (node (node (lf 106114751766673) (lf 87969185513504) (lf 106114751766673) (lf 106114751766673)) (lf 61029808136231) (lf 1035920282600914984) (lf 7527136367765052981292))) (node (node (node (lf 1187975) (lf 128649974808634) (lf 1187975) (lf 1187975)) (node (lf 48933166964745) (lf 675616911396077580) (lf 48933166964745) (lf 48933166964745)) (lf 1007707) (lf 1117009264881107028)) (node (node (lf 33537050976269) (lf 116554944118856) (lf 33537050976269) (lf 33537050976269)) (node (lf 62127843418129) (lf 7305604289999667413014) (lf 62127843418129) (lf 62127843418129)) (lf 3227973) (lf 864776897073512476)) (node (node (lf 58827831861283) (lf 1117009263874310228) (lf 58827831861283) (lf 58827831861283)) (node (lf 1558312547387064346) (lf 1044949476047454278) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3506547) (lf 963862685005971496)) (node (node (lf 991273) (lf 5682227753418909384712) (lf 991273) (lf 991273)) (lf 136355080093864) (lf 94567328940076) (lf 1116987273641525292))))))
set_option maxRecDepth 524288 in
private def p20861 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19425084c0971f009402445a3892e0812218c4390861168621b83fc8b3f0bac18a459d850e010a2ccc34d0191164624d80408b17089c13044fb89f6120a298c5310aed12c6299837c8947028c0244181845a094a026c18f0352014402680010301030621081a48173008404b806381ee018c25184b1017203020d1c02903460b3403a45838346121a2c0c49b007d15ee059831489b714642bf418183520602026c04d09b515ce0198598800700d4001456b97262e3a2b4c03d186d159e1438bd2808300bc020403f805e00fa207c47d081d103623e840c881711f4205438188fe0e021bec47f06f9098601a826080c70134031429380a60a4a12fc03504bd098e01a8262829300cc0a440c78062031a148c05305210a56029829480cb0134032456385fa0ada198c46506610cbe232832e830701440c14205890208121c1c47f07050dfe23f837e8413120410442078902081a196c46506590f6e23183da87af118c1eb43d988c60f622a7c58b0af514362c5850c89c3162c27045498b16153a272c58309c912c62c184b0894b164425244fd8b22158a08ac4fd022913ee27e84fa89e713f427944d789fa135a2a3c5490a8d14ee2a4853a8a631524298452b8a9214aa28cc5490a3112ee2a484ba8ac315cc2b0455b8ae6156a28bc5730a2d15462b98550891b168c246455d8b4615722abc5a30aad13d627a856a8a7f14fc2b444e98a7e13a2273c56709cd120e2d084828aff167c241457d8b3a120a22fc58108bd15de2bf845e897b15f422f448d8aee117a08ac4bd0229002e246800a97ab11fc5ea4bdb80b22f6a5ebc3c517ad2ed60578bb4854b016c152407980aa01e203ac05500e9053601d814c854f016c15341538076054a0a7c03b029d054601d8150830b01640c2426d807a09b2064c039019101ce02a807280e30154038407780aa01da074c05701d109be01e826e84e300f4138426b807a09aa5e4c23117912e5e0578bbe89a300ec5cb418189a20602620c41f090d13562b984d4978f0f1c5e34273807a09ca52ac15702b62952024c03700912f060128bc0919323240fe89ac89570bcc1f7407b895601ea61fc1ff107130f618f8ba6987702d461cc2ed011d30de0b88048896703042b384b2986b10e418345938a021262021c02f0085140e281850f8b26143a619c059036a023a154c05b0551078e0f1808e984701ec61180c6986300ec0db808e982b0b74017822b04fa0982252c4a500f5166660a81488af316642bc845e983b110c0f84c1b80f6306c093448b801601ec60e848a831301640c444ff8b0613fa284c4f50a11129e253807a97ab0c8c1bf4535807614d2266c055014e06742664495892a14aa29ac1b7029914962cc8534895b12b403d44f78b321492268c4d117aa0732275c4f709d530be095810c985b081c24bc49709d5122605184888993160c264449b8b06126a615c4d903a1309e2d184ea8943164c2504ba788be120c5d385769833117c60c854a8b372f2c1ec44d38b36120a266c02900e113162c984d2891f00cc613448980aa008c0384003898a1334244848f0932141c00144a9895201ea001c003008130a603d8261095214162c18504984f04f40a44bbf804a2efa26dc063039a12842c984da984b016c174808e896f160c25b4c23896e160c25444df891e137a001c00304c112d62c884b4982700fc03d8c13093130860958222983f164426245018b22140260ec593094d306e60984be81d7015c07544af824603042608593095d30662d18576982f123c2664c15899a01ec24784ac982716442524c1182da088a607c03b037e05322b8c43d0927124c2b84bb3804e2eca076c05701d9303609b822298170d94180858886d30da423d4c0986ea11ea24ac4950b1d300618083b89763079c600459788ce11d2248c4910b2e2ec2603c47508c230165fc8586980704a40864c01822e088a24bc4970b2b16542414bff97f60ee25fac46d04ba0d0a1dec483077a2fd42cb4bfd87762fee2a08bf98922165c24144f7892e13da5fbc3bb08ca0c7c2a18527065d2fd62cc854097e70dac5f8c39b06692fbe134823297db0e3c2434beb86e211ea2bdc57b08bd149e2c5852697d30fc423c4be78a76152427845338b4614ca5f2c5330b46161223bc3f108ed2f8e1bf8be188be14dc2c5857a97bf148c296c5a30a592f760f581db011d2f6e0de8184859f107c1c7829f059d162623a83b9063b16242c5854286270c4c041831c97b311941aa831f0659061e02c81bd030d2f5e1798bd6977708c45dd4bd7868e0eca155c05b05de08c41554bd58b2213625e9c27b14dd2f46043808b002d2f3e2318bcd87b62f2e241854f0b16166a5e4c03d05de09aa5e3c2ed07652f16213848697870bb418d4bc1806e02b40b58048977f00dc0b78048977b02c40f94bbb80b60bbc1524bb985d62ede01e822d04d92ed6175831a976700dc0578048976311842414baf873a121a5d6c47f051e2eae1be8ba9890614cc5d3c5a30b292e962c3854d8b3215325d1c42717430e542434b9f88fe0a3c1c14b9d973a25dc1ab8992973b0d6c1b089689737071c21f4b998902082c1024b978376054a5cac47f06460df25c9cb9306b60d7444a4b9391220d9445e4b9183fa07fc3b5835b0edd2e3e46288d506b2227a23ac46108e92e3617d830112a5) (ReplayFast.packedGroup 6 0xe6c09581088d2b1a5407783b50a7a0834230848117f2161c56c866906b619c41d68ccd19712b6629e8461041a12045fc8587090613cc081820701c619a41b286488d2b14f42fcc46b0bf117fe1068c068bf30d841068461090230122f8c41d19ad14f629e85f50c0a16ac34a85fb0902083c1b08ad90be617e423085ff0afe14ac196823f0be12b66230857f09a614ac2a485ff048231f2557c2410bfd28be07883ba8d2b18142d58461041e12041d28cda8bf3016c02b832118b617e2302c05500ae32ea29ec60500aa015c29e810b0b5514f608185f901c6181434a853d145d2a6e09b80d6945f040c2fc8bd50bee28b61b583348d2b040c2fc80e3041e332a302c1030bf21184240839b199216aa226c423089916a612982d68203040407880f7153513be02a805903c23382195c05500ae0caa1b3c39306ce0cd2270c0fb15f912ee0bd89d4889b016c02a830d05a9102634a85c086570e5c099810883f30a3c1be416b86420cba081c05b00ae0e341c4410195ae29fc0798ad881870f4c0bd828f081d017e3028cbf0b5203241d6848117d6171c34d820f01c6081c279805f089a120a02fc605197e16a40648cd317d6171c10783ad0d36038c10384f1097613bc26a84ed0a92016c02a805900ae017c55781031552045c11181c1032e180c5e986c108120f6435b405f8c0a16a40648cd317d6030c65f85c7041e0eb434d80e3040e13b427081f909e212ec6728101004203245f5821b00ae0cac2f58201027e139c301849d00be00fc516822102d628a2516c05900ae088c0658a2f031e28b2195c0c917d6015c0ab815b0656088c0658a2e8657015c1108a291646033c0b88b21066e2c6c195868099cb18142d480c919a62fac0618cbf0b8e083c1d6869b01c6081c27684e103f2086c02b811701f602541118ce502b6333c5074ce580ae17ac100816b09ce283c24e801b803600fa671c15b007e2c6624e84e704012b8602a805716322b8407d8aa699bb15f4249843a86331b14354808700fa015402b866f063233724eac48100b2015c10489d5092d338621281a499bf15842774cdd85fa2ac60308ab099b315f4668c55107ad15c62b8857c8baf0f4c1ec45a999a232fc3028cd30bae1214230805500b233642d581a503ba07fc2d44cd980b601642d184190b81168e240820d0b45175e064860519a2334c1d6848519b2175c10784610902016c02c84830b4613cc10384190d2b038c34a45d7875a083c2308481090613cc10380e30bf207740ff85d699b303241d6848500b6016420c8055090a01640d2820f08c2120466c8cdb998e17e266cc20f08c2120466384610902168c34a4cd780b6016420b4cd58902168a669c085043133466698351197e1814668860519aa334c1a88cc1197e18142dc820f08d6335a669c0c9198232fc302833519a616e4235820f074e32e466bccb50d25334e06483a7197e181419a8cd319ab038c1078461090230b2669c5bd0b6a0d84668c46b03fe16a409f85bf0b56083465a4ccf9782088a666c46109020d8466485b4999713cc1034cc9841e331e0718c2c998b161c23a4cc386360b52660c05b00ae0e2265fc08500aa015c10c8cbb8256041265cc67306c21a42605c05500ae0e5c0968108892b12541974605981616b465c805500ae0414095860508f607f43114cb980aa015c0668104996303ec0788ab0981703246588cb918160e9c30c4c0b97d6188c65d846b181531ce63984d29817187c605860c997b320c1964cbb97d6188c0ff8c710b9532e60648cb117d6188c09b861919720d943064cb988d607fc2e5861d027e17b465bc215196b118423a8587196715345fc845907b132c60648cb117d6188a658c1fd0c091e3e3cf878f047a1df2657c45508ba0d0a2d1c17b0b4532b602881a9095932ae0b1815084c70f7c1314b4588860bac18b4a5b836a06640c24a47948e296c0ad8b44948f055c0ae8a46995311fc5e74ca787a60f5a334c46b08e918de6538637047e19a2653c2410476194a152c41b083e0a92652c1b90431328e02c81bd011d32861c8810a9447289c2038a22984700c46114c9f811a054264ec43903a1326e1a38c9985e609c21e7c2ef079d325e0de821883eb029c03a41ef83ea02040f74c95873a01bc0864257826e0e4c12b4c938dd2084c4154c9186a62fda647c3d107b1323618f8353065d322e2ab854a99130e5c12b4c87883a121a1e7c23104d9095e1e784c104450936126801104ad32162be8493087d320e295857e99030e3419a4c7f89ee153463ec3d708ba0cb263dc1e7088d31e62be8561081d31de29384ec98eb15041dc4c738a4e0cba638c1e7044531be11a83d698db0e2c24341e383aa078a098c131011d31ae0f08222980b301423a4c698a2e14e2633c1e108913196090810298c70bb4188808e98c30f4c2074c5f8842121a62ec055014a023a62dc38f0711156e1f0855b097931660158072988702cc6214ac18136024c04c8ac08b2709842c9804098af02cc61c4c55872e0432629c42705ad30760b68c1c82e302b4013817098a303241a480da989f0e6c24341f3837207ca626c2c7090d312e175826c9893153c29b837c82e305c40244c47883e1062622c41d082d310e1e3813a986f0e642434bd3833e1062260c1b9187512862118bae824b007401f4065824a)) (q (ReplayFast.packedGroup 6 0x16a418d83150b5b11045f645ab847e2d1a2d4c08b0b520eca26dc4db18e914c6236853117e916a623c803d007600dc009800d0b562d4c5a68a450b5a16a401d8037148a00e42e781fb02ba18945a1822101a516b601d8037148a00f45a68013001a0fd41fb8253169609e432b863f0cba18dc21582cf0cb116ae01e8039006e004c00681f7144a2c44589815b07be094c58782790b9e0fd432b45a984f2094c5a54003800605222d2c391021916460d981488adf1644290456388ae104c20a828d02ea0df45f382048ab715f42b0840a89e313c429d837e8a73158429c40d5807200dc09b80d48a3311fc0718be289d308fc65344e1847a0f5a26dc35f047e31fa194c45d06520f5a1b4c21506d112ee28c855286d301841a0c57d0a2e0aea18cc4db0ac509ce1b98c80820300ac03c40bf801602fc27780ff87fa11e205fc00b09de0fec00584ef017e02140a6800b00be016c02c810103fe03fc2ef85e108562c5c0fb8b56821315242b74101810a053402584810016017c02b86bd0bd611bc0a38b25160a1adc1e88101075a1a6c07186050b8d04064f186bd010e016c00a805904e61a345a783410ab610ac36080ff8842105a05fc6c503fe179a05ec54907b1012e0058085027e05342e5804b181207fc311404b801613bc30f861d0c0a16b402f808700fa015400a800f0c2607fc31184090c321834129831b060208fc57989ef0b7a03fc5e7400b821217b4005862308d6187405e86130096181465b85ac817b040c30b847f0c0a16b410a8cb5179e0d4411a833680970d8c306400b8212003c2d48409001611e402583f70289012e2f685bf0c3e1864043807d00aa0164306831b060207dc59e8abd031e05b45a1400b88f604240058beb0c29002e3028375021210242d6833d0b5211cc2f6805f010e0054309826b00aa016408080d1001629fc56d818f04422b72005c33d0b4a086c043805b00aa012c02c8057017e02f400580610c22316c1d9400b953e2a744fe8aa3154a04f40ad822b001613a4100410180aa015c08084e082130c6420483190656042430185c70b560da4301820d0656171c07185b309761b022d9c395188116ae02d80590cde01842d5817b08361b022d5c05500b2015c55480e306d30e9434d43198212016c02c83690c0616ac081869b0b8219bc18c86c102f60a3c4f385a2863304241b485ab0b82040c34d860300aa015c18c85b30b8d0c6607185f1063117061cc85c118821b022e0c60302f60e64081869b041a015402b89d501c6042c2e345ab82120da4301868108ca16ac2e085a30d8117d623785f387aa2e9a2e0c05b00b2311a2dfc00f028916ae08483690c06017c33786810d52021c042807d00aa005400780590cc2093c18a82f9047616ac5ad8ac5029a063c0af8b6886d32fac1b445ab85f208ec226cb4b03ee2c3a1b4c44d06d22b6424085f70d0a19c410685ab0b6f0d4423d45ab88ca015402b8bfd022e04121b4c5b702060da42d545b7889a16fc5f585b68b7f11342df8beb0b5516fe2d4805f00aa00540078beb0bee19c423c864709aa1994030823b049e16f226ac38f09a916f655081f71575138602b805515322b840fb84e115ad16e61e88463174d1136302844c8b6b015402b85b38736042a2d4c5a908f11136226833d0b57021c1d945a9810a05341fa8152889b016c02b844d071114f617e8bfe89ab021c03e805b00aa0054007825305a20b5c220831a889b040c02a8015001e0164242838f049e113432885fb0b7a19dc333823b00c2335c55f817b0d4511361c7847b06a2040c240844d0b5617d42f9820f08ca0c7c2bf852b155e0cb2226c47b06a213541c7820d090a040c240805b00b2198c232857f0a56323420c844c89ab083423d81030902135429e84630cf114f61a8857f0a8e0ee417c864289ab11ec1a88465063e15fc295832d0afe151c2be84d517fa0ee408b82b5044607040cb444d89020834232838f0afe151c2d9866b02f628bc4ea440986ee11ea1b6c36d08f505de1ca844c821314f4084805f0c0a05dc2d4810308c216d420486908b6b08342408cc68b53017c2de840986e62a6a12ac1e7181905de29e8afd0a7a042430284090b6a05dc35182551882199a12ac4810cee083423086a30d3e15fc28c80610482335c15d841d0d4a0bec32841778a7a042430284090b6a0834230848102ee120c279820701c60e9433941778a7a0834240817708d611845fc858708ea0d8c32d41778a7a042430284090b6a11ac1068461090216a466b841d17f2161c0bb847506c618ea0bbc461041a120424184f3002a003c2d48255040e038c1d28061041a11842408bf90b0e15fc28c805b00b2017c02a804b00ae1a5c34982410cd22afc55082bb15862aac1ab817701760b7417f80df184516a602d8055002a003c2d445b580b6015400a800f0b7a16d459085b30b7217042d4c41f0b5116e6235820d08c212041d285b906422e9c1e985be9643083424085bf04822f3a204c53d08c2168c2044afd88c2168a204c53d0212181457e838b090a0834230848119ae10246164aa784820f5a54cca9903ee2a9a57ec46115fa168c3514afd890a335a34ac5770bf314ac19641098a7a015402b86950bf2042429e869508d60834230848117f2161c23a83650b6117e630285f90b692b6602a80570213) (q (ReplayFast.packedGroup 6 0x114465342b798d20ada664c4b10a95330e11f88ec92cb09041a9896489b70d7c26d45438a92150a206c3531451063611f8aa0817b0f4c21e818d017a103265fc463146910361e9840c997b15242eb4109821210fa26dc30109b532ee1ea846f08560f860a383e099730d7c56b4c9d84822592649c5330a95320e2318a2498fb09043168c7988a20f6a63ac24115b5319e2ba83b88ae3071c2b84ba997522f9a616c53306fd308e5f589128aeb151c2ba4c1d85fa0be44824c0597ca00ac08542a785e20a9a5fdc23b17b12fde17a83b897c32f845cf4be786420dfa5f2c1070216029403a4be388ae2a822f3c46108ce0f542f3859697bf07140c84b75915e0d944474b61838e32124f1c05500b601f40438cc292cb0c7c550469392ca1a4c4f18b6092cb25945ef8b7492cb25944bc835d11f92f7e1ab836312152f4e01c803701b12dd6495835513292d864b58359120d2d6e1cd837506691aa63548bd496af0bc41544b5387aa10ac2064b458192034a59ec08307652cd602b805502152c8e04683b2964308bc1534b1d8d522e5206ec0dd07052aa623f8aa8962f0d6c1b28910962707f42b54b0587360ce257ecba508e92bc62118c3684af0dcc12b4ae1871a00b419c4add884a319a56dc5f9194d2b6618f8ad7847e13a42fcc5f90aa52b0e190898d863e263255fc46f17c12af61a88aa095770f9c1f783f302992ade120823f11e52abe1208aa0955b0d7c11f832c95530c845504aa5848231fa550c46519792a7e0f38448953b2f7411141e983d207640474a9b805201e254cc47907e224b251cc3f708f128de1208a3587a611f466c42b980c20ae2517c02900e528ae1ab836312210cc66418330945309042ef4a2588fa0f4c2cd455b88fa0f4c2ad4a1583fa24ca509c549194d0c761dd831d08e928460fe88cc941f0d941ae899094032f9c10446a98a4a31d2339c1fd11b5078e0f1844888a314ac2a9444f8ce6113c228840f0a720e0a339c5950d5214cc33949ff86c20d8c49340b381660c6a4f3c3d119b118a6180862893c70d6c1b288f893ab07fc3cf4775847e31fc2c346fb82422ff2362cbe508e91b064dd81ff0f651af60ff877489f713ec10f46bb847e2f6235bc26b07dd1abe1af835312211aa623e8c788abf048431440bd817a157a352c35f06c224ca34fc35f06c224f204ac46301291a6e1ac89668d2f0d7c1a988908d270d7c1b083531229025623e83d318f1019604a806489ab040c26a461581423272026c0970099184617a86108c27184c30a426385ce098a348c0b516891a3605a8c1c8cbb00b432e465985ba19622b4c0ad0ad1128e01184a28d0b06ec0c24681805a094233ecb6116b609e45274679854e08bc19c467787be000a339c45d070519c617e83b88cdf0704111466b87ea11e20dbc1b702a10a9615284148ccf057c29a4593815201da001c59300051996649820b041e1bea331c241194d18961c983348c2309f431245678bd629dc2b38a7a8bd718442f54661848208fc3bd465d82da06640a2465984520abc1484647883e0a742094645872e180a31bc01d013200fa2c8c3df0b2118ce1ce810c8c3b00e430e827904fa2c3a317c399067118b6190832c80cb0084032462997f60efa313c38701d518965ba828316fd188e1c782d4849f004c0068393049d019607d80648c3f28d451c8275146d187601c8037143e186613a8a248c2f05ec5cc461596ea0a145c0461384f209fc5bd461184fe09f45c34605827a15ca247c1af091d093e1ca824e8c07109424345fb94e60acc50645f7966a09f459b45eb96fe0a1c5c045e7891a16122f1c39906691776541811114fd17562ea8b1d01ee2ada2eac0fb01e22ab22e9c29f082516ae2d58a1113f603cc50745ab8b56280407b8a288b5703ec07889fe8b5317ac23c847b06a216a42d583f507ee0dd41b885d3060219d4341869d0b7a1a822e9c013001a094c01e803b007219f435786bb0d1608fc12e8b0d03ee2d1a2d5c47b06ea17ac23c85e708f616a401e803b002600342e981fb0c56189c18083710c6618a41f8862f04a618b412e81470b55174e2f5847908f60d442d485d90ba60dc42f185db0baa17742dec23f063e16f45fa45eb88f611e42f383510c4a19342fb85530bd607ec2e745eb87ea17aa2c9c0090002164a2fbc039006e151c1dd811701a5179e23d83750bcd17b61e883d68bd7194c64786568bcf179c2d48013001a17b412985ea8bdb179c23d8351007200dc326863f06e2034c322811717ed179e10d847b06a216a401c80370bda034c08b812b0bee179c326863f0b5e11943048481041e2ff22f3c5a9007a00ec13e82830bce2d1a2fbc01d013611cc67145ed88f600e401b85ed0c7e0dc406984650c8a04ac18f85af01d2182424085f7011601fc01d8037001a28ac1d980f7140601cc038838f0b0517de322847108f60d4401e803b03ee0d14329852f0af20fbc1e886568bdb00ec01c80370bce17b450f81f7147d17b62d4803d007600e401b8275144207dc52045eb807a17ac13e828315e117ae01e8037142a09d450945e387ea0fc42f145e78026003412945e38b9e0c042f145df863e0cb22d4c5a908f5172e045807f062a2fb4045807f0636171e21183148b8300f401d83ec8b7f0e4424345bd97be0cb22d4c37506e211e404583b300fe) (ReplayFast.packedGroup 6 0x359c180821d03a2073c0ab818b1ac62a12347c111019e29fa148c09f006a0b7402980ad151235a414885210952044453f8591061235922c8c439152d129e19e80c8815b02b45df42918a0a1a3c19e829102221a82148cd6905ba08ac282826107ba1a3c19e809f006a014c25284a7097e13642878bbf1ace020404183b5043a16441d98a8506f6055c14882fd03a135a60d68a969acf08740934d65819e2a4a350c0c914fd18161f28a948b2305840a8416982d22a5229ac0cb14fe07dc5428169019629fc0fb8c0f150913260fb8a848083026c020443384fa10ca0b2c1650a69028602886048013055c21c81b307be0b9c0508d6507be0b9c28284c904c200242c840a1814227ec13d8a93019e13f2050c0a103660564340c27d0ced0ba615e82e88acb0af454544fd83ee29fa219c2df0866159427e85050a3a09843508225044e0ab43408a8a886706b421c82df086535962b284329ac705840a24d61811e0bb42244a659ac2299413e8b769ac309d413c8a7490eb11f443a4b0b919a0d844584af78132026c585487588fe120443a456f8ade2bdc1598a908adf0ad41578a8e860f026c2b7830686130b7c1db827b0611147e1578307080e147c28782929abf056c0214307855e0c1a6aec0270091356e11782528abf084c2af4d598426082c3734d5784fa09d45334cd584163352650c05500ae32826aac2fd077d13ee10584fa8183015402c80c08ab7118c2ad4ce1827e002a572c05b00b2106a524cc271731038602a805919c1037e06f80e1091517562ea8ae49447021400582189437288c50d4a3b9476101c5244d5388ba31bc5824c5b81d2316a6a8c427175d353e1f78bc9082535361f783f89a9713bc00544bb857612ec1ed4c1998320f5a6a4c499007d351e09580da941f249c50789ba9a8b100c1f443e188de0f826a1cbc907dd350660783ee9a7f0d1c5e44191841a064269dcc7f198934d62bd8c708213057408483da8b1311a42c44d2387160e5c0754cc9890a0692011c0231a45322e19083d304820f5c1478cc898cb13a41b18afc83f30c8c0fc467785ce19da590c2eb04e1113e23e844e96370e6419d4ab588ca2fe2555caab01ee03c455a4aab955603ec58d4ae5951a2bac0798ae48cb3101c32d40c78176031a21dc18f03520732174c2e9164106ee0dd814c854f08bc153440b887619642054c39838210fa183c2dd060d30d613483ea97ab118c65a845508a6166a56fcafd07b50f661e9855107b112e61078c6509722a8e61382068f1700b468c466f8cde3212353c7870f1210ac3c546a1814230d2057c0af006e30e234ec0590376023a347c2e30456097a341c0af0786342a326c039006e193233ac20f180d142e27b850a864b026402040b7816e0c941a2464d8256034a315c0e317a916ee13c8b7887c716a435385bb0d42119c1f18683007a00e41a7835106d62a8c32686750b0e13dc1d6868f0c5a08fc34e461d88d62e921f1c3e30d4216ee01e803b07dd0f8e2dd85a90d4e11a40fb869d07a20f642a585510aae16341f1833f0b2d176664583e28b7716ec5e983510b521a9c2348d3b0bb2022c03f8adf03fa18ac34e8d3f1a821a841f9864d063611d430e8587046a34d26a0c25d0c9934fe69d85d9007600dc57fc22102e52b7e01c803701a52a8e2d484750d4d16ee2d486a7007200dc0fe862b01a634ec2ec807f007a00e4006812b15be16ec074813f15fe01c407b8aa2892b125423a4d3d884a07842234d3b8b5207fc3534615835a1852692c41d082933fe1f98d248beb01bc67f44cb88fa17d2169c46317f90b46169848505a10526265849d007e00040a44d39804a005a69bc46317f132ce2318cb283a7077c0e9808e9a6b15341ed4139827234b2699c3730c4934c610881c7043d34be240820f17f134b610b808e9a5704841dd4d2993fe240c1b289749a4f105434283ee8c27184c53d4d2583b2112a691c0a300e93486068810c9a3f0ba418a4d1d825e088a68dc07f01160c520c8c17b03212c36586835706c6224268cc05b1a3107b60dc81ec9a3308bc00b4d0f9a1e210c1b1885e9a1f0d846874d17811a0612002c0c7000a129268ac2f304d9344e076810696d707ec3d74b6994ae2da413c8b6a931b33bc4c6896e9a2308b400b4d0f86ca20f2686c7f506c21fba40ec7ff103a0d7c4064d0b85da0c52684c3150891262618f89889a0f03b40854d0596ea227c45c835f11a92dd65ba836306c22252681c4210b7d3406094808e99ff0e746294b0f83fe1d62098c2f9161d019e098808f00ce3152587c23b06be2dda515c3631135259e515890306ba259a586c88f06ba22aa4b1c96306c60d5c484496392c60d7447d4a1f961e287c13e8b0c99fb0f4c2704cfb872e121a649cc93173d33e6116826e88170f4c205498b86420c7c4c54cf788d2301a45dc321063e22ea67ac24119e931a6634862c985b30b42ca4cf5847e23da678c24119e133ce64788de99e308fc4754c3d88e230f2677c321064625aa676c42b017933ae124833899d300b40a24ce78282005a672c1fd0ed1338e146837c99b7108c16c4cd99832323a66bc46b0d89130622384c1088928962998be6817b118c51280bd0ada334e2a685d6999b0c7c63a4ba588ea2e942eb45858a5a1612649cc93194d332e120823f11e9330e1208cc298d3)))) (q (q (ReplayFast.packedGroup 6 0xbe1a68a8c801300245438003151a00f4651800305e62a32004c001152200240018a8d000e009c54281ab000a27ec0ac8d63005e028465683dd0a7e0f3c5478a97080e10c2018c01f05060102000c003151a00144fd8007004e2a140ac8d6300a60f745dc8a8b003e00042c085108003000c54682eb00a60f741368225164200c45478a97007a00046518a87080e002414982ad0b3e0d341e385dc80a700c45478a9700062a34175803d0002328c5438407004e2a1409e8009000e06ac00289fb02b2123c26384cf098a143c27a8183085e10dc18b82ad052a0dec0728634800300c454780530002001c0138a850356358c0188a8f00a600144fd802f0012000c546815907ba2ee4545801f182500060048007004e2a140d5800513f605646b1802f000100c60018a8d05d600f400289fb000e009c542815919462a1c1e783dd0062123c5458c1f003e126419282851a7e2a4a004c003151a0a445488009152e0b94313400980062a3401e8a9705ca2a3c61282db194612fc5e440038012009c5428569000e06ac00289fb02b2358c001827f1526027453f83490191027601384c880130b8c547800915220bb400289fb013a09e40e88565062902760038027009f2a140d5800513f605646b18677152d00260038009004f06fc0134031815a349417440278076001c00289fb004e2a446128a8f009e2a340ae8030809f009c548803b05d6023c00a8a9507ca312a018c027152200ec14682ed0d3a023c5438a97080e00c454a82ed000a27ec18d81d102c61742018ca950882105c0b185e0804f2a540038027151a32ac1ee8a97000a10cc4fd402787ca054a003ca89152a00c40038a8507ca059a003c00513f6056c5448031007a013c0038a8f00b606e40474007800e2a1c544804f004e00c401e828d0372023c20d8a97080e1782027ca8905e600c2003c027000e2a445448031007a2a5400289fb1866013c32e82ef086e2a2c547801f05060c1a013c0271511001e5448a95088600c41758a97007a30cc54381b10d1e1a441568007090e0b041638a8f15160b9420382290526144c29f84348063001c54a8a8d006202742218a97062e1a3c077810f0d1a0ab4173800513f606d4543848705820b1c5478a8b080e09e4149850304c1043e11582270a422a3a077c3170d1e2f12056c2bd062d02760188a8d000e2a4404e8a8f015a2a1c02c8c31150a00144fd8c150a12127c13e8d491abd02b60ba809d151e2a3400289fb152209f401880ad150a30c420d8659152d02b6003800513f630542838c1702b6123a04eca8d15220b7c00289fb04fa3524018800700b630c454280ad013a2a1a056c56f186502760d78d66809f06d40cc4031951a199c542803115222a5c00289fb0366056c00289fb1a921a02019c667150900c6046808b010e30ea013c16d1529001e54a816d000e2a141ee8a95004e2a5c1ef8a8d079e00c454884430d222ee417581ef0d1e314a018ca97000e2a141ef8a8d007a00c41798c328063352454a8a97000e2a141ef8a8d07ba0f3c547800513f62a1c0188a8b045a3452018c2e5050608a42d0851e804f001c54283dd0062076c54b83df151a0bcc013403187ba0ff454a4027807a023c00a826c800f0f740b34005952a2a5c5e08a891ad202745488d490a6a2a0c0038a7f022200c4170843900662a340138a9306120cfc0024027951a027454880271855001e003809d1521001e06485351506001c0878a81069a2a340b88a8f070e03b2003c007015a2a22003c00700662a32003c00704f63592003c5351506087416f803501de35a46a4804f000e306a077c53515060edc6b2404f8a6a2a0c10e82df009e1414253825e809f35242618126804f05a429a8a8302e22a3c12c804f0a0a05945448027151603bc1ee8c9f05ba06da013c037004e3462077c2df04ea162a027c535150605c454786a1098614d454180cf14fe044416f80351a9206b410e84a90246013c07781ce836f2a3426c8a950a6a2a0c0b88a8f00b610e40d6803705be00d46a48169036e137c0678a7f0222087425685e5153a17320dbc535036d30ae546800980122a120dbca83043a1852004c009152d059e0b381b68b232a2c00f828702b2164418386268d1f0c5c1ca831a8c6b03b4540460585da0f0c1d945998b3a2a4a192c159064915be01c84fc8ad30f7c54b42dd977e02046558157150902765cb8a94806714d4302822d04622a540198d6b0b32035a019c0110ad22a246b48535150602741188a8f00a608b45458a9105a215bc16e803315260edc14083050c6a147425281110b3229fa019cd690a6a2a0c04e8c9b0d1e0f9454b8a85087200cc252821d02ae30aa6b5c2f3068e0f0c34183b3176a108c1c782d68c0b34546b58605150935ae179826b069a13f26a4c09b013e35226b3c15b0005358e04e80991a932a0c29a89fa8ae7058c54a416782ce2a520ccc19903e100062b984a500023522350c165151114d629a8a948c4f0f3c54745218aca0c5a26cc009150912fe54b808d01020b8417382e515222a345478269097e349415283a1063512fe1d682aa896f0224042834f04d2005a148c2e1152d0016290851d096e00120e8c27d04fe2a441e18a92839f189c5404171806a0b74029809f052209d413d8a8b1526009c0b88a891ad21a3c25284bf09b2) (q (ReplayFast.packedGroup 6 0x96414682328213001419c838d066e0dac1a8862f0a0a3024084852105ea14d4441884d10b221bc43c823d00a60f6c444854b0a660c941468b948a6b14d42b9c56f0b1221b22b7c58910a211ac11e8ade8a6b162441f4521800a2c1419c838d01d618bc2828c090a6a14fc19b83510c5e14840ff875a8a43148411e81ff0ea514d6441884d10b21bdc17c823d09762c9c07b8af28a3f18446ab8a6e82130c4c20181090a0e2de40ff875b0ea608f43a845078a0e20ec17e884a8a0f0be418088568213220c4268859047a0be45bc40058a0a012c6048235005a06cc283818b027e147c198853511061d8c426885905f212ec1ed854d0ada15a456e888b0806042457c843f14ee055c05c800508a22c922b4c31303c2109422385659a820ffa29ac507027e14d429fc1ff0ea114d62828507027e08d41b2852188d607fc56f875a8a3f005c29086208a0f00b4282804b0a0e147c30d80168a4307fc2e4451f846a3024198822f10aa142c3e9884511060be4377810106ca1184030836908fe274c4398333076d141e01682350a0a012c60485070fb6188400b884d0662142c42c86f70a1f0be403084ba8a0f00b402582350a0e144c198850f0f92142c1a886e71902085465488408a27182400b450f8a0e0cc43e4846b0a1632dc373450b87362fcc095824b821a03241254507846a0d942358ade8a0b302443e850508d608d443d850715be1f4411a835119022fc443886ed08fe142610a8bce8a0f3024283887c8a0b302443e85050a0f04fc5874505981221f419b8b050dda0d443e8821517aa21ea281c8190fea203c67c825d17050246048841289fb13f407b80f315d913f600080f11571064626b819082c300940b0800489f72f04055822289eb0c8c16c44f1961a23141aa88b889d7118c232897e85cf0b9c46281ff0ed50b9e0fe81fb0f5500d601a82e71851137e19188ac89b3083c1e644cf8426083c61f874e898f131c264c7bd03f62372263c1ff03fa1dc2262c4c503f607fc38044c58d9e07f436344c386ae0d843d244c18f8a1d340e38778897f08fc63c86ba896f0d5c171431186221122259c89d0e26048449443c387860c4a256c8f1128a08fc4aa44a98e961d1411f8740894f2fdc167404986c60d843fa4005800a01220edc1db12b1127e151841a893300940a2418f962a07dc5aa4097842a1f32031cb6315a6063c5b640218042025c0c78062891f0884652443b88760412228c13f09462e3c07480ed0722300a21dc5a501d9014602881a9095110d605a831a827304e4111443386aa2f64285828888630f44270442f88c634ba20bc2fd087d09ee1f9827a815702ac5c742d780ba0b5a1f2c3010abd0f360718321068313c41034093805a060200dc093003503ee55a854108ca08ec17c835f035e0efc07d8340878f1a7c4dd43b781d20e221c3c48508250d66234832308ea16141a1405385f2014a1a6c36b05e609aa1a4c29b18b50cfe04b843a867b109c5f64331873233aa192c41d08250c5e01b8d3884ff119434a427b8b82130213bc22d067102960528c58818f044c063405780ae299413f827b04ee298a02bc057062e0a141408a6a862f2dc41438a5e80af015c5b942bd87a20d5c15e431584820d8469d417188c20d84190857f155214ec0b8837c86132f8c088430787a210342288aa685df109462742e99a3a34b2172c46b180d0b8e2338c06857b0af42ef407b896601ea16fc46518e50b7615e86ba85b70dcc5f842d981c630b2163cc3904450b0623183d11796138215ec45107ad0ade10a84d28563051c5a7405780ae2df2155cae102890a561d7808e8527104c20d84210d090a46231846511fd098e1e6857a84c306fc0a9425f81c6081a125c02301a508ae29d85250afe150407e83ba84531194113c48109f5087e240857883b7332c482823d129107461e8846d08bd073e1ac8bfe836f06dc369820b0da106de108820d0dc906d610a820f0fb506ce01e8d10835f1194198419994c60ac45304183830606643c941ad837e08620ccc78f030608ec3c241838cc21e3a0b8c2af17fd05a609d8167810208620b2c17b16a505665cc84eb043d04f620f85d2824f191c0c3412387e21302088c361180d043e2118ba08163076422340ad849618ba050c26907cd027601280d88123016c178808e80af29941418a6c80a70a3c15b81f8809f0d5c5144043846a0f6a020c29f188d00ce00b803184922c12017c47f004f11945d4400985a2109c155838f05b1001e20f8412800b02040a640018002001c542400189fa00040188a848003000400480b10192001401780270a02000400480b51522032419e800513f609f41318a968063199c004402f81b60d2c5464027801200cc24c800513f6056c0008009016a2a440648091000a27ec2ce8a9306962a3413e80428013032401780091512001c0274009819200144fd827f06922a4a003c001010215cc0a6400386b60d84455400180062a341798027150a13f406480011522000c546803d000a27ec0038027150a05646b18ca3150e01041ee848f183e1264004834b0b31002600289fb000e009c542815900022a440018a8d007a328c543804107ba123c60f849900622a2c0048a7f02262a0402b8347011e00b425b404180022a440018a8d000a27ec0038027150a0d1c5498bb70b21) (ReplayFast.packedGroup 6 0x3641a8810880af00dc01c80d3022e01fc06c835107c6015c084c46b063901fe02f8039006e04dc069405780be015c61085c480af19fc32f803b0bd204fc31081b50d6608fc084403b83fe197c02b83e3049e121401d807f05160c0422486c280ff07fc127805f0076088c08b805707c6197c17a8d1b0b960e6434c867f06420d7c1df854109ee2ab4359403b80be00ec0f08155001a051201dc05707c607fc32f8155011601fc01d831b0d860c0416e815b08062d4216ec1ff0cbe1b0c02b83e30602055403f808b063600dc2018a7685170a2c01d80371686056c52b424f82aa00ec01b824f148e0fac201424f82aa003416e848680af017c02b81370699015e0ff865f06d21b0c28285c5011601fc01e80370716348c1c9824f072a1a3c34c867f0cda015c23f846505f608ec1e4828b190a2cdc07a8b2686d307fc28285c50cbe017c03f803d006e0034286838b0726093c1ca86990cfe19b403983690c0231ac1e483cb00ad0da611d846508fe00dc10a806106d22aa41438a068a1b05541f5450580be0e5c099834d82aa0d32281c36f01a912662c785470ce110de18f821e87d700343018144869b017c006848704460b760cf81448577083c16c428b807600dc06fc15d01bd0a2613c8b3884b7193402f422584ba10ac53841cf847e0f4416e40d581aa017a0e0c38d067106a623e85e682f3082c103411b87a2334208ac47b06ee16a206fc1571489031650c82791605022631483e280bf022410c405188c6279a00ec0050096017c09f848106a20dcc1ba836b003a339c18b834d0072022432683e301a6061408b8051091e0b4c3594051807611842358051018a079c0b983f31a4a037c2fe85a30d55037e23a85870a9a2e9464786b880a300ec21b83ef00a1031624080c480a300ec24083f902e6070402880c58d16170c03cc4690ce9014602880790b2e11d4234868880f3161c2c6854d0926323c21f83010cad014624085fd0d0e11c42ff401d827e0504198850b00f20894025836b06ea0dcc1a8800502aa0fac24781cf0d621ad44da895b1336207c499873905f20184000801d046a0ce41c689a701c61aa200ec06105f20aec28a851b0a1a135c1458289032e065400e863704b606a404c81790936014406f811b018a04520e7c331027e142c025837306ea0dac0e7872f102a24544a685031329073e2318005027e012c1ba83310a16123c1b9801300be126424780a51a5a0ebc0e7894f0e66205c4d18503847a143a0e7c46309020d0407187350e420be40e7434186460d0224cc04b06ea0014240805f0e2a029469683af09ea2482247c20d041e1b8a1f5c46b027e0cc4285804b06a200142408c0707d6083410785090dae08f436d40a583ca02921f5c481180e08341078adf0db502160298085066733a419c408587d6014c025836b06a234cc604848507320ccc0a28011069a0f9c0a7849917b603240a680d3148e045c2238313082a02f43c686a7010902f628f8a770b762dfa042c46b010a0c743da86c1017a1d221f5c05300be012c1b58c09019205346748339090a088c10b81351ac2100a029c05f00960dac0a180170662014c13b823107361214064814d044604d45178413020233220a6cbc1091e034a029c04b00a62f041b580b984422d12029cc090096017c09f856507ce053c0a1836b06a234cc1118135025602ac5238017066228bc08b80530842104c20a82a11945014e00b83310202332419c82350f160edc029808507b6152c2a985330a8e0eec3d987a50f2207e43d640a5826a088a029c7b70f861eac3c687af00a61e62042c7b10f0a1e4c3d382f90b11017e0258c09002a0214670800b069a053405f84ef08060faa025cbd3009601f4670805f171e0362025c337005a06cc19a8399090a2fc46408d33000a30243c5804b01721414281813f0149140e209802d028a118429083e704c2144c5e0822301960d3c0c78a0f0b46140c40d842b10311416242802d036602e43c580a5027e104c282852182c63532282c46107ce09842898bc10446032c1a785048a272bfc06d4509841a083c36a4505831e0d941ad8b1709761fc44878ced122512ee49783598b461fda052c485005a051420980a484af07fc3c240a5820202945e0822101b5029611180a5034904060de8188817300b405c814518d6095c56e40b998e204d46858a9e80971e2c01681b301d6012c05c8101062631c412bc1351a15040609f810101d6012c11a848106b2095c4998739134e207c17c80e31561095e24082570dc608345e74359900a1c84284895a817300b40a280b9129e23dc39080e30ad22b74201896106022cc205cc235017224cc12b871481730be405c8739134e038c2b48b2d16620a3c2018325138502e617c823509020f6c25d854d0ada02e41078bce8173062c2b48add08061cfc5988af9017210fa12bc20f021312045e7404b846a1cd44da89a3041e038c1ed8aa30a950016025800504ae0dcc06a400598121414002833706722c14317836b071a03ac084813f028201e41ac8883109a216437b87db047a0be40308ac500022f1c555435982120014282804b0c5e0cdc1a8836b06720e3429081410a2614d4307885106b2339a289c33706d60d4441f83590a2514d617c85728a432104439885305f215ba1acc46908ea161c2928359172a))) (q (ReplayFast.packedGroup 6 0x14105857d0aa2090465381fd12790db6645889a856724644978321175a24cc10687f703fe04fc3c2429390922114420884d0642045463a425b841628d2045c0ed0115066e1d3890e822b20f4687810986ae045207fc3e707d22eec149408b8116121408480ff08262eec12740ff8212066c41d80ff05220acc477825b11e10ace106813f0fd9066e0848291033623fc48080ff107a096c106813f0fdd066e084819b04820acc48d85ed0aa614ac23d83510bbe0dc44844369800a279a159c1090336077623d835118f9066e0458109108a066c48c832105220e1c146803a833708343fb847902a304fc1fe410981161214084841317760f9c2908d408213022c1488005021223ac47b883b11ce23bc478832108ce0f442dc8467041e1c0c1cb88ed06c2165c10f858682130fe4045824d0522001408488fb107a241447f8907120207f44478151051a2eec0ee85950a66066c38280e3070107764808905041e1c141cb831311fa0bf45988b7f04062d8c5c484d107be2d420a8c905120e07f444788fb000a0544028819b073e1c140718b2f055e0f04598419b800a0e5c47e82fd025619ba0a8c905041a083c3f78705072e0c4c47e82fd16f22e1459882b304062b4c0cd8b6282130fe41268291021209045948151123e212c49f893701c6119c3898315072e24a20a8c241000a054442089211236119c0288315041e245c1cb870882a30904594832102a2038c0ee870f072e0c4c49282fd16f107761e885ed0a960014237848c821300144228933125a04241cb870d041e12dc1d3890c821324c449183610932165a045c291000a022c1468bbb0212093c0ee88eb11ce23bc478832107a20b5655f837c849f0fbc3358c0e83bb0034178805b051a0a4400281dd11f620f448282d518be1fbc127888f1a5a11e41fe813903ca23f411182fd022e0ef2127c905000a2d8401d8c1d064623f41b688f883bb0a4400281dd1082246448d8cf10bda152462f824f0fe50776146829106d20774120832108f60d4431684b10a4507761488c5f03b90da61908005108a211c120818587a211bc60c4109821223dc41d88e708d606141068c5f0fd906160028111180e23b41ab83a711d104260458bbb02120f9c201800d17760fbc02d82f1030a06b21a6c845109a210c193c46b06290426045810912320b7647d8921123633c415e84671212066618a83a7122d04261488005021220f447f890103320b56106848708421fba145c46707a23062084c32105160fe4146824d052204241208b2916be0544101803a8213317c084428b8822121a12dc0050331093e10684d2848f083410587dc83bb11e40ee83fc8273003469681e5027107763fb820d000a1654613820701c605045f2870c8117022c20d41998afa15446474185814a34b20a8c241109a211c2338315057a210c08ac3a7107d0426002884511fe1fdc499892d041a119c25b811101ab24341d38922815f082c028408b837a121c210818480bf048402f407f920e33d4499405786d63202025c41d088d0016240847f108200141d28842800b1204025884d0a7e12040028057104e2ec403f404b801a120402b882708fa2124002847f108210743068a3902460ebc3a88847042e051c0a88bdd08922784057815d13990016240847d1092001420f847f17da2102002c3b506261204283847f10820eb40258481107e0ed402b8827109a0d6c4fa800506f101fe045847f0902210402b882708fa21241d7860d074a210c03f8435001a12046968221014e276c283829f083e188a03fc48108fe21041d28843011601fc426847d1092035420f804b8096302441e40d5801a11fc2408841074a022c4258057104e11f442483af0c1a34b409a89d913be10e44ed85d30625022e006847f0902210402b882708fa212403f884d075e183451c841d02461d4442382171a5a051c0a881eb13ae315c224407f890211fc42083ad107e11fc240884108a60e94421835b0639015e240847f1082015c41e8c8106ea01fa02bc48100ae210c204807e80af120402b835106c211ec42640578902015c03fc1fd1099015e240847f108211ec23c80570dce01fc3e4833d1076211455280898a8234aa03fc4810dce11f4424847f10822114044804b071e107c03f408987e2211c64785431a5501fe24086e702420c9c23e884908fe2104425804b053e0d2402f82f5059e0b54015825280bf0efc2ba8b9a8097120442283b5064e20ec2838313049a012a02bc327090211f4424847f10820e446438487083e20ec1e18507049a2114025c24113dd00f66a887c8807711fc5d54039991e091a01bc199140d004e13c8b4a801b0454006807f002600ec01c803705160de406c40138a060f8c084800d80ae00ec2f4816d001a1acc00983510cbe096c2318039006e188424080d300ae017c01d85e903ba18042e2821503ce1b0c08b81370111004e02f803b001a17a401b805703ce022c01e80d50cbe10d42b3400d80be00f401b8013001a0b7412d804b01aa0f8c12782530c26015c01d805f0b9e16bc0ee85ef042a2f5432942dd85ba0dbc08483e285bb01fc01d828b06f1093e1b283610c7d015e127805700760a2e01b803901b20d4402f864d000a11ac14585a7041e32d42ed428b803a017a127c0570076017c00e85e8821300dc01c80d3022e) (q (ReplayFast.packedGroup 6 0x4560b880051aa2045438a4171841a083c3ff8d510e290396148806702fe0394084818508d605c20c2c00509a60c8423582430222301c1e98185083e072a0c2cbaf1742001423581110e160456071802681cb019c0bf8109041a083c07287f31aa21c22072c067064208341488005022a11ac0c287fb07a603920c2c46b041e109c6a88ba10e221c2c1e9836103310456190820f083e2ebc5d0870b08d60d8423a85870a4a338c2094109909a045423580050222301c0848842822b210419080fd88d603f44248115174903f6235841f175e2e843738d0f1086125407e831c82ff019c1488845126605f406ac46b01a905f6106820f0fee354438640a9848e109c0544171800a04446038917074e258a054c20b041e2ebc37c408b942a225a033c29100ce022c0b8817d02fe23cc47588e711de0c840548be911e102a623780a882ff022c033817102fa0a440c288fb107a23fc4818203001a0a3c321800502fe07720c2c08b00ce05c40be8b57049a0a440f1800d04b624741e98a390f021924120800517d2246c0c281470bda0c7c2a5814f1212155c5a483b11a5a0f84040840703122cea12dc24119160c84002818517d224d20f1c005123224bc190828f153205fe1ea82d482fb10742f882171a4a2f6c62f8add02fe0e7c176817c82e3022c033829102e223ac4738321012a078c4794257991e070c0c8c1910aa9078e446883b03c623c41f88237835a0fa20f1c20b099505fe00683a918c6078a0b8c08b00ce0a440b888fb012a240c41e888f02fe080e1918beb11f107764808123084a1fbc061c37d0a72030a0bfc20b175905c60458067052205c404a817f03ba090448e825b1125077612080050642322c44d820b03ba24d455e847683bb082c1b4417f9082322c4244171908a225c1058919064202540bf415197d6243204ac219037a3492045c0670522022c47588f711ce23bc190809501fe039c47940a987a602a204ac32111de23dc47883d108ce025447980a9800a039204ac8f711e2119c47783d106420014624828d0649022e03382910116054404a8171042e0774054891d11f6248467883d308d6001418a8c19122e0c7c1d389088153003410b80050406240c3218907051e0f4c2358c49064623e41d88d2d17ba168c3f7842515ba02a40c481a4840708dc101424388d6153a11bcc8b08d60c5449383a712ce31f20eec32517762aea0b8c09505ba003404a829102e207744818643120e24042338237064623e41d88d2d0b461fbc69e80a507fd08de1e9819a83bb0774101cc8b127907761908c8b04820014145893482e30034148841d0be205c40ee832311f20ec41d38d2d03d6012c2248d3507fd0776483890107a211ac148819b800a33620b8c00504820c840b88185127105c620e832102e211ac18a892508260e9c146890f009e148c2998b9482e30904002828a812b246447f8933064205c4497828f012a335c1be4199843e33120b8c171064a2eec10b8aba82e305c4499846b11fe00140cc8111124506664998257001a107432a81e7153e0c441858d2c82e308343fb8d3d027e0ffa0a8c08b052200140a8891911f62484449820b09a6149c027890919e200141d3891706c20c220a8c08b02a206640cd836d0482082c6458005127a05c455481cb877e249a0ccc1990337241c0fe888e8333019c0cc80ff864a03fc5dd83f31a8106660a882410332227c44c8467057a224418a83a71129066604582910416090400284d31552152455385ed08aa24e418a8357033624920a8c08b00ce0a4447f88970642082c0a8817f975a24ba0a8c93304160c8420e8095064a0a341be85630d89025649986a5012903560028bf90b0e001423a8111012b0d5c06a408b908a20f4420884d048220f408a862d0a56163c33440678116019c47988ef1906019c0458095107623cc0bf888d0c76083410787ed0e0611e40a8866b181e12ac0bec00d02f905fe477820b1905019e045809516ae0934148817f00ce066447d8cf1123a28d40068649041a1fcc23d847906a22b6c18f813f12120ff40a18bef002d0666033819919060254033819919162414321828f011605fc105820f111e1c1423d8351039623f417e8b1d06e223e20ccc0670116066404a41cb801a0ea467d83b5085106660ee890280cf022c04a817f052223fc497806712320c845d64067801a24641478655041a082c10787f7112e1c3423d821703320ea4033419986a224c449182fd163a0dc4486417f9092211441e8c8b108102560458291012a23ac47b88f311ce23bc19080e787a6001423580e587b212f204ac08b052200140cc88fb107a190448189050c7a23fc14780e5111e039c2ca80950a6605ec3f78381172a038c47c817f0e09039e002829111f6190448189050c7a23fc48380e5111e083410787ef0e0a11ac073832311f205fe0068643076205f60e982e881cf0f4c14784bd0aee158429d8c6104062e7a072c28f0416165451a80950ab614cc11b824302fe05f421681cb07020394073848a83970bfc0e58c8483330a440458293056609041ca8921123a329c2a9852b009e24242358198872b0a44045829305660e541b683bd0642090451a8241000a24f455089ff077f0e9c4b343bd841a083c645800d0cb624f43fd871108d60c5449383a9076b085c03343958522) (ReplayFast.packedGroup 6 0x145508235000a15f42a8848309ae2fe42a084f908f60d446a8811d038e34c408b863300ba065a08ec7f507720bd416785d70ff500e611a8291000a15f42a885950aba2fe42b682ad06f633742b8843d05ea072416784a90ff60fd420587f90a2213fc01c407b9aa202a4002889712461fdc0e38b61090615fc17a84d70a5601ec1d6890c80f735443fb83530bbe08a411a8117059e18cc497805d02f6064a01ac0d5007a0a4401a80e500f6241447388fd183a11ec1a883b90a8215146978493023a1c1203dc0e5006a035401e8027052200141d683af02e211ec1a8807b11d223b418f82030e06083c169859518e603c45514203801a18ec1c8812b1a5a088c053810c80f70904552852f00f6244c51485290aa22a9c2f68caf040624da03dcaa50a8214bc120807b040a242c2948551154e17b46578925040709641274171852224c44778923121a0bf41a983b90a82151469784930e1a047609582c681cb102406a403581aa00f40138291000a039401a890511ea227410583a51252134c293840d184500d607280d5007a009c1488005074a0eb41018bf90a8200d447388fd0b6e19c201ac0050522009c1d280e5007a0eb410184d30a4e00d404fc88d112a1a5c5148890806b00f406a80e5004e0e941d682910b6e001410184d30a4e2fe42a0820511d223b41dc8bfd023a027c00284d30a4e177c11c831f17f214bc0b88639000a086423881a70b7200d41a14205945219c448542038416223c44688950d2e01ea0eeccc3146a249a0b8c0050ae2134c2938a290fda0014269852714522fe42b6843d039204fc3bd40e5807a009c148800511fe24c4477889704162fe42a083a5075a248c48683530ce1035601e802705220014072838f01aa241c0b883a5075a24ac3498915063e2fe45508541046a0ee417a82cf127a2f142d187fe81ab039406a803d004e0a4405b83ad0d2605dc106810902fa11ac10684750b0e163c63f8547046a0ee417a82cf067a1fec3f883d3086d01a60348c0282fb0cf43fa416b83fa3412073c1fd1619039601380e7120a239c48380b711fa05ac23580e481cf093401380b70626039c47b893f00fe24ac17e817d02d62dda0bec3ad06f1039e05b80d5007a009c14880e702d70eb434940e782ee0834107816b0fda1c0c1c88487084223cc073831f075a23a20b5c24102d6019a085c455180d035601e810b02fa24cc47f829101a9042e47f88ef126624c423580b71246042c072c49908e902de1d28026807b009c01e819b007a039405b8027075e20f4422824d107609040068a390ea2183423d84791a5a0fc40f58847028e2a746078b3f01a2072e0ae8a3e816f211401e80e5004e02dc0cd883a816f20f42db8827074a210c5528541075a34ac41f86e7063e0e4463a8c87109100f60728845004e212c01e800d0c1a20f405b883b071e2fb419e841f0f9221241d78d2d026a320c1118215014e300c37340b7874a210c2db807b848231fc2a08670807b211442580e5107a009c14881cb0b6e0014413803d074a210c269852717f215b42a0852f09f2181c305833d0f922e6c18182f7075a20fc69882191a56177c6468471023a069c12280b700f5072e4258827108a039441e802710760e9442185b7048231fc2a0856d082e08746aa419b88462fb20b5c45508ae03f62fc83d681cb2134422802701ca11ac41e8005074a210c08880fd063e0eb441f40e5907a009c41d83a50699019e5528cc4804f00341488067004e108c07281cb0942352c091819b02d623ec47f87051202080c102416b8336019c01380e5052205aa0cdc26b107905ae2118baf02d611e41f88243123611bc0cd831f03b9066e1e8819a848711e41f88423175e090c26c870e84d7009c072806705222114420800d08461834091884704870f44190800508de33620f4c3d103d108ae0e18228840b0f44237851883d311bc15941e3861e07ac224417788d605da0bfcbdb1a4905de0028c06822b0f4c121410b8d4a248a06ec06f0bea042c14680dc81f3108c19282bf088900ee0068177061a108c32383a7088a11241d4826b03d2349c1ff402780ce0a44013883d021223ec002817f022a1fba013c29100ce03940e580f9004e00141158beb03c6142401d87f312120c7c23882050b7224740cc891a80771424190828b083e00ec146841285171424145420582f6081465e84ec8567153c2768206852731dc103428b800a0b6436a825b8b461c42115c16b073a310425d4027908a210419087c9000a11ec1a881e30dce085420480271085078e1ce812b1a2507765f5890881f30a4403380e5039603e423c81e30c9207720f1c2910642078c107800505b1078e23c8d510b6207765f5813f07fa00340648143002e053411181351a5a099c6a0416b923205f41e6870c81f3109c5d0884310820c844228d510dce001423d835117d620fc07a8027804e0b4c07882de81eb03e40b58c910a4603d451240f981f208ac5f341cb81ca11ec10c808d06ee0dc41d94199883e104c5e48d26831306442eb41858b46226a01ecd59042200f2072c06701ca23ec41e829102fe1fbc0848005022b168c481841f175e04520bfc109000a354408accc70e090426106820f0fde354438240e580ce05fc08480e5124205c41908291000a04543ff85a3127a107c5d782d90e29))))) (q (q (q (ReplayFast.packedGroup 6 0x27c4134139810204ea01bc0370bf60abc15a8a0a806700cc013817d0271061651180a682fb0e6c243839b160a0b3461741398066009c2858033004e0e6c243812b021a0684111411d875204e2019c02716b6009c2da8027023a0e6c0028b05046a00b419a803306a2022c23183db0aa21634334884d113e24fc49588f7041614f20b8ccf7112100ae0158d0682a3032406c406f80de341a091c247104e08443e4411f82de2d1208ec2db004d046618f807a81230ec4053400d801a0242029c00d00a5021600680848213003464440d5801a1e2a019c00d006502de0068d60815300340e940a7801a34b2047c00d1a0101e60068a9c80bb0034673404f801a328a01ec00d18b900e60068c56806b00340474017801a005a013c027006a00e41d78d4b001a34b409a8a9c807300f44478039006a28e40fd877c807b009c1d6802700f20e3c02e803d009e027c14880a901aa0a44013803d006a00e4027809f00ba01e41c5838f14722fa405480a7063e0d4c05b829103f60462054c485070a104a03cc027075a017401e804f013e00d40138039052201e41d28a39014e02a45f48109112224443bf890f04ae0cf43f8410986a60c7c211809f0212226c44c83d315b608d419e87dd02f6323c2a585550aba135c2078195051a0b5a084c00509a6152408c811d02121c3c301812104561fe2084c00507a60c7c084411d991e24d208cc005063e1e243c383d3021311b45d340a98522009c01e80350072013c04f805d00f20e940538be9015203564748a37122102de4468c75113502a61a9831f052200142698aa10a92090464784ac814f003451c88950ca2249c0ee8423024624943c1825702f901e6006805d007a013c01a8027007210742f883a5027a048c04f8291000a02da02ec03902a2003401a80390caa01742428123125a0a4401e804f013e001418f846d00f217cc4974079806a01740138385192e311202ec897004e00f401a8039009e0e94491870d024228e4301878504561fda027c035004e0ebc01e82910722180c02e80790722180c3f7804f000a223c2ca8c27190e185c481405d806a009c1c88603075e017403cc00b001a04ac54e405d806a00e40138391007a0a4403c80d509420e9402e83910c060eb412380a9000a134c2ca8527184e28e4084889111d22444053877e82131034446861711e503560068291004e00f401a8039074a0e4403c8603048e001420e85f1075a04f409180b789a615242938c8f023102a600287ed12ca1fc202ec3910c0622543fa805d124e02a451c8782815300343288257014e249447684230245029e0e181910cc501e63018247000a225c3fb8c87125e05ec034ca490b2900e60138035033600d401e8027007201e4382820f074a01a203cc391074a013c034c3ad120e001447c869319ed013e1068487084a1fba01cc027075a02dc01c8069007a0a443498079009e05dc47b8915199a24f2027c005041e1c5438187070e220c7c027846907a612342914079800a24cc3868079121900e60348039049a00d401e8027083a17c41d6811f074a1a4c1bc80a90a12029c0bb88f700fe1ffc38a8061158d029e2c98077014e1122054c00d0be22b742bd8a9c80d3009c1d68027006a01741d2803d05221a4c0348109015200140bb8915127a047418f83d30a5611c42bb40a9800a08343ff87ed0ff61fc412083d3063e11a413f406980ba24bc054835880bb0e446434039807a009c1488039016e022c02e83ad000a027c5fc854109a6149c2a4869300d204741e9817101aa22320b8caa711da34ac381409f8416083c37c405d8522009c01e8035016e022c1d6800500ba091c04f84d2823f003404680830529027e293811d03fa027a08ec8f7122a1034495411991e22494206890e80bb180c1c283248073009c1d68039021200f4123829100ba022a084c027006a02a61c8860280bb02a402e40e584820af2054c00509a616542938c270152223444f80d5809e2242054c61700d323cc49e804f122101763ee81fd0ffd00e60138391190e00d601e8027006a00e447f8109027a320c4814039804e035401a8039074a01741a4847909aa2fac00680c9075e0c5c06981351a59017600680d5004e00d41c78039074a11e426a83af00d234b201cc03501aa00f414880050152039402e8039125212cc23d806586a22ff201cc0e500ba00d401e80d50152009c148800508f611e41a88039112e1be444a842f0906150426b833d0fba01943b283f5113201446768235094e226a032cbdf190605d4020889a8073035423d835101ca017401a803d01520ab40138291000a04742bf852b00ca00e40e38b6104520bd409083ad0e0e177c11a82cf04b500e6148802701aa00d4156803d0152039402e847b08f20474032835102e2001436a81210abe08a421c81c90e820fd43fc80af0472091401c4065800a120c26b8bf909f20d44325864f0fea1c2c0e38b610ae20b841d6890b1a620c7c08f811918e60c14032851d032606c4252417192461c343fb8121038e08a208ec035067a009a02ec035007a0a446a8805d113a1ff45d7841f19aa24ea02ec0351aa200f4148805d0fba2ebc20f818480bb0a44013803d006a01741d68d510fe22ebc20f85a3122101ee1e8846d19b1017607280d5052200f401a80a9004e01ec23d8351063e) (ReplayFast.packedGroup 6 0x44437e87e308fa118424184f300ae078a088c35108fa11841b2857d0a2e015c19b823502221be2121c1fd0522000c5f98b748247090c105812285b307f415cc2b9052211cc682835108e604fc19b8235197e131a15cc2b908e604fc26784c4857307f4148813f05720d840ff876e857304fc0018bf303fe1da2148c47d08d6301c23582d8800707f4001428d825a32520e9c0e302f106a62da82bc83471c8c393825d0e0904463ee8893111a0a3c15c400388e6000c08888bf098e22c418f8357052206a446b4111800611ac6698587161a11d2051c8bb0519000e6998b93000611ac23e846108ea161c051810917f1028e239813f174a131a001c003025a0e5c605810d020e074c00b80c901a6028c251845100ea0a44076829b074609c411981a3175d000e23582db000607fc17084750b0e153416e811085c311f423088af117a1dbc18f8291119e23341ea8cd8822311f423581110bae22c216ec46b05b6000c16cc4750b0e15342eb82d88487090c3f142db972611ac16d84750b0e11f424842db88d611d42c3854d00860b662398195027e131a16bc38b0c050b564a182fd12e10b3e6748b04859b26044a38431120505963f088b71166059441542b3841608443e5426b8fbe083441441e3918e082441841d19022185c43641598846078a08ec46109d5035e24082d88143082c0ac409788c60742024c049103900e61488ce102e200e2024cd0d00920d94403403980720a44670801d08e6047434940398522025c01c812b1822050467080a1002d025e148801d08e600e4095809706f2032406b409799c2047201cc2910072007409f82c7012e0acc1354097859a083c04b42cd8dd2083436c42c7858e085410686f2858f1f5c10786de852300e41638351027e04245f88291055d0b1e01c813f021618740ca42b3800a319422b8ad6855f0ab43f0820d10550ab6108820b0f990a461b180048217042c3f4820d106d042e108820b0fad00e6085829107e633840f3803918e10a4608a810a8073085c01c844a84af08fc11e884e822b0fcc11b410b8216338408e810b003a0a441568b9d055d010e0218b0482170a4408581151a6611ac10280e7180d04562358115173a0814603411588e611ac230820509a6301c1a88257190207f446488e111860c8c08a410b874e042c148820505ca07f44698361116d042e148820506d60cdc1b38235179e0014085836513650abe10282e4821708140858461040a166c339429188e60a441578ce1023a00740528693014e0ebc43a82e4855f0a4415982af05ca34cc07342b385220aca15ec33101590ace00282b308d611d414a8586806316d4018805c852b1534230829517f2116407f887518de0702159c1fd17250abe0fe81b685230a44156cce102e30ec40b84291874e0a44002816b052b0b94240845308fa03fc23a877510c50a46002846106ce0dac516838d066e21d411a8bf9179e15045088365180102b60568016851b137c455428b83fa000a135c26b0dde08543e9426b841a083c36d425b84b61bd410686e084b7083c10a87d883eb0c84265419d833a07d212cc13701b5095e4d9835b1331080e21281a082a7054c0b94079876201e20c9c1930422082c3ea412f890211f43af4079812204bc03c419584060652127c24f0dba083c3ea424f842a0834378424783fa233a0bbc32102ed090e10688308473090413f42278242089a115c1ff03fa1d3a104c17b01c60822114c427186d081e1d280ec82d711cc0b54205890211f4443406586de0192101c20b04221f4a0f4c23b12b1077609a807883a700a408641b7890211f441b4133898604ca0d8c85b06b6217a001c003117a0d5c45741a1945e069206cc0d90156035a0cbc083027506563f2820d1065064e3f3820d106904260db8109041e08543e341918022051207fc48101fd04ce3cd835b0f39048e10887d08213084c0db408b8902022a07fc47d10fd027e0f38c7b0896108c2bd408b841a34da032c13306560422019c397025a344a013c17b006500160138c09000900ee1918518800b009c00e800480670a3c19180e314020e0a002c03b011624cc0198027113e24ac23180ff0e2a0484426809f000a16546138065032103fe426839b05de321c3ff85a3127900ee045802706ce24541b98c8112420c8c426803305b61c540718393013e24cc301833b007608d449e810f192623da045c08b03fa209c0138033013e11840028595184e03fc1c6889301c6209c0138033013e081a07fc0270066027c07f81fd000a28b4448856b19ed022e0138033013e1184002808b03fa1be41cd8c8708d6226c1e9857d174e15446a9409f82460bbc04f40ff9a66009a01dc02706ce24544908323109a118c0198005007603fc0f48938806700cc013801d803a02120b8c0a5014d00ce0c9889d112e209c01986f9013e05c40138195112a118c002857f0a763204449862b112228b42f18337090a223411a8319051e0a34209889a832b05c43128026832705c423d8033013e05c401380050116118c0fe884d0e2a165461381919902097c490417781c62e7a0b8c02706ea00cc04f8351004e00141b5817702e2227a0bbc02706d60644019809f06a200140458463032605dc37d892a82ef00cc04f81768327001438a8cf70e0d06461b9802682fb2c8c10c409f9ab2)) (q (ReplayFast.packedGroup 6 0x4401f8071978213ec606822308960bb404f403f802211e400f4039857e347a008c1250036004401bc25507ee0062008c011003f0534606801986f20542008c00500360fc400f8039029a088c0a2801104de00a400c8c0f19d2352c09a8473043602dc009818500e60bc42118071007e00dc3ca40b79a96088c09a844100e7085c05b407182ae056c5288a5714a6297450282b507be12b201cc47b00360fc4239821b003e303c0a2818719d2004400c802904de05341118135019a00140c282f105da004c01f8038807b2cfc13c8b40807307dc50d401f803607846358425026a04043018203034a0b2456e401b803e006c5e08c0c8037006c00f82d900420de401c84fb027e062c08e89c310461cf44cf8985127a27e435d8527056d00e600f816f09f6007a010c4fb02de11e200fc01f00360b6401e8379034e05040108a7b19c2005c0028039049a08b405c85ea807b008423c4013802601ca010c03d003606ac23d81a702aa086c00d803d02da303409f816302820de417080a5044601c4066818705720b1c07482dd0042001414b82bd046a08145e789c0834f069c23d84030132036a100c73d130a22241e689aa834f069c23981cd803e0de20d3c01b034e06ae49e899f130a12fc4e141a788f2001400d83fd08060ddc0d38b45042e04d41798034834f1a8c356867b09b61afa0a6c0c9029902765bd8a7b0c260a0c5908b86807329ec5bd828305fe2e1a00dc01b007202740c5c47317820584606869306f22d5406481f7162904960b784fa8137303404d409d807a006a01cc01b08e600f45a281370d260de404c803901922c540fb826116a9026609b83790d2629ec1108099019202740a2409996de02640ae821b0316303c5aa81ab039a137424d812515f502ae05e8004807b11cc1fc80390805006e00d8c0d1782007e09b8b448037086c05581550402139c24e84e509ba00f409f8141003e1a4c1bc81a7026a01c400d8bc1030e08ba00dc3790d26055400d415f83ae057c01a826707d9069e66781a6845f2b545b2833f16dd069e01e809a803729ec00d8ad48157007c01e81a7015604dc349837914f608845b7815d0f461eac3c68ad90f79069e27d8b4482930bac21a409b86f2036a00fc03d01360fe41ee813f02de05040b6815504363034100869306f2138c27284e70a02137424e8149044604d4038801f0302094c117825b00362b3c5688c151599052604d816d018f303417f40b9858a313204dc403007b031c27d803d08f101ce0398a44807b02e401e4073947e09d4520403d8656031c080800508f6088c09a833b05960bcc0a1818b181e03a412c8bc3019a0d441ee821b068601cc01e8583034e0b0c127809b02ba056c18c8b428137080427284e709ba12740a482db0506026c0e68b3e829305240fb8af685b72d0c31b8aee849f0bbc188824f05b6055c52a8a5d080e292a16dc2db06021ec411f879c868711ec1118cc91a822f241c48bd6859709345e282cb19910cee607814500221adc179c2f31a810cae06383fc807f00fc192c15b0027004c141827d168d004e0098b4c863b281c506827514110c661418b3e862f294413a8a52862328ec52142f784c205ca170c25905c1031e0028259018d0bbe5268a69080e298201fc20109ce127401f801b01362b2c13c8ac485d30a0c13c8b1085732c64188402194ae28c45278021142d031e0638297852e11ea00fc25b1582006c01f801f158d0a5e09f82e1052e10a40a0813f0cd6121c1cf800b002e0e1415c42e1814a2f0a14bc141014a04fc03882d100b6005c14b80a685bb27f40fb8a02818f055410d820109c6139c25a849d08f216dc063424f94f229cc2038a4e818f05bc126824f071e0b14063847a849f0934626824f08f5096e53a8a590c2a29f2127c14104a608bc1db80c6844b0c0417b40c7828203a409f80a500e205540b68223022e0334188866b19f208d412d824f0856089451380c71465093e23e824f05ba25cc17789ae85bb0c044e8862884b70b7412d82e105d10c46560801b024a0002187c7ab04ba1efa124c24901590c365c58b6f08722e1a185c86102f62022184c17b10190c1639c888309b2269a12ccc0d06ee2f0412c42ff85da02ce21a80b304450bde633843e85df2b5c634898885d311f44db8993125225dc1ea831f08ca14c2170c2e112fa22041e689a485c3329c2a5853305c2262c65c42e192d22194315896c85bb1cdc3968ad90e510b6e3d087bb15b21ea216cc2d91222240c1a9892685b30b64357835513210b6634d8974857b0c044c88975097e26c215ccc9b04650a56232857d0aa208fc1eb845d15410a4612e84328487228c12088ae83c713a4002410b99fa0012045c8031016204c5fd87fa800707f400188d90116000c2358243052222d400181b703c6042c2358c0706ae0e9c460429182220dcc4608b1b113608d41ae8ade8117000c46c81e30fd211ac4688291116a0d8423a8587011620da148c00311b2090c31882bc8487000c45381e308d6090c69988b51456019a121c46b11a2042c0db8c0706ca226a0f1c1fd000604fc35e405786ae019a001c1fd00060e9c235800300ae04440f184731a0a001423a8ba50b0e065414a41e380ae109c5d082b882230e64516405780ae0e9c001405783fa0a442398d0505b2090c00182910212) (q (ReplayFast.packedGroup 6 0x20ac4148067106504d62358461026a12045fc8587051611d209ac1fd106a20ac416882910660c1c418405f8016000c0a4805f07362c142da802d0269017e00580030212052403c800b02b2057c172401588fe120400a87cf10a61bac434882f10e20d6c17e805e80f30dac03c415f88e6002c589415988fe12040fe882e8293040c005800300ba048e5ed849e816f048c0ca82af064e02da059c1fd106501060ba804080e701cc3f580730165050e30f85f705060a2209bc8e319da1faa092c985101a219c30b88b8805700ac098401f803e020c5bb411b854e0eda080c125020103862be811b01c1049e441817b103d03be1e38294819703bc42c40c5828204fc1cb83a1024d01d60628b00804731540ce80750046032a09ac13f02630074093c0ed17c9049610682111071047e096811e82031f6c10587ea81df22a4402861712bd03860c98cbf138d036e4c2830910cd032e0408152818f15f40d78aa10aa20ca205ec05d001b049c00640b98046348205bc2b304d502ce10986e281570a8c11940a992f2261c17e894a814f118c3328cbf13ce2602043c0e30971020e041808712fd026e2698a130135029623184d319062f3c2a48ab70599026e4c2895f193a267a04cc083191e329c4e34087847608fc4ad4083847a08fc4a5405b8106016c151801681070e1c1db4079866a0cdc24280d508250196081806500b901ce10a82110e01007600b8127003901ae231859a80cb0e3415183b6806f09c468b803680c7175c64789c6809f2b0c16f4049879a268a01ac30512fd009623f848110f100760068016803711fc2408872802b11fc2408876801b0a74623400b809e026c0058073001900465aa815716dd002e006800b027e13ea005c00d09f600340b08bc1004a002c244801102de11e40028017186a007408e8bdb002a2ed404f83cf05a200fc11180cb01a2063c024801b003e018a00ac223019603441a7400d801a0044032800d0022005401a84ef00f100d60088beb002a0034008812b003a351c09f80d3192a100c1a583130149005600a8c210019005600a8011001601e40064015800a002c01a808319d2199c035801117d6100c00a407d83d225f2038c97104762542035c0ab07de0ff201ac00d0022075c0f28141025610ec01a819d07560e74689405992f608ec4ab4055847a08fc4a0400d801a013e1d38010801b00445f5800c803734a42d18d0e801f123c0da86f6801b004404c800d001e01f4070800a801f006c006c00d013200440078055009e0f3c038809f05a200a400b8265016e051403580a6809f02640078055001a0044134809f00ba100c00282ff068e013a02ac05900aa002c66480a8801f003400e80990292003c266809f05a208c402e8403000a005606d804e801f003c02a805b03020b42006c01d0132004400a800d00fb0564048400d803a0054059807d080200340168143000a02f404180c6801b007400a807d010e031c00e8015016601f42008099028a109c0438005017a0b2c1118217020204d40064087828a077c04880108107020c21a407d803a02e400ac00f002a01f40438ce10016352c077840304a602aa059c0990166108c13d8d40816702cc05cc171002102a6005842713c5026604c8beb0021026605c809919c2075c0f280a90282004400b8265006903ce07d89bc817f09a402e40a9813202e404d8313003a05b4052c24d0155026605c809b003a03cc04c80bf002202940a1801704ca02a204cc24d013103ce05c809b0cce351206dc3470021029604180a48173026c05c80b70172338400e809b062600440a0824d000a005c13485210179030606680128173026c00e84030172303c52340b986260934002818300422de205bc3f905ed02ce20183e6814b0644136409b8136006e0f581e10022002c04840138036004a04fc02d0365026e11181350022352c0484083811a020c0f840018baa16ac13c8aab0002026c0798ae2813b0a0c13e8b6681372ba413c8aea81330ffc18980aa809f013c04c8285050229da04cca67050e2de2010c02105f20c043cb40218f6a0bec3c8401180420044039cbc1184101c617580b2809f2dec5c3828314f5011e1cd839d04990086008812b1689004600e8010803707dc50f82e90c32288200cc01302ae0c945298b6904ea2942008c019003604fc2448011000a2f0460680210d260de40b7807115aa011c189824d170e2dec15a830d03b5011e0b7807100422f04606869306f2011c09f802500e602645ed804e81332e1c5bd82d104ea2f245c040738636021c039403f97b6106a01bcbc90835006600d80110032079c01b804a8033006c0a08019007e05cc04c809b19c204d400b81bf04c200d413383e6813319ac17b403f8032006c0a080110132027c05281370d26338400b803f000a07942b3815f19f20272052c0db013f073404cc01908f100fe32383128033006c0b68c0d007e0062039c647002d00fe008801b0282338400b813f014a19ac64c8bdb007e013e1268d5b188d00fe00d801119c208cc15080a6803713ec00d401f971a25844c381311379006e008801b003e09645a28135190e107420984150072296c224401b968a006c23c809880372d1400d801107fa04d4179833b009e10840a181a10182106414e80168037004452d86670836350c1fe40118036) (ReplayFast.packedGroup 6 0x11c028800100b204f4044811d024e0d2408483790d26001411f8141030e094c0414089823a047c43388b901b601a2041c11f16ba031c06d405980a2011c00581090046006c0c0805900362b0c01a80250d2606340024059812e22e2028c02315e20002023c023021e0002011c13f0002008c088801b0016042408e814100820e3c1a48cc1002d0106012857d090615442798046806f1aec00240238002008c00d800b021200dc028804109021bdc41c888310ce21bc43e8cb306a60222020c11d021215f42a88083023a04242be855100b2120c27980410116323c4e4408b991e1cec41089b9038e089a020c041024d01664428c8f1105014601b800100460d2400d800b021232040e0800507f209bc1a88139046a014424089dd0dee20e4090887c80a32f3c46e8739137e27144cd89b504ba27cc1f24037874a008e00d8023023a00940058109090613cc002805900fa00940028153006e014411f886703a625ba023c047010733cc46e404780fa011c647873880b3237446f88c5039e22e2023c07d191e00de44181d3134d008e0058109000a006c1fc8001066209bc1cc8025067208d45e780eb004500ae08487db0dc61ffc4068815102e2f6407182928047220c39c89bf134e266c071825d1655000609f802317d6008c000802b147210a424380470b7e2d5c67d8c99028208cc5e883b28047002c00d802b0046001408e8127023e04040454023806e008c00d802b023e002c0808083023a1a4c02c809b024d020e00280010056061c58285b507360cd4602809f0172032407680d3075e098c58282350036047c0058101179e046c04181268047008c0004099885233ea015c13f000200ac1d68099090a2f6c20a403797e60002015c13f00020504052802b0016093401b80a7072205f2053cb35016e02ac00b40a580020e5c1d28cfb084202660a080b68057000458285b5073604fc0a08251024600aa041c9e9139e09f44f2407f88c6038202cc08300fd000609f8001075a0162045cbcb01310166045801b02fe28e402c408b80022fac00083ad0036022c02cc11f001604240b580588117022c00581090002006c002807917d6093418983f9010627c45bc8b8d01521cfc079896081170e9c000407d910a1cec12f89a880b7270c4e289bf02362d4a02cc10912b6270c4418739134e046c071828f089d0006000800b027e042402d807701ee11e451c840908f63264002824d06260d440c3816d02de016403e82570902029203ec10907b6154c295807d036e029203ec109197e029c0458205038e27aa02cc10901fe03ec098805900fa01c4180867d16d20c2c0e3823b100104c607f8131026f119407f8aa10b2a0c7c61381d1132d04c64be897105aa1c944f6855e814f0a5405340fb8dfe22c446680fb1149049e46e89c31106335440f40f78002016c03b811d0036047c09f800b02120014126808301ee1a4c1bc818716ba036c063811b824e270a07bc3a500b5021e07b816480ef0e3408d81c080b7006c09f800b0212000402d8a3900ee021c0398097000a02642a58553184e14ac06580f797f6267c40a861710dd021e4ad89c311061ce44d3881f004e266a03bc01b000204fc02d8a39001601cc6998061000a006c09f800b10ea0424098405b8002002c09f801b010e016c204817c80b721d4084811d00e6052404b815f0b2a309c065804d0482279c44281d3135101364e188830c2e207a000c05b031e11ec1a88005026e093451c80f708f20c4c64c8405027e006c005815501d62cf403b816d02de2f6c0c98001028605c40cb8b690cfa05cc15c804d0639065e18082fb0e31064e0cb83b2831f03dc09b801b0302007a02dc14100b5062e46e88df1152231446a8307117106164ce898306a626e200fc24d000a1a4c1bc8313003d03de1d281370812060409f801b01ee00120c0c13f02fd03de041824d07f22a6c57a8ac902a603dc0758b2882a71cec397872b039e1ce209bc065027e05fc043cd330016302400d8025027e04241fc8005153603ac09b8061179e01ac11e83d112b901864ad88830e7226d44d3881f00c2021a09cc0d102722ef40a94173843a07cc5b44069818a01a20b8c7310e521c7c63e873682d704c40024097804a25bc4b5898312fe059467784f3012d05964c2880d0c2e219a0b1c3d1063e08e2039c0730fd61c0445488c51072232c01388e282bf1b8c39e873b19da1ce20a4c9cb12c22684412873f135a009c44541378fd61c0445488cb1072038c0308ab28263118c241857d09e6154406584e108620f4c4e3411f890211f444440e791ca237409b88de818b084c10586f6816f2cd4098401b827e006a059c23b047e1c6a02fc1651169006e00d800b000600fc02f85b300470314096811f0282008a02fc01b1a66006c1d3800b01ce006c005805f02c5019e14a800480bf002c1d28158807f06b41d383ef04322f240de841a8037002c001805f016602f405b803f00ce0524240801b075a057a01fc00b15ca06b402e83ef046200fa05ec39d166a02f2059c00b00be02cc0b1800b02d5058e08482e481670424240845302b20eb40af8cb5016501060208b9882bf06c41ab836110d505260fe8b0b0292091c121805082931184269854906c2323c459401b88fe1204229801b10ba214c18a887080cf0b94240845303fa)))) (q (q (ReplayFast.packedGroup 6 0x3408f87c30f7e1eac3d183d5063e11945d34059807e047c2318bf90ab207ec03b404b846a0702020c00b000500de00380010842003c01b8c6d027a002c020803f011e011e240800d023a131c023804b00b201b4120818507a2019c60c406d80da254a02cc481001a011c02c804a80cf0c7c173405980b201760fd88a880b3090455789e7063e2672025c1fb1171011e3df87ab0f4601e40b187988083003c0038037084231b4000809d008211ac0008007001e00dc08e81ff08ea161c025833d08ea161c02e8d2f008d012e4ea842f0d91011e55287170e3a0f4421b4041801e00dc00081ff0eb604f402c4037801e021c04d804b023a00940178035008e010403380370e69019e006898d041e027c03385b900fd019e03389b8808304740178047001a263401280410436028439987350e5e1cec39f83d1043e123413f854f0a5e150429182450a6e0d141dd83b9065e0dfc05d8113060612ba050c20f001a009405085b913390286012800d041e13d404fc5b91351011e006898d13061cac033896e8083047401f8040805f009408e86f710f221bc441887d10ce0d4c07a804705a603c4017409d83fe04ca04dc087001e001c0008603073e0ffc07c40878016012c2d9800f0002008c264800d131a047401f802500f6090460c83d1092e01f203dc8a903f61e62011c0231171018612089e68097002c025405d89021e7c3dc86cb0f4e083c25b40598eaa1d743ab80e50ea5012e02c800f000200ec240846b098a07f40ff84cf014616e43b9403b8002131a007c00b001e0e341db80d50671003e000800f007e023c26480278076009c02e804a8077003401d87ae801f000402c81ff001e1314107805d81c60d041734059800208aa025c1fb0e0100ee23187bf0f561b3c1e8803a804f2dac465401591aa07ec3db400f83fa1db2003c00b000d003623784711339001e000800f000e012c0068af1004d0036001800101ce00341c78349198202b404d400d8006016423181090081001e007800d000e0a7c14c8bdb0549003e00080150006003c1d7806100ba07ec03d4061871a19e41db400f802a000c000800e802b012c0848001002a021c00082aa802b012c0bf80010212005402d806108c6010200ac10908d600545c88c0680970e94084804b013a0474020404b813a00041d2804a813b0e4c0008332813707ec02e407b823a237441c88b9090201ea04ccce50ede0c9c3b34097800601ce0fd88e2801f003c0fd807280970424173815905ca0d5c0ff8ce4804f012c04b400f801e009a04bc11d0006047c044805d024e07ec03d408f8ec6022e0fd8838810f04d40c581fb01071e8c3cc87b70f7e1ef418387aa80ff26741a98982804f009c3a6407b91be0464462407982661edc3d583530f450176001812f0ef201743a640778006237c4728cbb11c501b61a9894c80cf0f4428c406591be231412e82b08097108c1ff804b088a02d40f640638df621f2013c7af0f861b3c3d58763004e1e6202fc7af0f461b3c1e6876280bb1f0c3d1876302f61194034405b804a232c46e88df118a0c8c231807a809b009446588b90e0220e40518465057500de1a9872e80630134444402383f61e8a00dc7330e7a07e43974001800219ac01183ad0046006c005802500622fcc09f83a700ba040408e812709a6120c2a484f300be0492018c00b003600fc0128023000204fc01b803100b60474269854900ba0164044805f800a13a4077405d8046000400581ad15ca02fc1f7405b803604fc0058001004600dc018803f00f20dac02c833708c608d45e64037874e008a018c3f30762086404080b10b8e33fa011c0010cd6008c000803106f205440b0816f07d100ce3498066806300cc000838d020604fc64081c1006e00c405c809f0192034c1d7808f02960fba01bc0330382040c01b824900ed016639c89c5103e046c4da88dd110604840e380a0806f0194019c023001605f2011c3a50066008c0008ba30036002c69983a5023a066408f8101090613cc01b87eb0e0220e4465820911c500de080811d0332047c24184f309a615240938165006e078c026c73d03a626aa01bc11f0afe14ac01b886e804704fc011403f818a1c0410788388047002c0008115007e0e9404c801b0016000401f811f020201cc699811d090615fc279852b0196021c002400180022fac0114039807208740a140018016008c51c8001009a0e746208d5108f606a41a88479000a326459a805d02de01640be829b019208cc0698235022e016c1ed854b0aa614b42ae852b0a8e018c02f806d063e2fd455688ce80db22f426d88c280c701b4156806280db1aec1dd832d131e21ac22d80ae80c72f3c1dd848110bd016e0ca80ff00b6236c45888cd08ca18a202dc13712e225f440481c7044901661e2804f840e041a026c0230002002c23c804d02fa0d2426a805c809b1024011403996d2027418b4023827e006c00080230942013c0058101023e00e408e804d09a615240314051911620942d189ca809b23740268cdf00b5013e0118001027e02f2023c025009d007620f839d003a104c036829f1a0d00e60008031004704fc0118047001600042118bed0072014400d80588073002c64b8001074e108c10c8c45010207642248039190d016608e8127011200940848005047e01fa023c00b0036) (q (ReplayFast.packedGroup 6 0x82c00e87970476006c3dd401d806a1f1400287a1073a00ac1b88c41003900d60fe800b0eed007600e87ba80670f1409d402b88f6000a008c01108f20ff40238bdb005500c65cb8bc1089100a60148583028900be0fb8b32805b067c0f7402b9a86106a011c0230ee1009e27e8b1f09fa32c457340258ee61da4148876a803b1ea400e87c08037118c00d40238ed208fc3b2401f88c608fc00d401d863e0d5456b401b818e116422d80fc802f08fc11e88a0802b0f4401740118002303a007cc09000500362048002800f01540384003801e0eb4003800d0002002c001828d019206a41bc80d88007005c003800f001a1284000818700360aac00181ef0d260de420180150021005e006813d001d003600783ad000e009c0078391001a180c00b801d000600cc00f401d800e009c018800c802f001c0078391004e00343018ca1000209cc19c8403005a005c13b8d0300060f9c20180050626053c00e81fb00c90076010830f16fd0036000800d003a000c08e81270202047c0128036802b000c5b789f700a20724011401183de1f0c03c874d0ec61304020400d8066003c00383910002321c00e802b001a1a4c00083fb03de00540a78010805700740198378802b020c00a802a80670e940074031800e340c007401588d612042ff801480571d543ad8759064e1d4a007c00b001d009e0958223087600a40ce40158e961d0c3a280570e8d003e003800f09420054212864502fa0ec410c80810372342200ac007001e128400080270006006c0be8bf3023a049c00a88cb107222a445c87eb11c60c8414780c2802b047408088750b2a309c0fd8014804f05fc00740258202009c03940158ec61de43a686170f85003e0078014803b00cc003401b872e04b40274015806200940038015073a006c46f88cb11ba0f442378463006a22e41908577183216e429d823501ba040200dc0010352047400e81fb003500560188025000e005446f88cb115223741e8846f08c600d445c8321005500d65f9805a802b00040188025000e00d40fd811d002a1ef201ac001004a0e6c19c823503f61efc3b180af0f7900ce00082ce8063001c0018031003b0e7459a806f003900c60188007000200cc0fe84c703fe0262019c00117e611ac2638b9115fa010a018c003000e0e5c67d812d0b660e9c210824a80371efc3b187790f461ebc3e1820b03e900563df87630f321e8c1058060800f001c00a8031075a006a018c3b11a960774048401b802a001c1d3803110ea000c01f8219010206e4025803500760014024801b0066022200dc01b1789012639a804912f100ee00a80310006001c1d38219010206e40258001007e017c1cf86030112131404583cd00750126024887c80970ec40888a2d090a342201dc1fb119500ce1af82948063025400a402f88de051c2ec8c8e802b002c00a402b84823062011c1c50fd500560078015007e001c015802311ba20e446f846309020f442378ba7075a04444658321117100ae00a80231152237c41c8481007e2374160889e804707ec00a800700021b3c3b18481007e1ef42318595184e0eb4033401583fe005400081fd0ee61d3c3638481041e00043b782e306ca1d9200ac3a7000f005400386030036002c10c401b884a02040ea81bd034206941648448800f008c02e800b004600c4003801b002a00040158037023e0474000806b03f622e446e8033118900ae08e8421082a04f40ba808f090201a445c88dd11aa22a44b288c4800f008c02e801500a6001c00a802300360164000803b00d6012c65f401b8046017400580230062006c017898d0002047402681fb0055006e01180150036014c01f401b8046001c00a805900c6014c0368463004a0004241859509e614cc114801a80d701dc471401b80d601ec00d81d316d501de0fd87c280db000404284c680c7008c003801500b22224641888280630e94011803100bb002c01f4031804600545d1800701d601741d482a9000200c4031406b88c601ec38088c511c6232c23883d301c60c8c5f04031800e005402e8ba30002002c03d803108e21eac0fd88c48063047c231848309e6134c2a4806b021600c2035c46311c6232c1e98ba706462312033c77903a61eba031c9c311061ce44d3895b01c60a3c2018b2e80bb2e8c0008421082631b45dd8d4080b30004023c421082a06ec6a740158016005201bc11d023e1f0c3d587a30f7a00ce1e98c3c80571b3c06b87ae802b00dc0008109002a325c69280030056022408e8003024e047c019402b992e34940018109074a00d402f8201131a0014023802b0386175c0c4855310de219c29586ba8057203411f802a808f22e42788ad6808305ec5ac40378016000410c808d1a660aac1d9402787a601aa011c0410016025400ac007001f08dc0008402801b100c11b40078016001c01b800f00b20034001811f007e0004023833d0046005401a802708ca00fc37b886f10720d4c0314047800600fc000804710de2224441887d10ce216418f835318e90036001800d023e00045d182d7004626342328067012e13241e98465001a00fc02e807700da153c276807c80ef322c43c406d88ca0f542a7853703f6232c0bb870080cf000c08f87c30f7e1d8c36787790f5e0f54071845f09e605e202cc037000600fc007800100ce131c001805880cf) (ReplayFast.packedGroup 4 0xbd4001800500022fa40a7847b06ea005406080388033000c5f4847b06e2326200bc24d0846004c17a800b194a112200ac00100062fa400982f5000a053c23d835100160dc400a814d0031005600e876a8027000c23d83710026032400a40138006004c23d83710c0a066c3414015800611e4009847b06ea0dc430284410b7e002c621801500022fa40a78c9b0886001401380170306007c011821d167e07dc5834017802e00960128a5102b62cfa012c1570395005e0fd8025002e055c0ae88d7117e09745204027800611e4009847b06e216b43024025804a07dc50e82791611009601e8a3c804700bc03a401580022ecc5a240138002000c5f4800508f6008c64d814f06e200540648012802b000c23d800101a2128c0128015021a03a2012c00308f212140184015800611ec00080d109460414013800500462fa4067837506e2053c66d844d030602cc39281a3002a1c9a011c00d000611ec1ba8371049a12840128023019a3142011c00308f600341ba8371049a128401280010016008a012c24d000235740228b3d0692094a011cce9067a2cf401980d2803f008c012401d800a1da43b885bd0ee5006e01a87c5001a1ed4005877700361b34109800518121e841af801f0f75006e01a87c516b6001400687b500161ddc3d0835f0ec2))) (q (ReplayFast.packedGroup 2 0x8200dc01b002e002c0b4401b8006002c23c8167177d0066001847b001e001400583711812006400d4011801e0004001847b06e2004200dc8b7118612fc46d4019800207ec00d401798a2034a00ac0070049004e001847b00020344251843a801f002c000800f02ce2e3a007c00f002e002c00c8ca50026) (q (ReplayFast.packedGroup 1 0x44002800b035a004c00c837106a230240668129178612ac1d985bf072200b401486b707de06440498009002a11340c1800701be089200ac301002a) (ReplayFast.packedGroup 0 0x6801b0026005c0078001000611e423d83fd0036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20861 : (runProg 6 (evenMask 217) (s20861,get4 s20861 0) p20861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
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
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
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
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 34] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6693 := (m.poolC false [43, 51] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h52 h54 h64 h74 h76 h90 h94 h100 h114 h119 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u89 := (R (R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94) u122 122)
  have u82 := (R (R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94) u122 122)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u111 := (R (R u127 (R (R (R Z3258 u119 119) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3259 u119 119) u123 123) u125 125) 127) u128 128)
  have u79 := (R u111 (R u95 (R u71 Z751 71) 95) 111)
  have u81 := (R u89 (R u82 (R u65 Z845 65) 82) 89)
  have u18 := (R u82 Z864 82)
  have u25 := (R u89 Z1235 89)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have u31 := (R u95 Z1553 95)
  have u47 := (R u111 Z2401 111)
  have good : Claims4 f s20861 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5262 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 (R (R Z1420 u12 12) u26 26) 28),Z6716,(R u28 (R (R Z1420 u12 12) u26 26) 28),(R u28 (R (R Z1420 u12 12) u26 26) 28)⟩,(R Z2717 u100 100),Z4246⟩,⟨⟨(R u71 Z321 71),(R (R Z5574 u93 93) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1829,(R Z6885 u74 74),Z1829,Z1829⟩,(R u62 (R u57 Z3131 57) 62),Z4584⟩,⟨⟨(R Z675 u46 46),(R Z5667 u100 100),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z2047,Z7194,Z2047,Z2047⟩,Z3642,Z4989⟩,⟨⟨Z1046,Z5779,Z1046,Z1046⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z7828 u52 52),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3841,(R Z5130 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5305,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u95 Z1640 95),Z6757,(R u95 Z1640 95),(R u95 Z1640 95)⟩,(R u126 Z2807 126),(R Z4414 u93 93)⟩,⟨⟨(R u7 Z344 7),Z5598,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1909,Z6909,Z1909,Z1909⟩,Z3373,Z4654⟩,⟨⟨Z774,(R Z5685 u100 100),Z774,Z774⟩,⟨(R u57 Z2089 57),Z7303,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3691,Z5010⟩,⟨⟨Z1118,Z5814,Z1118,Z1118⟩,(R u111 Z2428 111),Z3879,Z5154⟩⟩,⟨⟨⟨Z164,(R (R Z5524 u93 93) u100 100),Z164,Z164⟩,⟨Z1729,Z6811,Z1729,Z1729⟩,Z2916,(R Z4475 u100 100)⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5621,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1953,Z6987,Z1953,Z1953⟩,Z3470,Z4716⟩,⟨⟨(R u90 (R u82 Z904 82) 90),Z5710,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z2204,Z7581,Z2204,Z2204⟩,Z3759,(R Z5061 u100 100)⟩,⟨⟨Z1182,(R Z5857 u114 114),Z1182,Z1182⟩,(R u111 Z2482 111),Z4108,Z5187⟩⟩,⟨⟨⟨Z267,(R (R Z5545 u93 93) u114 114),Z267,Z267⟩,⟨Z1788,Z6857,Z1788,Z1788⟩,(R u62 (R u57 Z2966 57) 62),(R Z4508 u100 100)⟩,⟨⟨Z605,Z5647,Z605,Z605⟩,⟨(R u7 Z1987 7),(R Z7055 u74 74),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3575,Z4934⟩,⟨⟨(R u82 Z999 82),Z5750,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2254,Z7668,Z2254,Z2254⟩,Z3806,(R Z5112 u93 93)⟩,⟨⟨Z1223,Z6407,Z1223,Z1223⟩,(R Z2635 u52 52),Z4176,Z5237⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5271 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1471 u31 31),Z6724,(R Z1471 u31 31),(R Z1471 u31 31)⟩,Z2738,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u71 Z328 71),(R Z5582 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1839 u52 52),(R Z6890 u74 74),(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z3318,Z4602⟩,⟨⟨(R Z702 u94 94),(R Z5672 u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z2055,Z7241,Z2055,Z2055⟩,Z3651,(R Z4994 u100 100)⟩,⟨⟨(R (R Z1075 u81 81) u93 93),Z5789,(R (R Z1075 u81 81) u93 93),(R (R Z1075 u81 81) u93 93)⟩,⟨(R (R Z2346 u105 105) u125 125),(R (R Z7848 u52 52) u119 119),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3860,(R Z5134 u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z5510 u93 93),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u1 Z1666 1),Z6764,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2821 u114 114),Z4434⟩,⟨⟨(R u71 Z364 71),Z5606,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1921,Z6920,Z1921,Z1921⟩,Z3385,Z4668⟩,⟨⟨(R u76 Z795 76),(R Z5690 u100 100),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z2145,(R Z7375 u52 52),Z2145,Z2145⟩,Z3712,Z5018⟩,⟨⟨(R u7 Z1132 7),Z5830,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u127 (R u111 Z2435 111) 127),Z4052,Z5162⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5528 u93 93) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1743,(R Z6817 u119 119),Z1743,Z1743⟩,(R (R Z2928 u119 119) u128 128),(R Z4484 u100 100)⟩,⟨⟨(R (R (R Z545 u73 73) u79 79) u91 91),Z5629,(R (R (R Z545 u73 73) u79 79) u91 91),(R (R (R Z545 u73 73) u79 79) u91 91)⟩,⟨Z1965,(R Z7014 u52 52),Z1965,Z1965⟩,Z3501,Z4911⟩,⟨⟨Z940,Z5714,Z940,Z940⟩,⟨(R u111 Z2222 111),Z7606,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3763,Z5066⟩,⟨⟨Z1200,Z5866,Z1200,Z1200⟩,Z2493,(R Z4134 u93 93),(R (R Z5223 u93 93) u100 100)⟩⟩,⟨⟨⟨Z288,(R Z5551 u93 93),Z288,Z288⟩,⟨Z1805,(R Z6862 u119 119),Z1805,Z1805⟩,(R u57 Z3021 57),(R Z4530 u114 114)⟩,⟨⟨(R (R (R Z646 u73 73) u79 79) u93 93),(R Z5654 u100 100),(R (R (R Z646 u73 73) u79 79) u93 93),(R (R (R Z646 u73 73) u79 79) u93 93)⟩,⟨(R u71 Z2007 71),(R Z7074 u74 74),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3586,(R Z4969 u93 93)⟩,⟨⟨Z1006,Z5758,Z1006,Z1006⟩,⟨Z2271,Z7707,Z2271,Z2271⟩,Z3824,Z5117⟩,⟨⟨Z1227,Z6473,Z1227,Z1227⟩,(R (R (R Z2661 u113 113) u119 119) u123 123),Z4182,Z5243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5279 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u62 Z1515 62),(R Z6733 u74 74),(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2755,(R Z4380 u93 93)⟩,⟨⟨Z334,(R Z5589 u100 100),Z334,Z334⟩,⟨Z1893,(R Z6896 u74 74),Z1893,Z1893⟩,Z3331,Z4624⟩,⟨⟨(R u7 Z710 7),(R Z5676 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z2076,Z7273,Z2076,Z2076⟩,Z3665,(R Z4998 u100 100)⟩,⟨⟨(R (R Z1098 u18 18) u54 54),Z5798,(R (R Z1098 u18 18) u54 54),(R (R Z1098 u18 18) u54 54)⟩,(R u126 Z2384 126),Z3866,Z5141⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5514 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z1698 65),Z6774,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2849 u63 63),Z4456⟩,⟨⟨(R u71 Z368 71),(R Z5611 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1928,Z6927,Z1928,Z1928⟩,Z3415,(R Z4685 u114 114)⟩,⟨⟨Z799,(R (R Z5695 u100 100) u114 114),Z799,Z799⟩,⟨(R Z2162 u46 46),(R Z7390 u52 52),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3722,Z5033⟩,⟨⟨(R u7 Z1145 7),(R Z5839 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u127 (R u111 Z2444 111) 127),(R Z4076 u100 100),(R Z5172 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5533 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6831,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u57 Z2936 57),(R Z4488 u100 100)⟩,⟨⟨(R u76 Z590 76),Z5634,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1972,Z7027,Z1972,Z1972⟩,Z3517,(R Z4923 u93 93)⟩,⟨⟨(R Z968 u91 91),(R Z5732 u114 114),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2242,(R Z7625 u52 52),Z2242,Z2242⟩,Z3780,(R (R Z5103 u93 93) u100 100)⟩,⟨⟨Z1207,Z6009,Z1207,Z1207⟩,(R u57 Z2509 57),(R Z4144 u100 100),(R Z5228 u93 93)⟩⟩,⟨⟨⟨Z294,(R Z5559 u93 93),Z294,Z294⟩,⟨(R Z1816 u100 100),(R Z6868 u119 119),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u57 (R u27 Z3034 27) 57),Z4556⟩,⟨⟨Z653,(R Z5658 u100 100),Z653,Z653⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z7145 u74 74),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,Z3595,(R Z4974 u93 93)⟩,⟨⟨Z1015,(R Z5768 u114 114),Z1015,Z1015⟩,⟨(R u76 Z2278 76),Z7798,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3829,(R Z5121 u114 114)⟩,⟨⟨Z1231,(R Z6623 u52 52),Z1231,Z1231⟩,Z2697,(R Z4208 u100 100),(R Z5249 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5293,Z35,Z35⟩,⟨(R u95 (R (R (R Z1600 u79 79) u91 91) u93 93) 95),Z6749,(R u95 (R (R (R Z1600 u79 79) u91 91) u93 93) 95),(R u95 (R (R (R Z1600 u79 79) u91 91) u93 93) 95)⟩,(R (R Z2770 u113 113) u125 125),(R Z4396 u93 93)⟩,⟨⟨(R u7 Z340 7),(R Z5593 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1900,Z6901,Z1900,Z1900⟩,Z3351,Z4642⟩,⟨⟨Z761,(R (R Z5681 u100 100) u114 114),Z761,Z761⟩,⟨Z2080,Z7294,Z2080,Z2080⟩,Z3677,Z5005⟩,⟨⟨(R u82 Z1103 82),(R Z5804 u114 114),(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R u126 Z2391 126),Z3875,Z5146⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5519 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1720,Z6788,Z1720,Z1720⟩,Z2888,(R Z4471 u100 100)⟩,⟨⟨(R u1 Z392 1),Z5615,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6941,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3451,Z4694⟩,⟨⟨Z804,(R Z5700 u100 100),Z804,Z804⟩,⟨(R (R (R Z2187 u74 74) u105 105) u122 122),Z7469,(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122)⟩,Z3738,(R Z5045 u114 114)⟩,⟨⟨(R u95 (R u71 Z1163 71) 95),Z5845,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z4092,(R Z5178 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5540 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1765,Z6835,Z1765,Z1765⟩,(R u57 Z2942 57),(R Z4498 u100 100)⟩,⟨⟨(R (R u76 (R Z596 u74 74) 76) u92 92),(R Z5639 u114 114),(R (R u76 (R Z596 u74 74) 76) u92 92),(R (R u76 (R Z596 u74 74) 76) u92 92)⟩,⟨Z1976,(R Z7038 u74 74),Z1976,Z1976⟩,Z3545,Z4927⟩,⟨⟨Z976,(R Z5740 u114 114),Z976,Z976⟩,⟨Z2247,Z7639,Z2247,Z2247⟩,Z3786,(R Z5108 u93 93)⟩,⟨⟨Z1215,Z6307,Z1215,Z1215⟩,(R (R (R Z2582 u18 18) u52 52) u54 54),Z4162,(R Z5232 u93 93)⟩⟩,⟨⟨⟨Z298,(R Z5564 u93 93),Z298,Z298⟩,⟨Z1822,(R Z6877 u119 119),Z1822,Z1822⟩,(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),(R Z4568 u114 114)⟩,⟨⟨Z658,(R Z5663 u100 100),Z658,Z658⟩,⟨Z2041,(R (R Z7165 u52 52) u74 74),Z2041,Z2041⟩,Z3615,(R Z4979 u100 100)⟩,⟨⟨Z1028,Z5772,Z1028,Z1028⟩,⟨(R Z2289 u100 100),(R Z7810 u52 52),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3835,Z5125⟩,⟨⟨(R (R u27 (R Z1367 u25 25) 27) u31 31),(R Z6695 u52 52),(R (R u27 (R Z1367 u25 25) 27) u31 31),(R (R u27 (R Z1367 u25 25) 27) u31 31)⟩,(R (R Z2713 u100 100) u114 114),Z4224,(R Z5253 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5264,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1455,Z6718,Z1455,Z1455⟩,(R (R Z2718 u100 100) u114 114),Z4248⟩,⟨⟨(R u71 Z322 71),(R (R Z5575 u93 93) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1831,(R Z6886 u74 74),Z1831,Z1831⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z4594⟩,⟨⟨(R Z676 u46 46),(R Z5668 u100 100),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z2050,Z7195,Z2050,Z2050⟩,Z3644,(R Z4991 u100 100)⟩,⟨⟨Z1049,Z5781,Z1049,Z1049⟩,⟨(R Z2320 u46 46),(R (R Z7832 u52 52) u119 119),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3854,(R Z5131 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5308,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6758,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R u126 Z2812 126),(R Z4416 u93 93)⟩,⟨⟨(R u71 Z361 71),Z5601,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1914,Z6910,Z1914,Z1914⟩,Z3375,Z4660⟩,⟨⟨(R Z779 u12 12),(R (R Z5687 u100 100) u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u57 Z2095 57),(R Z7305 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3707,Z5012⟩,⟨⟨(R u82 Z1121 82),Z5821,(R u82 Z1121 82),(R u82 Z1121 82)⟩,(R u111 Z2429 111),Z3881,Z5155⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5525 u93 93) u100 100),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1731,Z6812,Z1731,Z1731⟩,Z2923,(R Z4476 u100 100)⟩,⟨⟨Z493,Z5622,Z493,Z493⟩,⟨Z1959,Z7010,Z1959,Z1959⟩,Z3471,Z4722⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z5711 u114 114),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R Z2210 u47 47),Z7583,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3760,Z5062⟩,⟨⟨Z1193,(R Z5858 u114 114),Z1193,Z1193⟩,(R u111 Z2485 111),Z4110,Z5188⟩⟩,⟨⟨⟨Z268,(R Z5547 u93 93),Z268,Z268⟩,⟨Z1790,Z6858,Z1790,Z1790⟩,(R u62 (R u57 Z2970 57) 62),Z4516⟩,⟨⟨Z609,Z5648,Z609,Z609⟩,⟨(R u7 Z1990 7),(R Z7060 u74 74),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3581,Z4935⟩,⟨⟨(R u82 Z1000 82),Z5753,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2256,(R Z7680 u52 52),Z2256,Z2256⟩,Z3818,(R Z5113 u93 93)⟩,⟨⟨Z1224,(R Z6441 u52 52),Z1224,Z1224⟩,(R Z2637 u52 52),Z4178,Z5240⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5273,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u62 Z1504 62),Z6725,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R Z2740 u54 54),(R (R Z4375 u93 93) u100 100)⟩,⟨⟨(R u71 Z329 71),(R Z5584 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1844 u52 52),(R Z6893 u74 74),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z3319,Z4610⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z5673 u100 100),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z2064,Z7243,Z2064,Z2064⟩,Z3653,(R Z4995 u100 100)⟩,⟨⟨Z1076,Z5793,Z1076,Z1076⟩,⟨(R u126 Z2377 126),(R (R Z7851 u52 52) u119 119),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3861,(R Z5135 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5511 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z1672 1),Z6766,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2826,Z4442⟩,⟨⟨(R u71 Z365 71),Z5608,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1923,Z6924,Z1923,Z1923⟩,Z3386,(R Z4678 u114 114)⟩,⟨⟨(R u76 Z796 76),(R Z5691 u100 100),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z2151,(R Z7381 u52 52),Z2151,Z2151⟩,Z3713,Z5019⟩,⟨⟨(R u7 Z1135 7),Z5833,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u111 Z2438 111),Z4056,Z5163⟩⟩,⟨⟨⟨Z194,(R (R Z5529 u93 93) u100 100),Z194,Z194⟩,⟨Z1756,Z6818,Z1756,Z1756⟩,(R (R Z2929 u119 119) u128 128),(R Z4485 u100 100)⟩,⟨⟨(R u76 Z577 76),Z5630,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1968,Z7017,Z1968,Z1968⟩,Z3503,(R Z4915 u114 114)⟩,⟨⟨Z950,Z5715,Z950,Z950⟩,⟨Z2224,Z7607,Z2224,Z2224⟩,Z3775,(R Z5067 u114 114)⟩,⟨⟨Z1202,Z5869,Z1202,Z1202⟩,Z2495,(R Z4136 u93 93),(R Z5224 u93 93)⟩⟩,⟨⟨⟨Z289,(R Z5552 u93 93),Z289,Z289⟩,⟨(R Z1813 u100 100),Z6864,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u57 (R u27 Z3022 27) 57),Z4540⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z5655 u100 100),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u71 Z2010 71),(R Z7075 u74 74),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3589,(R Z4971 u93 93)⟩,⟨⟨(R u82 Z1008 82),Z5759,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u76 Z2272 76),Z7713,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3825,Z5118⟩,⟨⟨Z1228,Z6503,Z1228,Z1228⟩,(R (R Z2663 u113 113) u123 123),Z4184,Z5245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5281,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u62 Z1516 62),(R Z6740 u74 74),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R (R (R Z2766 u113 113) u119 119) u125 125),(R Z4384 u93 93)⟩,⟨⟨(R u7 Z335 7),(R Z5590 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1894,(R Z6897 u74 74),Z1894,Z1894⟩,Z3335,(R Z4628 u114 114)⟩,⟨⟨(R u7 Z716 7),(R Z5677 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z2077 u100 100),(R Z7286 u119 119),(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3668,(R Z4999 u100 100)⟩,⟨⟨(R Z1100 u54 54),Z5799,(R Z1100 u54 54),(R Z1100 u54 54)⟩,(R u126 Z2386 126),Z3868,(R Z5142 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5515 u93 93) u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z6778 u119 119),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R Z2850 u63 63),Z4458⟩,⟨⟨(R u71 Z369 71),Z5612,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1931,(R Z6930 u52 52),Z1931,Z1931⟩,Z3417,(R Z4686 u114 114)⟩,⟨⟨Z800,(R (R Z5696 u100 100) u114 114),Z800,Z800⟩,⟨Z2173,Z7415,Z2173,Z2173⟩,Z3733,Z5034⟩,⟨⟨(R u7 Z1148 7),(R Z5840 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u111 (R Z2449 u79 79) 111),Z4080,Z5174⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5534 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6832,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u57 Z2938 57),(R (R Z4490 u100 100) u114 114)⟩,⟨⟨(R (R u76 (R Z593 u74 74) 76) u92 92),Z5635,(R (R u76 (R Z593 u74 74) 76) u92 92),(R (R u76 (R Z593 u74 74) 76) u92 92)⟩,⟨Z1973,(R Z7029 u52 52),Z1973,Z1973⟩,Z3519,Z4924⟩,⟨⟨(R (R Z969 u81 81) u91 91),Z5736,(R (R Z969 u81 81) u91 91),(R (R Z969 u81 81) u91 91)⟩,⟨Z2243,(R Z7626 u119 119),Z2243,Z2243⟩,Z3782,(R Z5104 u93 93)⟩,⟨⟨Z1210,Z6087,Z1210,Z1210⟩,(R u57 Z2512 57),Z4150,(R (R Z5229 u93 93) u114 114)⟩⟩,⟨⟨⟨Z295,(R (R Z5560 u93 93) u114 114),Z295,Z295⟩,⟨Z1817,Z6869,Z1817,Z1817⟩,Z3071,Z4560⟩,⟨⟨Z654,(R Z5659 u100 100),Z654,Z654⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z7147 u74 74),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,Z3596,(R Z4975 u93 93)⟩,⟨⟨(R Z1021 u92 92),Z5769,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u76 Z2281 76),Z7799,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3830,Z5122⟩,⟨⟨Z1232,(R Z6645 u52 52),Z1232,Z1232⟩,Z2699,Z4212,(R Z5250 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5295,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1606,Z6752,Z1606,Z1606⟩,(R (R (R Z2771 u113 113) u119 119) u125 125),(R (R Z4398 u93 93) u114 114)⟩,⟨⟨(R u7 Z341 7),(R Z5594 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1902,Z6902,Z1902,Z1902⟩,Z3353,Z4644⟩,⟨⟨Z762,(R Z5682 u100 100),Z762,Z762⟩,⟨(R Z2081 u100 100),Z7299,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3679,(R Z5006 u114 114)⟩,⟨⟨(R u82 Z1108 82),(R Z5805 u114 114),(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R u126 Z2393 126),Z3876,Z5148⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5521 u93 93) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1723,Z6806,Z1723,Z1723⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4472 u100 100)⟩,⟨⟨(R u1 Z398 1),Z5617,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6963,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3456,Z4698⟩,⟨⟨(R Z808 u79 79),(R Z5702 u100 100),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R (R Z2188 u74 74) u122 122),Z7570,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,Z3739,Z5049⟩,⟨⟨(R u71 Z1167 71),Z5848,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z4094,(R Z5180 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5542 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1770,(R Z6837 u52 52),Z1770,Z1770⟩,(R u57 Z2943 57),(R Z4500 u100 100)⟩,⟨⟨(R (R u76 (R Z598 u74 74) 76) u92 92),(R Z5640 u114 114),(R (R u76 (R Z598 u74 74) 76) u92 92),(R (R u76 (R Z598 u74 74) 76) u92 92)⟩,⟨Z1977,(R Z7041 u74 74),Z1977,Z1977⟩,Z3546,(R Z4931 u114 114)⟩,⟨⟨(R u28 Z978 28),(R Z5741 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2248,Z7662,Z2248,Z2248⟩,Z3789,(R (R Z5109 u93 93) u114 114)⟩,⟨⟨Z1217,Z6331,Z1217,Z1217⟩,(R (R (R Z2586 u18 18) u52 52) u54 54),(R Z4166 u114 114),(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5566 u93 93) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1823,(R Z6879 u52 52),Z1823,Z1823⟩,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),Z4576⟩,⟨⟨Z663,(R Z5664 u100 100),Z663,Z663⟩,⟨Z2042,(R (R Z7168 u52 52) u74 74),Z2042,Z2042⟩,Z3619,Z4981⟩,⟨⟨Z1032,(R Z5775 u114 114),Z1032,Z1032⟩,⟨Z2295,(R Z7813 u52 52),Z2295,Z2295⟩,Z3837,(R Z5127 u100 100)⟩,⟨⟨(R u28 (R u27 Z1399 27) 28),(R Z6713 u74 74),(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,(R Z2714 u114 114),Z4228,(R Z5254 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5266,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1469 u25 25) u31 31),Z6720,(R (R Z1469 u25 25) u31 31),(R (R Z1469 u25 25) u31 31)⟩,Z2719,(R Z4372 u93 93)⟩,⟨⟨(R u71 Z325 71),(R Z5579 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1833,(R Z6888 u74 74),Z1833,Z1833⟩,(R u126 Z3207 126),Z4596⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z5669 u100 100),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z2052,(R Z7225 u52 52),Z2052,Z2052⟩,Z3645,(R Z4992 u100 100)⟩,⟨⟨(R (R Z1070 u81 81) u93 93),Z5784,(R (R Z1070 u81 81) u93 93),(R (R Z1070 u81 81) u93 93)⟩,⟨(R u111 Z2323 111),(R Z7835 u52 52),(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3858,(R (R Z5132 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5310,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1659,Z6759,Z1659,Z1659⟩,(R u126 Z2813 126),(R Z4422 u100 100)⟩,⟨⟨(R u71 Z362 71),(R Z5602 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1919,Z6911,Z1919,Z1919⟩,Z3382,Z4664⟩,⟨⟨(R Z780 u12 12),(R Z5688 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u57 Z2099 57),(R Z7330 u52 52),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3708,(R Z5015 u114 114)⟩,⟨⟨(R Z1126 u94 94),(R Z5825 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u127 (R u111 Z2430 111) 127),(R Z3918 u93 93),Z5158⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z5526 u93 93) u100 100) u114 114),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1732,Z6813,Z1732,Z1732⟩,(R (R Z2925 u119 119) u128 128),(R Z4478 u100 100)⟩,⟨⟨(R u27 Z512 27),Z5623,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1961,Z7011,Z1961,Z1961⟩,Z3498,Z4724⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u114 114),Z5712,(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R u82 (R Z913 u81 81) 82) u114 114)⟩,⟨(R Z2212 u47 47),(R Z7586 u52 52),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3761,Z5063⟩,⟨⟨Z1195,(R Z5860 u114 114),Z1195,Z1195⟩,(R u111 Z2487 111),Z4114,Z5190⟩⟩,⟨⟨⟨Z269,(R Z5548 u93 93),Z269,Z269⟩,⟨Z1802,Z6859,Z1802,Z1802⟩,(R u62 (R u57 Z2971 57) 62),Z4520⟩,⟨⟨Z615,Z5650,Z615,Z615⟩,⟨(R u7 Z1993 7),(R Z7061 u74 74),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3583,(R Z4966 u93 93)⟩,⟨⟨Z1002,Z5754,Z1002,Z1002⟩,⟨Z2259,(R Z7683 u52 52),Z2259,Z2259⟩,Z3821,(R Z5115 u100 100)⟩,⟨⟨Z1225,Z6465,Z1225,Z1225⟩,Z2649,Z4179,(R Z5241 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5275,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u62 Z1509 62),Z6726,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2741 u54 54),(R (R Z4376 u93 93) u100 100)⟩,⟨⟨(R u71 Z332 71),(R Z5587 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1871,(R Z6894 u74 74),Z1871,Z1871⟩,Z3325,Z4616⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z5674 u100 100) u114 114),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z2070,Z7265,Z2070,Z2070⟩,Z3654,(R (R Z4996 u100 100) u114 114)⟩,⟨⟨Z1078,Z5794,Z1078,Z1078⟩,(R u126 Z2380 126),Z3862,(R Z5136 u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5512 u93 93),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u65 Z1689 65),Z6767,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2828,(R Z4446 u114 114)⟩,⟨⟨(R u71 Z366 71),Z5609,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1924,Z6925,Z1924,Z1924⟩,Z3388,(R Z4680 u114 114)⟩,⟨⟨(R u76 Z797 76),(R (R Z5693 u100 100) u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z2157 u46 46),Z7383,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3716,Z5026⟩,⟨⟨(R u7 Z1139 7),Z5835,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u127 (R u111 Z2439 111) 127),(R Z4068 u93 93),Z5165⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5530 u93 93) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6821,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u57 Z2933 57),(R Z4486 u100 100)⟩,⟨⟨(R u76 Z579 76),(R Z5632 u114 114),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1969,Z7018,Z1969,Z1969⟩,Z3505,Z4918⟩,⟨⟨(R (R Z964 u81 81) u91 91),Z5723,(R (R Z964 u81 81) u91 91),(R (R Z964 u81 81) u91 91)⟩,⟨(R u111 Z2233 111),Z7613,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3776,Z5071⟩,⟨⟨Z1203,Z5979,Z1203,Z1203⟩,Z2498,Z4139,(R Z5225 u93 93)⟩⟩,⟨⟨⟨Z291,(R (R Z5553 u93 93) u114 114),Z291,Z291⟩,⟨(R Z1814 u100 100),Z6865,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z3032 57),Z4546⟩,⟨⟨(R (R (R Z651 u73 73) u79 79) u93 93),(R Z5656 u100 100),(R (R (R Z651 u73 73) u79 79) u93 93),(R (R (R Z651 u73 73) u79 79) u93 93)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z7077 u74 74),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,Z3593,(R Z4972 u93 93)⟩,⟨⟨(R u82 Z1009 82),Z5765,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z2274,(R Z7725 u52 52),Z2274,Z2274⟩,Z3827,Z5119⟩,⟨⟨Z1229,Z6609,Z1229,Z1229⟩,(R (R Z2664 u119 119) u123 123),(R Z4200 u93 93),(R Z5247 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5283,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u62 Z1520 62),(R Z6741 u74 74),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R (R Z2767 u113 113) u119 119) u125 125),(R Z4388 u93 93)⟩,⟨⟨(R u7 Z336 7),(R Z5591 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1895,(R (R Z6899 u52 52) u74 74),Z1895,Z1895⟩,Z3337,Z4636⟩,⟨⟨(R (R Z728 u31 31) u47 47),(R Z5678 u100 100),(R (R Z728 u31 31) u47 47),(R (R Z728 u31 31) u47 47)⟩,⟨(R Z2078 u100 100),(R Z7288 u52 52),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3674,(R Z5000 u100 100)⟩,⟨⟨(R (R Z1101 u18 18) u54 54),Z5800,(R (R Z1101 u18 18) u54 54),(R (R Z1101 u18 18) u54 54)⟩,(R u126 Z2388 126),Z3873,Z5144⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5516 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1712,Z6785,Z1712,Z1712⟩,(R Z2851 u63 63),(R Z4469 u100 100)⟩,⟨⟨(R u71 Z370 71),Z5613,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1937,Z6938,Z1937,Z1937⟩,Z3422,(R Z4687 u114 114)⟩,⟨⟨(R u76 Z801 76),(R Z5698 u100 100),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),Z7461,(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,Z3735,Z5040⟩,⟨⟨(R u71 Z1158 71),(R Z5841 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2454,Z4084,Z5175⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5536 u93 93) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1763 u114 114),Z6833,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u57 Z2939 57),(R (R Z4492 u100 100) u114 114)⟩,⟨⟨(R u76 (R Z594 u74 74) 76),Z5636,(R u76 (R Z594 u74 74) 76),(R u76 (R Z594 u74 74) 76)⟩,⟨Z1974,(R Z7032 u52 52),Z1974,Z1974⟩,Z3531,(R Z4925 u100 100)⟩,⟨⟨Z970,(R Z5738 u114 114),Z970,Z970⟩,⟨Z2244,(R Z7628 u52 52),Z2244,Z2244⟩,Z3783,(R Z5105 u93 93)⟩,⟨⟨Z1212,Z6245,Z1212,Z1212⟩,(R u57 Z2518 57),Z4154,(R Z5230 u93 93)⟩⟩,⟨⟨⟨Z296,(R Z5562 u93 93),Z296,Z296⟩,⟨Z1819,Z6874,Z1819,Z1819⟩,(R (R Z3092 u52 52) u64 64),Z4562⟩,⟨⟨Z655,(R Z5660 u100 100),Z655,Z655⟩,⟨Z2030,(R (R Z7150 u52 52) u74 74),Z2030,Z2030⟩,Z3613,(R Z4976 u93 93)⟩,⟨⟨Z1023,Z5770,Z1023,Z1023⟩,⟨(R u76 Z2284 76),(R Z7801 u52 52),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3831,Z5123⟩,⟨⟨Z1234,Z6675,Z1234,Z1234⟩,Z2701,Z4216,(R Z5251 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5296,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z1623 28),Z6753,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u126 Z2800 126),(R (R Z4400 u93 93) u114 114)⟩,⟨⟨(R u7 Z342 7),(R Z5595 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1903,Z6904,Z1903,Z1903⟩,Z3355,(R Z4650 u114 114)⟩,⟨⟨Z768,(R Z5683 u100 100),Z768,Z768⟩,⟨(R Z2082 u100 100),Z7300,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3689,Z5007⟩,⟨⟨(R u82 Z1114 82),Z5809,(R u82 Z1114 82),(R u82 Z1114 82)⟩,(R u126 Z2394 126),Z3877,Z5150⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5522 u93 93) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1724,Z6807,Z1724,Z1724⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4473 u100 100)⟩,⟨⟨Z447,Z5618,Z447,Z447⟩,⟨Z1951,Z6966,Z1951,Z1951⟩,Z3467,Z4704⟩,⟨⟨(R u1 Z823 1),(R Z5703 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2189,Z7573,Z2189,Z2189⟩,Z3741,Z5052⟩,⟨⟨(R u95 (R u71 Z1169 71) 95),Z5850,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z4096,(R Z5181 u114 114)⟩⟩,⟨⟨⟨Z247,(R Z5543 u93 93),Z247,Z247⟩,⟨Z1773,(R Z6838 u119 119),Z1773,Z1773⟩,(R u57 Z2945 57),(R Z4502 u100 100)⟩,⟨⟨Z599,(R Z5641 u114 114),Z599,Z599⟩,⟨(R u7 Z1981 7),(R Z7042 u74 74),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3547,Z4932⟩,⟨⟨(R u28 Z987 28),Z5745,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2250,Z7663,Z2250,Z2250⟩,Z3801,(R Z5110 u93 93)⟩,⟨⟨Z1219,(R Z6343 u52 52),Z1219,Z1219⟩,Z2613,Z4170,(R Z5235 u100 100)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5570 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1825,(R Z6880 u119 119),Z1825,Z1825⟩,(R u62 (R u57 Z3129 57) 62),Z4578⟩,⟨⟨Z664,(R Z5665 u100 100),Z664,Z664⟩,⟨Z2044,Z7173,Z2044,Z2044⟩,Z3620,Z4984⟩,⟨⟨Z1038,(R Z5776 u114 114),Z1038,Z1038⟩,⟨(R (R Z2316 u46 46) u47 47),Z7823,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3839,(R Z5128 u100 100)⟩,⟨⟨(R u28 (R u27 Z1401 27) 28),Z6714,(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,(R (R Z2715 u100 100) u114 114),(R Z4230 u114 114),(R Z5255 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5270,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1470 u25 25) u31 31),Z6723,(R (R Z1470 u25 25) u31 31),(R (R Z1470 u25 25) u31 31)⟩,Z2735,(R (R Z4373 u93 93) u100 100)⟩,⟨⟨(R u71 Z326 71),(R Z5581 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1836,(R Z6889 u74 74),Z1836,Z1836⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z4598 u114 114)⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z5670 u100 100),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z2053,Z7240,Z2053,Z2053⟩,Z3649,(R Z4993 u100 100)⟩,⟨⟨(R Z1072 u81 81),Z5786,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u111 Z2336 111),(R Z7844 u52 52),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3859,(R Z5133 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5509 u93 93) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z1663 1),(R Z6763 u119 119),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2818 126),Z4430⟩,⟨⟨(R u71 Z363 71),Z5604,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1920,Z6919,Z1920,Z1920⟩,Z3384,Z4666⟩,⟨⟨(R Z783 u12 12),(R Z5689 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z2136,Z7372,Z2136,Z2136⟩,Z3710,Z5016⟩,⟨⟨Z1129,(R Z5826 u114 114),Z1129,Z1129⟩,(R u127 (R u111 Z2433 111) 127),Z4050,(R Z5159 u114 114)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z5527 u93 93) u100 100),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1735,(R Z6816 u52 52),Z1735,Z1735⟩,(R (R Z2926 u119 119) u128 128),(R Z4480 u100 100)⟩,⟨⟨(R Z515 u12 12),Z5625,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1962,Z7012,Z1962,Z1962⟩,Z3500,Z4908⟩,⟨⟨(R u27 Z926 27),Z5713,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u111 Z2220 111),Z7605,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3762,Z5064⟩,⟨⟨Z1197,Z5864,Z1197,Z1197⟩,(R u111 Z2489 111),Z4116,(R Z5222 u93 93)⟩⟩,⟨⟨⟨Z287,(R Z5549 u93 93),Z287,Z287⟩,⟨Z1803,(R Z6861 u52 52),Z1803,Z1803⟩,(R u57 Z3020 57),Z4528⟩,⟨⟨Z618,(R Z5653 u100 100),Z618,Z618⟩,⟨(R u7 Z1996 7),(R Z7063 u74 74),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3585,(R (R Z4967 u93 93) u100 100)⟩,⟨⟨Z1003,Z5757,Z1003,Z1003⟩,⟨Z2269,Z7705,Z2269,Z2269⟩,Z3823,Z5116⟩,⟨⟨Z1226,Z6469,Z1226,Z1226⟩,(R (R (R Z2660 u113 113) u119 119) u123 123),Z4180,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5278,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u62 Z1510 62),(R Z6732 u74 74),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2744 u54 54),(R Z4378 u93 93)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5588 u100 100),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1879,(R Z6895 u74 74),Z1879,Z1879⟩,Z3326,Z4622⟩,⟨⟨(R u7 Z707 7),(R Z5675 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z2072,Z7267,Z2072,Z2072⟩,Z3663,(R Z4997 u100 100)⟩,⟨⟨Z1079,Z5797,Z1079,Z1079⟩,(R u126 Z2382 126),Z3863,Z5138⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5513 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z1692 65),Z6768,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2848,Z4450⟩,⟨⟨(R u71 Z367 71),Z5610,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1925,Z6926,Z1925,Z1925⟩,Z3413,(R Z4682 u114 114)⟩,⟨⟨Z798,(R (R Z5694 u100 100) u114 114),Z798,Z798⟩,⟨(R Z2159 u46 46),(R Z7386 u52 52),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3718,Z5027⟩,⟨⟨(R u7 Z1141 7),(R Z5838 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u127 (R u111 Z2441 111) 127),(R Z4074 u100 100),Z5170⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5532 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1760 u100 100),Z6824,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z2935 57),(R Z4487 u100 100)⟩,⟨⟨(R u76 Z581 76),Z5633,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1971,Z7023,Z1971,Z1971⟩,Z3506,Z4919⟩,⟨⟨(R (R Z967 u81 81) u91 91),Z5730,(R (R Z967 u81 81) u91 91),(R (R Z967 u81 81) u91 91)⟩,⟨(R (R Z2239 u105 105) u123 123),(R Z7616 u52 52),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3778,(R Z5102 u93 93)⟩,⟨⟨Z1206,Z5981,Z1206,Z1206⟩,(R Z2506 u128 128),(R Z4142 u100 100),(R Z5227 u93 93)⟩⟩,⟨⟨⟨Z293,(R Z5557 u93 93),Z293,Z293⟩,⟨(R Z1815 u100 100),(R Z6867 u52 52),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u57 (R u27 Z3033 27) 57),Z4548⟩,⟨⟨Z652,(R (R Z5657 u100 100) u114 114),Z652,Z652⟩,⟨(R u71 Z2016 71),(R Z7102 u74 74),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3594,(R (R Z4973 u93 93) u114 114)⟩,⟨⟨(R u82 Z1012 82),Z5766,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u76 Z2275 76),(R Z7728 u52 52),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3828,Z5120⟩,⟨⟨Z1230,Z6611,Z1230,Z1230⟩,(R (R (R Z2665 u113 113) u119 119) u123 123),(R Z4206 u100 100),(R Z5248 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z5290,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z6743 u74 74),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,(R (R Z2769 u119 119) u125 125),(R Z4392 u93 93)⟩,⟨⟨(R u7 Z337 7),(R (R Z5592 u100 100) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1898,(R (R Z6900 u74 74) u119 119),Z1898,Z1898⟩,Z3341,Z4640⟩,⟨⟨Z758,(R Z5680 u100 100),Z758,Z758⟩,⟨(R Z2079 u100 100),(R (R Z7292 u52 52) u119 119),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3675,Z5003⟩,⟨⟨(R (R Z1102 u18 18) u54 54),(R Z5803 u114 114),(R (R Z1102 u18 18) u54 54),(R (R Z1102 u18 18) u54 54)⟩,(R u126 Z2390 126),Z3874,Z5145⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5517 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1718,Z6786,Z1718,Z1718⟩,Z2878,(R Z4470 u100 100)⟩,⟨⟨(R u1 Z389 1),Z5614,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6939,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3425,(R Z4688 u114 114)⟩,⟨⟨(R u76 Z803 76),(R Z5699 u100 100),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R (R Z2186 u74 74) u105 105) u122 122),Z7463,(R (R (R Z2186 u74 74) u105 105) u122 122),(R (R (R Z2186 u74 74) u105 105) u122 122)⟩,Z3737,(R Z5044 u114 114)⟩,⟨⟨(R u71 Z1161 71),Z5844,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2472,Z4088,Z5176⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5539 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6834,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u57 Z2940 57),(R Z4494 u100 100)⟩,⟨⟨(R (R u76 (R Z595 u74 74) 76) u92 92),(R Z5638 u114 114),(R (R u76 (R Z595 u74 74) 76) u92 92),(R (R u76 (R Z595 u74 74) 76) u92 92)⟩,⟨Z1975,(R Z7037 u74 74),Z1975,Z1975⟩,Z3534,Z4926⟩,⟨⟨(R u28 Z975 28),(R Z5739 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2245,(R (R Z7632 u52 52) u119 119),Z2245,Z2245⟩,Z3784,(R Z5106 u93 93)⟩,⟨⟨Z1213,Z6299,Z1213,Z1213⟩,(R (R Z2581 u52 52) u54 54),Z4160,(R Z5231 u93 93)⟩⟩,⟨⟨⟨Z297,(R Z5563 u93 93),Z297,Z297⟩,⟨Z1820,(R Z6876 u52 52),Z1820,Z1820⟩,(R (R (R Z3118 u122 122) u123 123) u128 128),Z4564⟩,⟨⟨Z657,(R Z5661 u100 100),Z657,Z657⟩,⟨Z2038,(R Z7158 u74 74),Z2038,Z2038⟩,Z3614,(R Z4977 u93 93)⟩,⟨⟨Z1025,Z5771,Z1025,Z1025⟩,⟨(R u76 Z2287 76),Z7808,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3833,Z5124⟩,⟨⟨(R u28 (R u27 Z1349 27) 28),(R Z6693 u52 52),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,Z2710,Z4220,(R (R Z5252 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5301 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1630 u31 31) u64 64),Z6756,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,(R u126 Z2806 126),(R Z4412 u93 93)⟩,⟨⟨(R u7 Z343 7),(R Z5596 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1905,Z6905,Z1905,Z1905⟩,Z3359,(R Z4652 u114 114)⟩,⟨⟨Z772,(R Z5684 u100 100),Z772,Z772⟩,⟨(R u57 Z2086 57),Z7302,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3690,Z5009⟩,⟨⟨(R u82 Z1115 82),Z5812,(R u82 Z1115 82),(R u82 Z1115 82)⟩,Z2396,Z3878,(R Z5151 u114 114)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5523 u93 93) u100 100),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1726,Z6810,Z1726,Z1726⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4474 u100 100)⟩,⟨⟨Z458,(R Z5619 u114 114),Z458,Z458⟩,⟨Z1952,Z6974,Z1952,Z1952⟩,Z3469,Z4712⟩,⟨⟨(R u90 (R u82 Z901 82) 90),(R Z5705 u100 100),(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨Z2198,Z7580,Z2198,Z2198⟩,Z3756,Z5054⟩,⟨⟨(R u95 (R u71 Z1172 71) 95),(R Z5855 u114 114),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,(R (R Z2480 u46 46) u64 64),(R Z4100 u114 114),Z5185⟩⟩,⟨⟨⟨Z261,(R Z5544 u93 93),Z261,Z261⟩,⟨Z1787,Z6856,Z1787,Z1787⟩,(R u57 (R Z2948 u25 25) 57),(R Z4506 u100 100)⟩,⟨⟨Z602,Z5645,Z602,Z602⟩,⟨(R u7 Z1984 7),(R Z7046 u74 74),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3550,Z4933⟩,⟨⟨(R u82 Z997 82),Z5748,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z2253,(R Z7665 u52 52),Z2253,Z2253⟩,Z3805,(R Z5111 u93 93)⟩,⟨⟨Z1222,(R Z6347 u119 119),Z1222,Z1222⟩,Z2632,Z4172,Z5236⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z5573 u93 93) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1827,(R Z6884 u74 74),Z1827,Z1827⟩,(R u62 (R u57 Z3130 57) 62),Z4582⟩,⟨⟨Z669,(R (R Z5666 u100 100) u114 114),Z669,Z669⟩,⟨Z2046,Z7181,Z2046,Z2046⟩,Z3635,(R Z4985 u114 114)⟩,⟨⟨Z1041,(R Z5777 u114 114),Z1041,Z1041⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7825 u52 52),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3840,(R Z5129 u100 100)⟩,⟨⟨(R u28 (R u27 Z1403 27) 28),Z6715,(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,(R (R Z2716 u100 100) u114 114),(R Z4232 u114 114),(R Z5256 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20861 ok20861)
