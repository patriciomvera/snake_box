import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s36154 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981870489734168604) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 8633895973994342301736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430036163) (lf 8043744298613848326220) (lf 14430036163) (lf 14430036163)) (node (lf 66527500738633) (lf 8781532972581023940640) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647185) (lf 983051) (lf 647185) (lf 647185)) (node (lf 1044928033423917192) (lf 94564443029548) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449731143) (lf 972854494452875272) (lf 7449731143) (lf 7449731143)) (node (lf 958573) (lf 7674755369545411149892) (lf 958573) (lf 958573))) (node (node (lf 117110136316053) (lf 7896161310237346398232) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 918833288083767348) (lf 1450033) (lf 1450033)) (node (lf 119311441748167) (lf 909804095509020684) (lf 119311441748167) (lf 119311441748167)) (lf 3244331)) (node (node (lf 88521223397525) (lf 837755299040804892) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466155389082) (lf 1053942375477149750) (lf 104466155389082) (lf 104466155389082)) (node (lf 1585320401457348688) (lf 7674728321559367811092) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3539291))) (node (node (node (lf 1597603) (lf 837768490630152199) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 8412634124301227360296) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 8634040113371674230868) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411765419) (lf 8191237164420267802660) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695903) (lf 7895963151853741735960) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 8043744281021662281772) (lf 129205167022243) (lf 129205167022243)) (node (lf 53331750395921) (lf 7674566185375712411656) (lf 53331750395921) (lf 53331750395921)) (node (lf 3514795) (lf 1071984269159415912) (lf 3514795) (lf 3514795))) (node (node (lf 18143619768341) (lf 83570937561112) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959873587) (lf 8634058110177997701172) (lf 3959873587) (lf 3959873587)) (node (lf 14564360344) (lf 7305676342096147333132) (lf 14564360344) (lf 14564360344)) (lf 3211577)) (node (node (lf 4228112407) (lf 918820093944234012) (lf 4228112407) (lf 4228112407)) (node (lf 12819325087) (lf 102262635036730) (lf 12819325087) (lf 12819325087)) (node (lf 1859747) (lf 118757993480214) (lf 1859747) (lf 1859747)) (lf 3309929))) (node (node (node (lf 1122313) (lf 100064618807350) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 11275272232) (lf 1384489) (lf 1384489)) (node (lf 1053962173398221003) (lf 981902372954128470) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1648378493627121710) (lf 1044953871946678310) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 11879456909) (lf 6715425574329711493144) (lf 11879456909) (lf 11879456909)) (node (lf 90673421238059478307651596) (lf 128654404042796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430150867) (lf 8560172030501967134728) (lf 14430150867) (lf 14430150867)) (lf 3326223)) (node (node (lf 118757994471560) (lf 6641602571436743295004) (lf 118757994471560) (lf 118757994471560)) (node (lf 3691307031) (lf 8633913996089433210934) (lf 3691307031) (lf 3691307031)) (node (lf 122060489179290) (lf 7674755338759085572108) (lf 122060489179290) (lf 122060489179290)) (lf 3162439)) (node (node (lf 10625756950164884619280) (lf 1026906483659112476) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13624713411) (lf 112158239719496) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425541) (lf 909834881834975254) (lf 128108474425541) (lf 128108474425541)) (lf 3424633))) (node (node (node (lf 614411) (lf 14228185172) (lf 614411) (lf 614411)) (node (lf 3288670217) (lf 7822239236948668891180) (lf 3288670217) (lf 3288670217)) (node (lf 112713566560397) (lf 125358956118106) (lf 112713566560397) (lf 112713566560397)) (node (lf 16510632146) (lf 972886382974910512) (lf 16510632146) (lf 16510632146))) (node (node (lf 115459056894099) (lf 819738703118647320) (lf 115459056894099) (lf 115459056894099)) (node (lf 3154468903) (lf 837768493180338228) (lf 3154468903) (lf 3154468903)) (node (lf 12544308438262509764628) (lf 6272559594774731063308) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3440925)) (node (node (lf 837756402579759250) (lf 7896017197248293535772) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120508441) (lf 7896161326730020814902) (lf 8120508441) (lf 8120508441)) (node (lf 53332690001951) (lf 7305631310497920057364) (lf 53332690001951) (lf 53332690001951)) (lf 3293521)) (node (node (lf 11208532131) (lf 8633850937998068514856) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 119854821228616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798311) (lf 972885281986871322) (lf 16577798311) (lf 16577798311)) (lf 3441023)))) (node (node (node (node (lf 155659) (lf 819747500218302504) (lf 155659) (lf 155659)) (node (lf 99517413499043) (lf 837761897721184296) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729259987013) (lf 119860458373196) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621353596925313064) (lf 8781541979780278698016) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 385055) (lf 702645109585575960) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 94566053642284) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 7305577260705321746440) (lf 14966989007) (lf 14966989007)) (node (lf 1711431637323710524) (lf 1044953873959944260) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 954862087250813074) (lf 8634031073187070640152) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1369121227842846736) (lf 8412670159695316156468) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122609976631495) (lf 6272586616372495335436) (lf 122609976631495) (lf 122609976631495)) (lf 3178801)) (node (node (lf 87971467575444) (lf 954848888547246108) (lf 87971467575444) (lf 87971467575444)) (node (lf 4094074925) (lf 125356540198966) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401323032608) (lf 8781541973183208931348) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3375457))) (node (node (node (lf 2483101701) (lf 954862086109429812) (lf 2483101701) (lf 2483101701)) (node (lf 10846928735012546469894) (lf 8412670153098246389800) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 113813212455107) (lf 8634058127770183745620) (lf 113813212455107) (lf 113813212455107)) (node (lf 130857655943338) (lf 999917875538673700) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1140957193) (lf 756688308335345688) (lf 1140957193) (lf 1140957193)) (node (lf 1053944578930204834) (lf 963864886311043116) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14027440332) (lf 8191093033839028895752) (lf 14027440332) (lf 14027440332)) (lf 3293449)) (node (node (lf 1677910025) (lf 10201530392) (lf 1677910025) (lf 1677910025)) (node (lf 4094074901) (lf 98964100350004) (lf 4094074901) (lf 4094074901)) (node (lf 52232909840411) (lf 7010555458514021908492) (lf 52232909840411) (lf 52232909840411)) (lf 3359035)) (node (node (lf 12819112095) (lf 8412670146501176623132) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309471) (lf 116560715481146) (lf 105015911309471) (lf 105015911309471)) (node (lf 59930430972003) (lf 792723697592205334) (lf 59930430972003) (lf 59930430972003)) (lf 3162479))) (node (node (node (lf 79791760533807327459983364) (lf 112159246352456) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112241189) (lf 7527082324569524437036) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921925) (lf 1026938369496318038) (lf 44535388921925) (lf 44535388921925)) (node (lf 958563) (lf 972874287944171562) (lf 958563) (lf 958563))) (node (node (lf 14026940553) (lf 8043591147639215128600) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292621) (lf 819754093060210740) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698602707) (lf 8560181037701221892104) (lf 14698602707) (lf 14698602707)) (lf 3227927)) (node (node (lf 50031738740763) (lf 7822194192156302082076) (lf 50031738740763) (lf 50031738740763)) (node (lf 135252682399910) (lf 981884780365283382) (lf 135252682399910) (lf 135252682399910)) (node (lf 6241869901) (lf 8191291194421656813580) (lf 6241869901) (lf 6241869901)) (lf 3293511)) (node (node (lf 10805829785) (lf 8634103132980131954716) (lf 10805829785) (lf 10805829785)) (node (lf 14161600707) (lf 1053958868151468104) (lf 14161600707) (lf 14161600707)) (node (lf 127558718603460) (lf 118760543928342) (lf 127558718603460) (lf 127558718603460)) (lf 3187075))) (node (node (node (lf 81000833945388945089052676) (lf 117656804851798) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318121824421) (lf 8412535047308448284716) (lf 97318121824421) (lf 97318121824421)) (node (lf 114362968260748) (lf 15301640288) (lf 114362968260748) (lf 114362968260748)) (node (lf 958517) (lf 8781587024572645507120) (lf 958517) (lf 958517))) (node (node (lf 46731190542357) (lf 837753101628162072) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 918833285130944564) (lf 7449468967) (lf 7449468967)) (node (lf 118761551708356) (lf 7305577262904345001996) (lf 118761551708356) (lf 118761551708356)) (lf 3277089)) (node (node (lf 981886983952621714) (lf 98966515908636) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1405189057927249944) (lf 8634031089679745056822) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 105784551419033653416149022) (lf 972867689397911572) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424597)) (node (node (lf 15235080355) (lf 6862999535715749363752) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 8053850184) (lf 125908377247941) (lf 125908377247941)) (node (lf 15235342503) (lf 1044953871141371930) (lf 15235342503) (lf 15235342503)) (lf 819738704125280280)))) (node (node (node (node (lf 548883) (lf 1026913083077722152) (lf 548883) (lf 548883)) (node (lf 125905692598437) (lf 981877083783888936) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259986953) (lf 13690994764) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 8781587015776552484896) (lf 1925227) (lf 1925227))) (node (node (lf 1187975) (lf 85772107743256) (lf 1187975) (lf 1187975)) (node (lf 90068884532267569981440010) (lf 918828890037256236) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 882780298318888968) (lf 16040714443) (lf 16040714443)) (node (lf 210014640521278) (lf 1044953874094161990) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 47832447000599) (lf 963853889584152600) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702697) (lf 8043744285419708792884) (lf 11879702697) (lf 11879702697)) (node (lf 1108007568621101254) (lf 7231844329804901122060) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3326257)) (node (node (lf 1302559) (lf 1053928081825792028) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 12214796342) (lf 1564735) (lf 1564735)) (node (lf 7181459523) (lf 8781587009179482718228) (lf 7181459523) (lf 7181459523)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 12080701492) (lf 4630618117) (lf 4630618117)) (node (lf 100617059377319) (lf 981877084186689576) (lf 100617059377319) (lf 100617059377319)) (node (lf 129206375243971) (lf 14227865684) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315742797) (lf 8560081975002093977638) (lf 7315742797) (lf 7315742797))) (node (node (lf 2214731785) (lf 7527046284777389129752) (lf 2214731785) (lf 2214731785)) (node (lf 33538393350187) (lf 981879284820557868) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027440272) (lf 8560036922513145774088) (lf 14027440272) (lf 14027440272)) (lf 3244301)) (node (node (lf 2214797321) (lf 756690504137375772) (lf 2214797321) (lf 2214797321)) (node (lf 1482916) (lf 128654940913716) (lf 1482916) (lf 1482916)) (node (lf 12765570287955624935450) (lf 972874285930905612) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3277117)) (node (node (lf 14966841503) (lf 8043744272225569259548) (lf 14966841503) (lf 14966841503)) (node (lf 1564833) (lf 102262635233338) (lf 1564833) (lf 1564833)) (node (lf 59930430971973) (lf 891806189405683734) (lf 59930430971973) (lf 59930430971973)) (lf 3482023))) (node (node (node (lf 92919001391241) (lf 125353386082376) (lf 92919001391241) (lf 92919001391241)) (node (lf 2751782921) (lf 810742497369554988) (lf 2751782921) (lf 2751782921)) (node (lf 59928820162629) (lf 125358687682646) (lf 59928820162629) (lf 59928820162629)) (node (lf 974899) (lf 8781541985277836836906) (lf 974899) (lf 974899))) (node (node (lf 7674638256168252833928) (lf 810731503863889944) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 96768634470540) (lf 819754094670823476) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698569875) (lf 999917873659625480) (lf 14698569875) (lf 14698569875)) (lf 3162395)) (node (node (lf 102815008792731) (lf 8633850931400998748188) (lf 102815008792731) (lf 102815008792731)) (node (lf 3691421721) (lf 12214403126) (lf 3691421721) (lf 3691421721)) (node (lf 6510321693) (lf 1044953870201847820) (lf 6510321693) (lf 6510321693)) (lf 3244363)) (node (node (lf 10805780625) (lf 10469965852) (lf 10805780625) (lf 10805780625)) (node (lf 8338874188302428700867) (lf 117654187327560) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127558718357668) (lf 118761215098902) (lf 127558718357668) (lf 127558718357668)) (lf 3416479))) (node (node (node (lf 112711552868493) (lf 119855828107354) (lf 112711552868493) (lf 112711552868493)) (node (lf 128104984289447) (lf 837764093523214380) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436465227) (lf 128658162139236) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 972891881472655422) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321931657363) (lf 83569326751768) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819243183) (lf 98962489540660) (lf 12819243183) (lf 12819243183)) (node (lf 118761551593620) (lf 8191020978444014092300) (lf 118761551593620) (lf 118761551593620)) (lf 3260709)) (node (node (lf 33537319477275) (lf 7822239228152575868956) (lf 33537319477275) (lf 33537319477275)) (node (lf 11584834534455804051498) (lf 117659958689846) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1004422578034032798) (lf 8781415872393642328084) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3359063)) (node (node (lf 55528357404707) (lf 8043591156435308150824) (lf 55528357404707) (lf 55528357404707)) (node (lf 125358554316997) (lf 128650914381896) (lf 125358554316997) (lf 125358554316997)) (node (lf 16577519783) (lf 8781415878990712094752) (lf 16577519783) (lf 16577519783)) (lf 10201653272)))) (node (node (node (node (lf 1335431) (lf 11543085063) (lf 1335431) (lf 1335431)) (node (lf 1026915284316102818) (lf 11274879016) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729796874249) (lf 1053954471044661324) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076604459) (lf 972868789983297572) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302663) (lf 6715371531134182948888) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 8412670155297269645356) (lf 129204227498147) (lf 129204227498147)) (node (lf 8781650092566125297862) (lf 999873890375352328) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3252619) (lf 999917878491463760) (lf 3252619) (lf 3252619))) (node (node (lf 84023517546404981246148614) (lf 119856968712216) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11879653521) (lf 117659824472116) (lf 11879653521) (lf 11879653521)) (node (lf 119311374647448) (lf 972867688861040652) (lf 119311374647448) (lf 119311374647448)) (lf 3473717)) (node (node (lf 6375612447) (lf 918820092333621276) (lf 6375612447) (lf 6375612447)) (node (lf 4228309023) (lf 102261024423994) (lf 4228309023) (lf 4228309023)) (node (lf 15369789635) (lf 999883785980035094) (lf 15369789635) (lf 15369789635)) (lf 3457381))) (node (node (node (lf 581639) (lf 954863185621057590) (lf 581639) (lf 581639)) (node (lf 11745419427) (lf 92367030583336) (lf 11745419427) (lf 11745419427)) (node (lf 129207314800843) (lf 1026937271326900308) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315497005) (lf 972886382303821862) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436088337) (lf 8412490000317058220056) (lf 5436088337) (lf 5436088337)) (node (lf 26941055082509) (lf 94566053838892) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 7305793433487435923464) (lf 6107603027) (lf 6107603027)) (lf 3211535)) (node (node (lf 119307817394313) (lf 756690505747988508) (lf 119307817394313) (lf 119307817394313)) (node (lf 1499191) (lf 7527109351664846848054) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 8781532961585907662860) (lf 122610245001371) (lf 122610245001371)) (lf 3309887)) (node (node (lf 53328528777233) (lf 981870487116922908) (lf 53328528777233) (lf 53328528777233)) (node (lf 4765294659) (lf 981896874993221704) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 1071953475719790614) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3506547))) (node (node (node (lf 92369178402950) (lf 589835) (lf 92369178402950) (lf 92369178402950)) (node (lf 26940786647049) (lf 810742498980167724) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939107644646129676) (lf 1053962166686449754) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13651122103079349665842) (lf 1071975469979385898) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3422740499) (lf 819738701508034584) (lf 3422740499) (lf 3422740499)) (node (lf 3288719403) (lf 837768491569725492) (lf 3288719403) (lf 3288719403)) (node (lf 12544308438262509879364) (lf 5682263784414951669772) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3293467)) (node (node (lf 120409073885339) (lf 6862999529118679597084) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120623129) (lf 918834385984782390) (lf 8120623129) (lf 8120623129)) (node (lf 1826911) (lf 118757188091924) (lf 1826911) (lf 1826911)) (lf 3457357)) (node (node (lf 2885984291) (lf 7822194198753371848744) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 117655797940296) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577847529) (lf 972865490777276442) (lf 16577847529) (lf 16577847529)) (lf 3539325))) (node (node (node (lf 112161729937549) (lf 15301927012) (lf 112161729937549) (lf 112161729937549)) (node (lf 128104447385737) (lf 8633913990591875072044) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302214727) (lf 666609718516678668) (lf 5302214727) (lf 5302214727)) (node (lf 2023639) (lf 7674737355146901635140) (lf 2023639) (lf 2023639))) (node (node (lf 117108525670547) (lf 7822338305145354944536) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452267) (lf 8043699249423435006004) (lf 16040452267) (lf 16040452267)) (node (lf 65426780905495) (lf 765688905285681164) (lf 65426780905495) (lf 65426780905495)) (lf 3260711)) (node (node (lf 33537319477269) (lf 8633895967397272535068) (lf 33537319477269) (lf 33537319477269)) (node (lf 12752216234) (lf 8634058111277509328950) (lf 12752216234) (lf 12752216234)) (node (lf 1004422578034032798) (lf 7674638249566820237332) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3391835)) (node (node (lf 55528894341157) (lf 819747495990444072) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027664485213765386246) (lf 8412670172889455689804) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1108013066850189478) (lf 972874287273082912) (lf 1108013066850189478) (lf 1108013066850189478)) (lf 774704900767711243))))) (node (node (node (node (node (lf 155653) (lf 10470088732) (lf 155653) (lf 155653)) (node (lf 95119098552483) (lf 100066832859176) (lf 95119098552483) (lf 95119098552483)) (node (lf 14430101703) (lf 963882478497087564) (lf 14430101703) (lf 14430101703)) (node (lf 66527500738601) (lf 7674737335355692335136) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 385035) (lf 6346382606463792283672) (lf 385035) (lf 385035)) (node (lf 1044931881915957384) (lf 1026915279751938092) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7449862223) (lf 666607513118081032) (lf 7449862223) (lf 7449862223)) (node (lf 893021) (lf 972891881875308612) (lf 893021) (lf 893021))) (node (node (lf 117110136348821) (lf 8043735262827291246616) (lf 117110136348821) (lf 117110136348821)) (node (lf 11215841098488869093392) (lf 7896161325630509187124) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881991) (lf 936825693675896844) (lf 122610110881991) (lf 122610110881991)) (lf 3391789)) (node (node (lf 88521223397517) (lf 8633913981795782049820) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094124085) (lf 12214599734) (lf 4094124085) (lf 4094124085)) (node (lf 1585320401457348640) (lf 8191237155624174780436) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3277151))) (node (node (node (lf 106663500726406) (lf 837768495797583924) (lf 106663500726406) (lf 106663500726406)) (node (lf 88858040197222780681601030) (lf 112161460944936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 117661971955796) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129207851638955) (lf 7674755351953225105444) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695919) (lf 8043537104443686584344) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 8412679162496524402732) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 53331750363153) (lf 972865489569316872) (lf 53331750363153) (lf 53331750363153)) (lf 3178761)) (node (node (lf 1677910037) (lf 8634103130781108699160) (lf 1677910037) (lf 1677910037)) (node (lf 1482805) (lf 119858847760436) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 7674611223571009454092) (lf 1794139) (lf 1794139)) (lf 3227961)) (node (node (lf 6375596055) (lf 7896161312436369653788) (lf 6375596055) (lf 6375596055)) (node (lf 12819292335) (lf 112162668904506) (lf 12819292335) (lf 12819292335)) (node (lf 15772442819) (lf 999887084514967574) (lf 15772442819) (lf 15772442819)) (lf 3359083))) (node (node (node (lf 40134926016521) (lf 954865384644313146) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663461) (lf 6715425585324827770924) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173263995074) (lf 8412697199984778100822) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16040943823) (lf 7231916403891613597738) (lf 16040943823) (lf 16040943823))) (node (node (lf 14026940557) (lf 6862999526919656341528) (lf 14026940557) (lf 14026940557)) (node (lf 90673421238057828838834188) (lf 1053936878858616876) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698586323) (lf 7674737322161552801800) (lf 14698586323) (lf 14698586323)) (lf 3195157)) (node (node (lf 972865490711117960) (lf 6715389547731715719196) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638307581975) (lf 102266795671606) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410617757850) (lf 972888579582279692) (lf 120410617757850) (lf 120410617757850)) (lf 3211591)) (node (node (lf 10625756950164750401552) (lf 1053928081825988636) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14161584323) (lf 981901273039798344) (lf 14161584323) (lf 14161584323)) (node (lf 128108474425509) (lf 936856480001851414) (lf 128108474425509) (lf 128108474425509)) (lf 3449251))) (node (node (node (lf 1155085) (lf 116557293224020) (lf 1155085) (lf 1155085)) (node (lf 7046832169) (lf 7896026213243641315372) (lf 7046832169) (lf 7046832169)) (node (lf 114912724033677) (lf 128657491050586) (lf 114912724033677) (lf 114912724033677)) (node (lf 991349) (lf 8781541988576371720240) (lf 991349) (lf 991349))) (node (node (lf 1220629) (lf 7822257240352062128152) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 8633913994989921583156) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530437) (lf 6493920523659648335884) (lf 119311307530437) (lf 119311307530437)) (lf 3178785)) (node (node (lf 981871590655615122) (lf 8043591149838238384156) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1405152774043533336) (lf 8043735279319965663286) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 6510338127) (lf 7674566191972782178324) (lf 6510338127) (lf 6510338127)) (lf 3342673)) (node (node (lf 11476967587) (lf 94569274638376) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 125351037239368) (lf 117111747289283) (lf 117111747289283)) (node (lf 15637995687) (lf 972886381498515482) (lf 15637995687) (lf 15637995687)) (lf 3506559)))) (node (node (node (node (lf 286731) (lf 92368037019688) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 918826688061177896) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 981896877006602316) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621361843598065704) (lf 972891879459389472) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 647199) (lf 7822122132363240767512) (lf 647199) (lf 647199)) (node (lf 90067113590792198824411146) (lf 7822338316140471222316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 7674512142180183867400) (lf 16040730831) (lf 16040730831)) (node (lf 7449862207) (lf 972891882009526342) (lf 7449862207) (lf 7449862207))) (node (node (lf 954862087519248530) (lf 116558433779736) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1369121227708629008) (lf 8634031088580233429044) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 999917878962176198) (lf 7674539165976971395084) (lf 999917878962176198) (lf 999917878962176198)) (lf 3211569)) (node (node (lf 87971467575436) (lf 981870486714122268) (lf 87971467575436) (lf 87971467575436)) (node (lf 4094074909) (lf 1026920778652483638) (lf 4094074909) (lf 4094074909)) (node (lf 1859683) (lf 7674755343157132083220) (lf 1859683) (lf 1859683)) (lf 3408225))) (node (node (node (lf 4630585349) (lf 963869285364187188) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 116559507521576) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410416455883) (lf 119860995244116) (lf 120410416455883) (lf 120410416455883)) (node (lf 129207784521898) (lf 1044953871812460580) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 2214731789) (lf 6641602569237720039448) (lf 2214731789) (lf 2214731789)) (node (lf 1053944579064422562) (lf 981879283209945132) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 114912791199888) (lf 6494001586253917896712) (lf 114912791199888) (lf 114912791199888)) (lf 3326217)) (node (node (lf 18143619751945) (lf 6346436651858344083484) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557072917) (lf 8634103146174271488052) (lf 3557072917) (lf 3557072917)) (node (lf 50033349713947) (lf 7231916387398939181068) (lf 50033349713947) (lf 50033349713947)) (lf 3391803)) (node (node (lf 14966595743) (lf 8634031075386093895708) (lf 14966595743) (lf 14966595743)) (node (lf 860289795624386718) (lf 954865383637680186) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 57731139264581) (lf 118758396182550) (lf 57731139264581) (lf 57731139264581)) (lf 3285391))) (node (node (node (lf 79791760605864921497911300) (lf 116557292929096) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288670247) (lf 7822230229749414133804) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 14362083414) (lf 44535388921869) (lf 44535388921869)) (node (lf 958547) (lf 7674737340853250474026) (lf 958547) (lf 958547))) (node (node (lf 11879587985) (lf 810731502253277208) (lf 11879587985) (lf 11879587985)) (node (lf 95119232770189) (lf 7527091336166825705524) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134467) (lf 972888579313844232) (lf 14430134467) (lf 14430134467)) (lf 3277079)) (node (node (lf 85231410240267290920763402) (lf 7895981168451274506268) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16510337207) (lf 100062001168438) (lf 16510337207) (lf 16510337207)) (node (lf 6241869853) (lf 8560226075896518934540) (lf 6241869853) (lf 6241869853)) (lf 3342663)) (node (node (lf 88521223381137) (lf 125354795368476) (lf 88521223381137) (lf 88521223381137)) (node (lf 15235342531) (lf 14227767368) (lf 15235342531) (lf 15235342531)) (node (lf 127558718603428) (lf 999907975236206614) (lf 127558718603428) (lf 127558718603428)) (lf 3219847))) (node (node (node (lf 81000834017446539126980612) (lf 14630469639) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 92919941079177) (lf 8633895976193365557292) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713499443340) (lf 15704342624) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023543) (lf 999917876343980080) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 954846689523990552) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 954862082686779444) (lf 7449600047) (lf 7449600047)) (node (lf 118761551708308) (lf 7453151215494289850380) (lf 118761551708308) (lf 118761551708308)) (lf 3293473)) (node (node (lf 1286173) (lf 810733702887145500) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 116560447045686) (lf 1531963) (lf 1531963)) (node (lf 122610245099727) (lf 6494019607249497178132) (lf 122610245099727) (lf 122610245099727)) (lf 3473749)) (node (node (lf 15235113123) (lf 810740296735686696) (lf 15235113123) (lf 15235113123)) (node (lf 116561924366530) (lf 15301640264) (lf 116561924366530) (lf 116561924366530)) (node (lf 16577847495) (lf 8560289133987883630618) (lf 16577847495) (lf 16577847495)) (lf 83571943997464)))) (node (node (node (node (lf 548899) (lf 11275395112) (lf 548899) (lf 548899)) (node (lf 125906229469349) (lf 92365419773992) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874309) (lf 112158239883340) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030211084331) (lf 999917875270238240) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1302673) (lf 702645112806801432) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 7896161321232462676012) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 891787497707847688) (lf 14966972615) (lf 14966972615)) (node (lf 3187075) (lf 1071975471858434118) (lf 3187075) (lf 3187075))) (node (node (lf 47830836371475) (lf 963853891194765336) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879686313) (lf 963869282746941492) (lf 11879686313) (lf 11879686313)) (node (lf 1108007568553951430) (lf 7305631306099873546252) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3375413)) (node (node (lf 2214846491) (lf 10469572636) (lf 2214846491) (lf 2214846491)) (node (lf 4228341815) (lf 918836583665827898) (lf 4228341815) (lf 4228341815)) (node (lf 7181459491) (lf 999917874464931860) (lf 7181459491) (lf 7181459491)) (lf 3375461))) (node (node (node (lf 73735) (lf 12080021515) (lf 73735) (lf 73735)) (node (lf 11745435815) (lf 119858042454056) (lf 11745435815) (lf 11745435815)) (node (lf 129207314784459) (lf 116556286394452) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742765) (lf 972881984257245222) (lf 7315742765) (lf 7315742765))) (node (node (lf 3288473609) (lf 7822194189957278826520) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131661) (lf 1026915279752134700) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027423888) (lf 972870987127537672) (lf 14027423888) (lf 14027423888)) (lf 3260685)) (node (node (lf 88520954912905) (lf 7527028272577902870556) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482900) (lf 1053941276905127988) (lf 1482900) (lf 1482900)) (node (lf 12765561280206010400794) (lf 8781442889593360089100) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3162431)) (node (node (lf 999903581619609754) (lf 8412679153700431380508) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1450145) (lf 125356808634426) (lf 1450145) (lf 1450145)) (node (lf 57731139018789) (lf 1071950177184858134) (lf 57731139018789) (lf 57731139018789)) (lf 3359091))) (node (node (node (lf 756688309946753158) (lf 128651921014856) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 7046766631) (lf 8412526040109193527340) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 128657222615126) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 8781587021274110623786) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 6863008534118911098904) (lf 1204243) (lf 1204243)) (node (lf 95119165653132) (lf 8412535051706494795828) (lf 95119165653132) (lf 95119165653132)) (node (lf 8043744303020015894674) (lf 1044953869933412360) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3195163)) (node (node (lf 120407194837147) (lf 94568469331996) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120623157) (lf 100063611781174) (lf 8120623157) (lf 8120623157)) (node (lf 6241820749) (lf 1071975467966119948) (lf 6241820749) (lf 6241820749)) (lf 3342667)) (node (node (lf 725166411895472272) (lf 6641602578033813061672) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1613893) (lf 1026938369496236104) (lf 1613893) (lf 1613893)) (node (lf 16040927459) (lf 122060286967830) (lf 16040927459) (lf 16040927459)) (lf 3441021))) (node (node (node (lf 112711552966797) (lf 1106016) (lf 112711552966797) (lf 112711552966797)) (node (lf 128104447402121) (lf 7822257251347178405932) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436465223) (lf 1053967665184194660) (lf 5436465223) (lf 5436465223)) (node (lf 974935) (lf 999917877283504190) (lf 974935) (lf 974935))) (node (node (lf 99516071190675) (lf 1026904284635660312) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040468655) (lf 1026919677798449204) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 8559955859918876213260) (lf 1761367) (lf 1761367)) (lf 3162407)) (node (node (lf 15944730714125) (lf 7896026204447548293148) (lf 15944730714125) (lf 15944730714125)) (node (lf 11584834534455804051482) (lf 963870383869182006) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122610177982622) (lf 7010555462912068419604) (lf 122610177982622) (lf 122610177982622)) (lf 3424599)) (node (node (lf 29140078370853) (lf 810740298346299432) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 983112) (lf 1630279) (lf 1630279)) (node (lf 1108016365787955398) (lf 7010555469509138186272) (lf 1108016365787955398) (lf 1108016365787955398)) (lf 83571944390680)))) (node (node (node (node (lf 1597575) (lf 11543830572) (lf 1597575) (lf 1597575)) (node (lf 1026919682362613922) (lf 92367030386728) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 12101532530700077023300) (lf 13691191372) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 13355938164705535475786) (lf 972870989006585892) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1433735) (lf 6862945483724127797272) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 8634031084182186917932) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 972862191034384392) (lf 1712209) (lf 1712209)) (node (lf 3260675) (lf 1044953874765250640) (lf 3260675) (lf 3260675))) (node (node (lf 84023517546408279848181766) (lf 981868289704280088) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 797232803100295312) (lf 963869284357554228) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311374647448) (lf 8191093036038052151308) (lf 119311374647448) (lf 119311374647448)) (lf 3506485)) (node (node (lf 2080595991) (lf 8412634117704157593628) (lf 2080595991) (lf 2080595991)) (node (lf 11732412989545260630046) (lf 1026922976333332538) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789603) (lf 882793492458504214) (lf 15369789603) (lf 15369789603)) (lf 3506533))) (node (node (node (lf 1122439) (lf 963870384875814966) (lf 1122439) (lf 1122439)) (node (lf 12282290339) (lf 125355600674856) (lf 12282290339) (lf 12282290339)) (node (lf 129207314768067) (lf 128657088397396) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 8191246172719034187814) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 8633850929201975492632) (lf 5436219409) (lf 5436219409)) (node (lf 59926403915789) (lf 8634103141776224976940) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107619411) (lf 7674728314962298044424) (lf 6107619411) (lf 6107619411)) (lf 3244303)) (node (node (lf 87971199090824) (lf 8412471988117571960860) (lf 87971199090824) (lf 87971199090824)) (node (lf 3691405335) (lf 7822257256844736544822) (lf 3691405335) (lf 3691405335)) (node (lf 120410684874907) (lf 7674737324360576057356) (lf 120410684874907) (lf 120410684874907)) (lf 3350935)) (node (node (lf 53328528744465) (lf 8634058096983858167836) (lf 53328528744465) (lf 53328528744465)) (node (lf 5033746499) (lf 112156629106760) (lf 5033746499) (lf 5033746499)) (node (lf 107598678058756990325784612) (lf 118760006991894) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3252619))) (node (node (node (lf 106507) (lf 9060679752) (lf 106507) (lf 106507)) (node (lf 57727649128485) (lf 6863008545114027376684) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114897932) (lf 14630518874) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023651) (lf 972881984928333872) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 8412535036313332006936) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 7527109350565335220276) (lf 3288719399) (lf 3288719399)) (node (lf 12544308438262509879316) (lf 5903624713299868942348) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3326235)) (node (node (lf 120407194820755) (lf 810733699665920028) (lf 120407194820755) (lf 120407194820755)) (node (lf 3557105689) (lf 8633995060882726027318) (lf 3557105689) (lf 3557105689)) (node (lf 53332690034775) (lf 1071938082556788756) (lf 53332690034775) (lf 53332690034775)) (lf 3490125)) (node (node (lf 2886000675) (lf 7895981175048344272936) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 119853210615880) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040927431) (lf 6494019610548032061466) (lf 16040927431) (lf 16040927431)) (lf 3359103))) (node (node (node (lf 112161730035853) (lf 15704580202) (lf 112161730035853) (lf 112161730035853)) (node (lf 128104984289417) (lf 102266124582956) (lf 128104984289417) (lf 128104984289417)) (node (lf 6375989323) (lf 936825696159399948) (lf 6375989323) (lf 6375989323)) (node (lf 2023607) (lf 972886384317087812) (lf 2023607) (lf 2023607))) (node (node (lf 117110136283283) (lf 8043699234030272217112) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226791) (lf 918833286473154612) (lf 12819226791) (lf 12819226791)) (node (lf 12618104422856248672326) (lf 792710503452557324) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3309863)) (node (node (lf 85837127663781805736280084) (lf 100066027552796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12752216218) (lf 119858981978166) (lf 12752216218) (lf 12752216218)) (node (lf 53332690051105) (lf 972874286467776532) (lf 53332690051105) (lf 53332690051105)) (lf 3440987)) (node (node (lf 55528357404677) (lf 7527091329569755938856) (lf 55528357404677) (lf 55528357404677)) (node (lf 12027664488512367419398) (lf 8634031101774372962380) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1108016365787725990) (lf 8781442900588476366880) (lf 1108016365787725990) (lf 1108016365787725990)) (lf 810733703893778460))))) (node (node (node (node (node (lf 286725) (lf 85770967646236) (lf 286725) (lf 286725)) (node (lf 99517145063587) (lf 819747499211669544) (lf 99517145063587) (lf 99517145063587)) (node (lf 963883583311200390) (lf 981896875395989580) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 57731139051561) (lf 972886381901168672) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 647179) (lf 6641530511643681980440) (lf 647179) (lf 647179)) (node (lf 1044931881915941000) (lf 1053936877918814252) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14027448523) (lf 5903624711100845686792) (lf 14027448523) (lf 14027448523)) (node (lf 892989) (lf 8560226106682844512324) (lf 892989) (lf 892989))) (node (node (lf 810733705035423890) (lf 954846690329395224) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11215841098488869093392) (lf 8043735278220454035508) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653084887) (lf 118756651221004) (lf 135804653084887) (lf 135804653084887)) (lf 3457325)) (node (node (lf 86322065875085) (lf 102265050841116) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124077) (lf 100063611977782) (lf 4094124077) (lf 4094124077)) (node (lf 12986944728738600452128) (lf 8781532965983954173972) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3318163))) (node (node (node (lf 872488965) (lf 837768490630152203) (lf 872488965) (lf 872488965)) (node (lf 10846892702916925472774) (lf 8043735271623384268840) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 99740291233317385855918090) (lf 963886876543598676) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 130857656139978) (lf 8191291207615796346916) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 927837191354318982) (lf 756688306724732952) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 8634040091381441675308) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12396576851988690042896) (lf 8191075019440519381000) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3227913)) (node (node (lf 18143619768329) (lf 125354526933016) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187605) (lf 981883682867068980) (lf 3557187605) (lf 3557187605)) (node (lf 51133398212635) (lf 972870987395973132) (lf 51133398212635) (lf 51133398212635)) (lf 3277113)) (node (node (lf 6375858207) (lf 8043735265026314502172) (lf 6375858207) (lf 6375858207)) (node (lf 12819292319) (lf 8043735281518988918842) (lf 12819292319) (lf 12819292319)) (node (lf 15772442787) (lf 1071944679626637334) (lf 15772442787) (lf 15772442787)) (lf 3391851))) (node (node (node (lf 40134926082057) (lf 963872583899070522) (lf 40134926082057) (lf 40134926082057)) (node (lf 2751782949) (lf 6862999537914772619308) (lf 2751782949) (lf 2751782949)) (node (lf 1053962173398212802) (lf 119861129461846) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943791) (lf 7305703380186586021930) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715081) (lf 810731500642664472) (lf 10805715081) (lf 10805715081)) (node (lf 90673421238059478307602444) (lf 11543707692) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14295916739) (lf 972886380290555912) (lf 14295916739) (lf 14295916739)) (lf 3162391)) (node (node (lf 1269787) (lf 6862963500321660567580) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 918834384642572342) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321755) (lf 8191264172823892541452) (lf 6510321755) (lf 6510321755)) (lf 3227975)) (node (node (lf 88521357631641) (lf 10469769244) (lf 88521357631641) (lf 88521357631641)) (node (lf 15235326147) (lf 116554675683400) (lf 15235326147) (lf 15235326147)) (node (lf 125909316706469) (lf 118760409694230) (lf 125909316706469) (lf 125909316706469)) (lf 3473785))) (node (node (node (lf 42334217805837) (lf 981902375571374166) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727649128457) (lf 8043600165833586163756) (lf 57727649128457) (lf 57727649128457)) (node (lf 114362968260804) (lf 1053962167626055770) (lf 114362968260804) (lf 114362968260804)) (node (lf 958565) (lf 972888581998198832) (lf 958565) (lf 958565))) (node (node (lf 46732801122323) (lf 8412553050711841521688) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 102266661453876) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 7010429357724455305228) (lf 117112149942421) (lf 117112149942421)) (lf 3211553)) (node (node (lf 981886983952629915) (lf 810733701276532764) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1405189058061565976) (lf 954863183003811894) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 6510338079) (lf 972865490374623252) (lf 6510338079) (lf 6510338079)) (lf 3375445)) (node (node (lf 15235063971) (lf 774711502937882664) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311491) (lf 128649974775880) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040878279) (lf 972891879056736282) (lf 16040878279) (lf 16040878279)) (lf 756688309341978648)))) (node (node (node (node (lf 548875) (lf 954855489039663144) (lf 548875) (lf 548875)) (node (lf 125906229436579) (lf 954855485617012776) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874311) (lf 1026932871938179148) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241449) (lf 8191291205416773091360) (lf 15638241449) (lf 15638241449))) (node (node (lf 647215) (lf 8043483061248158040088) (lf 647215) (lf 647215)) (node (lf 90068884478223274941366282) (lf 918828888426643500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 972858892499451912) (lf 13893198023) (lf 13893198023)) (node (lf 210014640652382) (lf 8560226107782356140102) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 954862087519273109) (lf 954846691940007960) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 97318524526761) (lf 116560312827956) (lf 97318524526761) (lf 97318524526761)) (node (lf 1108007568621101266) (lf 972862191302819852) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3244337)) (node (node (lf 86321998758028) (lf 85768350007324) (lf 86321998758028) (lf 86321998758028)) (node (lf 4094009373) (lf 128655075131446) (lf 4094009373) (lf 4094009373)) (node (lf 7181475939) (lf 972891878654083092) (lf 7181475939) (lf 7181475939)) (lf 3440993))) (node (node (node (lf 1409392645) (lf 981883683873701940) (lf 1409392645) (lf 1409392645)) (node (lf 100616656707747) (lf 954855488033030184) (lf 100616656707747) (lf 100616656707747)) (node (lf 129206509478091) (lf 981901275053113428) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071985919098699946) (lf 8560289139485441769508) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288473613) (lf 6715389545532692463640) (lf 3288473613) (lf 3288473613)) (node (lf 1417261) (lf 8634058105779951190060) (lf 1417261) (lf 1417261)) (node (lf 114912791199888) (lf 972868788104249352) (lf 114912791199888) (lf 114912791199888)) (lf 3178765)) (node (node (lf 2214797333) (lf 6641584557038233780252) (lf 2214797333) (lf 2214797333)) (node (lf 33538661720085) (lf 125356405981236) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765570287955625001034) (lf 7305703363693911605260) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3440955)) (node (node (lf 12819095707) (lf 116558702215196) (lf 12819095707) (lf 12819095707)) (node (lf 12819243169) (lf 981886979791339578) (lf 12819243169) (lf 12819243169)) (node (lf 57731139264549) (lf 999890383049900054) (lf 57731139264549) (lf 57731139264549)) (lf 3309935))) (node (node (node (lf 79791760605869319544422404) (lf 117656804573256) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26940786663433) (lf 7896017206044386557996) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132458688581) (lf 117655798022230) (lf 51132458688581) (lf 51132458688581)) (node (lf 974947) (lf 972886382572257322) (lf 974947) (lf 974947))) (node (node (lf 14027071633) (lf 8412526029114077249560) (lf 14027071633) (lf 14027071633)) (node (lf 97318390243469) (lf 7822239241346715402292) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 972891877848776712) (lf 14430134419) (lf 14430134419)) (lf 3293463)) (node (node (lf 85232590957989897410068490) (lf 8043555121041219354652) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16510279846) (lf 1026920777310076982) (lf 16510279846) (lf 16510279846)) (node (lf 6510321749) (lf 8781587004781436207116) (lf 6510321749) (lf 6510321749)) (lf 3457353)) (node (node (lf 10805813401) (lf 128653330300956) (lf 10805813401) (lf 10805813401)) (node (lf 14161633475) (lf 116556286296136) (lf 14161633475) (lf 14161633475)) (node (lf 1044961022799544484) (lf 1071965570347876374) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3375485))) (node (node (node (lf 95118293082253) (lf 14630838362) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104447402149) (lf 100067101294636) (lf 128104447402149) (lf 128104447402149)) (node (lf 114362968211596) (lf 128650914381920) (lf 114362968211596) (lf 114362968211596)) (node (lf 991351) (lf 1044953872617766960) (lf 991351) (lf 991351))) (node (node (lf 46732801187861) (lf 963853888912949272) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 963869282075738164) (lf 11879702699) (lf 11879702699)) (node (lf 972894631594852500) (lf 7674512144379207122956) (lf 972894631594852500) (lf 972894631594852500)) (lf 3326241)) (node (node (lf 18143888236565) (lf 6863008536317934354460) (lf 18143888236565) (lf 18143888236565)) (node (lf 33539064422427) (lf 954863184614424630) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610245099679) (lf 7305676346494193844244) (lf 122610245099679) (lf 122610245099679)) (lf 3490133)) (node (node (lf 1017906985415508131) (lf 7527082322370501181480) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 125358017388738) (lf 125352379449416) (lf 125358017388738) (lf 125358017388738)) (node (lf 16577847463) (lf 8191093047033168429088) (lf 16577847463) (lf 16577847463)) (lf 963853892201398296)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11274616843) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 1026913080728682536) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 125358016593996) (lf 44535120437257) (lf 44535120437257)) (node (lf 59930565173323) (lf 1044953871544025120) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1433745) (lf 6346436649659320827928) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 8043735273822407524396) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714439) (lf 936823494652641288) (lf 16040714439) (lf 16040714439)) (node (lf 3195139) (lf 8191291228506517274698) (lf 3195139) (lf 3195139))) (node (node (lf 84022336846697872777953286) (lf 981868288093667352) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318390276241) (lf 8412679166894570913844) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311441764505) (lf 7674566187574735667212) (lf 119311441764505) (lf 119311441764505)) (lf 3391797)) (node (node (lf 2214846487) (lf 85769960620060) (lf 2214846487) (lf 2214846487)) (node (lf 4228341807) (lf 954865381221662778) (lf 4228341807) (lf 4228341807)) (node (lf 1876195) (lf 1044953870738718740) (lf 1876195) (lf 1876195)) (lf 3391845))) (node (node (node (lf 188423) (lf 98965107179572) (lf 188423) (lf 188423)) (node (lf 12282306727) (lf 1053934678895755304) (lf 12282306727) (lf 12282306727)) (node (lf 120410416439491) (lf 8634103163766457532500) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315693645) (lf 8191210143922015158310) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957257) (lf 8043555118842196099096) (lf 5435957257) (lf 5435957257)) (node (lf 33538124898341) (lf 1053936877919010860) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728595) (lf 972874285662470152) (lf 1728595) (lf 1728595)) (lf 3293453)) (node (node (lf 119307817394325) (lf 7822176177757792567324) (lf 119307817394325) (lf 119307817394325)) (node (lf 12148048020) (lf 12080578612) (lf 12148048020) (lf 12148048020)) (node (lf 122610245066955) (lf 7674728317161321299980) (lf 122610245066955) (lf 122610245066955)) (lf 3244351)) (node (node (lf 1318945) (lf 8634040082585348653084) (lf 1318945) (lf 1318945)) (node (lf 12752126112) (lf 12483231802) (lf 12752126112) (lf 12752126112)) (node (lf 59930162274341) (lf 891809487940616214) (lf 59930162274341) (lf 59930162274341)) (lf 3391859))) (node (node (node (lf 83572548509830) (lf 589831) (lf 83572548509830) (lf 83572548509830)) (node (lf 57727112241161) (lf 8633886968994110799916) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947140) (lf 1053959968602800214) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811059) (lf 999917875941326890) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 819738699897421848) (lf 1543675923) (lf 1543675923)) (node (lf 96768634421388) (lf 100067638165556) (lf 96768634421388) (lf 96768634421388)) (node (lf 46734814781461) (lf 1071975467697684488) (lf 46734814781461) (lf 46734814781461)) (lf 3244315)) (node (node (lf 102814874558611) (lf 774704905868115996) (lf 102814874558611) (lf 102814874558611)) (node (lf 3691323417) (lf 7822338321638029361206) (lf 3691323417) (lf 3691323417)) (node (lf 6241820701) (lf 720657306387398676) (lf 6241820701) (lf 6241820701)) (lf 3375437)) (node (node (lf 1335331) (lf 6862963506918730334248) (lf 1335331) (lf 1335331)) (node (lf 55530236715075) (lf 1053959967663112264) (lf 55530236715075) (lf 55530236715075)) (node (lf 15638225095) (lf 127557845188630) (lf 15638225095) (lf 15638225095)) (lf 3473789))) (node (node (node (lf 94568470151309) (lf 8053850119) (lf 94568470151309) (lf 94568470151309)) (node (lf 97318121808009) (lf 7896044227642150830124) (lf 97318121808009) (lf 97318121808009)) (node (lf 6376005711) (lf 15301804132) (lf 6376005711) (lf 6376005711)) (node (lf 974903) (lf 1044953873557291070) (lf 974903) (lf 974903))) (node (node (lf 117108257235091) (lf 10201137176) (lf 117108257235091) (lf 117108257235091)) (node (lf 11745452199) (lf 12080185396) (lf 11745452199) (lf 11745452199)) (node (lf 47834326425623) (lf 8781316788803793485836) (lf 47834326425623) (lf 47834326425623)) (lf 3211559)) (node (node (lf 51129237069845) (lf 8043600157037493141532) (lf 51129237069845) (lf 51129237069845)) (node (lf 11584825526706189451290) (lf 981884780768084022) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122610177917086) (lf 7231916391796985692180) (lf 122610177917086) (lf 122610177917086)) (lf 3490135)) (node (node (lf 55528357437477) (lf 8412526037910170271784) (lf 55528357437477) (lf 55528357437477)) (node (lf 98530627489893313900199942) (lf 8043735291414593568844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365787955366) (lf 7231916398394055458848) (lf 1108016365787955366) (lf 1108016365787955366)) (lf 756690508365234204)))) (node (node (node (node (lf 1335443) (lf 11543085067) (lf 1335443) (lf 1335443)) (node (lf 1026919682631049378) (lf 7822338313941447966760) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1663051) (lf 8043744303011894837332) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535475754) (lf 972874287541518372) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1695879) (lf 756688305114120216) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 116559775957036) (lf 102816082649251) (lf 102816082649251)) (node (lf 53331750412361) (lf 7231844327605877866504) (lf 53331750412361) (lf 53331750412361)) (node (lf 3318163) (lf 1071975472529522768) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 1026904284635856920) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691421747) (lf 981883681256456244) (lf 3691421747) (lf 3691421747)) (node (lf 119311374647448) (lf 6494019602851450667020) (lf 119311374647448) (lf 119311374647448)) (lf 3522869)) (node (node (lf 4228112411) (lf 8633995046589074866204) (lf 4228112411) (lf 4228112411)) (node (lf 12819325111) (lf 1053944574500208698) (lf 12819325111) (lf 12819325111)) (node (lf 1925347) (lf 891800691847462934) (lf 1925347) (lf 1925347)) (lf 3539301))) (node (node (node (lf 1368199) (lf 12214919222) (lf 1368199) (lf 1368199)) (node (lf 12282355879) (lf 1026913082071089192) (lf 12282355879) (lf 12282355879)) (node (lf 981897982156300482) (lf 1053958869091172436) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7449960527) (lf 972891879862042662) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731940489) (lf 94568200896536) (lf 9731940489) (lf 9731940489)) (node (lf 90673421238059478307651620) (lf 125355869110316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839151123) (lf 972885280778911752) (lf 5839151123) (lf 5839151123)) (lf 3260687)) (node (node (lf 118757994471572) (lf 92369446043676) (lf 118757994471572) (lf 118757994471572)) (node (lf 4228309031) (lf 837769592691966006) (lf 4228309031) (lf 4228309031)) (node (lf 122060489244874) (lf 972886380558991372) (lf 122060489244874) (lf 122060489244874)) (lf 3547567)) (node (node (lf 10625473221738958618640) (lf 119857237147676) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 6644359235) (lf 1026932871938015304) (lf 6644359235) (lf 6644359235)) (node (lf 107598678076771388835266596) (lf 999903577189629974) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375481))) (node (node (node (lf 221195) (lf 13690830855) (lf 221195) (lf 221195)) (node (lf 2751766537) (lf 819749695013699628) (lf 2751766537) (lf 2751766537)) (node (lf 114912724082885) (lf 119854821277786) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 972885283463266352) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 8633895965198249279512) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 7822257255745224917044) (lf 4228259887) (lf 4228259887)) (node (lf 12544308434414017740820) (lf 6051198665889813790732) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3375389)) (node (node (lf 120409073901723) (lf 7527082315773431414812) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120606761) (lf 112162400469046) (lf 8120606761) (lf 8120606761)) (node (lf 6510338139) (lf 972862191839690772) (lf 6510338139) (lf 6510338139)) (lf 3178833)) (node (node (lf 3422871587) (lf 8043555127638289121320) (lf 3422871587) (lf 3422871587)) (node (lf 55531042086981) (lf 1026940568519524424) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040927399) (lf 972874286870429722) (lf 16040927399) (lf 16040927399)) (lf 3383707))) (node (node (node (lf 253969) (lf 983047) (lf 253969) (lf 253969)) (node (lf 792726454291169416) (lf 837764096744439852) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449731147) (lf 118756651999244) (lf 7449731147) (lf 7449731147)) (node (lf 16577650871) (lf 8560181070686570725444) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339658901) (lf 918817893310365720) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452263) (lf 8633995059783214399540) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248672278) (lf 882782497342144524) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326247)) (node (node (lf 85837127663780156267462668) (lf 7822257242551085383708) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 104466155389082) (lf 981884782378696758) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332689952801) (lf 8781442893991406600212) (lf 53332689952801) (lf 53332689952801)) (lf 3473755)) (node (node (lf 55528894275589) (lf 7822239234749645635624) (lf 55528894275589) (lf 55528894275589)) (node (lf 12027664488512300269574) (lf 116561923440716) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1108016365385072806) (lf 972885282389524512) (lf 1108016365385072806) (lf 1108016365385072806)) (lf 819740903148535836))))) (node (node (node (node (node (lf 548869) (lf 810740300963545128) (lf 548869) (lf 548869)) (node (lf 125905424130211) (lf 102265856147496) (lf 125905424130211) (lf 125905424130211)) (node (lf 44535120453701) (lf 8634058123372137234508) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500509225) (lf 8191246169420499304480) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 385031) (lf 6715317487938654404632) (lf 385031) (lf 385031)) (node (lf 1400875) (lf 11543314476) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 7231790284410349322248) (lf 14027448519) (lf 14027448519)) (node (lf 761917) (lf 999917877686157380) (lf 761917) (lf 761917))) (node (node (lf 954848893111279762) (lf 8412670144302153367576) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1369121227842879504) (lf 954862083492184116) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 135804250415303) (lf 1071933684510277644) (lf 135804250415303) (lf 135804250415303)) (lf 3522861)) (node (node (lf 88521223348365) (lf 837755300651417628) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124061) (lf 8634103147273783115830) (lf 4094124061) (lf 4094124061)) (node (lf 1585320401457250336) (lf 7674737328758622568468) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342687))) (node (node (node (lf 1409359877) (lf 98965106786356) (lf 1409359877) (lf 1409359877)) (node (lf 10846928731713944436742) (lf 954855486422417448) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99740291233317385788735498) (lf 981901273442500692) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857656139946) (lf 8560226089090658467876) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1187857) (lf 92369177608216) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430763) (lf 117659287601196) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12396644407632502259728) (lf 972867688592605192) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3260681)) (node (node (lf 2214797335) (lf 128653061865496) (lf 2214797335) (lf 2214797335)) (node (lf 4094074917) (lf 12080382004) (lf 4094074917) (lf 4094074917)) (node (lf 52232909905947) (lf 8781415867995595816972) (lf 52232909905947) (lf 52232909905947)) (lf 3309881)) (node (node (lf 10805829787) (lf 954848889352650780) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309487) (lf 954865382027067450) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876069) (lf 765702099425329174) (lf 1876069) (lf 1876069)) (lf 3457387))) (node (node (node (lf 79790579942186610048679940) (lf 102263642062906) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 810742495758942252) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 981902374564741206) (lf 1679437) (lf 1679437)) (node (lf 131407344681134) (lf 7674638261661448142890) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 11879456905) (lf 7822230218754297856024) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292645) (lf 6863008549512073887796) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 8191246156226359771144) (lf 14295916691) (lf 14295916691)) (lf 3211543)) (node (node (lf 50031738724379) (lf 774704902646890524) (lf 50031738724379) (lf 50031738724379)) (node (lf 12752183462) (lf 954863182198407222) (lf 12752183462) (lf 12752183462)) (node (lf 6241869909) (lf 972891878117212172) (lf 6241869909) (lf 6241869909)) (lf 3260743)) (node (node (lf 10805829789) (lf 85769960816668) (lf 10805829789) (lf 10805829789)) (node (lf 13624729795) (lf 1026937269984591944) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 936857579513495574) (lf 128108474179749) (lf 128108474179749)) (lf 3506553))) (node (node (node (lf 80999653353768227677749252) (lf 14362402902) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7046766601) (lf 819749696624312364) (lf 7046766601) (lf 7046766601)) (node (lf 936861435992506508) (lf 14630715482) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958549) (lf 972891880533131312) (lf 958549) (lf 958549))) (node (node (lf 29139004497941) (lf 8633913979596758794264) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 837768494790950964) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 7231790286609372577804) (lf 119311307415701) (lf 119311307415701)) (lf 3244321)) (node (node (lf 981886983818403986) (lf 8633886960198017777692) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1405189058061467672) (lf 8412670160794827784246) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 6376087639) (lf 8781370836397368541204) (lf 6376087639) (lf 6376087639)) (lf 3391829)) (node (node (lf 11476983971) (lf 6715425583125804515368) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 786504) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040878247) (lf 999917874867585050) (lf 16040878247) (lf 16040878247)) (lf 810731504870522904)))) (node (node (node (node (lf 286739) (lf 963862688294420520) (lf 286739) (lf 286739)) (node (lf 99517413531813) (lf 963862685005971496) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453641) (lf 1053954470105055308) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638233256) (lf 8560226086891635212320) (lf 15638233256) (lf 15638233256))) (node (node (lf 81605370723245044590002182) (lf 702645111196188696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267570048622602) (lf 112161729380396) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 720650709317632008) (lf 14966972619) (lf 14966972619)) (node (lf 210014640652350) (lf 999917877820375110) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 47830836387863) (lf 8043744270026546003992) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702701) (lf 954862085102796852) (lf 11879702701) (lf 11879702701)) (node (lf 1108004270019068102) (lf 6493974566855176880140) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3309873)) (node (node (lf 87971467526284) (lf 1026906483658915868) (lf 87971467526284) (lf 87971467526284)) (node (lf 11658617006051033448476) (lf 1053942376416755766) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6778806339) (lf 8560226080294565445652) (lf 6778806339) (lf 6778806339)) (lf 3490145))) (node (node (node (lf 2483134469) (lf 12080021511) (lf 2483134469) (lf 2483134469)) (node (lf 11342766243) (lf 963862687287787560) (lf 11342766243) (lf 11342766243)) (node (lf 120410282221763) (lf 1053958868151566420) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742821) (lf 972874287675736102) (lf 7315742821) (lf 7315742821))) (node (node (lf 5435957261) (lf 6862963498122637312024) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131685) (lf 119858310889516) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912791199888) (lf 8191102041038283653128) (lf 114912791199888) (lf 114912791199888)) (lf 3195149)) (node (node (lf 1677893641) (lf 6862945485923151052828) (lf 1677893641) (lf 1677893641)) (node (lf 93091568025196665124454420) (lf 1026919679140855860) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12765570287955625000986) (lf 7674638245168773726220) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3522875)) (node (node (lf 14966579355) (lf 954848890963263516) (lf 14966579355) (lf 14966579355)) (node (lf 1564849) (lf 12483035194) (lf 1564849) (lf 1564849)) (node (lf 59930162520133) (lf 792726996127137814) (lf 59930162520133) (lf 59930162520133)) (lf 3342703))) (node (node (node (lf 79791760605869320014209030) (lf 119855827861576) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128487) (lf 8043591158634331406380) (lf 57727649128487) (lf 57727649128487)) (node (lf 42336231399437) (lf 8634103164865969160278) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 8191246174918057443370) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 98966247473176) (lf 14027202705) (lf 14027202705)) (node (lf 96768634470564) (lf 8043600170231632674868) (lf 96768634470564) (lf 96768634470564)) (node (lf 14698569923) (lf 8560226073697495678984) (lf 14698569923) (lf 14698569923)) (lf 3326231)) (node (node (lf 87421711769747) (lf 774704904257503260) (lf 87421711769747) (lf 87421711769747)) (node (lf 3691421737) (lf 1053942375476953142) (lf 3691421737) (lf 3691421737)) (node (lf 6510321741) (lf 999917873928060940) (lf 6510321741) (lf 6510321741)) (lf 3195211)) (node (node (lf 10805813393) (lf 1053928082765594652) (lf 10805813393) (lf 10805813393)) (node (lf 15235375299) (lf 981902372551442504) (lf 15235375299) (lf 15235375299)) (node (lf 125909249589412) (lf 936859778536783894) (lf 125909249589412) (lf 125909249589412)) (lf 3391869))) (node (node (node (lf 112710479126669) (lf 14630469643) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318121824393) (lf 819749698234925100) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695823) (lf 983136) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 1071975470382039088) (lf 8121147479) (lf 8121147479))) (node (node (lf 83417800140907063963435012) (lf 981868287690866712) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 981883680853655604) (lf 11879702695) (lf 11879702695)) (node (lf 117112082825364) (lf 972858892767887372) (lf 117112082825364) (lf 117112082825364)) (lf 3195173)) (node (node (lf 18143888236557) (lf 7527091322972686172188) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 8412679167994082541622) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610177982670) (lf 972870987932844052) (lf 122610177982670) (lf 122610177982670)) (lf 3539285)) (node (node (lf 1351717) (lf 7822230227550390878248) (lf 1351717) (lf 1351717)) (node (lf 125358554259650) (lf 15704342600) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040648871) (lf 6494019613846566944800) (lf 16040648871) (lf 16040648871)) (lf 981868290710913048)))) (node (node (node (node (lf 1204359) (lf 1053936879865249836) (lf 1204359) (lf 1204359)) (node (lf 810742502202319010) (lf 1053934678895558696) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 57729259970569) (lf 128656551526476) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076801099) (lf 1071975469308297248) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695889) (lf 6641584554839210524696) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 954857685445673004) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 118756382785544) (lf 16040845519) (lf 16040845519)) (node (lf 3227907) (lf 1044953874362597450) (lf 3227907) (lf 3227907))) (node (node (lf 84023517438318590189256710) (lf 8412697165899917639704) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879686289) (lf 8634040095779488186420) (lf 11879686289) (lf 11879686289)) (node (lf 14564376788) (lf 972865489837752332) (lf 14564376788) (lf 14564376788)) (lf 3424565)) (node (node (lf 4228128799) (lf 7822338307344378200092) (lf 4228128799) (lf 4228128799)) (node (lf 4228309039) (lf 981886979388538938) (lf 4228309039) (lf 4228309039)) (node (lf 15772459235) (lf 855768595756695574) (lf 15772459235) (lf 15772459235)) (lf 3424613))) (node (node (node (lf 319495) (lf 100064618414134) (lf 319495) (lf 319495)) (node (lf 100617059360931) (lf 11275075624) (lf 100617059360931) (lf 100617059360931)) (node (lf 129206509461699) (lf 125358553464916) (lf 129206509461699) (lf 129206509461699)) (node (lf 7315693613) (lf 972885282792177702) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288604689) (lf 774702705234247704) (lf 3288604689) (lf 3288604689)) (node (lf 24741897609229) (lf 11543511084) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 8560081958509419560968) (lf 5839167571) (lf 5839167571)) (lf 3162383)) (node (node (lf 119307280490633) (lf 8043537106642709839900) (lf 119307280490633) (lf 119307280490633)) (node (lf 12148048020) (lf 837769591081353270) (lf 12148048020) (lf 12148048020)) (node (lf 122610245066907) (lf 972885281047347212) (lf 122610245066907) (lf 122610245066907)) (lf 3277119)) (node (node (lf 53328528777241) (lf 117658213859356) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 954875276826345544) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280644) (lf 118759067353110) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424627))) (node (node (node (lf 92368641532038) (lf 1105992) (lf 92368641532038) (lf 92368641532038)) (node (lf 3288670245) (lf 98967589650476) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114947084) (lf 14362280022) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 679987) (lf 1044953872215113770) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 7527091320773662916632) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 819754096281436212) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 666609712141336588) (lf 51132995510293) (lf 51132995510293)) (lf 3277083)) (node (node (lf 120407060603027) (lf 6715425576528734748700) (lf 120407060603027) (lf 120407060603027)) (node (lf 8120623145) (lf 8043699250522946633782) (lf 8120623145) (lf 8120623145)) (node (lf 6241755165) (lf 891794094777614356) (lf 6241755165) (lf 6241755165)) (lf 3391821)) (node (node (lf 2617548835) (lf 774711499716657192) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 14362001480) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638225063) (lf 130856380121110) (lf 15638225063) (lf 15638225063)) (lf 3506557))) (node (node (node (lf 112160656195725) (lf 8053850123) (lf 112160656195725) (lf 112160656195725)) (node (lf 128104984289445) (lf 837764095133827116) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449747535) (lf 15704457322) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 1071975471321563198) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626131) (lf 83570937364504) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226795) (lf 7822338320538517733428) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 738667307118805004) (lf 52232641372183) (lf 52232641372183)) (lf 3227943)) (node (node (lf 18143888187405) (lf 819740900531290140) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911211163) (lf 8412697182392592056374) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609909481630) (lf 7305703368091958116372) (lf 122609909481630) (lf 122609909481630)) (lf 3359067)) (node (node (lf 55528894308389) (lf 98967321215016) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027628456416746422278) (lf 954875277631717452) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1071984269831225510) (lf 7305703374689027883040) (lf 1071984269831225510) (lf 1071984269831225510)) (lf 774704900767711239)))) (node (node (node (node (lf 1597587) (lf 819754097288069172) (lf 1597587) (lf 1597587)) (node (lf 1026919682631073957) (lf 918826689403387944) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 58829979623499) (lf 963886874932985940) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355929156955920744490) (lf 8191210142822503530532) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1433759) (lf 7822176175558769311768) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 954857687056285740) (lf 129205167055019) (lf 129205167055019)) (node (lf 53331750395977) (lf 7305631303900850290696) (lf 53331750395977) (lf 53331750395977)) (node (lf 3350935) (lf 1044957173837004894) (lf 3350935) (lf 3350935))) (node (node (lf 1253401) (lf 10201333784) (lf 1253401) (lf 1253401)) (node (lf 3959857203) (lf 8412697181293080428596) (lf 3959857203) (lf 3959857203)) (node (lf 14564376728) (lf 7231889365801174908940) (lf 14564376728) (lf 14564376728)) (lf 3178809)) (node (node (lf 6375596059) (lf 112160655638556) (lf 6375596059) (lf 6375596059)) (node (lf 12819325103) (lf 12482838586) (lf 12819325103) (lf 12819325103)) (node (lf 1859779) (lf 936836688792256534) (lf 1859779) (lf 1859779)) (lf 3228009))) (node (node (node (lf 1630343) (lf 12214255627) (lf 1630343) (lf 1630343)) (node (lf 6715398561535624495238) (lf 128654135607336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053955576194228418) (lf 14228062292) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 7449960495) (lf 999917875672891430) (lf 7449960495) (lf 7449960495))) (node (node (lf 10805715085) (lf 774702706844860440) (lf 10805715085) (lf 10805715085)) (node (lf 90673421184014633310388236) (lf 1026915281094344748) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107586579) (lf 8191237149027105013768) (lf 6107586579) (lf 6107586579)) (lf 3293455)) (node (node (lf 118757524668552) (lf 756690507358601244) (lf 118757524668552) (lf 118757524668552)) (node (lf 4228309015) (lf 8412553067204515938358) (lf 4228309015) (lf 4228309015)) (node (lf 122060489244826) (lf 8781541968785162420236) (lf 122060489244826) (lf 122060489244826)) (lf 3178821)) (node (node (lf 10625756950164884652056) (lf 981870488727535644) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 13356277955) (lf 13690830920) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304034852) (lf 891820483057057814) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3408249))) (node (node (node (lf 352267) (lf 981901276059746388) (lf 352267) (lf 352267)) (node (lf 57727112224777) (lf 7527091331768779194412) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082829) (lf 8634103167064992415834) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 7674737344151785357360) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 100065759117336) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 8043618184630142189620) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726246480931749908) (lf 6124985642184786214924) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3391773)) (node (node (lf 120409073868947) (lf 7822230220953321111580) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120606745) (lf 918834387595395126) (lf 8120606745) (lf 8120606745)) (node (lf 6510338135) (lf 7231844334202947633172) (lf 6510338135) (lf 6510338135)) (lf 3244369)) (node (node (lf 6644097059) (lf 774711501327269928) (lf 6644097059) (lf 6644097059)) (node (lf 55531042021381) (lf 14630469704) (lf 55531042021381) (lf 55531042021381)) (node (lf 16577798343) (lf 8191210137324945391642) (lf 16577798343) (lf 16577798343)) (lf 3408255))) (node (node (node (lf 385041) (lf 1106040) (lf 385041) (lf 385041)) (node (lf 1044931881915957412) (lf 981879282807144492) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6375989319) (lf 5460866824533992112136) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583272) (lf 8781541999571487998020) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 117108525703317) (lf 112160387203096) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040583343) (lf 112162266251316) (lf 16040583343) (lf 16040583343)) (node (lf 122610110882003) (lf 891789696731103244) (lf 122610110882003) (lf 122610110882003)) (lf 3195179)) (node (node (lf 85837127663781805736230924) (lf 8043618171436002656284) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12550750362) (lf 1026920777310273590) (lf 12550750362) (lf 12550750362)) (node (lf 53332555735073) (lf 7305793440084505690132) (lf 53332555735073) (lf 53332555735073)) (lf 3490139)) (node (node (lf 88255274414894044227608610) (lf 819747497601056808) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13893165251) (lf 954875279242330188) (lf 13893165251) (lf 13893165251)) (node (lf 1908841) (lf 8191237162221244547104) (lf 1908841) (lf 1908841)) (lf 963856091224653852))))))
set_option maxRecDepth 524288 in
private def p36154 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x122405246c989ee300234fc69f00d51aee13d80568d6f00cc04780330d6e1aec3e487bb0d461b24023811504820ce411f502d80be3ef2815c7410d451a7601980610d3a4042814c6d30e85409e15683029fc73f8c0e0500b8776402a7c7cf8f011d40961708f6ea047033c80f50218e861d3e3e5874ea03f0bb4052501d8066023c35b87c90d46012c00290009f33023c7cc81168e8b023c35b86bb0f921eec35187450092001c1fa501b807a0bbc0525017833a017480b501986861bea80bc0d7202b0d0c7de5009816611e4804501188e200cc1dd9010a02700cc808c40f07ed403e3ae84a49eef3ddc04746c18d82023a806c033024a045a805c619084d402613284110d3300cc34c5007855e0c0a7f2c1251fc9401635b808ea007023c35b87c91f7540067b982249fff04a437d47b58fa21ed432c4ffd8066091c01480469ff70dbc1cd4ff99f821c327fbc1250162093416d86fa9efb00cc015841700911bee0198fa10f0a1bec111800f000a3df27d0c0330d521b347d04f8f9f1e08a239bc7ab0e6d3dfe0478f7f03813fd67cd86d49fe7078c168474b8e761d2a34fc69f011d3fc61658fef83c6085a35cc6b9011d3fb67e181bc9fd7078410b4fe99f821ac27f3c5450976156c2974f61807a3d82145c05f05151cae3e8872a9fcb00cc0588195037a04547f1cf9b0dcd3f8601d80c700ad3f7e06082cd00e93f76177823e9fb71a243df87d10f9d1a86350876c9ec30bbc7b04fd9859a063a7ebc7df0ef31f443bc47c18f861f0235fc6bf011d3f563ba87910fc51d9e3e887669fa719cc2af86909fa306b41d54055807601527e7c32107260dca3edc7dd0fb63cfa7e6c48b01493f2e24b85749f9302f403a4fc783b608aa7e2c7bb0ded3f0e3738fc18f761a927dfc12503793ef601a808f1f3204727ddc70906111ca63ee87288e1702841d546ff8dfe1c2c18246af8f961aba760c6590d123b043d94fb99f6a1a427dbc6631e7e3ed63448ec10fb53eae02f803703b63eac14686f51f2f1f2c37f4f8f9f2e1bda379c0371f551a7e35b87c90d591a763a5808f0d3e1b02349c6f30df61a4c34e86a30e923e3a7d9c6bb011d1a6604786b70d761a4c34c86a30e8a3e3e7c7804a9f63023c1fb86bb1f5f1eec3a24fad8df61e143a44fab83b6089202ac11f00a93ea61dd84f707f93e9e0948f689f4b035c7ca4fa3806a02cc1308129011e1adc35d86930d321a8c3648fa1808e000c08a4f939f26023a385c7cb0e153e7e24280a49f3b3e640474f959f2a023a7cdc7bb0d913e663648f978f761aea7cac6bd1df604527c9c6bf1f230c1c387c69d0e1d3e3e00383f68d8b1f243624f8d806a00a405881251ed3011c0478f690d451b5e3d586d69ef33de43794f8b833604527c4c03b00a93e1e3e486f280a700ec02946d38f961b4a3a0c7c90e813dde7bb86be9f0b00dc1258223037a1bcc3e486e29f0706f47c0c08f1eff3da437146cb8d961eac37c4f7d822a011c7bdc6c51ef31f2435146e5837a03bc37286c38f961b0a7bbc2231eeb1a7437d47a58fa21e927b9c6fb011e1a7435f4f7185ee0a9a7b7c1db04453db61818f6b811e1c247b4c7c90d6d3d9e0498f65812a0eaa7b1c03d05f63d860f0823e80b300ec02c4f5f8cda1a3c7aeceaf0cfd3d6e2ae85809eb3008410b4f57893611927aac21306613d4e0f486608d431a843e34f5180a205027a7c551036e160a7a6c06f08d93d2e0a3817a9e7f19b434847158fa21c522c2c6890b0a3cfc3e74f499de2008a7a3c6750d213d1607e83329e8716047a0c7671e7f1f443c54f3d81fe062279dc4c10a2a3ce607f84ea9e6f040419947b78f6e19623b4c7c30ed13cd63b287778fba1dda799c7770fba1ef2798c6590ef61f0c3db4f2f8eca1dc63ee87708e2f1f0c38b4f2d839e01bc0c54f2b8cee3ca608884fc9e4f0bdc1514f2585ea0a92791c3e908c93c8621984649e3f19fc78ec58109671f043e1878c895312a404b84b29e37199c25b84d89e33007c1f54f1783c60dfa78ac37b06fe3c4e0f18f1185ee0a92787c03b018e09d40294f0d807609e402c4511878e1442785c48d078e1112784c5d50cc13c1e666840d19893c161828f038de61f2438447338f921cca780c0970142074a77fc03f0cf21012099c03b018a04cc02a4efd8e8e3bee3d586ca9df317542ef86609def02740114ef58cca16fc779c6890f2e1f0c3e94ef183ca1982777c03f091a1012776c49701493bae06e84d29dd306ac2b84ee787860f143304ee58aba1612771c0c5007604e402a4ee1826a148276fc48909613b7601d80c704ea015a76dc03b04f2015a76cc0f30412008a288c48d0879142e288865d0a153b5e24484b1012615d2767c1ab03a515ce1e08ece8adf15cc050856e9dab121c2584ed38076032402b4ed18076032402a4ecf88ba121421e4ecd890e1012765c4cb099a0cc4764c20d00453b1e2a4841f0c623b162968ec38d121ddc760c7dd0f993afe0f382a29d7b1efc3cac7d10f293aee15e8eb98d121c143d887d49d6f19740d6834a9d6b152420f85329d6715142974eb181ba037c0c44eaf8f7a3ab63ee87da9d57037c0b14ea98cbe19742fc85f305fa08fa753c4c5098e008a752cea50c6628fc1098b309d4b3a9452b821313c53a96108821513ed3a8e2a2855b097614b233fc6630cfd) (ReplayFast.packedGroup 6 0x165c219853d22421892895c63b0d1944a6261912787d213ba892c67d0a2513b626084eca247084c19b51218c761564346511f8f661e9c30f511d8cbe17241e183eaa2371304275511982b2445e2198542a22b156479f511387d2173a888c67d0695443e10a8330a21b0a6c1bf510b8b2e1892884c4330a79441e3b3855f220b1e2c2c0510387a613a2880c1590a7d43fe2cd8022a1fb157429850fb897243e63bd90f78ed2136a87ac20f066143ce2cd8599004543c624d8580a1df136c26c80e307a6063c23681b509361622876c4c30a79435e2a390d6a1d70a6c31350e98b2e172a873c7b9063e1ca41ba4fdb9fb619fa872c29b06f1438e3ac877ca1c30c7c1ba50df83c60a9286ec06100be436286dc103066d43662c6861ea1af12e429950d585ee0ddc7e850d3806e1d247d78f751f66377e00582249b33018423e87909b2f3cb4052419d833a066c869419d833a365c0d18dde833b06840ce81a51b31434e0cf819d1b79434635787429a5f02d405480b31a5d433e1dd8411219b0fdc865d02b009534a616f82eb1a51142624981a70a1214dc2b850c98356033460050c7806a13dc3e18efd0239431601680350156430c09086ad8d8a1ab2861c17700cd430616e839aa17f00ac0598265082e012a85ec59d0c4942ee16e90b98d7e1ce41cd50b78056102c1fb90b5a0560122859c56b099214f2858c5371d5542be19f8114a127031c84950ad83420d0c08a50ab8b8e0fb2854c0db034e06040b050a78666087a035c0af0062114c03550a58636028c2564f7780ba00dc173819d1eed410e2d29042a14703742f2c5e50bd61982850c343209d427e1e583c90cc142767bc8224a137094481250999dce0faa84bc4c109d142563d5877b0a59424e13d8056a12312e4296508f83ae3ff47bc8222a11b09dc18d508b804a105422980491fd201a2844c5970b91421e1d080a4a10b0ccc10d46b38d66019a841c2f1036240ba776c1b11dd94206198810ca0ff191c2ce862aa0fb3b9c1f7507b8aa61a2283cc3bf08093bb617f8eeca0ef0d047c590758d9608a2839c4890aed41c62498404a0ab4154812506f86823e2a836c31f06e141ae2298068a0d30efc2818404a0cf0efc1f5506580420fb2782c2db1e0a0892831c4f70239403e3c8900ea0c303dc82fc2050045417678b8216a0b713cc2b850599de2087282bc3b907ed415637c872506c5414e77985bca0a30d0481286cb1f1540ce2e383eea02f1b147c55013817a015a806c1930d671acc37481bca017064c0b680271fd940261df83ee8dff017c15786fea00b04bc02346ff83b21bfa800c3c30cc13fde0238f7b1f153f1e3e78fab8f1e16027d4cf871f753e3e22a875b0f9d3e360928f8a9f0b1c3c18446b7807a1ada3eec0b71f091bfe16c86fe8d3f016c34f47d9806e40023ebc0371f1d1f5603090088d3b11e434e469380721a4a3e9c1951f191f4616e83088f9b018480547cb85ce405a3e4c0391f8d1f0e23d8fa88243065409046bb807e1aea3ddc03f20651ede0ca900c8f6306547fb47af88e6404a3d6c2e11f55012e019804a808f00cc023404d80660132024c0330091013e019804e8b7719942dd45bd8cca16f20a5c05d0295088e01b822280d7016c035428d80be0a320a6c05d02990fe601c83f887ef00e41fb406780b6019a1fac03907e90ff601c83fc87f700e41fd4227806e089a115c0370455089601b8224845300dc114411d806a047208bc035022d046601a8118823700d408d4115806a0452211c06108451096030842480d3016c034432f8cd20cba26ec66709b9138633384e089bf199c26f44db8cce136a148c05f0521109e030842689b3199c26c428f80be0a3a2dfc6650b7d16de33285b68b7319942dc47ab8f861eda3b9c7c30ee51e5e3e187968f531f443e647578fa21d5a381c7d10e051b7e3e886de8d2f1eec34b479f8f761e7a391c7bb0e451e463e490048e7b1f243d4472f8e7a1cba38ec73d0e391c1e39e87068f1f1e443c7477f8f221dfa3bac7910ee91db63c8876c8eb71e443ad47a78f621e9a3acc7b10eb11d363d8874c8f331ec43cc469b8fba1a6a3d1c7dd0f451cee39d87ae8f0f1cec3c347638e761d8a3c2c7850f591e863c287a08e4f1e14393438f8f560e3a3c1c7ab0f051c963d587248dd31eac37446958f961a52377c7cb0ddd1a263ec86888f9f1f5c34447cd8f9e1a223dcc7cd0d111ece3ea86888e631f4c34446598f72196234dc7b30cb10e3e398838e802b1a6c00a46978d2e005234ac69500293fb605880331fd9413e1b7819d05c60e6a812c03720493e2e06b80351f153f7601e8fdc9d9b00fc766504d81923b52825c0cd1dbd08fe01e823e880b00fc2024eef878e3bba824c0c91db5411e05e8f88a08b16641e84fed9fda011a821c5a300451c163d887048d4b1a943dd870d061141062cb862aa07f0b7481ec0b706051bfe37f828ca0770cf437b4f6f849a3dba39acf9b0e693ffe2ba85771ff713242a147398f0a1ce27b7c0b31ffd1bde1738037033a3fec37b8f6e8df70d0437d46f78dee1eec39a4aa18abe2a823a9c73b0ea51b463e486d0824303540908114a07306bc81740578076015a81bc0db004540d624b901a8a57078410c45258a56149476046bd818a3e22047c6bd011d40ce0679031890e0292817c0cf1803)) (q (ReplayFast.packedGroup 6 0x8a403f9004a54b0d0441b52a39ef601227b0c2691ec148266819208a543075c1228222a53f125c94ec1b10ae9479e0ed91e6a5370f748c051a1a34231c431a8c16a34318c43178c149bb30e2c1c68a589a1b34348d08dd8991b355464b812319194a6649288ff07ba242a94bc40f1cf14a5633d85950be53c1e0ef8f06a5270dfc1638f14a497334c0efd24b03bd4a4633e834ca51f0f741ed8a0a80cf0094033453781be14da946c6cb02354a2e05e8076a51309dc16385c7250f078c10c5285898614fa941c1af22913d2e2a58f4aa5031984773927f8b42008a7aec66d1eba1a3293ec3bf1d9949ee2a68fdaa4f30dfc1d54f2583ce3c92033c0a900ce011a93bc48f0a7215d293ac5a308621892939c29b059d3fd67fa814c8ddf1bbc37a4d59991a04a46ac52718c6a16da64acc950816103c6e1526f8a8e12e426c524583ae49128bbd1770b1149b62918570a4d714e40b15269832a02dc7cc526782ee1ace05586b29a1b05dc0b68d0ca4cb00fc285809d013244c42ba5263834639f627b81169cf339e420a84171d1939e673c84191cf949860bb80ab00d1497e2e4925d8cbe13ba92dc5210a3e13042775259807e00ec92c8cb91986104c6645259997633042038cce992b00ec6488407192932ee2068cbaa4af0d0c3d85255896a1982929c03f0cbe196c28952518d4219fa927ce7b082e3a42926c40b08223a22925c40f08223a6a924c1db0fb11bce17086f2a11f091c847524780220ff2922c2432415490e2a391aa83bf3a2c20c8e9083bb077c0ee869aa4831d1c7d78efb1f66002408b4cbb881232ea91fc58d0c5e16e291ec5950b9548ee32f865b0a1d48e630792378b2a173a80cc74f0de917ee17390188bef17ec32d85f6a46b065466b5033803640ca919c6c5022948c6336868ca45f10cc312522d80e611b28c9c19b232548ae0fc86370b7d48a619585ba9a07004c00290cc991318dc6814c87807e321c20784151afd321e01f803b1912101c6434c8f8076323a913c5451f71489601f803b198e04a46e550b7877242da911c243048e32d2182cff90609487604e8099007e15dc90e8574a44300fc260850ea43f00ec668521d8992143a647cd55191e04b4641c1271905323e6aa803b190b323c0918c849aab04c409781291aa9486e11586cb02393cbe2a68f2ea43300fc01e8dcb068238ea909c15903113cae9098f2a9b3f00f41a64ca18076367c64a81271941367e09881291b3d485e01f803d242b16542fc52138ee21e22908c09d012212c2797c4b724223cbc795521181d6455a907c6a70e8e103c1fa80070091483631086230be543060cb90c0a4170b6c3ec46fb82521bea904c6930449481e1bd82aaa40b075c901c2e9044948062748108a3ff190c2ce85f2a3fb11848fdc3c108793e0e0cb8f828a6f14dc0b451f99ea608fa8fbc263061147d6294814ca3e7066c06b811ca3e300d40d186bea3df02fc0c18074a3db132c1e78660a3d702448f4c3c10045479e170822aa3cb068408e51e3885642ca8f0c41d0a81477e3d3877ca3bb13048edc67d0cc1475631a91d4a3b30f6c8ebc58d0b6d47561ec86010b6d474e0d49174a3a316e432984daa39f0f6c89751cd8ca613542de514f8a9a453a8e3c38d238d472e03c818aa39310cc2355139a27217228e3c63900ca116e3d9875908b547162a2855d0a59470e03982d0a13b427402551bd8ab6470a71ac54d0cce46f2681c1f50b7d33f607184da8897112c681844919f9112e225844f1b8536f66de83411c69470e0888da3026232628e0d1770b05196632c91bf8eda13628dec3210726467a8ddc63b0d1d46e63d491b78f7e46d6336867ea3671e6438c51b181c606328d7c58d0b7146b62ff85caa35712e426d476f8e3a1dba8d4c025008d174e2e98660a19f11e486751a79f6a1a3a8cfc385233d46962ae852ea3471eac3f050f7a1ee1cc289bd13709b13f6e3318fdaa34305cc68b4f7d9efa28a67bd8114943b28a450e83d91419467e31982890f721ca41b8519d83d619828cdc66103d60dfa8cccea30ab61de43c58582a32f017c16c86be895f15dc04984aea04311e41dd83fd2042109a8cac47d07760ff28c9c0d71f3146468a58444a31f0b9c0d28fb2a31b06b41bb8160a317032c0d480a4a313032c0d580a4a30f0bb41638e3183c60a8a65bc01f22de3a9c0834cb1996232dc1288e30a30b03140294cb184c6092c1308cb08fb71f6c3de5183899244028c0c58d0b7945fe225844919cd42d685a83f4a2fb3f5c297517b807e142a8bcc0cd017e33b2865c473081e432c1fd4fe9882a3712033cfe900cd45de3c787cea2eb0bdc05251738c4e3c2a8b8c0d501ae33627ccc0351f3145be2cf916d8cf619828b5c097012a191a8b4c31700e20b428b3c48107ed3e760ca8f9d023545961bb8f26a2c70e441438378a2c3030403c515f873a0de2757ceaf0d214576039818ea2b70bc41d55159867e36aa8abc4b709b5453e25b914ea2ab1a1c2af8fd322a7160c8a8c78f0fc5453e7e984db229b1da43f0514b899214fa8a4c0db02c1451e1c88fd2a28b1b7c3c55143898613a28a0c07305a944fe89b84e0a27b117c254513b88c244e61e083eaa26f1db43e751358aba44ce2a28582a263130c27550dd8c5e4372897c7670f2a16dc32984d8a25b130c27751218cda) (q (ReplayFast.packedGroup 6 0x16f638b8797065e4f242de53cd89864f329e8c59b040e172a9e7c6790cc14f3627493cb87820fb29e4c3d301c613ba4d0d3c91342153c4e353c98aae15446094c0d981a153c2a8899a981b30342ab89c092bb257457d855712c925762a7855112b94f1e2ae877b0fc2422c9e2d3151e7d447e88f82a4934f2a542a28a96934b26942a2854b134d2696613855113493c7678e91b4a78718dc3d453c183f229aa9dfc3db0f36475a9dec4b7237f0f6c835879ba37e1e6a4dcc55513714e8e19d84fca6c74d8c33f48cd86b22332975c1cd031d447e2cd92ea9e6719b425c8667083a4c0c79990fb223e1dec2ff832508c21eac2c585c898b34eec3338aad1642317c63283890c6e07e433693a30f9e1ecc62c876d0f320c9499a91cd0b5716ac7604c59955a2c846328c59071219b493d53bb8a8e153462c49b98a8e15344dc53b9897244da9dbc35314c94ed61ee912ea7670e748b1c23526511df6981855d0efa1dfc3d387e321b2458c79f53b18c022bba9d0c38927414ebe2a3866726064c9476153ada39a3b029d5c0b91f054ea62a3854d163930162a385530a9a30129d3c0a300420a929d1c667274618dc9d2c1f90e621c5c3b4931ca7472ab487d8ab494bb0d4c52e53a183f24da29cfc4f719e14e7614390d88f431e843a45377a6ee1e6a9cdc55f0d194e662a68976a7134e245614a538c5e18cc52950ffa1fe172a3bac35316c913ee3c787750eda19cc25b855f09f54e5e9b8842b02b24adc29f865f1e2a0dec2e782f708c20a940c593310032474a9cac67b069944de3339136a66301bc0c5933103194c7698e832ea7270d4c53453919e4a0d229c7c60120d54e361a98b54a7170d4c530538986a629aa9c3c35314bd4af6319863114914ace95e92b302b2062c0c681cd0211493e3cb924ea70b1c741975383863a0cba9c0c39d06f54dfe1ce9328a6fb3ae416152bd803a007c95e537b80ca1f3c3ad8458932f26649bd89970a9e269a9bdc5510aae2fda4ccc5530a9a15544cc5379a3660cba9bbc76d09c14dd6142928b05a94dce0a2914aa6e313440af853ea6df157c8e0536d878e123421f536b86f206b40b153698b1a18bc9b3cef30b714d961d982d4a6c71efc3bc8ea2a6c3025c222535f8cf217f29aec38712b54d6e0a3898ea6b303e4011535786a60d7450153558ace14b29a9d1b526a3180457a534f8f2e46029a6c6730ace3ee29a5c60113254d26222848508d9248e1af8922a68f03d407044b38b0612cc33f503789d213ac1e09036a68b007c2224c438abe310a9a1c35317112cbe3318665165d4d06331866910694c9e04f80a1264d4cfe3bc9104a67b007c084533b803a05a296cc01b25b14ce618982d4a66f132c011533589c2136419591cca1b318bc86c533381c64572998c1cb02114cbe326867ea65b4b9c26c52d9813a111295dc3cf088943be3df87c70ece1e3c87751df896203340c5511f89724c0c3bd87790ed21e2c8774967a5b2259a325c76d0f35192688f86490c96187c8ef8532a23f1ee488f877725754cae0f581e30b954ca633d8348a64f0aac0108444a64b12e498193170ef54c8e1a98b6aa64317fc98fc3d30b9106e60dc900ea63b195c26d531b819a12c298cc4910c8d4c5e3b4832909b547b68f68444a62b0e44989c14506f54c46631930921f743ec981530f9d864c0a986c31304220b52985c283058e0a02984c9cd01da30ea983c55f09f94c1617386fa983b15742af8c1ca60712e48e24f338972471479991b489f7136427d84070b014c0601192ff899a1982783cf0724953cd625c8f3521ad4bf61ab8ad0a5f7471479acf3509b14be609d8520a5ef133489252f58176403a979c7770f1143861c190e0a5e30d8446552ef862e0b52976c55f0b054bae0f185cea5d30f6c78d52e78eda4b963e391b4a5c73ab47e952e19fa62c5a96fc9d101da30fa96ec6630cce2c3a96dc1a701493e7601a8f9ca5b30e0c1c58982a5af25a41c38ae4a5ab0d5c46052d38f7e19fa968c35306be0d7444c52cf836a0ed2966c66525854b2e02b813aa593079c17a82aaa58f03b4962c86306a620e2961c62f2585439e1c190e6a587163488f4ae385f2191a4b3cae3070e259a960cb2d0c5e2cc28e3c557238d483e05a920e8df7094437d51f785ba47da94dc0bb0611463e01b918e895f122425750cb816a432a863c1a3218d4a5e24086409e0b093c7824f6f85b63dba34ec0b50d39493e317929aa49b126c94b4f4b870e3d2a65dc411197547d6926924ea3b3067c8fa506b8c5e4762057c0af20d5462e178918aa1fb06ac2bb508d819e4232861c02d218542be0d090aea117151487e500b815e422a095c12b20151f4605b87d08f9b11e43e647c985ca1f223e1c0390f853b962a28ee49fd709ac7f55277835e49da935c1af24d549860169260a30318bc8c052bf8a9a455a090c03502411aee06386ba8a6f06bc29b50b1835e42c275fc2f51d7d4ace9598078a57b0a94051843ea577194c29952b982b2150295bc15906fd4ad603c807b012e4aac22052b3812a025c1528021087d4ac624b92af85f20292834c49320d14ab60fc82c2a557056494252a9803a086a3a2c7450002003485a52a7868e2102802c0b324113de61a0812904a203540139005022a022403e82291ef2011a802c02704a21b3477d8f750d4e) (ReplayFast.packedGroup 6 0x18f625083e926aa25e41b584a910d618fc604863d0a9e19a43e7878f10ba4f6c5ef485d8abe0d7c48c8f3b188918fe2ae863f07122a3c20f8e95093e2a1a31fc55d0a8a19b4334816b06fa1ee43e78fb900c2107c2108ead0f1e48c42c0858306be18fc05c885d1f0521ae0b58c0718c619b4334855d15820e243dc87cf1f724704756878f06a60d7c0cb92310b020bac05c839b037a1ccc37144a389463e0a250c4a110d64e2663b863315894c9699286310c662a42992cac30c723062435c86b0942319a435c4a126aa25e4435886f87122b12435c55d0a8a19a43e7878f10d631dc1be841f183521ae8788f2289434d544bc84a110d621bca058631181121be9c4846a90d70d4c1af886b264a11aca058633282121ae9fd85858c6629b2250d3550b0a5034250863d87122aba250cc630cd205ac604886b10de153c3dc87cf1d5a1e3ca0a8c450abe3f4c91885830b020bac31e835f09423e0aa0acf3b06be2462a06d40d0712504e9fc908aa8231574547841f150e12a4a07c49f1d2950362ae85450cd23edc1c8835306ba50341be841f1446458c5ae540d86be0d4c9fd5409a7ee457a9fdcb8d124e4c94975c0ff25d54f7e33d82350b2a18342fa458592f24d54791846b093616149c4c86d27124e9e1a98b7a8b0b4e9c2c2838906a64c9453645858aba151403186690f661ee42c28fb706fa0d4c3828ead036a0e449929231076a186418082c114d94e9e9d3838915814e9e2ae85450cd23f1a9aad35518b54e961ce8348a6b3197c2cd859926b213ba9aacc6b26aa31ba9c8c48b09614e269c0915f030a447c277829d1d4d4d569aa83e927120e2455b5389a7120d4c6088b83083e15249c0915f028a0a1c32453898c662ada9aac35306be4d52992d38122be0e740c19324a6ab2e0c48f915f073a0734992d11f05da0ed2988c23b256f17e42fa92b5892a10124bcc979091e49dc2ba8aa583620dea4bcc32312f108de4bc930f153a08dc4bc8c310c660e24334841d06fa30aa4bccaa525562b144bc908b86a629b21bec54506f92a9611b8aa5256a4aac31983890cd2107498892b706fb1ee43bb87b30f4e157484591c5028a194c327861f1f720a1c1be53118a8a4ada984c55f1eb94ade5bd835318cd4ad695589789e67299c1a98ab8954b4aac4bc8b83154a110c1e683c109de03fc1a9835112412a961f48aa506a617243068f32a5672dd42a48b58a3633bc410b48d986be2362799c34f147125e68af897908824e9c2214c5986a62e0a552c65f27f525e61f492d92702457c0aa911f012a028c14e8445079a12c49ef4817828a14ca1d3c4bb26a908de40b83a7046e4ffc4bc8669187631ac2a68c5912a203b43988769257e2a949c48c71873a457c33e939098b325e411b8817187631ac2a683a727fe19a463893092749305e246936d26620292556c6690e621ecc38b8705065e0b0c03191b0933b038c43dc1b50311205e11b93ff12f210746358817133a0f3488092b4902f25e46358c170712205c5568159256e10ac796887b06f52ab620e8aac982f25e460b8159256e4dc4215837b1e220bdc00c9331210d305e4bc8c6b187608dc9ff841d0a9a19a43dc87772606316243dc3a122e908de799823707820f4c4bc841d18d630ec60b93710a9a21ec984802309c21db43e38c7706a646d45c685ff2656457a60bcc291876318c25c92fa933b110c95992b6846f3ccc20e8c6b046e19a41d3899d28162b044e68c1700ca1f3c3ad84571377127c5f74237937610bc9b8823718ed26ee7998979083a31ac61d89bb26213cce4bc8f33261f4adc9cb92b29e673ccc63b52b58cd22b041c48c2918764c3c6314f3392f23ccc6354aad98520e2454d9325155930a62a6854518513cce20e8c3b18c64eec9d78f3328153d3e0fc8ef492f325e463b4a018abe3d3a4bcca0125564ad463593ff074e19a44bc8551280646e24bcc35327f225e295aca0125564dc4334940918d64ad41e98c17158227345f79401893e471a95aca0125564dc4261940918d613a495a835f0952305c56089cd28022fbc032855f093e3522a05cc170c722b024cec5510a9e2672a04c42f07d208de1a9887b171a457c88f8237004528065008c76a80f0e2456154058ee61dea500cc6b14024ffc631854515820e243368fdb280731c43008beea803314c28a8926a7ff31c431b8ac094032804220844301460084152915f27fb0d4c5c64a0187d20d4c1ae835f140213bc9fd85cf0b924ff42228021042e09b49bf8b8ca7fb0fa40518097090a447c236915f00ea03fc46e4a0187d24b6432f84c50b9e1114051911f22be28041038ea6a7f70fa427792d90b360f3c788844501b6028424293df02c54fe68af839d27ef3c941a353f58bfe172245dc8bb06b229aa603c54f0a8a301a4ddc5510a8a26ea9f9cead228d0e9e1c5838912a108de11b83a7068d310e2ae8c42a7e3015c0a053ef8e2e4fb632a832ea7d70e244aa53e981fe147a9f3c67b0b4219829f2c5670aba31324dfc9bf18ba152c4e349bf8a8a15444df53e395f6152458e53e18cf2147a9e9c65f0cba4f4a9efc023078211b40c284ee9e230dfc788837aa7bb4f744b2854b16394f762a2855112c5236e1af88daa7b7127c2c053d98c0216e49ebcebd0cfd4f5632b85bca7a708ec2fe437d87220df2624c5671891)))) (q (q (ReplayFast.packedGroup 6 0x26ec25a943b288b2c349d484d90eda1f1c8da8b34a8774d7c1f282370cf2494c0aa89bb096a0f4c1ce815928764d5ca069440a8870d4c5015441a71221bc89b543b873a1284a1a8b6d069e28b2a1ac35d06a627f29afc23724a618349af525382aa05440ac859b0b323bdc9299422a6bf0e741cf815102b208dc2e782171ec60064010934900de0294a1a840326bd27fe1a989fea86b4e4498c8464a833166c788540d8a9a151c62e53978a8a289a9b0cc5d097230ca955cc5d1866151c26f4901830a060c09d803b2026081ca114237846e05642508901154a15dc2158493092e150c32e865f06fe3c942fe51bd9fa63d1c5b9511f891210ac2324901a72e4ae2460c3b106f51f6e3ed91b48b0f123c2bb42378942240428b8587046e4fc44608017255523069f883e52846007408490ff0282081c88f936100ad08de2c384a11202145c1f2823726aa457c46045878942240428b83e5281a161c9fc88c1964e15bca1d91bd07623cbc46051bd831e411c8de540d8942240428b83e5046e161e775858727e30ec40c0837aa66315342704f358a8e3cd22c3c3e50b0e3c44a118155255700ec0a081088b8300ec0a045878b8e170400e89790212178430681ed0b0e0ed484981408b0f04241bb933127e108de48083e5046e4d542c383b106f1161e48082370ade128428b83e52876161c32d92ab0b954d569959434a5570f940c78463208e32349559423007e3c1c3f552ab991a081ca0c9217125223d430388a6a42f3a6c70a857d1d3d161e25092ab242e508a11bc9010b8217fc9fc84a10a2e0f94a1d8587036a0ec49aa866b06f605140aa8183046d4d569559423002e134c4dd52ab803a134c4bc4f2f9e4a0de22c3c4a10b8e17042b7851707ca0624955818f02a20554037913b08c6411c64689bb0bb2177c2f084990b0e0a7600c81ed053a02924ddc97925023bdc01e803f0136191c2fe4587a84650341a987e8846f128428b93f9287619a49aa823708d2126c2c3878b0f1a1de43e0867f271250741c491770a9a246e2a28c2c8b0f16242c3854d183908de250890107ca134c9fc856f07a6107411b854d1e6a51044dd891b16fa157c79754418a9a19fc877943d896e3112a1dc1cd027950d6a1a9422a87315146155359880a17da900c03b027d447e1f28f15030a508c23482071da53d360668f4c9203128428b8901223e008400f85990b92173c9ac8217021209b49bf88c18ade2c9c5888d931c7e374c09183411181447e2b789012692447c9ac920122be411c1bf818323794b6604892d8a85750eca15846c920350e4480543b88d6060c1bd540786a622b2480d34900de4b64a11859b0b9217fc88f837f028a0de41d884a1280e25e43359359003a0424823943b0a2e3234a1e84650936240448d8913121a151c99f49018cfe1efc3e387790f1e24042a68581287f157c2ae8c44920324047f38902a87b15bc20e8237125219fc3df877921ae2462a1dd201287300842cc85c90b9e183410b5201a6b2128428b934900de411ca03911f25b24804a1152d9813a4b642588464a4030074900837907625066646891ea23f447c04d829d2845501e32f84d30b9e055478a53598942145c0e69359004216642e485cf042e09e40a053598942145c9a4806f26b21194258809d0146508c88f859b06fe17242e78185209204fa9acd34925b21114a1180a30b36447c2e4837f0c1a0614809813ea5573ac426944a1a8664d6425084c3255605642a1848f280d1286250935907ce0fa42218b3528323cec6389428a83312a42b78b2716225062a08c55d16414cfe7f3855b267d14c62a2858125e614c28decb191646233c8de8ad4a7d313a49f484eea6b34d6426192ab02b213a42a18aa5091e50442bb543382060ccaa0ccaff16462cc457a940f883e503a588c55f0aba2c429acc4a12832130479d84ef02062cd49ac9429a852233a9acd35923b950c61c883b4a85710a42585359898213bc07c859b0b324d6477b809924a715d4929542986b22b52a0cd41901fe50ac2509419020650a4a1981450bfe0dec1c89430a86f107c1be543581360a92a19c65f285217340a28f14a8632cd459391b50f7a3ab4a17cfd3163150a6a0c865f0942040c2e485ff164e2cd48da87bf0ef250a2a0cc4f12832147aa16c1a903115066a0c941aa8532c647f38b22a84f27dc3038af4a83707340c7941b00f15066a139419285250ae28f84e8a853197c26291131e2a06149a4542781fe0734277818f0cbe01bc88985c91db604ea57ec63915f950962a7854515f1508e011942182aa3c42a0fc0970ae150765588fe71551506e05e813a91f7153c2a288fa96af153c2a28b56a833496c2785349a69211aaa0bc0c30961505617682a48943128426181590a864aac2479407154a15dc27494118a0a25e4788540d90820d443f9540b86be237aa03c3e927f70f0421f535591b224841a88b8491b30d4c46c44a1894215bc7d5c4c11f4b16549e749798b36198231ec5950cc1128625083e90c7a21aea0586310c662a3a31fc0351f4918f6250935512f218f431f886b18cd301e48d8f3b188d26ee4388c470cf24a02435c3e90cd221ac1c4941090d70df420f83e9183518fe31e84a107d24d54603863f18c921763e7855f1f5518fe334855d280e1f3c3c7863f1376160231fc3e91831) (ReplayFast.packedGroup 6 0x1e9c9ce837e97cb3b9c1f64b5f8cca4da25a2c3dd24de28d632585be8a1b143428784930ae928ce0848188846f025c2bb4015846e00544ddc15916bd242e1e98f5690db0284255485f89963b22350cb6b06b2242a298cf2b0b01149620e8f5689432d1492140158a4a318c2988525002a3d5425086a1146a2f9461786070a8e12e45fb46a19d6a30ea298c525094230f45f88c6518da1534298855d17f514962928c0b18b600547aa84a117be217c43686a1185521b63038a328d4315348da87bf0f8e1d9c27d886d188a26ec60286a090bf12845ef8f5501ca3ccc5fa8a2510be127c30389bb236a1f1c3c7858118323072799cbdf1eaa28cc30391b50f7e1f1c3b384fb181221b462283d7137619e492a84d8981714946334c058cf2198425a84cd0996136476483d324712a4626586608a4b00547aa84a10a4a2a446028c0b144e0d847a289049817302c2a384b9146e181c5fbd1b50f7e1d9c5fb4c0b94260d847a288f0980b15142ae8eb51796218451586a10c0e302c8da841d0f7a1f1c756878f1e7e16041c8849b06f6119423485c7030a0cd2548c01509422a446188f5517ce30441eb926f146e1db430392e495233d542508eb515222ff4515841f0c0e3012548c4a11d6a2f2a292c525152231ba60cc6791d961982548c4a117e630fc298c0151eaa3064298841d15223b1e2e38330952315742a2923908ca3c5424d81450b024bcc60745318a8a2d1487d45258942039463784a10a4a2ffc5e6841f18162a440a285308a4b4c945f9852518351a863508155137617242e583e51d913ad62ae84b90a9a30b43bd87e1278a303a616c76917ed30662ae854d0d420514607877b0ef21da43c5926f0b020f4c20a849b0b9249644dd4c0b8bfe30fc602d1b50f824f1a5fdcafd183114c62ae841f093e14c25fbcb4509b52d7e78a833096b71ddc2974b4ba20e3c6a5a2c0e306652bf61eb849f1e8649ba57bc77b0ed249ba548d4191e2a3c4482e85cc951b154c6084a5583c217e211bca55046e2cd23bac54f0a9a2bda11bca91094200540ac823714aa4b74a0c87750ab22bf4343815915fe2a343f1878f0b02127c57a4a8d951a3cfa57ec86b161a2bf42a681b50f521cc40c487bf0ed2038c8da932109c12bf6586854d23812a465938a55846e128400a815927021dd42ac8a5518de21bc334886b02b230fc2a687a90fbe2e447a38a8d87220dea535c7a90fbe1a3252ac4a1002a05643ba8559270208dc52a8a6b15170e248454a6b82b24e04334886b28321284991854d0e6247043b481b50312038c27084db07a6193c9fa8fda94ab00540ac938118b121de247843e90eb038c0c4477582b24c3c2a047018ab24ae236bc49b0ab21602145c1d90d2e1c04145461783c650522c9c5950b9903966028bf6802b005411b8b270b262c8ca128a5515fe2bd425c83d7093e0394937841f0ece50448824593a6aa00569fc82370029149625c841f01cb0f5c24f84d908aa1d643b5401589421dd4602801501ca0e242928ab115862a4454484b9083e0f5c97d452587124edc29284b907121a149d7855d262e107c3c693db150914961c4938681cb19a407293250f9e1db42928be118160f5c24f84e122ee116c07181b500c6063a292c6690f723ab43e7877f181e14942c983d72771164e57e8bf08a4b19a460c8b5f06fa19d42ae831d0a4a185c34640e581ca0d4c2c8c5910c7218c4535459196b618cc52f40e586a62dec33487cf0f1e0d4c9dc80e507ae2d3c20f93ae81cb2d148dc855d0826160200ac4a10eea05ac546801507123cca00acc050cd20dac3e7875b0eda1dfc5458b8518262fa443b887526c231746368eb5063a0f5c33a8ec71d82107c22c92ab033e164c2c8802d01ca052c36b80149517301433487cf0eda0d4c5ac8b4b16ea0f5c93747758eea2a2c5b1835318592a2e5458bfb07124e2c54f4bfb8cd22fec61e943717fd2fee334938d06a650dc5b44a8b951618e43188a9a95172fec3198a8a8eeb1dd46194afd883e4c0a52ad2bd15fa29529aac4a11619494e25c8eb29d6b304c9b08c5d1d6a31b28d2c189031a02fc03c505d80420faa5fbcbf70a9e15145fa4bf797ee15246134f4d8b2a45b25dbcbb70a9e2f12607c4b923492a3660786310c662a32607cc0f0c722ad24ddc59b0b32508a480cc3b0c662a7211bc23712021834350d4191e2a172a11bc901283208dc25086a10992150c82e837b0b9e0ec489d818a8d432404a0c8237094241742e783d30cf2198425a86a1187e5034a208b348d432404a0c905d0b9e172c11b86790cc212d41bd83b10312038c2ff83d3137646d435084dc937724042508b0d27024d7a480c237094205640a8815524a626ec2e585c907ca3d341038ef7284611142ba809122f612c4290890108d13d3611b815924a626ec2e483e526aa457c2e5943b1ec60e7c33c85f90bea3c2c7a6535f894250d27a6c40320fd26ee30689ba9e5f49bc59149bba6be08dc9298f4d07ca0f4c2ff815502b2128433c89bb096a511411b815924a60f9433c8155137612d41e9814509423cbc9c48c3f281a136489b876507121ddc55c91a515614b661ae8a129e5f08dc797867906924d5a7a6c1590b9e50ec13b820725b20ed4a1181831e9a50aaa1dcfef06f14d7e306935f07ca0f4c11b92530bfe05540ac84a10cf2)) (q (ReplayFast.packedGroup 6 0x3d145928917120f0d6475a8906857b00540348b2102b23bcc1bd9381096a0e447ab89bb057a2c241c48a9915464c5c97d4b099f6e0d4c2af8b6e857b19b43318b09162a157c8a782bd1f712c965b38eb516ed245e5bb8359122d2c86034801518e90cee0fc838926f24602034cb21067601a49fc8c5896430cec6374b03898a4ada567c6790cc22b0e2cf927e958312ec3e7934d0efe2ab61c893130a5d29be2d0822f0bf1267614e925492334f9c011406980d20cec593490b82b20dea034c06906764fe47a28b8306b2247a43dc5670d611e7e1f184ee80d30cec0348b288c170fb4250c021043110867ea84fc80d350cc034437d8cae14ba19dc4210676182c1be8ac10aba151431b838906a63edc1c8940917190df6210833b0c1612841be835318e229b23bec8b306b229821bec55d0c5e1514332838906fa1c060da91c08ddb1d8c37644a189420734a09837d8aba19b431785450cca07e41c487a90d120df47db87df0e0e0e4434683b50c321c02250c4a127f20d7ca0344a18c5e1634336866503f20e249ec835f220e23b2210c4a108422cc23b9c4b90d631efc3de87791d5a4f1429744218b1a0cec30584a10cca10843be80ff1e7607340c4814527f21574336854515aa2c6425d86b10ee63f4a3bec60b09424fe4a1444218676182c250879f18e2108456a476b8c5e07d476144218aba15145868833105e1df43b5842126a61efc3de87c70f2a1de4756878f271e303c79f85830b02064c1cb80b9201d1e9e1ac88ce8f3f4fe42508ad509420cec3cf8b0d0ed62bfa3cfc33b0c1612842ae866d0b1a19945868b190efa12e43588fd3083a0e441bd814512151dce19f8c0a86770cec638877306760a749d3860a8ee70cec63884a106760a743b98f3b1192182c1ac8ace8ee71284305833b0ee60a743cf835318e22de23cfc33b18e2182c33684a106761dcc14e93b70c5e16340fc93d906a62d223b9c29d160a0a7459093b1236a1efc3ca938f15dd0cee30584a1067649543b9433b8c16128419d877396464fe49d346b18fbe1f843da877327450cee30584a124b205641bd8f1106fe006419d86b102b24e0484546b19e4a0e841cf83911de6197c32e86b10a9a05649c09322867705649c080151de63d5c14384b5067619462a68b0c86770e4433686650ca226742c6879f039a0624a1780e30fbe1f843b387b50ee6136c5668b0306764c1a3cfc3b114651ac61c4863702b219b433287a91f721f7c2ac868f0a8218ec60b85fc8ca319943d487b31f6e1f7c3d3855925c2478486c460b894201a4328860b0982151498786650aba2cd43cf8145158a07e41c487310f9e1dfc3588eb28f3f19e4795460ba7f219442a28069261e1284332860b028a2cd43cf8c5516e62aa42c6831d0cea07e41c48731249e3b02305c55d0a8a4c3c332837b072246f43ef87e10f522cd41c48ac314de2aa42c684bb0c151e7e2a28523261e12ec5fd46b18ca64f52328c0690942194414e8b250d6231c45be46b189e60d44603429d82b23c54788837f1e4a0a72328c06924aa319a250d43300d2194425046a18c5e3af2328c9bb1d6a4fe47a28b7b06b22462250c06927f23d143504069802a31d40348ab909422ca41c48c6d0b1a4c3c61f86650ca250349b087310c164fe45c24651957207e41c48c6d261e05649c0837f1e2a3c445c28f25063a19d4556829d257a3132034c0691589182e18e86750f550a760ac837f03d600841bd83a1230613242b58543053a3cb421f42bd81c621ec8aa4069987e1534250930f0cca19440348b3318ca0e242ae87a90f721f7c3bb8c0f028a4e041bd8b8f07223d1a034d3f90b1a4c3c2a6866502d62cd41c481f90d121ee43d98bf50e3a1ddc3cc8069050e44145be831d0cea4eb4197406983f219942a683890f661e648c083df07b61a2438393a1255a0af405680690d621e7c131860a8e030c0415e46518a9a4c3c0ac93810ca22ccc5c781f9155919460ac837f050e0dec1c8854d261e199459a83890f523d0c96187df0ca21074380869097eb1534332943717ea07e459244a198de30fc2a6932506623c540a28c0f0ef61da425053259376319a990c4cb0b3e4f3a98ac4cb22dd4c3e31b862f15853f5e2a6855d181e3f5c7a352fb8fc23f4a556c159063a0e24556828706fd4bce5c18353164d46be338881e9d87180c75e4bfb8cca2fec2c68ac318ca0e247614bfba35e0e24a0e8bfb14dd46be39887cf23361dfc7f38b7c97f7466c3bd4875828a21d2485c55b0a9a4cfc4858bfa97eb19945fa4ebd8cfe3af48d752e587ba0f6c5df4c0b981614ba325c64b23014af62c68665096e1a6c3c987132302135c19752ab8ce612ec2b3917d0d210e9e20f83a6a4b30074a10525589863bca927c4b50b79466e18e86770f55454e0a28188962f454c3484b0b95420e24588499d962e2c2c8aa899d229d441e2a287b90eee1ea43ef8fd3262a3f9a882c55d0a8a0de41bf8391028a3ee487dc64f1d653d5e9ff86330c5e2af2761cec31fcd3d0e0fc8aac9e6b15344d34aa18aba2a82487c55d0abe243a799c093014212c422284649e57466c7884ef382b244042a18aa50b0d318e77991d6988b1534a1c4c198a9a15145824c0ba80a13f2602c48f0ae12fee57b925297ef107c22a4bf5a49e1cc23b5c41f07ba49bc79a876b028a) (q (ReplayFast.packedGroup 6 0x15444004e3b863e0e0c1b94dcb8abe21ca663c353107532be43f8873281220ac04e80990aee157c6578cc7244a1f9a663c11f007a00fc71d803b198e372c00c834104a2207c4039055068e393c1c8839d1e4e1f6c2ff930a995f21cca04882b0abe027404c857710fe00f401d9423195e50943ed8391282a0d1c40f542982521f9aa11c66b007619ec40f842109ea3264a1194258822209aa11c81f282a1f6a210d4151e7e0d042104fc3816206f47e180489d0b102c742542190e6157c2ae8864a83f157c3f6541d8abe21a2a0cc72b06e1505601e8dad867e0cf46d65413839a0502a04c87f281220c2a08c55d0ee5502633e940786a620f26cfc67d1b3d50162ac87daa7ff155427053e38c763d7a9ecc03d0cb60d329e3c287059d4f163b38f1aa78719ec6cf53b9a4ba173a8ccc54523314a6e16f929a9edf0d047b749b980e611aa30dc62f0c3526964dc89a4a3af18bc8eb50c38156430a597c669165d32de0108cb69f2b00d47ca50bb832e42ea3eec2db0fb9490601a9240a3ef0b7435f870f23ed3eb68ca8fad04514ede20a802b00914ec637c86a7275f011c907c005044942d6092920f081e3bec3db8011000642d28c9c05d23254eb633293c2a2a316048a88690a74719943d453a1862e0c3c052539d819a3f328c4c2f323114e4e63b863118354e3616a82d3061e0aaa9c5d38b06be0d844f7538b918e0d7444f53878aba3d1a977c06d25dd4de604f80a10c8d4da6843831a9d5f47d465e8eaf19a54d8674f8e8f082233425a5c54d16954d7e28b813ca6b31974070535587d217229a9c02301e205549a6c4cd01c14cfe33d8235256d4cee05e8078a65750949f153258b320f9c2e453238126072c69253178a8e4ee2989c65b06954c3e0cb86b2a60f17b433052ff8a7a150c85981af01492ede5db854d0aa62eea97dc67b1d4e1982970c4c3098e05a296ec59b0416172a961c0f1031d4af699582aaa4ff063c62ec18b01b6042260fd3e5183e317292cc02302aa0dea548c67d15214956583926f16392bde57b9302a1cf0a24873524f9956063a8f0c5590d21476e1f384c509dd46f633c92fe97ff46f4619854f17fd46f62a6855318253e3e24f854d1f1d45de99d82a29c3718e424f854f22ed34960b4818a9a3334647248d31056e387268ccd19055e0ae46924d199a320acc70d51838b3245f61f285c8a2ab17dc5ad8eee97f7055c5fd510785da0a9a882c4c923b5422e5ad9358a10f0bb41798626a0db44e48854fef85da0a8a436c09310d902be01880ae9ab3078c154412f86aa0d6c56b41239ab204bc0918c969fab06b40b44fb7803a085a7a7c35d141929de1c4838314ed3d0e1c1906c9e5b0bdc155428d8c320a32795c3cd0879217e8ed8c4f10bd3ca6049941e8a4f1cac3da852706e53bce33492dc8b0f161c2a14ec39c2a334c7368dd50f62390275ec4f723253ad621784649d5f10246624dc3814a36fe2b681530a7d284e506914f142533f676480f7066532c62e585990b360cd4655c0f7004531c62cb862b1fde172a632c66d236a0e447574c5f891212aa62cce571cea0dbc6f44c47830606140a14c1f8abe311a60ecc1d183d310625b8c40838b054c0e28188989f19f497f4c4d9d4e008c07c84ea988701cc2344c3581fa0cda613d1250a2d307e60f8567184d243e48789150ace24423a2c0390e8930962949020982f32c4133826304a632aa605c0dd0cc1245e33689169773127c5dc4c0780da062a5fdc4d10a7d2fd61258e3e97730f5c7414b798b2e0a6c313862b09222ddc5bc4b8fa87e3d725c3c39f210d2de61bf837902a205641cf80a5003610f41d791c296ef01b418b82d096df0e247a74b678972151c4ce4b5b8cf217d25a4d0df06f12cce6e18c91081e36fa595c34f06a222a2569c6770976107c2a4856715a650142964b258b1a47524f2c1f903ee279230dc58d0c35180e300860314312b4e2b38ad296430d4c5244b1f897250f258ac67b0be92c2682f833095a712ec79442bd87ba0af2560cac503f22cd2325c64b24dd26765ad87b892471d9c67e49178ce619d45b949078ce6159c25d917d0d190af61ed8bc0853b0f741ed8bb880d312e425d8c24802b01a414e801518d10a760348015053a0af42a2854d18be267461a42bd802a01a414e890716560af46398917189e3cec4914917802a01a414e8abb120e2cac1c482bd133a317c63986630ab62b02483d433057b0054034829d122e0af46388b86857b0054034829d18e630d415e801500d20a744834917802a01a414e8c73186a198c55d8c4f0abe245c62f8eb516560e24560cf571581245e48b89bb82b24e0248bc01500d20a746398c35170e245c15ecc5f1d6a0af248bc29d00d200545c3890798e626ec15ec35316550a76034829d133a005415e854518c10af69fc82bd002a0a745908069120e3cec4664907857a005414e8f57133a2c840348b14857b50cc14ec069002a0a742a68c36853b0af46388b2100d2005414e88db97120d4c59648cd919a236c56948cd86a6233214ec2bd053a2c840348015164a245c7a28906922f3d1400a82bd053a01a448b8b20857b4fe400a806916422c2415e86332726294a15ec069002a0af45908b09162b310c3318b1f162a2cb258fcb7706a62c7a58ac35314d22dbc1c48ac096130af400a80691642) (ReplayFast.packedGroup 6 0xfda814c7c32052476264fc127193d49761078c3493030fa492e911292fb52cc4c0854d12f952ce2a88555174d52c600f84cf295f150ca0f853ca95b4f5c8eb54ab8c024e3aa54c9af0a9a271a4bfd4a9175a15444bf54a98a9615144c054a7839a03fc8ae54a5a9460a5c1bc54a38046057c1bd54a18b2e007c14d90eb20820dfc248815f0879527e14d927305a6030403b549d8b36082c889549b871a52662a887a8a92f17f47778624a92b0d047f154938afa06640e0549186b223d2a47cacd06ae27ba97ec35d25f9523629c8ee893fb0d744fe548b8536457aa44d02b00991cfe3a0873ea90f02d49db4c638c5e318aa42c9af01d625aaa41c1cd02853dae05d8f6aa9030c7c1448374a8ff1674313547d87b623c2a3dc5031ddd51e61e68535088951de6058022a507150c941853ca8eb44bc96954738c22107c2218e80a8e30a5c1bf546f842a48f2a36c3e909d151ae6278022a313125c8c452b988664ae2a34c497091e42f2552c1af1549519e01980350072324aa32c0b304ca4e92182d42b04b20c129a3c4c302be4d1aa31c4c10cfa143aa30c55d24613c7e337855b1e3d4e3e9eb938e9e830e4c19083709dcb490c7a08ee4a8bf036c06e853ea8bb0be49ce545b85ce08a2a2cc65d0691515e17d823ea8ab1204904545385f20aaaa28c23504fd43ee2ae8ead0eee43ec346544f8cce15543d44d5d99de35740b78d648c0b29045f9860518e950ae014942aa89b0994027544b80520122a24c2ff0c8d511e0938131192d511612693b0a88346741514fc383263f0aa1ec195024a3f0aa1dc52302c550e615982d9060550de2e3821ca86b4674793542b84b2011a967c391259d50a60128048a7f712149fd542186420dcaa0fc1af02c1320e09681b51aaa320a684c05f00ba3422a0ec477090234ea7b5c2df1ed64a6aa0ac01f07d93f8e0ca8fe2a81306540938fe39fc604529ecc2af1ed94e9616c8308a683172410d52e7890a11aa953c1e705ea08fa930c0931f11487e1378056a433434c1fb91a3801a004c3ec5199890611dc2c04c5f8b2a317a899c55b2265451623884a4a137008c0798332a0c7167c20085f8a00b12dc7bcd2e709b53dde3328fdb0c9a4d9a7a5d1a30d21395675384e89b970724663c3a5076932fe189927298bf18342e54c01887614f2571c1cd076921c61c387a890d30b6c80248658f2a1d9c3d485bf065a137a431c29f0526005242dc1a7019a3e7a423c0bb094921161998216906b09ac0f0823e90570d0484d4823819200ec0d88c00900b0bd405241eb854e0a8c0f586248fff068c83146ada4c21ab409047ef8192317a27ec62115c5117e061845f00ed07762cb8626800b07740028caf106221cc1a9883d0abe00fc01e834727b20e443ed85ff0bf107760028caf03ba20aa210c59d21d5077601e8353069a20ea002c869000a077408f851e83bb001404e80990aee32bc439803d0fe607746e58421069a2102210c67301c600ec90c842110c603fc273880510b61544a0a9151081e101c65f4421a82a453a0eec7f3013a02642bb8873007a00ec09d81b5283a073440285510b061e247568fd3072250549534005813a02642bb8873000a00ec09f803d0246507c90f8e3f1ba63de46c9414b815200947fb4005802e0014084810b0076504a002ccaf09fa5084002882b10d22194071803d00760d4c1af883b0fda0d1c9d280ff02820e4442287ff036a3cfc7a586df0fbd001627e9421013a02642bb8caf007a005c90f800510e2052c3f980ff100a058c6e98e3f1bce0d040a38841274a211a0a5c1291ba50016411921f0ce6026401f803d002e3a3c71f8dd309ea10840a5816b020a058c08f8de71f161b347ba835d20ee089c03f80051fed052e339803d1c7e374c01f8e8f09ea1084411921f2682026c04c8017003207740828163023e379c0cd80d71f161b1c36686d31eea052c8f3836b1caa0d747b782a30fea0c4c73541dd8ce600f471f8dd3007e3a3c27a8421243e03fc0ee8125032a0d747f280031fd907763398873007a38fc6e9803f1d1e13d4210921f1c2606040c38de71a9e02a40ee835f0fdd077633985452332160c23c87891d5a0774348835d1eed208e90f8673007a20d441684bb1c7e374c210881f10461fec07f9428904720b404c801702d6058c6f381472702208a27ec09d013215dc01f803d002e130c29f84fd198e19cc90f9145106a3a3c71f8dd309ea108440f942b28120412a15cdd31e720604a1a87e6a28b487c261853f10e64514a1588051e7206046e987f3286b0494709542b802e05ac082803d1c7e374c1a094091081451690f8673098614fc0a280e3007e00f401d80171d1e38fc6e984f5084250ac0b58551071604140a081b502f645142c1542b807a130c29f8099002e50ac79c816126fe1ff2a15cdd3002e04140c081851c26353c0928195004a0d747f64cc7898620ac4348cc70ffe3ce4a154cc7898620ac29f801702d6331c08244fd8986027404c85770a7e21cc00b855f105613f40b58105198e21a227ec4c30abe1ffc79c941f06be507225ec0d5097a13f2a17c627050e4382a15c35f0fd9509620e8624995f32bc43f83530cf620f2a11c34705060e442ff87da998f331ca04c0990076005c912839d02c24c2e0e680ff0275489601e83469c9f051c7f348018a8a))))) (q (q (q (ReplayFast.packedGroup 6 0xb9467a95371dda33c4a9dc4f72a7317bc674553785ca096c67a54e980fe54dc6718f6129d23372a9bc411077602341fb874b0d5601fca2694938252335a918c08d00fe0b5c067901b0f7612146748ceb077613e463f921f99ae04a4815520785b20b946718cf5019e122c80d503584ba3372253c47300521064a7086ab0ec61a8c3a080b5094e432c8088ceb091e157c6784c79816a04c4a4946e199e609c467145ad84de09cc671873d19e513d60eb822709ea1be22bfcce309f3031c90f436780720ef466d8195024e11cc05c953519be0cfc1c883f309ea1d1c27c86cd1f361ce439386e729f60d9c1b181c1037a3384193857d0afe079c17a85ad028a017404782eb19ea17b490385dd241a33cc675840d07760fda2d6c17d0dba3ab439490e107360bac91844f9877a336c0ca80390236045427b800922e233c404781af05ba0bac6718cf5018e40d227ac3bd19b602e42398127032a31e477d86e90e4a046c08a8f8b038206f41b184f709f213d4069801101b245c42bf816b071633c4935817d19d61b84a5987ab19e616b42068608aa6b0cfc0eb824505ce088c37c8fc51df63ecc0048114aa6709bc1da5531867e335aa97c4f30aed54b63458cf4aa57424c671552988262efa83ad0750235549e1a08cd6a9f30bf467a80a3013e1a2ca7c521b834200d41a1800b1f663ef4007cfc5001e08aa005c0090016486aa92c2fb2a473c0c66f520b80be076c9058241049a548602b8c7eaa3f0b5c17782f119be33940ed834323e708ac36591f2aa3733d404a8477090633b47b6cedf19e1096e02f85ef19d200e42ee8cf3014e025c04980952a3631fc06480c52a0633b466d8ce308e60b64157825b246a3db2a8dc5ef19d2177467980a70052104412f804b0d52546c3878ce3200f0b64803551b819e33b4a8d951d88e611dc67485ef19e9546e0678ced012e024c014951b19d2432c2798cd709ee53e2a8dc0cb19b6017c2f78cf505ca1f4c66b551983b20b841238224aa2f049466b551585b20abc18255118e825442a89ccd70252046aa88c5ef19d217741fd841119e5543e0d886210a8615e2a86c6fb19bd542e30882aaaa13004400981170d960892a83c7470e923bec7ba81172a0b003c11255038076031c05254d78672535c66b550186d605ac0b054ff8ae233c2a7ec19705ba1e42815c41104ce0fdc815804e9f07065c02f82e3011e3e0c39b816b209e0e6c66c836b02c153ee02f82e31f6553e62bb8cf0a0470b6c1708ce320463382a7bc7d905fe33d2a7ad26b19b153ce7738022a9e300f4a15804719ba078401580231dce339aa59c03908e2018405c94b3080e339c8498ce329ce48d43c8870906120c1c1258257055a337c66e85c710ed52ce05c803908e201848498ce329ce52cca77d2351f6552ce23883bb29653c36030840d19e6424c67194e70f42336c05c8473007206643c88f0ca9cf0b6c16f94e719bd3c363d08cdb0afa0664030840d19e6424c67180b908e61b8ca7680591e1a09041398cdd19be075c90554ed823e0702a75c4f719ad0ac615884a6a9d3097c01490cea73f3bb49cf47d988fe1f6467854e78bba33d2a72c0c500ad538e93b818ca9c302d402546098c120fdaa6fc3ad19c9537605d84a68f43103c2b0cc7f077b3b8c67742b1881e12043d7901107f60ac46758561077a33c2304c7a10c11536e133804ca9b310347778ce8a9af049c7c5524980be4922a6ac05f00c23384675848522e9534e31d822107e641242fb4243849e090c1268cf319ba31fc781904919d93c0e12582e919ae0d0494d8f030451534605d82e9049a533e2079454a99b339c9fdc45d27f50a9e05b8199054d1f66239882319d91cee3ec8ce10de61bf439d86410c22186467585391e151f6624981b1007645d4062923519b50a9e12782db0fb2017c02e800b19c23364782822506ee0bdc15686fd054e1cec30886408fb30b6c01b87d90d7e3db40ea81db0f0a0ab4670864122ca3c9c3088f10a99733c4a64c1a319ad15962b284a6a13b0004005909ca52f0184238901c8eb33dbc66b43bda4ee0ef222ccce50762336a1deccd90336335a158c00d05be02ec23980390d82403c3b1873b094e19042a783bb07720ef400680bb08e600e463c863108b21d543ac87a30f66187c1588f928e7b1cf4131929a90ef09ac295473d881a0b7c05d84730e1a1c243888faf0e7a1d8c8b383fb252e211c25383b70776157c308844719d621dc67854c799c60b7c12080bb081e3e14a62c7490d52459c003804aa9871a2c67254c1877212041fe4fbf8d1633c22e9c5d90ba536a6036818e9b43368465e840f1d053686203840b199933ee08383328a0f141c28086609947328c0948da099ef02c47df42b799ee0adc1578cfa99ef33dc1598da881d75304a61894901d62502a61c0e701d2292aa60c8b3110603b44554d9b826204a46cd444fa982362c2278ceca983114c2248ceaa97f049408d54bd81aa3e528a6c251009d451622491449b7b120c3e94dad9b5a36f25bfc37f035a0de2533cad114ce07e45bf50f9897243e42964d558a9a154449a4c85a29a49ba641cd5519063212660c40f080e3302a5dc4131d1552e689c83f09abb13049e7417f81da05fa686cd0d1ab952de11a82829cf317fc2088e788b6733742d98ce6a96b139c1f754b39f5e) (ReplayFast.packedGroup 6 0x3e5408f812524c231fa27acf5319da40f466d80b908e64e7c67281ad19b213d4093919289eb010c66f82db19c63d4c676903d19b611cc05c90b518fe010c66f8edd19ba09141a084f4a73f3d4c676903d19b611cc05c804319be0b9c90d503d9ea633b4239804319be0ef40d381ab035231fc66c8cf119ca02d427b87ca9f1711fc67484831cfb176c67a4c25858e42320f4c1a923a5035e8ce82aa8087010c06b8cdb077a551206bc043024e335a021c0d7184a1b140218ce304e209bc6798c7f03d254fc9cf8ce519e21a9c3748e7d19b631e46768f538142024c2584e7daa623d4a021c043113702dc05985618ac2336a0f4cc250d8a035c73e8f8a8087309436280430e1a3f049cf8c7f113607a4674489b877a0c0473e83b483d307a406b40438086226c674902b8bde552467a489ba07a31fc9cf8fc10066309436280d7032239f467282dd113609b4679953f19e211fc7d9800d2055226e63f8c250e66064466e9531113540f661286c501ae010c04f83bd04d6336c66e954919ea40f467081e70bde33a401c8e7d19ca40fc15682a50c4233ac030847929f939f60c881ad0362335c8b88e7d19e130963518709273e309463f503d85b20abc81e4c258086035c139826f19c60ef466d80b72a9233d404f822f0bde17b467487d106164e9467282ad19c206b40d882a5241a335c66c8cf10c2233ac27b8c24aa930b7c184539f81ae4e7c679827104da338c66e80b328554e7e06b80432a92338c1348cdd00524e7c026554981ae02cca26939f88223e2e67481e98bde33d40f48cd69ea7069c66b8f8b19b1226e05982dd060a0e6c15682af19c20dac75f469599e60fe62f18ce8875304a463f4381824e336a06bc09300ae335c63f838119ae035c67743818252336c0d48ce5035633c4021838107f254b21c0ccdb035233940d38cd90086079c670838106de072444d40d798fe010c0588125075233d41fc81e119ba00a402386a30d8a1a5406b91f08d2b06440d6939f22e2045a1d4cc7f024a02c402181911f7e1a54aa48001000600a47ca8cdd05be0b947a98ce307523382aa4c12500861a5405881912a92011c0048a28aa93524c0198043032202c434a8ff71ed2336417581ad19c9551e0298c7e808709040498043023e014caa2d49318fd010e120809300ae010aaa1c26319c551e6120809300ad046e2408cf48087335caa18cf30bba33d42f18ce9090231fca3c804319e206c40d5811aa8f331fc04f823f03c240d208dd47919b5010e67484f719ea064419c811b0d9e1d2c2d983fd008600340088f9505d60e94672554384ce31fa1fcc5dd19e617bc674809307f2014c63f841111393bf677e811aaa7f06c40d58cd701ae336a1fcccf3013e08fc66b83f909ee33c40d881ab19b654fc06b43f9813e08fc66b8cf30672064408d86cf1df61d2c353954318fe1044026800707f1550e04f823f2a7f13e46e551f18bba33ca8e9c13119b53efe240848308fa33a46deccf128f633aa2d9c4f707f507a612085b3035206b40d88cdb19b233c40f4805d024a3e1463f45b38482339417585b3077a09bc66d8ce3024e02dc19f83090e1a3e6c7c58cd90d16474a370c6a30d8a42ba2d9cc7f025233942d98cdb03563efa2d9c1b501ae33cc13883b483d306b40d88cd919e201747c28c7f0b661b846de81e89f0b120c1378ce305be02dc7c291f08dc306c46788483035a336402e91710322028404f8c7f016216cc75e953f19d116ce16f85b30dc11a5619c8093013e08fc95381e119c2337402f82e52a7636f434a8c7eaa770cfc6725479848231fc81a8f5381ae33cc63f80b103c2178c67485dd19ea120485b8ce70b8e421206bcc7f04ce339419f80d719ea31fc05881911ea633740148ff7008e336435181af0d8a33c4a9d94be9ea7035c67a8c7f016233942f78ce908223d4c0278cf10d4606bc3628f8d19b1474e0d78cf09efb31fc1328ce505ba02c48e98cdd00520c1415682af19c2079c2f782a519d218848678cea81af31fc05880d719b206bc7df8ce49ea702c40c88093013e104427b847f0e8a0b741718ce319c209a42e6c2c70635035e67285b301ae33a424085cc83d3078466e40d7836a05140d9805d0b66028431d8c7f01ae07a40f081e719ba097c2f887d31ea611f4a3c8cea81af035c67285b318fe173423e8ceb1efa3374014825f067e3fda7bec3c70322028404c8c7f23a60ce47be8ce723d217a4aa0cc4f0809474e0da8f610769173606b805d03220cfc7ca45b38142024c04c85ff18fe01fc17282eb05be33846728ce323a606b40d88cdb19ae45c4678812507523374014825f008e1a8c36287b724c613cc674813b0bd241e467385cd0b66105c47943a99ec20ea48c3553f80ba464c35b84f30056548683c8ce68acb0ba412a846f0926121c2468cf119da33ac20c80b50aca4a5aa44c41129120fea6dec1a90362336c6de8cf08d2b08bc02b411383ce338402f81e119ba08bc66b953d05f613dc67881b109e607549cf8cf509021a54a908ceb022633b48bc80cf19b6338c12c87d2aa4308ec0f382fb03623ca429c9278a8f3189ca3c469599ba335c27b8cf103aa00640528489091e33b4675952102270eec01c802920221a743a181130d294e7e0f38ce103c2337400c85ef04b64e7c674553d83ce33840f08cdd0032)) (q (ReplayFast.packedGroup 6 0x42dc08a8ce71df615cc94486a719da3374207944a8da3020c2f78cf505ae005c02186d119d612340528083003a0b7c6718f0d063208fa786c6d119d6123404382e519c2188c00f95408db7005c06490308da3107404380830bde42f2043c08305ae034c00b801d0086021c67a82eb05ca0b7c6728ce119c64b24792837706d60b1c66c8cdd0db608fc1208271062a09bc67980a518fe48c40148ced0832129ca708ce90d46124c24686d10f0f33c48ec8cea8db7020c0438cf505ca338496482eb073a3392171c40f1e1a31fa043c087092a33a42488ceb0776125c678848b19da020c04680d30bba33cc20683f70e861b4c171836b23b21b5406f8cd885c7021c2488ceb092e33c424a8ce905ae034c00e8043055633841718ce50756096e19c90c719ad021e041808d00fe0b5c00b801d0086029404382ab19c20b646719503019631fc66d85dd0bce17bc12d8cf319d233747b0833922da487c098826701be335c0038ff719b1021e04180870dab179c9834087803e0dac04180d30086134406f84cd19ae111466c8ceb0bde33a481494fe81070b5c66f82e919ea020c3238cdf05c233841738ce5010e0ddc04182e919ea010c36a8cf1269a543c26885788dab337c1708ce105d233d43108ceb0c220b9c672808706ee33641b582db19c6020c00b918b19b61594676808d0112034c00f857d0a52476436d87530f0e109c2b483bb09e64ad4674408799be0b6c671804305ae020c1738ce5002e02941708ce1003a0c5c7934083802e337c2b28ced05b6338c1738ce505d233d403f82d701a6010c24b8cf101060eac1d6833919b615f4a048cd681070ba467a849119d6125467483bb092e33c400b856519da0b8467082db19c60b9c672808d010e020c069836b06ee336429491d90daa1b6c7d78753084e18449498cdd03ae1a5c0148c7f1e1a0fda2b2c2e919ea010c2459022894b481c1708cde887f0ba412a82250dfa1d8c2b2424799ae11dc93085a10c76008401a945b048e337c17781e7045e178c2f891f919c233cc02f82e50d7e1e443c2875d0c82184430c8ceb091a45cc21f84c9088e53642524247a8b649840ea801900860ba4a3c805f00c2338467582ed03c6123466e9503014a31fc065824719b608940928f870d463ff2a3cc2e9006a11dc93081d51f663f141a0822aa8b700640d18195034233c466d8ce50926462a9e9d3d327cd47ce17484f723e54f6601a8cd6a73f11dc2408ced0f7633a2982c241008609c4679939f0632406a008c1a1006a49843518741001200443c882e705ba337c67184f9260a31fa9cfc495094e33a2946c1a1006a498409292a30d2a1a8c7e087410d8a0454004801125194c162f787af19d11a569308049081e106434a52a3834200d49308001000e000c08a86cf1f361d2c946c7af19d217bc67a847705d63eca8c9c03724c2094419e90251f8a53ec856c1a119ad30961768c24a03b12540218fcd85e6540a7c5c2f31f993e0637e8f870e961a8c1fb8007009939f613d826f0bed1fbe240803905ca017c3f781a50a6f14dc67247ef89020b9402f803924c21b043a5840f0b66335a29bd261075a336c0cc8f8118f10a3e177827106360ab42eb848f19d640443a18f970e9e17843f78ce105ca18643e6869d051e0dac0a48cd90a6e19823f7c48f19d640443a586ab081e49841638cdd00521fba146cce103aa0b9414647ef84ba012a35dc25719b913d602f93d8889f032476f424985f60ed2122c245077e0f1c2278cf304921aec67183c719d60184676847129ce0ef466d80b7246a178c66f80370f22092c7dd444f848a0f1c1df8ce709ea33b4233844f2a5113d612283bf078e092623587ee848b124c20281e98a0633ba0d4c04305ae0b7ca818ce283230d0c946945a814309241278cdd1dba338a02ac6cd19c23dd48f340438322010c66f8f5319da49840d480a118fe0ef466d81e919e206c40d78cd719ca33648b882e70686017402a8f95093a3f8a02ac0a118fe024c02a41e9814231fc049805519ae3d4c6768475014231fc0f481ad1cfa33920f4c04319be028463f81e905b6338c76e8cdd03ae33641a0906f048a1b347ba822683d3336402e91711ea633b423a92610086337c0c883411f2902860d48f5319da498427a8ce90086337c0508415083233bc6738cf320f241a42ed84f319e233d466b8f8b29260ba490d919319ca06b466c41a99ea633b40d4847119d611d467884f519d251ec67741a99ea633b493081a919b607a46728cd7024e06c4678857d035a45c4021949519bd07a60f48c7f19ae39f60218cdf1ea633b49308e7d03220b9c1a194790fad39f67a98ced24c213d4674804319be0284030805d010633ac66c83c7035a335c672921b09e610120f4c1a919b63d4c67692610086337c0f4805d0002002466c81ad19ae339409292a3215907a67a98ced24c2010c66f81911cfa33cc12a901d05ce33940d681e919ae336402786a30d8a41ba73ec4f519d239f47a98ced24c213d4674804319be00dc0c880a129260ba47d98fc1276e01246738003077e10142798f9919ad06a67a98ced24c2010c66f8191077a06a463f8cd7260a3392930c0b50172158227ac4f519ad40f6128920889eb3d4c67684730086337c0c8903d19b602e427a84f719e206c40d78ce519b245c4173834300ba) (q (ReplayFast.packedGroup 6 0x13341a083a8899b335c05b8cdf0682011608b8ce90902335c0cd808300ba00d4360874b0d7e3dd405b8cdf01a63e543eb822b0486004c0eb8ce307ee337402291f88753045c6748cd701a6005c02180a724c202946768489090a33c48638cea816f051408b8ce9002e007402184f505f61e1c73e8ce3016e08fc19c80e109a213341d4846f08fe02947948cf08753335c0cd805d0106034c7ca8fa3024e158205bce7d19c6051427a82fb0f0e335c0cd805d022e33a401a8083106a33d41d480b7090209b463f879119ba1a8c094942a906b420c676814509ea0bec3c38cd70336045c67480d3002e010c2ee848b273a33cc0528cdb204603243518c7f0d8a049441a5083848239f4671814509ea0bec3c38cd70336017408b8ce9006a020c23990029cfb051427a82fb0f0e335c0cd805d022e33a4041801d1cfa33b48418fdd1ec21b441378cdd19ea4c1463f508380ba335c0cd8083028a13d417d8787006a045c6748e7d19da11cc0478efb29ae476273ec14509ea0bec3c3805d022e33a466b8083002e010c06790831f16029467883a908de3af484983ad19051e1e08b8ce919ae034c00b801d0086029c930889b240e02946768ce30752122424282711fba33c46758339218d13d60a29359003a13d467987871136338c138834b1fb91e1e66b8ce509ea33cc2ee8cf52a62045c67484810336020c02e80d31f7a13cc27b8cf10c8233843c2836b23164b223c2ccd700ba066c04180352171190666b805d0336020c01a8e7c89eb33940a2811719d2335c00b80430bfe0ea417e920709ea11bc23980a519da45e481180cf0192336c3518ce318fe1b147c6812506723df227ac117028a17fc1d482fd240e335c0cd805d19d200d404180d3011e3beca9887ff19e2125c81443a9a6b217cc32f80e0822f0ea408b953119c9045e66b8035022e512c66f919719b2066c041805d23ca1afc3c286b90da617bc67a84f5046617c42f483a90672034c00f8017003a010c1d5836b260214d4268814d0c8242843088f0b0af21e1a8f2c4f52896337c11980170086029c93080a5090e33b28cbc0df0a6913d61d48cd709ea140a36dc2f105ee338c670889b049a492227ac4f518fe045c1d4833919ae00d400e85e31fba4a9c11f8cf319c6338417d889b04ca33940d091970e1e4e9227ac3a919ae54ec66b83bd19b6065408b83a9067200d4041804323ca09049d886db19da4984a258cdf0bde09ac1378cf519ba338c27a8f6b19c20174a2dd0d519b1512e66b834107514ec604a82f104660bdc6718cdf19c2226c90551e587520ce466b801d00ae025411f8502822f0ea466b953b022e31fc23780170086479405282ff2a354796064824519da11d4678411799ae47940948116a3cb11bc1d48339003a010c8f28095276233cc132825519c6502680d8cdea763178c922c25119bd47961208043047e337c12a824d19e6338c2ed939f19e9045e040808b08de335c04180d3003e101427981171df64ec466f90758bde33d47df8cee9df3335c00b80432106033c672901b0686337a281c34119bd0ea6281849319e2335c23781a3090e33b493080d30106123467580611f2a047c04b8f890751140e66b8083003e010c20284f3248a33b42818c7f077a1b6c0648cdb00ae3e240ca82410466047c83a8cde8a073be4671801f080a13342798cd701a633bc2818cf10346047477d81291136020ca2291e49df34914676801700863be406787bb1f16546a922c01f080a49140f4c1e919e14916930801f080a13342798cd70106034c0d184751f7a002c8f2c53519bd427612a909d0fad3be666b80d3003e3be417782f105da337c6728ce1080a13cc8f286cb8d96479a77cccd70106034c00b8043014a1eeca8180a7019633b463f8cdb024a065408a8f951df6017400086a719b2012406f84191df233ca850c493091a33c42948cea8db31b6439c90a09e07226c9228cdd1e06534c676534d8f42515463f530784a231fa8ecc3ad19b5129623780d3003a125424b849119d233c4675852923b20eec25252938086093c12a8ce32a0631fa903c0170086029c93080a5091633b28fccedd18fd462ea348f0d808615da73ec6bf0e72413a368c481048216b463f840f0d3114d62f485f10cc11296213836b2a1502de67a848100720fcc120805d077a39f466d8ce3032602dc35f80878e1e5522041ccd705ae005c02180871e1a33d400e8083094a190c05285dd19e608fc3688ce90112034c29a917318fe04a441ac04324c620d408b5173877a03240288cdb19da049c20688f4a053010c3ff811d106b54bc678453585ae005c02180871e1a33d400e8083094a190c05285dd19e608fc12086d119d2023403f801f0d9e3bec3a586a7204610341fb85b307f6001c1dd83b919e213cc0258ceb19ce15e463f85350a72445c1f688352479408e6769179019e032466d8ce318fe0494208944c894b3c3467a86d119d2021c041808d01a6010c19c85dd0bce190c36a8cf3189e134466b857919e21ffc86386cf19d61d2c31085b319c210342528cec9e1b021c31d90bd05be338c1728ce105d63394368808701060b5c00e8f0d047e09c490690d526b13c3604382e519c2188c16f8ce305d6339431d86d119d2020c046808900fe034c19c83450cc2335c26885f31e1a424c63f4f0d8252) (ReplayFast.packedGroup 6 0x90ca9286f319da1bf43a59195298233ac2b98ce680ab028c009808f19be0b8c6788cd701a601f4930889b19da338c77c82ed00aa0472115c013011e337c66b808301a60bfc17c8ce519c206841a1902c8233004c0478cdf05c633c40228cd919ae020c069853919d6018408c822b19ea0bfc67281a1202908ae08c804519b20b8c678853919d6148c009808f19be045c6748cd70106486c8108ce50c320bdc67041198146004c1718cf119ae034c03e9261113633b46718ef905e60bb408e8cf519c21b1c3a781188027023c66f82e319e2010c279801324c2226c1d48ced19c6028c77c82f305da15c467a8ce123ce406408c4013822e33a466b84f3011e337c1718cf10106005c009819519b60ef435c8c7f19ea08ac8648ced0f420944a2a422b814643f2009ccd7011e337c1a08cd709e60b8c678808301a611640098cf506de1ae41c08f94802711640478cdf05c633c40228cd9022e33a466b80350106034c00b84f51f663e543eb8faf1f8a047c121822b19c6004c0eb903907ee3374676840f1e1e31fa27ac2e319e2011466c801700860184675848f0a723ca4052445985c633c40228cd90086028c22c80610ac233aa22cc45919c602540478cdf19ae00d404180d31f663e547e2811f09ea33d417c8ce1204a0904126954689eb020c121822888b3023c66f8cd7006a020c1768ce100be3dcc8f3408f85c633c466b80350106010c04780a305ea0bec17782fd19c233946718cf500be068444d86c10ea6046482d845919b60ef463f8cd7006a023c1778ce31136020c17a8ce100be0bec67281a11f663ebc0228cd901be045c67494f907f619e420886ca88b3023c11982e319e20bd467082fd19ea017c04182ef19c6226c66b803505f633940d086c10ea604647d98f9b0146034c021905b1f321edc213c11f00b231fa08cc04519b2045c67485230a721f34675408f808a336406f8641011e109c1718cf10752045c6748cd701a6007427a8c7f081e0fec3a3874b1df61aac22c823f067204a408c4459822e33a42078cd704820446094804e811f109c1718cf1008a336408b8ce919ae020c2798459021e023c67a84f518fe049466d86b70d3a33aa047ccd708b2043c08882e319e20ea408b8ce9006a020c069836f092e023c77d902888b3109c0228cd901be116463f84f50c831b5467a44f5808a336406f811719d200742d6823f22da175c67984f90e7a338a22cc11719d2335c279842705c633c41d4808301a6007432084f5032a068422c46cb8cc2175c67946b9892e43f235bc48f291919061718cf1008a3364021806119d6123c2b0c5390ae113d601a86c10d6e1d2c00387ae884f0b8c67883a9008a336408b8ce919ae00d404180d3003e005c00e804319da43242448cdb014a06540648c7f024a109c27985710a4614e4675806107761ae43c886b70e9e1a8c01580290846408c6738cdd088e42ac679442785c633c40228cd9022e33a466b808301a63e643a28061081633ac67385390ae50ea600b8043014e4984052848919d90b8e08b8ce919ae007427b82e319be109c17d83a9067208fc12084f51136338c7b0827104de33746798c7f005204a4a4444f5808a336421383a9067200741718cdf05f6037c36a90d519c2017c67a823f19ae068c08b8ce909ee00d404180d3002e3e6436086d10e9633b43e18ceb024e216c66d43a985c6337c21382fb19ae068c08b8ce909ee020c06987ff0d9e1d2c1d48fbd099b00341fe442785c6337c6729531084e226c67182ef0751109e672811719d2034c66b95310ffe3e6c1718cdf034613dc01a80831f7a53ec67082f506de54b2171d52705c6338c08b8ce9084e335c0d184f70106034c1d4800b1f79109e08b8ce919ae034c17682f119c233941a186cb0ffd0fd6a6f8cda86df011466c801f003a017c0308ce106de33aa171ccd70346045c67484f70106034c44d82e318fe0ef466d842719ea0fd4252c1271f310fd600e805f00c2338467583f50c42514a213c89b19ae068c08b8ce909ee020c12180b687eb011466c811719d2335c069836b06ee33941a187ff0e6a4302171c89b05c50dbe24886210556057c22242e399ae020c0d186fa816f434c8d183fc808b0dbc0228cf5016e337c66b819b0106010c179920705c6540c37d8c7e85c7011467a8cd70336017408b8ce9006a020c2378491092e122c3608ceb19e233b43a583bb09ee0b8c1fa436f99ae02dc66f834119c60dbc05b8cdf022e33a466b80170086109c67284a508de11cc3ec80a522f231fc3d88cda894b338c44d804519ea335c0cd805d022e33a404180d300863ef427984f719e2125c2bb442786de226c0228cf5016e337c66b819b00ba045c67480350106005c00e8043099a1ae43e586410f0a1b4c3a784f309ee33841b58cf1094a0aac05286110c4233ac1dd84270a463ca2266c11719d2335c00b804308de11cc0528ced019245e463f925719b50dbe44d804519ea02dc66f8cd70336045c67480d300860bfc17c8ce519c20d0c1b786d90c82053423f85231f9633c2022c0b719be335c0cd805d022e33a40418481099a13d4671889b1e06011463f83430db6339227ac4cd0146045c67480b719be335c0cd80d300860bb41788ce119ca076ca8f836f068647cc27987c919e21bd4369926d0299133605b8cdf19ae)))) (q (q (ReplayFast.packedGroup 6 0xabe1218cf305ae226c1de8cdb03ae08947828fc5055e1c3467087d105ee3392111c3bd19b600ec0058ced0192010c0e08487014a0bfc672819705fa337c17c8ce103b60b5c12080131f12047c19e903b04461f7466c86f902d61cdc171c2e302c107066748cd706020ef41da83bd19b606540058ced0192226c1808241048600ec02194d50382337c13f85650682534ca7b87d68383010c01d80c929aa09041de8cdb05f6208c0528cf109163e1467a400b84820ef466d800b19be335c0ca812703820c2467441c191360ef466d836703821bac387902a86cf0ef466d857d048a33c2184c00b19be0ef466d8cd7024e06541358cdd113609041218cf300761cf41b38cf519ca0c242be8cf122e63bb2184c40d08e6070437694dc8017002c66b408591360c22005c2db113609041218cf3077a336c0ca800b19d211cc206921880170ef466d819505b600dc44d8241001633bc801847108ea36f2005c06119d6017466c805f19c202141de8cdb032a0b6c44d8eef09e6002c90d833921aa3392121ccd70ac233b49308243048209ec139827919c6337c66e94e706823ea49504243848633d41c085db19d10e061de8cdb19ae049c66b83bd19b61584676838109ee33c4279824319ea52cc67584911e190e061de8cdb19ae158467692611fc2338ca738473032a49041c0924724d10e067f08ce329ce335c2b08ced08e60ef466d819524c2490426642439fc2338c27c8ce90ac233b41f98cdf04860e0227cc56119da11dc7f08ce329ce49841de8cdb19ae065401a8127048a33c42be84f90dd61b8c38787912536017c004824b19c23f8c66f8339254d1586a9585ff032233d466b83bd19b60324093844f19e2120c8248cdd032a00d401d80431136539c769827319be0d0495095351f8a3394a6a8fb289f3226c0e044f5877a336c0cc84a5889e33c222cc4911f990fce1de8cdb296633ac1f984591f5e13e467184a5095711e467344a58076004c8f481e10d760e0223cc473080e415a22cc459077a336ca598ceb0afe1b9c1de8cdb19ae065408f84730072498400982df29da3ecc0de857d00ba05aca7a8cf088b316b402c438199d2548c1de8cdb05be11cc01c92610b5a4a6c3878cd7032a205435f436f883200cc03082df08de4bd48bf83bf1ded02c609880b1067200cc009804306de338c1778f83273e0e04213ccf519da11cca9c43a984ce47c21c0c0cf008611bc80d436f86024b3a171c36b218108ae2cb85ce832304746718cf309364e448bc80c919b631fc2ee8cdf19ae0d043d8414d8eb231fa08ec48b0103033c25840419136338c9308ced0086010402687bb19d21044040807f19ae524c08e84f719e240bc01e826719be0d047c08228823b524c66b889b19c649846768043008201343dd8ce90822020403e807f023a33c48178489007a337c94995092a0e0fda08ed49319ae226c671926119da010c020804d0f7633a420880810b6610443a3874b1df61aac931800329b5023e44d8ce301620ecc66d404d98fe226c671926119da029c05182f305de0bb467a8cdf19c2095437986fd0e960134674808f07760ee46758ce702331174255404d98fe335c44d8ce305de337c12a82ed19c21bcc7c386a30df23bec1788ce524c233b403e8129032242bc2798003009a105c93e8ce6822f0bbc66b8129022e33a402183b9023233d49cf90b70162476208cc03d00861774679811900aa33b208cd26108e6487a08bc2ef047e19ec01e8013213e008a069c2d522c902de0b48cd8811f10448b34083808600f4354870f014a406c17e8ce319ea226c132954880ab033c7c5404598fe0204045808d00aa010c02282f3205d015601e950c808b336c63f8ce30106337c02a8ce5016e0ce466d8c7f008a022c23780430aee15d404784f30cfa148c264917119b252fc36386cd0da61ce4387814d209e0dac6709441055a098481f40b798fe01140928f7d23e1015666d8c7f0106337c02a808fa4ee33ac23c953880ab010c237857709e601140928081002645c466c805506d61edc1d58efb068a1a9c13094f081070204045808d0df50156045846f0aee4a7c27985231fea1eda022c2fd05fe337c92b8ce48027045c674804519b2004c23f847919e249dc6754013808a336466b808301a6005c02182e319e2004c02a80b719ea0dbc24b80a5011e33b48bc90390192336c6718c7f024a49a2047c05505c633c405b8cf506de0ea40098cd70106034c0478cdb032a1292047c11719d2023c66f87a1002e02dc67a82e319e246246718119077a21a463f4119816e33d40478cdf05c633c400b82410232336c1de918918fe0934671411980aa02dc67a836f05c633c41d48013022e33a466b808301a6065485a84271f3102de1718cf100aa0ea4009804519b2045c6748cd70106034c00b80430232338c81c8ced016e090408e8cdb032a42d463f9503018e123c0298ceb023e01847cc411d80aa0b8c678811919c6004c66b808f19be0ea4041921b29bd02de02a82e319e2005c0228cd90232338c81c8ced022e33a40478cdf0752004c66b8083016e065466d83bd2699046608b8ce9011e337c1718cf100aa0ea40098cd70106005c12180b7032a336c1de90c918fe534467640558026023c66f811719d2335c041811900aa08ac67a921b19ca0bc417b8ce319c2) (ReplayFast.packedGroup 6 0x2c46714193814233b46718041007e002c63f8043032506960508ced19c6010401f800d19e6002c63f8043048209dc1388cdd19be064e0c986a31f0e54649028ce119ea125480f4193801631fc93094931ff902866718ed500830104258804119d2010c67680a119d6064c670901f2036337c66b800b18fe40443a586ab081e49840d2869d05ce33941d68c8f229906960ca81a107e9064e0508ceb19d233b402080432812002c63f90110e923dd412886f2814333b402080432036337c67480a119ea064c27e8ce0832711cc0058c7f081e4984170903c81630bb42e640a1801631fc1748251001631fc93094ce810b002c9834041801a33a402080a3010a0c6c0058c7f0766336c1d7825d04a2339466e8cdf058e3d840588ce0810b33a40058c7f010a33b4930840f0142124467590110e961aac02783b323a50286674800b18fe0214676800d008233d40508ceb091e33c43f78ce103260b1c66e802900960ecc3538cdb0dd231e20c9c0a3063502862378ce9001631fc0428ced081e4984681869319ea480c66f800d19e610741478498810b0034020846f01460274679800b18fe010c0c8902f090a33d418d8cf119d60214015802919ce3374047c5c70c1d0216156808f19be021466e8c2519c218643d64085a40a1bbc042408f8776002c63f94eb07fa1d0c3a38f971df6023c19c94c92a25023e7ee92a70519021615681d7040201362d3860e8083028c04e8cf3001631fc021824104ee09c466e8cdf0052010467a92050dfa3e1c3a586a3009633b481784850445012e20794e08083002c63f80290322125c6768cf129d6432a006c00d007a4e54006803f007a002c63f8ce90822337c9528cd6801b002c63f8267001a33d42ff800b18fe010c0208cdf0bee0ba4025901f014a338402682f100be1bcc6728fc5010a335c67781a106863efc84e4085801631fc20b8ce719de41a47df918f19e101060068cf50086406c237808f19d202146768485091248c46758cf1001631fc03084112992010434c4085801631fc208801324c2021466e8f6103c219eca798ce708f200ac3a586ab29c1023e177801300861eec1ff8ced1dee08ec1234085801631fc01490cf19d612142538cec80970ba40058c7f0086028c237804b00fe33a43dd8493091a33b46788ceb08324a5c21f819f034a076c66c8ce519c20ddc8c381d719b901fe20892088097002c0478c7e801b010c17980a500860154676800b18fe1244675849519d240443a586ab1f5e018424b8cf108de1064930800d19be01fc1d4804a80ff002c63f80030052337412d8f60801b002c63f8255231e013c672951723b1002e03f824319e6031c671826319ae064c66f824319e6031c67180c919da0214674840d08e6029c01c83bd19b600ec0098195001653743af87610eba3ebc38783f708f20fec3e8800d0776339c672879119d654f48f4400b814233d40c98cdf0bce032467680c719c6029c04b808519d2002c1218cf3077a336c021857d19e206a416c82dd19c23394953929f220a15da0d4c195081a11cc01c8fbb0e821e4400683f683270214674824319e60324676840d08e6031c67180a7012e02541de8cdb25260b6c91a9218810b090c67980a119ea4074671807f019233b444d803b002617bc66f82db049e021438687111f8a1d8c11281d500460efc1e38ce719d6104c8a24085814233d480e8ce3048633cc2f78cdf049e0b6c04240a1814233b40058ed281430284674824319e61cf40e08ce28143028404b807e8143090c67981932a86064c1218cf30086031c80d80a119bd064e021819319be06a467180c7203506a60c98cdf077a336c1228cf1035233940cb844f19da11dc00582268353002c1de8cdb05f6208c676923527b211dc0d4424580160ef466d803b0086120c0cc868b19ca0bec05280c9044f4f6467681a9902a3daa0c9c19319e2530c241824319e60ef466d8043054e338c1789502832706a41de8cdb044e022c0cb819319ca1cec66c422783520704671889b010a00dc01d80130e1a1c247e28d99044a33ac0ea83c700450706063807f80ae002e0058ce3018e07049308ced1daa09040058ce304ea33741378cdf008600ec0e0926119da015467a92050df21cdc03e807f018e0ef40098227203e540c67082f119ca0cf437b839b19b20dac0c78160844f33a4120800b19c609d466e826f19be010c01d81c124c233b402a8cf5240a1bf43a584850912088e6758cf10f86335a0e0c00b19c609d466e826f19be075c120824319e60ef466d803b00860704a81846f044602242b282e905ce0b846768cf519ca338480e8459092e33a46758cf1081a0eec2be83f70e8e1d243c18f75044e0ce4a7585690a52516a111c24319e6010c0058ce30382540c237826f19be09041de8cdb0076088c67a8055203a125c6768ce919e210340cc92188447090c021800b19c60704a81846f04de337c01b827519ba09041de8cdb240a3f14a77863b00c233ac24685f68383002c671826f19be09041de8cdb05ae0bcc17882ed19ea33946708197249211dc24184a519d9002e120803b0086226c0058ced0192070424380a505ae088c67a824904d6337c01b84f5048a5524678870d0e1e120c7e28ddf0d7d092601d800b19da032402181c1090e02941808241077a3374157824919bd)) (q (ReplayFast.packedGroup 6 0x1c053800f19c61a940428007014e002c63f804700fe0004020407f800e335c0ca8cdb22f2068c67880a7001631fc9db804f19ce1e84674906919dd01060428007014e002c63f80331f663da47e2920e801f335c00380a7001631fc0658cdb032a1bea006ccd7000e032c66d8195019e33b40538097001631fc01987911ed21a8c001802b009e3e64673840f09e641e4674400999ae001c053800b18fe00cc67281a10082338c0658cdb024a002466f83430bf609548478cf3001e3372004ccd7001631fc003804119c6032c66d8125001a33940538f6119ba00a403f87d3008e0024370407f801631fc7b08cdd0052001c66b80cb19b604940678ced0342029c0198241254e3384a7d8fc10d290106006800b18fe010412c824d00fe33740f08cde8083001c0538cd719ca0684020808319be0d0c3eb4083801a335c67281a1001631fc0198007014e01043c886a30092339c041802919ba021e0f08007012a02440058c7f002608fc01191e9077e33ac1368ce90faa33ca041ccd719ca06840058c7f0066001c05380411f4d01260058c7f00560122020c00d19ca335c0038091001631fc009805f00c200040048ce119d6010466e81e323d2339c03f80490d461b1409490ae80ff001c04a800b18fe0904126823f19bd012600380a7001631fc03f804722f2474a020cce5001631fc66b8129001631fc0048cd70342001c053833f01050036672800d19be01040248ce70026017c67081e700c233ac8f58006810704547bd942a8093010400480010672335c0d08007014e002c63f808319c6033c0658ced19b610540928a290091020e020805d19b2002419c8cd70342001c0058c7f0026010c041917919b6049408a8fe50d9a05ac39c82e281070ce466b800b18fe020c36281290229020e0058c7f0d46098403f40418672335c0d08007014e002c63f80330f223ecc3718f9b0082335c0d08007014e002c63f80330026010c6769179019e336c6718f8d21763364a808cf68083335c0d0800b18fe0ce40208fa319c5012e0f094f28083001c0058c7f19ae0ce4065928d19b5003e0208fb3001e3e52020c007019e33b466b80a7001631fc02f800919c204549448efb19ce1a9c9db400d84420d1a003c00719d2020c0068493299500360038ce9001631fc0208cdf0106335c0d08ce5008600fc8ba8ce1001a1a8c7c3882a801b021c0258ced000e33a40058c7f001a010466f824d00fe5482043c00719d2020c66b81a303d101fe015841529c1012e025800719d200fc006804119be0b6c0058c7f049a226c021848700fe029417c8ce1249201fc0038ce9007e121c02180a505fe021a050c19519b501fe03f8ceb19ea001c6748487008600fc050808722ea338430c804119be076c025800d05b6002c63f824d00261bcc37a8f970e9e0a441b584ad088e10942918149016d0286006804119be0b6c44d807f19d6002c63f803319ea3664384824d2a91021e8568ce480ff01fc672800719d23bbc025800d1136010466f82db09e6486c66b407f800e33a4243804b007e00340208cdf1136010c8ba8ce1241633bca3d94ca800f001c025c08b0105001e66b80070082140a003c083009633b40058c7f001a226c0208cdf05b6093403f819119ea48242058ce7000e021c7d68ceb090a0462043c10f19ad001e0208cdf009633b40058c7f001a093416d82291f0e1a8c37e874b0106226c0238007246a0ff466d84f319ae068c678848921f9020e006804119be002c0a6404b801a010466f82db001631fc126889b081e11cc9044041801a002c63f808705ae0bf467a808319da012c67482610081012e2f18087001a020c676800b18fe33cc132841904662862020c73d19e60c040058c7f298e01040254083810e0bd467082fd19ea003444d800b18fe028467982650106337437f90070c2218643868ceb1f824fec85f8ce68107003404380a119e6002c63f8265007a004c0f08083046647a467384171431020e0f0800d001631fc132808705ea338417e8cf5014600f40098ceb0c32020c85f8ce700460efc1e28ce90c5a10441198a1681430fe404382fd19ea120417a80a3007a003444d800b18fe17842eb82330472064c675811919ce00ac1dc840b014243320c9ccf519c2002c63f841d0c3218b40508a170816339c00994f28143002c1308c7e810f00f4006800b18fe010c0508ced1f3e33ac0c98ce904c2021a0c9c0a119da00f40219030810f02846768f6d014233b4006800b18fe021c208819119ea532416f889b001631fc0198d990e125522043c0a119da00f4006889b001631fc02180a5091633d404394c4814300f402180a1014a002c63f8cf3083200341328013032633a42f78493091a33d46788ceb143208bca64836e8327002c63f800d04ca226c39e8cf50922190c67590110e921c3ca32830b19c20ab479240a1801a0c040058c7f0bc633a42ee8cf5298e0b7c02082610097226c0058c7f0096001c01580290f5e339c66e87490b8e0784387902704310106239800b18fe103c44d86a30d561d043b182b0801b338c0068cf3008202842f18cde8143002c63f8251014233b46718041007e002c63f8043032633740d28ce10352029417982f119ea339423b919283530b8402f80a119da338c020800b18fe00cc2378493232614dc67841a5834a) (q (ReplayFast.packedGroup 6 0x65c3ed4425a5fe10e46e14411871a01942ab8eb905890fee3328667178d0ae62ce85a105550ade15c82b719f10fe615081ec87ef0c7c1c1832e87eb13142638ec90456139419a43f38aa225221dec39d22210eee19087b48753132488443818c6e07e43ca871527da16e21bec58b0c9a46ec3134371808a197c88b436f8c265062006c00d0be90d9e14490e0868b3a6c1298e3c867f4b945e583d917f90c2e2a98fb88613153c9ed42fb824a06547f642ef898610cc94184ee85cf12742b18f1c8087165c022822b2392078c165804285c73cfc3ef872b0ef20df41b942e18cce44fa157c44b1b810a4614882af14410ae603182b71b4e0ae46d742d7a13e1012158c01d020d0abe50e829107ae2852153c0f715850a469478a1c851f11fc27b83fc851b354474d8e892016334a13ac0dd266d09c6a99834684cb07447a8426384620e8c1a3425fa2de246212ec0db02c502fe05f807684b713442678ec884ab18ac169849123f90216042860127ad093e01082a305520be493a42498b4a0112123c01d043109161ee92708487008c07990848453155411442398aaa262a114c0e921ed089e00f8104844b28bc1ad8b1a8447302431a8c608443147c0c84201a87e316a0f4c1af1809079e0f38da3025232920f3c131024e32620edc35d119d075e780857683ab19741a541c18cd2439a0d4c67b0695069674e8e710d163a620cdcda1082a33120c9d32d2715012e01e804a8323511c6514173898619b427783d32959053618f862f071607e4a408289255a05cc1974149898251b208dc515223504661c6863926f5045e1c6863900ca155c9be41138c760772088c4bb10f5043e144832107260e141b840d381e2457205bc51f09d5022e33d808b1705021e33c865d222e44240a9808681170d4c1ac835701162c9a050c38515c1023625b83dd0aa61362045c66b06663d140718103120a22947aa891d01161db43e3867f0c0223c2045c679122212dca3e84dc810f51a42bb40858c0216fa041c1b10aed01fe14d862a809f47241f18049804616941508045886618aa021c075012a030c79082a4808352a42aa8551186500ce0118ea70f3d00a6a06891b1865004e232846b0023030c03a400f8cce2d9a006c65b0691002e1088c5e801314a43644007885a42f2000c0090672003c66f8001000e002c7b08cdd2a6e338418c92a68017002419c800f19be335c0058c7f0082336c0928001011a001c0538ce301a20b7c16c800d19ea3384674819129d217fc2f68ceb216e4834a664009801e337c66b800b18fe010466d81250002001c05380130012338c06882df05b20b740068cf519c23394674819103ce1044a2680430d46405c66c4009801e337c00080070122002c63f8013002233940048ce12a6e0b9466e8cf503c209a42f6803280130044672800f19be002466b800b18fe010466d8125000e029c00981e7008633647fb802919ba09a416388448023001c0678ced001e337c0048cd7001631fc0208cdb024a00040468089014e0bac9518cf5008e1a8c0089232808746346d49164801f0104000801305ce0b846728ce1001e33640c7918c801f335c1a0800105c2338400380910aca33b416d8ce30012002c63f804119b60494053906f1fee3bec01580290d4e339c66e804f251210646794009801631fc9228001001631fc0048ce505d60ea467a4009800202340058c7f001e002481a404180020234003800b18fe032c67182db05ba337c6728041001e09640048cdc8083000400380cb19c60b7c67a82db19be023466b800b18fe003467480410d46544427984f70d7233c2020c00722f2002c63f80cb19c60034674840f19ae029c088400d80020b7c67a82db0bde337a000ccd7000e029c0058c7f0002022c0068041008a45e2006c07f19c6002c63f824d001a337a020c001001601fc00380d1008233ac66d804319d2335c63f808319be012435186c51f0e3bbc27995050f6d010666b800b08fa11ec020404999b6020c66f8cd7001631fc092807f000e03446718001008633a405380470092000c673927d09e6511477d87b681070004021907519d10036006800080ff00040458cd7000e029c0058c7f019e33b4022d51d2a19010e66b8007001611cc240847f19da45e4020ccf5008a33c2006c00b18fe0034671826519e6178c2ee811b19d1003600380950086033c9cf84268013001c0f082410cf602440058c7f002653cc1308ce7022e338a000c0070122002c63f80130012000466f800d0482003c1a2826104ba338c66e81e10067012c08b8ce6801f090466b8007014e02540058c7f047e3d8c66e825904be338c67980cf0196178c6768cdb19d2044c85a400d99ae002c63f812919ae00cc050803300fe1aa438786a30e82335c0cd8cd90012000466f800f001a338c0208345010633a40428cdd010e33840f380d2810f001c0539006810b001c8bc80910026012c255408399ae068c678819b19b2142429a4041800e00cc03f86a90e1e335c0cd8cd90012000466f800f001a338c053800b18fe004c0208ce12a2a33747b1826d28ca33ca020c1cf231900ce004800119be003c0068ce319ae001c053800b18fe00cc7b48003005600a47ca8ce719ba0ce4043400f800e004c02f805d19c233640f3918d22ca0ec46d44001801631fc66b8129010a) (ReplayFast.packedGroup 6 0x37fc33084ff0fae3ca216fc473032a3e747ca84f309ee03542bb8d8285b311cc08f8339007620ac6fe8f9d09ee15dc743406b88f20abc3a185a70d5e14ac156806a80730b6409b8e6f1bf234c472e819500b6101c01c42d9823e0ce484285a705b200046878d2b0956048216cc47300b60abc6fa8d75032a52f2157c4530062101c1dc84790e7e0f82057c2d904d600ec02c81e10f0a17cc057803b04d601640f087850be6175c33d887a815f09ac02b85d703c21e1433d80c929ca01648098dd1027a1e0c0578ee708ce0abc6e28407177d0b6676e8db504d600ec02c81e10f0a17cc2eb901305b20ab40168cff056636c216cc00904d6015c05394e500b2404c6e48d9d19fe04dc6ab90c31f221ad2004c26b007601640f087850be6175c19c8edd29ca404c004863f005a0ab416c87a105be34fc7498e09218a04dc6c447a19cc237dc69681370fa50b666e682df1b6902be0f0826b0f0a19eca72805910b604f2004c03b03c209ac02b80590f0a17cc2eb867b00123fac3eb8f4510ee171c08f80c9014e024c76e94e520261984755802d05b20b9416f8ddb1a3a391c6f78e4302de403405742d985b204dc19942d99cde0b6472c402d84d607843c288770cf62114792885b22150026044803b04d6015c02c81e10f0a17cc08f833901923b74a729013055a00b4004887505ba15e43d08e17026e42146b385c701aa380425581148f4309ac809805929ca015c06481e10f0a0ce415685790bae19ec76e87a1026e39dc42d889a8f430ce484285c70f4243140908d39095712ac36747a1800236143d084788af33a747088d4d026e43146c8400985be00b401d826b00ae01640f087850be621a415685d70cf60ce4064809701263b74a729013112619843eb87ef12221f743c1885b07861f6423383770af20022488c26b00ae078401d80590f0a17cc2eb867b0cc21f5c06480971dba404c09b90850b8e11b4795889b873a1f62449c2df05d634a46f98e5b218a04dc6b9402d805a0b7c135803b00b207843c285f30bae19ec76e8db710f719843f78ea70a2d00b61358059055a0224a7290131bae047c09b8da51a0e356c016926690d30ab4135805903c21e1419c8edd29ca404c434887b05ca0b7c6f78d1d1c92431409b8d6a90f721d416c8e591a4e37c409b90c51ae121d67378d331bf604dc8628d7c90d33b744348db305b236e2434cedd05ca0b7c6d7463f8c7e398c1728e448c7f0b6416f8e5088ff068c27b8efd08fd017602e863e90b719841e68782908f39fc2298d3e8fb318943ec44499d6e1f5c12e40099cc239747358e651cce37742248008906b11e43a18faf0d5e1d7c03591451a8920ae91d87ee904719943338c38900b3a9c2774039877200e23ffcd471b1a431470547ef952251aa3eecd311bf243146bd462180ba188201cc03909023ec217ec2fd047d1f6696482d08faf19843eac4d1099e008a225c21b0b2a4d02157c44b055e34042298dce8fa743146bb45f38cf6078494a85f30436167c84d47d189ca3baa3e6c07f092243aa3e5cb2907ee2ec23e4c387070625aa3e1cc690abe31423dbc5a50532189a3d8c20f066d1bae375899f0aa230423d7c4d101c11e86868806a815302a4a2a478d8ace2c4a3c3c5a30b4a16ca36bcf210dae44223c2c057012a08fa3c1c03b28ed1dbe2b6914a8ec70e0c4a247618b4610ec316475d813e024c18d475986661984272907c80bf017c16c8fb28ea7017c02d8d208e9f1314263905f21b51d1631b8635151d1cf621990bc8e770b5c2fe47398c761ae239bc66518c51cd6395877906e6195c75940e981d21efa388c4c10236145434c85b3077e13a2384c0230b4a4772171c55d05c51bf63188afe8df70a1ca3f46f9974618d45d946f78c8a42f2171c1470a960b8a37ac20300451bce78c810a8ddf02a48d440e98ece490a073c6ef290a03a40738b0e8ddf243444980ed11a11bb65d88551130d1bae2a7855713891b869a88b3488b7513c3c5866707ae127c170858902ee116a36dc54d12c91b667e7855926e51b4e5c4862f17191b4665792208d9713843b783f68d931dbc19746c7965a4d0c63a46c5a696272a360d2d707060e2c4c246bf87263f4a35dc3931e8d16ce07a802288f718d423d447f88fe16ca35cc67327351ade2a390f88d57103466046a9885e52c2352c0ad28711a8e23b88468afb0e242be469d815250a234cc51528c51a5633c906289fb124427e4693807a2012345c05b1a1119663338f8e8c83199c32c462188fe3af2309c4c925fd17ee2a693be8bdf198c8dc45cd85d23eb22d6c635168915fe334919a8afb18dc95645698a9a2bf22b2c3531655158e2a38c0e8ac32f3c2af8bda8a733bbc93e84688a6f18943158495255d07a629c81e88a5f07241da4529878211841f6452586ee024c04a8fd522ee036c6d4450985f2188486f45038cba0d320cdcda1033639ea27dc54f07ba51d227cc3090f161e343ca87c1265e475227ac5810a4a14b226ec55f22a113362af83931f71075e31b8fda82e33f9c0b89132835706ac0eb44ab8e9611e2253c54d09f5129611d81ec893b199c87b44998a96051c4ce4489897246ac43a852e89071654889447b8aa64ed2114c6670451066e0cd8e8a88e303b49ff44598b7246cc1fb444f885e0f94235443f807211cc8fb44278332)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d9c7909243109d075e43f84cd09e600fc01d81d703363c1c819833083af21fc336886110fe133427985210662180c43981bf0a9a00f401d881310060a0c2bc82130bfe206c43c838d03ad13ce43980e3037e005c0858109195e07341da8813007a00ec141827d0bfe07bc33683910cfe1efc3de87150ece3ab42798829258a0fdc1ce884289e700fc2a684db096a445428944cd90fe06fc01e803b09e604fc28b85c110160a0c2ff84cd106e0ccc1a98826899b00f41a384cd072250122e0c4f3007604ec0e681b5027e145c439887f037e00f42e08d550d3e0d1c26683910ab219b458b469f90120d4c19988068b8313cc01d813b039a06d409f8517007a0a0c13e903308160ccc2e0463f8cda12ca2e0c03d00760a0c2ff887310fe32bc2e085590c7e31941a3463f8c7e154496391af096518fe3fe83530ff5170601e803b050617fc43f803f099a144c26488010b820d4c96387fc8b8320b440f86710aba12ca279c1bf007e00f401d852102461f943f5828304fa40cc0cd440b807e00ec6438d871b02102c64541bf90fe0d8434f81bf0b8213cc28b866f10e600f401d83572402038c31f92bf0eda1f1c33f826704a632b231fd3c3107117060df869f007a00ec31f851706ae05042e0883b04c2094491283ad1c5d18fe1ab8d9f107906fe34f863f0fda14840df917b0cfa487234fc6a30d3e1fb46cf81be8d3f1a7c2d6c5150b5a4992351c63f09e61a7e79b80048c7f21cc337803d0fd6181c0df867f068e4fcc3de45c1807600f46568c970b82092c1a08cb510760eb491246058cea0e4c58b448984a238fa0dfc357037d070e2a6855d091106fe42083610fd101f60e1807d037d180e01d84fd839a13f22bcc03d00760c4c2bc45f3882a324a2f3c10309dd175e291843c89e3040c27844fb8c6a13ea2d6c1010da116ae2d591368af3083c13e44ff8a8e122227ec0fd0275133601f803d0a064492255c80f0fea20342aa9156890317fc92844798076366c64881271939114e917865f2211096612c8cac8897073c60344098faa0ff6150837e87c31e4c3ce87290e0e1c740a643b992a60e2c52b43079e6e480428a800485bf19dc26641e983d2333c7428e8c85b3157c25942918c1e17e2147c26d0bf909ae312862b05f251020f4d24d0d5633220dec3e924bd00d61c58034834725e498041a18b3607842e5412195ea04561a98b5081ab2bcc1a98b4c815f500c63b40a796221e3458e406b9d12095c148406188ee3daa02fca4b070629ca02ec6050c062fac3038a3a800300ec0f0826b00ae1e1402c80970002178c2f4805d077e1fbc202405d8cf600ec225909f213500b620494ba800309ac02b803b03c2032400087850bce00b43f7867b0fae016479486611d4e1774053901303de0ccc09b87831dce216c23385c90a560ab402e80090f860cfc7418e7b081a3a2202ec46700ba3a6474788351d0d017660f85610aba31245e28bbb0c0616b201cce891d22101c74d403588e203b4364402d80760784135878500ae00042f38edd0192177422592fb042e19ec80982d109fa11a484c40099d1e3a642068e9e800300241358057007601640f087850be6175c0538edd29ca404c05780350072017400081371a7a39847028e9300b6065423b8f93055a0acc0168e4c800300e4057826b202607843c280591dba015c01d85f30bae002408f83390192029ca72805f1a2634fc6968001032a507406a81211f2a1b343a9870f005a0ab4183405f80ba00e4057800904d6015c01d805903c21e142f985d70cf6047c19c80a729ca016c02f8d611c12035423b8f9503460684703405f80ba00e4057803504d6404c0f0878500b23b7402b867b007617cc2eb805f0012047c19c80a7032a01846c48d7f1aee11dc22980310d3e0ab4159802d1ad901860ca805b01aa1ab47ca8477108d017601c80af04d6015c01d805903c21e142f985d70672032476e94e52026397c69d8e8b1c0604dc6c390c5055a0acc0168e4a807309ac02b803b00b207843c285f32026539405380c9067219ec2eb800900be02bc01c806b023e045469a8d151a9a00041dc819509020354090805d1f2a1b3c68580610e9635041fe828f09e607a46a4411584d6015c01d805903c21e142f9901329ca029c06483390cf6175c004805f015e00e4035811f00b604546b18e1101aa12047ca81a31c1a06863eb87ef1e51045602d826b00b2047c0f087850672015c06480a71dba065408a8e691af21204a5e411580b609ac02c94e5027a047c0f087850672015c06480a7202600ec08a84810af20ab4159802d1ca504567ce84f3100a145a035c035023e04dc74e8e0b1a8e1e0c6058481032a016c3c8805d1f3a1b8c6f284f7037a3a640b5926b21620f4202fc1e10b8e1d6410d403988e602bc01a8009007609ac02b805903c21e142f9811f0672029c76e94e5202607bc01c806b05b2101c23c847f0e8e1d247d78efb0dd21c3c3af8115026e354c68b8c7d0d4606540de830700be045a08ac5ff023e0ce400080d5022a06843ed8bf285b301ac0f0826b20261e1402c94e500ae029c00480af023e0ce404b80931a6e344409b82df110220541ae8333106501ae0f0826b0f0a0164a728057014e00240578473007617cc2eb867b023e0ce404b809300b601ac16c813705be357c06a8f950346) (ReplayFast.packedGroup 6 0x20b414e447b93ae2834404847b039a03f48ae8a0a90574e1c5f44165979a12e45f686870d0a1d9c3bc912f24860f4c4158164905b2d441c984f58ef21a1c3428b95172e44bc23d84b907a62e4c5cc855d09e90a761c286870d0a20b45e18a7f225e0c4c1079141053920b64169387178920b63b3924301c61ec49c38a809057038c0c6482997362d345ee8393270e2f8a40dd35b17b908e611c881b1311209e1fd8bcd17da2d4c5f083210cea205625c8814903f180c5f5481b8aaa152c5e148178c86191405248158a8e16a2246c64323fe123485e4813a33a0aa2402c80508f22b62408c0ff2835203e52e8a4689030f4c240480d850e0112405c31906220292404c80906b20d5c44e480991aa0d844fc435586aa2d4a351c4c10fd10c56186831501490a0614086a31779201e66981291ba920161c1838914e1200e2a28f1e8e5b4d3c3964801a79a43b239dc65f0e751ff60d6942c866b0ac419a440987160e345234005800a10223fdc00510091fd600292b08fe7001496d47f1800a20aa224c00508911f5e00287d68fab00143ea47ef800a1fba3c3c0050f0d068e00281a28e2300143884709800a1c223f6c0051e911d3e002874e8deb001437a45b3800a16ca29bc0050a6d0fd600283f4884b0014212425b800a096a121c005048509d600282748fd7001456147e9800a2b3a153c005054d097e002825e8fcf00147cf4055800a0152019c00500651f9600294a48fbb0014a5147d3800a43ca3e1c00526011e860028e548f3b0014a2e479b800a4e823c8c00521351e3600292588f0b00149a94613800a184a3c1c00519611d7e00291e88eb300149274753800a33f23a5c00510bd1d260028b868e8f00146264743800a417a39fc00521fd1c3e00290368e0f001494046e9800a32da371c00522e91b460028d968d9f001483046cd800a3b6235ac0051d911abe0028eca814b00140524023800a008a356c0051d4d1aae0028ea88d4718d45df469f8c5e2fba320c4b71859180e31b8a868b6315542a6898c8b5719bc25b83210c0616a62d585a90b621902301c66f096e3f6c33f87bf0ece0eec2d78f1a8be70dc425a8bef0b1a0eea2e0cf4f15d516b696c8af08af3162c917451380e61efc8778795225e12d432983d30a7a16e4916842b03de020416a44fb81fa0622122c653048913ce2a983dd09f61934327879b24e1133623d92d289570e4471d403d807a2cda0c6c0731372063420e88168473151c11c4479870a0e0c52343778f721f3c98b87770f1e0f4c27a430787064d72174c07305a50af61a98aea850318d45f5404987c60122027c005009d06fe0df8377222d088624b8ffe837f16740224165979a0af45f64113800a1f546008022809300141f6911702be0122080c661013b00148214099800a2c22048c35315dd00fe1438112807b0d4c56c403b87c613a200dc37702c900660028caa802f08ec58a400580361fc400c809d010200fc43f803d000a0d6400b83ad068e20f200bc03b0322323c2738016800b0064002803f10fe02441d68c8f02060d7c413409190fe00f41a384cc807f006400d803b0a4202441d98190802f11e401f803b194202642038415193d001643f801b0fe200146cf8602800b001419993c3002e0242054c2e90151024600d87f0802f180c00d80170442041a00dc1bf0076006c2ff887f012221cc140880f0cde19fc3df87670202073409d80e301fe4afc406410190fe006c2ff8091037e0a04407866f0cfe1efc3b3830701c604042554307812200ec1838517027d0a06048801b003209dc14084f310c2040608080048503006400d8277012221fc2ff8873236a1efc3b3828101c613ce19b800485034afc43340918b5a218400d809100320a04205c27706610a060df8812812316b400c803b002e0244085809b876604ea048ccaf10e621fc00d85ff007e00f401d81cd0276038c04884b50a2615643ed8391068e13ca048c01b0bfe21fc2a68f78803721fc00d801900760ecc0a0401b8af200640df809d007e00ec00d93c30be6145442b809101c60cdc34f91230b820fbc04081e8812317cc28a8579278600640df809d0036024419b869f04260fbc040840a812315e419880190af20a0404d80910d46085418d46a3837e0274048803f0076006c40894b50c0212c40f44281813a00fc01e803b00360a0404082130b8252d40f445f38af2145c08083068b83215c300821310f115e600c84f3075e4892279d40710610066908801889034f5c2df41d787560ed204cc03f0076325459985f31b8d00660eb81bf007e00f401d848110fe13cc2d684c1066632bc28985590d460a0c13e8019191e15e42e040198132024400d801903a613bca1b85c707da01cca718c428d47201c1af87e48c070d6441e44f389020ccc0024481890221fa110c099012200ec00281030202074c11087f28903075c27984808b8300f401d87e528461fa22bcc35906a61f9a279cd9f107a16b41ac87f0899b0d6441b448183ae0264048803b000a040c08081d30a3e06443f841d7837e00fc01d887f099a038c0eb88730a2e12040cd8f0720660cc40024481807a00ec405884b109a0a0c3378481257d075e43f84cd01c606fc01e803b10e613cc0eb880b10960a0c13e82131b3e17fc0f7903310a220dc338867f09f61a843df884910a6)) (q (ReplayFast.packedGroup 6 0x165490a83bf256d1b26364895f0aa22c1a41dc0230fa62a423f7cbe70c0e28da138c271027512561918389077102d62a78fb50d71005e24a85f30bfe422400b8597016a19ec11a9215077e4cfa3ebc0732619125600b85f30bfe19ec11a93df242a1254a2483468fa31f44618854f17f91f462a68a8c8b970e241c183b9002a29ea05ac5f3002e17fc2ca82350d2a313c05a40df840e008a05ac5ff27a2008a025ca370a9a28aa013c9e30c6628fa00bc5f30bfe012c96e80cd0fde17cc2ff859500961724a3780170a2e172c02c8027267a0efc783812311e9009e3f785170bfe17cc02585cb00b21654a37942725ba005c33d8339004645b460587d701be15bc091883b121e379c6e98cd11d32009c05a835d1fed172e3f785f30bfe16542e485cb07ca21022e5c7ef0a2e17cc2ff85950096172c96e867b0fa11fbe02585f30bfe165496e87ee8fa3214c011474b841a0332025c04b0e9617cc2ca867b066208343eb8f4d10d23b9c3e883328e9717cc02585950e960cc2025c8671f6e17cc2ca867b10d245b4025850290d317cc2ca93f490cf17cc415c59523591fc64158a2a819b165440d40178be6005c76985ff0b2a172496e88670cf612a4258846307d20f9406680230fae3b5c43485210fde45b460582d701be1fc40c48c8d1a1a4d8444448698cf6302c09d4017802e17ca433c48709164a5200bc5950cf617fc25485c9247a0f9400b86b518160cca00bc4a9247a16542e4845d042e31c400b8861a2d64e4242fc597189d052e6a78cd11ba6052c6f3485b9a9e379c0b78e1290af0e941a34853869a0004605813e90a301dc168484f86620ccc07d86b4909b038c170484b8d6a16643a5473f8ba20f9439f4849827e539409e41bd8bfe4c941f481bd0b92166c2d941498a2a0522423c1a1252121062ca867b0bfe2104421c67b2131210699292b70476206a41ec38b01da127241dc82d1b2520e633191c0906f071c0a991ca906b13246df41eb83d618a2414c82907120e0c4ea483189864a0a416c90f06be029a415c54d0aa6287a414c9e9070a274a11bc093046d209e261866090371ab48b64815a78a1f7a15cc2f705711fc67758c8d121d1ec635684eb09d20f8c2d947358b421cd23a7c577035e150a39ac65f0b3e16cc27546e1a0fa119236dc5470a9a2eb236cca5316611b5e26190588d93155436d469f81b6059a158c2b10fe1104631c84108beb03ec0114229896e08a2006c3a3047a00341da42f18cbe17d2006c67b05e20bcc006464181f2008a2f9c05d0b6308d49ca4527896e03b436484da89f70f4c36b42818d9a0cc2090c12116a213ec01e805d050243d440f8a870666038c1538bd706b223d479b8f451796264c25b838d0aaa1272153c3330662081487a827509ea1fa4153859d01f603cc2d444f584ea4f3a090c1210a4e207c3368b51150e0d6447a8f371e8a2f2c27a89928b57132c3f445a986623c54199856181b6041a1ddc5b107762622293cb5106a60d5c57a90f5143113ee3318b4d09f601741a9835915e623cc87a83331e6e3d1440f8a8301c603cc5e3898f0aaa0e34398849d0c8212d43f48bd28a271d241bc44fb969a19b41a9835706b22bcc50a88f321ea3cdc7a2881f15062f1c4c784f58aaa0e347ed447b8e9e13aa1fdc38707264e1c2ae81470e6a1f7a171c38705c50eee2d884fa86e30e149d642bd8876189214ec5610aba159c5e8423980e6062a01ec03d17e503561c98ead0e523d1c2ac80d5284105962ae922681ab0514942403d807a0482048c35315e900f65a8803d1e6e524201ecbf302ca00f415e8b46807b00f411c816501aa2d44048828107f60e4c33691b5099a1f6c3df85590e563f3c7a08145050e14fc25a83bb0b1a0d4c5748371166102460b28b5101aa0244140c3530dc102460b28239007a2d4406a8393064219b41fd847b012103560b280d48473059401e838315e900f601e816597e60a745e584f502ca08e45cf866d17d6264c2aa8b51064201741fd85ab0b522f5c25a85130502207c34f843325061ec2289c3930f723ee439486d889f715445e244f584720fec5cf829d179601745a885ff09ea207c1ac88f5039a03f40c481451f9e1cbc344854d17cd0a765cf816504720fec5f58bcb16a219b48da84cd07261efc5df87db0e5615647e78f41028a0a1c2f9853e84730a745f982390bfe01745cf8385150e13d692e820f06260a149778f88847305945cf8beb179646d433683850d0e1a142668b5107261f6c2ac8a87177e144c5f3416597e6059411c83fb09ea13ec5cf8b51179619b4190852717be12e42d4452787262f7440d8fd717c513ee27a816507f62d443388b9f064246d41c987bf0e56508440d8bcb08f62f7a27ac165053b2e7c1c3899282cb059402e8b9f16a20e4c14e8bcd17c2209c25c8547070a2a2441587b112461f7a14ec67506420fec5e5829d17d620545ef429d870a0d64543925d11e905965f9816507f62d441ab8359053a46d43df872b09ea2e544758fcf039a03f48a944f5a36a1efc3958671173e0c841c98fcf028a11ec47781cd09f511ee3ed91b50f7e1d9c2a3926f0a4e16bc2f7429d978e2f7450a88f30a8e497440f85ee82cb0a745a98ba117c20e4c1c28a89105605943ef429d96a219c41ab867f0f7e1ef43e38ead0f1e20a427a838508f6) (q (ReplayFast.packedGroup 6 0x26ac8ab89b48e77197439d4a5587a219742fc4125824a243a05bd0f5016d0c36119830d04fd02de7aa80b6939b198477384e507d526162ac8f5c8e87168440740b781223d5c05b8f451e6e19b448e8fda816f16c47ab80910cda02dc54c867f0f7e1cac4c287430a9a2b3a4c2c01512391d0e52a8b6a816f2bac4e680b706660cc408180fb1e2a23bc3a1825d0dd60f8c28f9142816f2734575866d012219fc3df872b151a2b3c2a88985020602da4e6caeb0cda0244153867f0f7e1cac5678551286626164c289cd12f6043c4a94aeb9eae2a62574cb830aa225ea567cab718d62e0c0878bae95932e0c2a68b6a958713243f44ab3985e15444d54a99812217ba4b8c9710aaa151c4ba497196c6152c4b84a8fa7762a3a23dc10308f52a4672b90551c811b6e4338a9127760a2436d4a91951e0a245d28545174d2a3e6148c2e951b131c262809894bb0d5c52e4a8b961a0e0c5d44a83870a0e2457248af87060d7c45745cb802a172a0c6c3d303192a063439410938327041c68ab293532a641c689a88b97172c53fcae5070a295a472d0f5002922e645c838511c929ce5398985070a254a539c387071a29ea538c1cd02750cd61068334906f024c41b4a5da6ae2b5252dc791003a026252acc3b153a043c5d44a5394aa0d645294a5594060d8446f4a5386ae229a514c4bb0ace12624add0f51ead25664ad8941070a25624d9c9a922ae26ca513c38b12f528862a88a1d92f60d4c4b4491d923a26b42a88c3094330c745a14019841200624f4c15d154a1502140c2810665251e4a3835312b924b649689e787160e24495492d925a0e344e949d7835a27568a48332934f269c1c283831485269e52d8389158d1dd63ba8b070aa62bea4c7c98f16b2154c5b2499d8662081400c4999970215345b4498f8a9e15345aa42f18bee4db429e865d05e1006600c8332928f251c2a8855716b1226e44d8b650aa225c24c6c5510a9e24ca4c5cb490661262619889798666091c083496f813e0a945bf46ab94aa1aaa4adc38d070e29124a3c96f0a9e25da479c8f31aaa289a488c1550f1a0ec40c448db814608fa43fc0a308090d9e31d94608347040c8ed90db09d6131c35a409186ce068c00b812101223d5479b88088fdf2a1c1c6899281230d9c0488367002e2d42303c59526a90d9e30380170bfe21fc1b3800b28de24421b3c367002a17fc43f81a30b2a4d54303866311b63cdc7aa87ef114e288c4f1891b127a06dc70d48db802e1e9c1b380150bfe21fc0d1859526aa1bac00b92f30346005c1dc886b0cc61f3c3c7894706a6295c57f8969093e0c248e3855f0aba0f4c58c88db1645251e5368b5d12f6127c18491c70abe15741e98b7116f6236e28a914286cf0d9c43f8607002e236c7aa8a0306b2229a46dc367002e1e9e46d83530f4d236ea058ad486cf068c79b85ff10fe068c2ca9355002e2044435866307721bac3d487b90f161ca446d83671705236e33187b90e520d4c44ccb3114ae043c5724367971a29b456a897b16ba2d0c1b38309028a051c2ac928516f521fe30080171712068c43f8f3711b5225e73c8cbb1972104c661483d8a2a130401d882b8b66046a362c6c506a60d6444b480f8bea0cca362c9e706be226224ad4190fbd068e36281a3001617fca379427107a005c30394428347068c5e586c50346181c51585ff101e068c00b8b6b06a62c320d1c01710562d440d186c5092a084c1ab8a18905720ac00a81a30d8a181c00b8495042628dc4f18a03147e38d4503482b905624762aa854d138921369bc83aa905717fc36281a30646181c4158ea5247920ae30381a30d8a21344158213123724f41c689e2923329b41c6897a909b181c3628595002e17fc48c884d0426083451b893d08b60d6451188a722fa1e42426c59307a6213419b49199406203e109923c83832fbc3198a868347068c00b83b91516295c1c2801515c9068e24a86c50b2a005c0d1880f038220f45988ac9002a2c9c71a8ad8907b005c08a41c1802e07bc2ff85c907a620f457a41a3802e181c24a86c50b2a17fc0d1931f03822cc47528ad514ae24642a68b2692334c5c59186630d120b841ac872f01c6233c08781cd24262b920e0c35f06a62e3453688df039a07042a68b82838318cc98b8b7b05c2038c9098189168605140e041a38c0e07bc3628595002e17fc48c8207263e20f47528969262e246c2aa8b2322fa44dc3ea84b7163219e40d1483d923a0d4c32b8b8d14da25ec31985551079125641586c4881310244a3838912b50ee61dc849512470e344b4491b9332005c89b86571236247457f896908b62c9a48ec353006a25ea48dc6630fa20b841958a5715fe25a4a008b269233005c303891194060d4ca1348f38aaa153449c45278716149a477c09f07422d2244dc555273121de1c6838912b11b1600b812100ba180436290f511b51b1600b81210c022e2461b887718a221fc00b81210c02236c00b81210c022af47ab8c69002e0484331854d094e1f3c7a2838d0d89224e1c6936e90f7180446d4879802e1804090487790f221dc02e887b002e2e2443fc359124921ee00b8601054e00f243cc05d10ee13d61988333040a03cc3f584f490ef005c43ac1210c02005c46d487386ba2bca434c3e70e8d219e79a89a70a8e2aaa429cc0b020d1bf637e8b309083) (ReplayFast.packedGroup 6 0x2c4023820f051e3f2476e83b514b6007c0008051040a167c9ca869d0cba26dc178809f01460bfc1cf85770962455401e94af08da262a178c2f117e526de1f883c1077e11a443085f685e319744748eef209a17ac1ff846701060bc44c5cc6f1836319c60f940e91d3167c2fb931907a11a7616b85f886cb334c3778d508163011c02e836503920744a72851719a602c47368261148102c602e83ad01620de44ea8c5917690d9602e80470d3a0d9230bc2c70c2d1a7602b8093012e03242bb8517242e31ba1b2c05d008e0d9428b80410276334c73680e304c228b450d89b714790d96023805d1fbe0d9434e474184320c6c01081e5012e45ac845469d9ec2145c6698e4104a229021b2c05d023e0c8c19c867b06ca41f439286a70a2e3a246a88cd3290e1a7474d91f5090e020224ecf01150a1d02023c04706610a3e28b8140808f12741098279041e3d5c023828f036a14743cf8041162a3c042b889290246041c00f83ef0e8310140cd428f8a3a2c4a023c49d0426083c7ab879f04f209dc1208323023e0da428b80410e3e1c8c39287410e1a1a9c1478141036a074403a8571008e40241f783c10786174c58886ef1a86351c8088d3c808f011c2ed819a8ae32f644ca8a8911262fa2147c49d0a2e09e4020820f042609b40f785ff10c20504825931b0146121c2428a5b0b3e0a3c32e867b07a20f4c1d8853d131615c401e449d893a0cc20ebc0950126031c0eb449d8c1e23a402c8aa320261654a7280571dba412400085c7042a08341da809707221e44a24804108da007c1998ad301c617f43358ac515762f644ca849d17992aee6378c571836127c26e45038a063d32474c3310c1e08549c48abb11c6183c28e859515d62c5410a85c711d12c565428b13832224a255dc60f042a4e242e3851700822aec10682150b8e04fc07180f315a6066c5ec8995179a2a2424ec4b7071a1272569c5df05af427c77b82d69577145c10a84a90282074498d807525cd23a628e860f0b2a2aec09188bf921a23a445f89211c6a238255dc51d01c6041c60585df03362f644ca8bcd15762e82508c3af0691282e4ca829d10b527e63078215211a028c040484d8ebe0f0410683ee8c970bfc426458f93f2283c5088a0b15a622722b8c5710402192c6d6858f1711284e5098a0e912f32cc66a8619199507a644b81e8808f2c4469786ef008e00ac69b4b11999a32d494d8cd48d57197c32e86aa9613033c8524afd89522bce54684e909d60f8c07d8098840350fc10047438b3e1d0a575c33319f619ec60549b787b64ddc835491d893e306a325cbe71862192c63442019896159c100470b81461c2a3c9c1b10106028c1d5464ba37e192c620458fa3ae1e4c3bb891d163e163a48ecc231752393c6154571939626dc4d6891d2779124e24984050d5215c2568c5e906992aee25b8ab38aaa0e1c24e4aa3a21e4e2254dcc6b18a6453c61d4a3587b628d49744a859e024c6a19bd081066d29ce33387b30f320f6c2db8653226d29a61f491db26921feca4e8075012e030c2228f2294cb29944b1854712bd29962aa854b1609155e50f85571271298e49c854b146117863378fda83db4b7410582970bc207b24bbc9770a962dd24c0c981222603d43e94a618c1a17224e4cb572565270e59d8b3d167e13cc59c49c1959a2b442798aca8ea72acc2a6855513850916122875293670fa4a4e87fa8de312dc378418da48649bc071818c8c3752ac09041cb839636a225fc515212d0a2e25f828a85cb0f94011428ba1ba186c86c82e5051526ae525854d14a126a6809909305a9260ea4e873f8d5a51b235ad1830d6a1cfa4b9c5510aaa2412473c3e51d69174691c85d08033006419848e3866a0ccc2b08f109177260488988b981f21f4a43bcf63254e0de2432d22d0ebe310a422ca6124862992411c63329350e061c4838089f3180427c41ad870a21da00dc1ad00351e7e33188228efb13143cf47538cd22192378c54d21dd095612a86268487090c10d46598a4651ca21fc0bb087d04662ab81188c0f078c42245fb87ae1962212c4c908490c1605983048b1f18bc2fd44f58ea60cc21eac60d0c0d0db61ea858f0b6d02de05b81d906da43d47a293b314e50db60ec84f503b23cdc1b680fd071f07349af436d83b202dc79b8687012243d419883331eaa25cc0f780e30cfe1efc3b3838f0d4226ac1b6838d15090e3e34389a91366455c1c68aa286db1d9c3438685012226ac4e4838d239e2a6a0ecc5b11306267455d81d90cf2132c15ac40103ff148428741d9938243d44c1899d00420aa455d80b70122147445d877d14c6076430681fe83b3090472b8dd503b2084c0ffc8b906b229a41c28b3e83b305ac19183371c560ad40ec81ff0de20e3c1b68de92152061470a8d51024e065401786b28efb1df41c28b3b06b2238a45dc8bb070a239c1ac8b40957750cc4c14a99842642048914a638b4e2a6401e49738cde19c4531838d12e5260e4e080b721ea29ca4a8c951071a0e144c1495194f20e1c4a849c1a1ea00544e049c995760e344e449c1812202dc9d982a70cda19fc3e3878f0f7e1e5487a85a906660cc478a88ef04ba2a3406d8099040a07bc7aa86850242147c274870f07a60f8c87685bf0ab227041848c14959f19b43504a998d0e26d69c7864f237d164e30685929357)))) (q (q (ReplayFast.packedGroup 6 0x33c78388f4804b145c147819104b201746698e15004a0ed4736839113ae09846f488a51142227c095914e804b37540ca8fdf1aa200944bc82ad0d6605bc0bb8de90ac236522e2c09d0c4d0cd60f4803c84b30cd428b860f042a0834023859d076609642e286270bbf0acc15145c58bba176409388530246229a12cc3350a2e183c2e38215041a011c1d985ff0f2204fc07180890a323afc12781270952265c12c4519a08207741e685d2866b011c14785190c1e16742e38aeb042a0cd428e8047076a06447938f630a0641040938eef0336227228cc28f008e461c28e860f0b3a27e42e3904103ba2bac77785d90336214c646851888333a247418419197909660cd8364849b09649118ca7049a387212cce2f04b2386228cc89d11ee0d5c46a4449921e3c1c42d888886d34ad42f5909e86070c0c1a08fe91ba10cf619e8cac86cb283c506900514350cf671b84151c790c0e128905506c61c9435386ef1a3e105469140ab81563dfa093c1270496094465a4127995a098471740b7816e0d0419e8dba816f45647194075995a38e42078e3c808f011c03a8303016e147434e81268607011c1b2807506620c0c63b436580ea02dc13c8330816f0cc403a80471dba53941da83910666038c54d407580ea011c2e285190bbd01d619880470a2e11242e28213041e256c0578075016e02bc39340b7841e047c12083231e2a05048f783650d4e1c9405b83688e4f1e7c3a98951007a17bc3e78c55187a129c6364075841e047c120832306720d8c39286a706ca099403a45c58662112410982f1041e3d5c0f785ff008e1d4c6398c55187a28d45f844498b8a112419b45c5808e112428b85c50bbf177c34ec09118ed177e40389268b8b011c30782150892145c2e18aeb0e1a238c2e28123124d171630785c315d6171c0838853003e177c24e819b13f216a628183b488930cc428b80470d3a112409f80f30b8a08344ea85a90e1b285c5a7835717e116a62ca8f0705ae17c42f585c9077e3bdc8454449866603cc07180470d3a145c2d4867b0d4a08342ca89d51e9a0b5c25a84491e0e3c544c88bc903822acc5ce46a58a560d3234ec517027e145c2d4860f0282171c10685ff008e1d4c07180890e1a066c5ea8bc9200a2fc22d4c3310a2e011c10a85a88b8b145c02385a9815e183c058814088ff12841f742ed870e28a2154c2150c1d02260798ad2808f011c04880890a3a0bb423f8127866e0904191800104f2081410786bd1c2a37542d482a9024e099a23fc08900b20bb602380b705d90eee1f584a906870efc78342ed81120cdc044847f066a011c34e82150e4e17143f7866d0a3a02441768e5710c20eec35242eda54e0a947898e411baa0bb41598e7506863b0a430c8611e0e3bbc74b8619077e4ad47504861a7f6218474b86191d411fbe0448aea8e4f011c23f87270112024428e869d10123a246698eaf082a3a6c25491831d991c9e0448333020e03747a64493866615849c0412599a63a2475784151d3612a47a98a851d9a124c70a86a91baa049474f447f808e02245298cfb003e0fbc044869d008e147404888071baa0ce41998cfb272a2bac06e853526263a44757839108fe1f6a34ec04701120bc454c869c8d4b02440e089b68d3b011c17880890b2a2bac52942b3812a0aca281c70b1ea63d9425842b3813e074a044c04701120acc1988303823e02441918edd0002145c7208e6d04960c0c107850313160ed2281ce411e261c9c54843038002390476e8e6d0496539402b8093012e03242bb9217146d0ace198804705e2022404880010b8e09e482482152026140c236866d132e21ac7ed891906ae246a044c331023e011c04883230606084c10a85170fde05040e481d100ea334c04482b31cea0ecc736826106ca1a743538e410e4a0cf41b142b39aa20eb47898f631cda395c60b86a51ff20d92044c047012208540e880751aa2047c0d483ad1e2639b472b82b30111275635a84a88fdf145c181820d042a011c04885c7051e074403a870d08da265c435866d1fb61fbc2ef909f0f211fbe10a819b0fdd26de3f78fda8e1b074403a84a925ce4c6a181c04701220bc414780b70163145c669811f06460ecc736826106063754295928701610c0e73680b304c2072408f8323055a022434e8e4105b60c0c386872306c61c9e1a08dd48d3b3d8c953887713aa3164503434581660b6c181870d1f823f149d7408981660984191833906c61c8c3938dd50e1a3e84044830285e302dc3074047808e0cc2133cdd5016339041a08a90808f011c058851d05e251bc10988e300b2356449481910246201c083801f04cd0bce05182f32115099e28e8f01150a290420282671e0e32cc544828917410bc605882f100b23e2435e8edd0002083c2d4809501260ed49ca83aa85e302c4494851d008e0644a238123020e007c1f7880700ba083c4ad879f0a3a010424e8570816302c41068213008e145c1788057000203243c8918317e631bc5208c1b093e0d12178c51701620834109804702820ecc5208c170b2a145c1d885c9035208fc051879126360efc7838bf2816302c410793890f3e011c02082f1036a15c434e898b82660cca34ec1d10392145c52d859f050608cc05283ff1d5e3c1c1e083c3209614f460f93608b3f0c4413480a507fe17dc08e8f0685e3) (ReplayFast.packedGroup 6 0x84c5799415004a01ec54681d30482174c01b90ed03562c4a01bc075004a15bc05480370d3e25bc0b140378ade01d402d8037025237420f4c013020e011c54684e883a7081410982411e6e0c8c18c831104d209dc1529395151a203c0e981e9077e094e78383b30322092a0f4c0af11d23bbc1b483ff112e0294477803d082e1062023c013020e00940f48047053a0c8c02e860f0a564a1c60b81d2808f041c01281e904a6083402342538026450c79b832300ba183c10c852b250e069c60b8021093a064413341e9804a004c3a181e904a60a7610683e7101d094e30782190a560084179874083d3004c01287431fbe041c8a1829d04a62c242e481e8853b041c00980251fbe0ccc1298f3722862c240f4820d0b4e03ec157939515a6066c38682590ade0a74244858e855f1d2c7b041e980ba183c10c852b034e07a4010887f0e81094e8a184e9098a4d22114c4e7214d0096012833083a7201c13341a7853a067e2b78e9e824b041c2744025804a04920ccc49f11fd00961048215002643d4083860f00ba00941998209042a3cdc0ca8be507da19ec1df8f07100e092a0cac3e30be9009601284a8824b08240234107802602b679b851e808f004c79b851f0f4100961f1880e80270cc40098025008e3b740008279041e02b47c486bd012a024c1da81070b3a2bac8aa83ab0a120ccc2b0837e820f004c0568f89004a3b7435e823704f214741da80c9008e083c10982051f92167457590bd0c5645941998541020e428c0048121141502b60098025041e3f24102821304f2000476e8241008e145c092819509520fc40568eef14b60edc21d829d0ade3a647438e9f1d1e11cc19f8608815b01440568a5a832b01440ca84690862296a0cac4b1091649d452d41259dba145c13c8051041e0814109800114b6049425483f1015a3bbc21d856f001102b62ce8a5507fe02b42978536815b1d2405641258b3a10c493a86f70c56205c15183a10a5d02a66628c9719aa334466584f706821732044c089025237246eb80a91a0902260948daa8027022419b8089004a011c2ce8aeb1532083c09280130242207c47b899517b22f34544838d045104961f7801f19f5004e0ca8025041e022428e8a99008e1674092819b1dde004c0cf82830be206644298122833f176c85e419984da4a6420c4195804a083c044851d008e167454c8a8509520644448833310a6041c32e801f01b60fbc88b801308be15bc0cc41258112049419b41779dde4ad43164125811200940bb827704d23f7c102821306220c4c18c8047033e0eb428e832303a6065478081a706f600f47838405003e0efc083833d024604920cfc025008e02240bb83110632084c28e8191049606540cf424b824223da0cfc51d04ee16747838eef06d218920ccc90f10b5049620c8fef024a0c0c2098ccc832b3d4c08e87e7217905de012814b84d24e52044c089066104ae115875f208102260128047011204ac141828f03a2072452d8817046642f421b80a482570224012821304d2145c14781c9075a4ca405b8a5b025604845a9412b8632167a058ceef0c5502ae256886d0f76122c2fb4089804a083c1028213008e09b43cf851701560a3c0da81d1039204fc044939514b6205c93a83f1132e066c090881f0ae102b6793862a8157009428b804709523d4c0a081d114b6205c93a4037806e0a746e98e3f0682052a01bc075006e016c64d8cc5190232d464b8cd1015a0b6c310405b881e378c6e48e8f1cc2067c7b740379cce33346e88e8b1bca3a6416d8d2f0c4100960128059004a011c0958331023e404ca728edd0002015c1da8095012e032411b8517072200dc02e908928de08343c8801f07820efc058811320fe181c071800914260a741298e3e8013080400440379d3e485c6a88e6d1d36390470a819908ea016c16d8037015504ae3078331008e06742d385ff004a047c80994e51dba000402b9049041a171c3c88093046e11b428b8997003e04f408980e304ba04ac1b2829d17ea39aa095c12b02ee092c0ca82db055e101c6f190771b910abe6f090771b89092e7338dd11bca0b6c83b417782ee092c0cacd311cba0abc73041778496399a095ce391c6e101c71e40b18b8a4a1c04e86b520d90096198802502ee02c4199810701b62302058c1770256009402381d103920ccc0798135013a02c410a9089019621340ca910b053e190c05240b1825602c40bbc28f004a147424988770666038c083819101b60dec1c8817684b332f46668cc5055e32020ceceef0bb6442a095c0250666038c0958493020e21dc06d837b07620e4428e819102ef0ebc09388a1113e453c452412b8c1e170c1068025008e1e4428c829f051e07440e480a50c8610dc312402584b2009428b8047025605dca37820d0b2e032c2ef8195a112165c82081dd1dde44ec42694b9092210cc22e8ee91e0e0ccc1d880db033a1a2c14e8e731cd63a3c74c843f1d3d032e065936882ef096409580250a2e01746698807114e09841288e6d1c820eb47b0931315d504ae12c8517008e04fc079812b28de0834844884d2082442c0b7c2f9054504ae012825901630174058402584b2011c28b828f03220094a37820d0b2e422409583b513ae3c9c82081dd1dde44eca5c8491008a11740418448825709640238597230e421c820831b1dde)) (q (ReplayFast.packedGroup 6 0x78414841998ce249ea0cac00901f60cc4102833301e719e413a87e901e607fa012c009004a0cc4199819503b219f484f819903bf2b4442941d9898214d49ca4195801200941998331262a06540ccd29101e60784011419583a6052e3a191dc8113148428383cb0f21009604480250952002415381950802052c2058331042608141f8803d0f2206620cac08900120a9c01284a901f6102c7aa83f10669052e3a18d5c81130ccc00480890b2a0cc410680b08113002433c80fb004a0c0430783311ec21a5409880f3029606541408088832b002425481250fd6141a0a5c60f0d561fb2098c521032900ae01588a7199e04c4707402583b203ec19980090662084c10282750fd203cc290814b0049076619980fb095200240ec80f3066219e43f587e901621abc0f0860f182e17e4009850102490766004867901f614840ca859510a503ee19980fb0d4600220e9c5210561069e770850a8347118c7a98d24833f0d0c1f74187830e06662908098832b183c01241878982179a044c01302422fb44ca8bc11512199404441818146025c18d414b8cf23c2428741259e0e419c04c41078b3a02c2062c20d01671654058402589520fc401240b1a37a16ac01140ad8b3a3572055c62f147500ae51b849f1445009604c80248027048450d4009815600240158013015a063c09e9046815b073435e40098056004c07e80f70266016476890471f120c641da818b0b62004c0158f89133a008404a80930662083c8b2821304f208dc05583ab004a05644728009013a02c2015c02b015702b428b402b802600ac05980ab07ca13d2055c013015600aca1983ef003e0f0c12f40ab8156041c09140ab8056004ca1983ef07820efc1e1814b0156092c0628f06820f00ac009943307de0f041df83c3015606440c08543020e230401e41078ade08049b040c59ea641cc9b0853d121d02ce055802b002602cc0d18f19223a097c009802b0166068c055833102960eec109803681670fc483281030d5a13aa055c02b1d8e02ac009814b0056183c2d88af3133a0cc410780b3018a0f0c2e99274818b0bc400a88bf124d02ce3078013005602ac2d88af3133a0f0c1e0833104da511c0c881230302061c07185430ba649d417883b108d202dc24d8b7d16da3b945c240ab802600ac763860f08f60fc2015c02b015616542e440ab8026052c01580ab01660cc4199820d01ee2b4c0cd867b06960ec40c888f4816700ac00984f50b32173c109801f004202ac09280368157004ca098013095200ac0ca8f5301560cc41998f55042a03dc27a89f904be03149ca823d04b6075400a856f07623f540c886d1121e11bc7358cd11d1e3a1c05990b6815700ac00984a91ea6443c19884f5042627e406280150a0602ac1da846b030e0cca015c1070026066404c816b004a0ccc0cf846d030a061c2f98cd31d1237a470a802b02623f0a0cfc1070332026401285b1002613c40838199013200945f9801719a62edc19980e3066205ac1b280a904c20d8473682cd051906660099413002613c408381951d5e12a424d8199066617cc0b58cd31d123754015943d100e385447b88eb11e223b40c386f123690666090824b17b22fa45a98bcd096e15342af8530832b12a4777848708d605de03784b0829703f4a414107820e183c00985b1133a007c0108025024b2b4c0cd41078c1e004c2d8899d09e2126c2548f53066209b410780c5002a0bc428180b716da2e145c58b73007a0f6c5a540c5886249d4235806f102d02ae7a984a9003e10bc89e842902d2477a04cc4190132104c20a8cd28133333420b8e9a811307d4208405b85fe17da012c12117e5004e0098f37004a0164546851f09d603ec02d80210131016e0098f37004a3e24049805906320314546851f09d603ec57984e9012e0ed404180c9012a203c8f583bf07ce43b412e805b07560cc487a837f03de09e414380090295016e0098f37004a0164546851f0dd213aa012c33100b6041c0098089040a04940558283004a2a3436a90bc829704845448bed178226543328116825338c431541258782203a055c05b06320c441348205042602240838013024a203c1df83e31e6e02ac19984e704a504960a5805a820f0cc4044805b00260094102880f07822a342e990bc811f066448f408980b6004c546812480b70cc4012801300b60224047829d0452182c02e8247094208649438249013a18ac0bb81a70ae6492a047c05b0112009408383328113016c00980252112017479b80ad2286201c487819e80b7023c0098f3700b60094154860f0b3a0fd4106819d101e0f44218807b00ea183c0ce83f50b4e167428f84a90336096447a81910ba6032c093808880eb4a9c2ee81dc80b70094009833300b601d408380a907ce213a083c01309ce03ec10a820900ba06543af84a907da334c04e83bf03be01fc41881a680eb004c012805b211201d4054c52b272901d601280130412167440d405b8c1e0fd47a64047886a029201bc8091436202447b880906a90096198802500263cdc0838047042608140ec8afd1eae074c0f48037296e2bcc40789a1077e3c1c02d4037804a011c1098f5700263cdc0ec810704da4e5457989a1006e016e1258bed132a2f645448be9288e199444940378666004c79b8107008e076457e81e9040a09b440783bf0782) (q (ReplayFast.packedGroup 6 0x11d607f8f39007229c203ac22b16f201d423a446788ce0f9c244829709270b3c1d7837889131d1c01184e7122111fe3df847b8ece117a23ac3e70e8e008c2738155234911ce0ac890b000a0e448f0910088df0f4c2c940758b2e317c03a44678b9e22e49dc4463906a4bbc04c84250f360a54167445f9e5e2c320ccca7f033111765838afb15e20f5c92a445387264e1a050c0a114a1112652b863915fd10fe4fe8acc877f24cc49883d7077d10f6004841594ba105221bca4f071a258a21ac38b070625b2214c38b0712250a183c30715b10fd600483f5085210d41ae8ad4886b0fd4501842980120d4c1ab89f688334bf44ff89f2882f0d5c565441594060d4c4fb43f580160fd2207cb0d24862c8a0cccb0d164e066456a43f987f22592206c40d07160e244a4440d94960e344af440b88160e2c1c48882881722ac1c6888488030fe44a7838912c90fe61c683f887eb0fd4435800906ca1bac1ffc3b90bdd0fe61c58a5087eb183487443d1a33a50d47f783b487970a6c12a43c18cf21f0a1dfc93724de24d21ddc5db0a22442a036c06d102e08a203ad0e900ea0fe21b4c6350c6e297a1b2c5ff21d202421aac1dd22160a8c05191fa869b2adc2a68a9c8687277c2a689d8815702ac51f43418a2a13b219ec59d292d0cde21680a4866b276c8ab89d8853b0a7451d4303975e2e8c5d984f317510bce49d8939126a13cc49942f1944a49ec51842dba54e51fa160c41d20810af6536863916b90ad633187311fb61da4327866f0ce2136c5b042b1833a183a157c92b0aa2277a154c98d0aad0a9e32f8624854b18d45ae4223844621c214ec63514450a468948a68851b278c31c8a22850b151449b42818bfe4224048424984922b1213cc9cf0aa231b213bcc770c5e31d2136c9d10aa231ba133c9550aa22ae212eca9f14e62afa12cc15b0f5d094e332905284a3306c61f8bf30bf631ba044c0891835093e20f8648830f061c011424b887a18aa124c6391835091e63486351821023e04788f484870e447af41878faa061a079c09d01e6008a114c09d057a008a10cc2ff05ee189a109c58b0295083e31b8a6c841b2ecc31b8a7a841322dc2a88882840b18d434441ff8ab218ec22941e9902e18920f2c02b1589078631b8ab683bf19e456191ec8253167437b8128815f02bc2df41d98faa14fa0ebc39127c5074e0ac84cf0876150a0d3c16f18e9067e3d982e1226e1e648e641958b4603ce12780f280734cec09c818e805b00e40168e83081a39ea0c3c43b07a105be31a8c1a815f4604057414b8c5605bc31241338a9a222a098c8ff0c6a2492081c3db1bf903f6332936681f7177431340f7902e17da079c4310c5503162c3853e8153020c1da4099887242ca044c3dd187d011e41a80470c25019e1d9818a807b1d1455e8639182900de1d0837a8027004c45e402b8c6e31d200ccac518ee2ed46378b911c6a30fa009c63712490026009800900320cc433e800106990066009802b0032016480981cd01fa063a00cc0130012267400c8051186a3b6c00086948033004c00486bd1f120254049831900320ed2015c013001200ac7aa80590662083401e402b8026002401590f500b200dc104803da6421e4201bd0131fc20b52015c01300120cc4015805729ca024c0f281d680570ccc004867900260cc4004820504ea00ac09b8791213e143a015c0130662002476e8133076a3e2404a809300330a9c1d54013805600240098037262a006201bc01300560ccc07b80090662212c01580090cfa0cc406286a4805700dc8878037055a004c0b580090032007c0158f4528660cc487a80890a4204c402e887719a6390403982511aa2201c033402b802613f401e8013006e006487a80990c1e01740158013038e073c01b8021003e02a48e188650f3a12c493a80a3055502a6a1981308057004c1da85a90032008400f945710ca305c0154099806e43d400983b3013202a4098833100e608243ac40a9801243d430780211fba1a5204cc1031fb2436a01bc333002600dc27a80090d5e50cc07e8679056900de01b80131e8a0ccc08180990a424fc40048013066603dc044833103221fa419184cb04ea1b3c0f081e300ba049c133409980260ccc0818f45006e00240548521007a02642d4931b2096121c0d34099833e0262054c013066603dc00480898152183a01bc3310112004c0048f45018a11fc0ca860f030e00da062c013066603dc00480a98b562672044d4330025009636d82c110cd004e0098331004a085410490f500120ccc04493150cfa090c0ef81d28113004c0a58008804b004c1988009018a0cc42d880a880270ccc00480f30802100c01280fb03b20cc4062860f00ba40240098f5309624c6c04a83b507563d8c60b81e504121b340448807114d079633c8219048e3bc478b8ac31d55004e0ec860f03ca082413a80890a6a0264093801283cb183c2958219182e07940098507013107660ec8205016217542f4828283b30a142f1827c8197026c290402581e603ec01280090cf2100c04081e906623f7c065821520fa11b2065cfdf0806020433c81d9048e262423f87eb0fd2119c28384c91e16032c0a041e981e6002433c80fb1eaa0a9c01e833120fa081413b808901310766357863c832b060404040f3801219e407d819506620ccc079820d03ca) (ReplayFast.packedGroup 6 0x4c6098800900da05fc1238b2c82ff0d54189806d026230340bf85ef236a46843de933924e64a2c15883bb846a09f21aac66d00da04c4606803d1fb504c60988355099602421aac13106aa0e2c4e2899f071646d43e3878f0f8a1d343df87570f2a0aa44c9435580122bfc8da87bf0262002426583548447002457f41318262180400b806d024106b60fc8f7682631bac8da87bf0e5606b40bf806d0cc617bc31a803d2342267c1899273059e1be4143829906be43841dd8131028a051c6e5822309861c44062430386be23f20d6c00912ba002420485ee82ff01b40d6817f048a005c004835310f62d32122c009165905fe0d6806d048a05fc123c38b139505fe12281ad132e01b42f7803d2342091c99c831324e6018c1678303050e46d43df87c70dbe1cac3b3878f1e860e441da81b50b1211445fc817f1335114622889cb08e230da122c1ad001201b459641ad80da21e4276800900da13c418981ad071646d44cf87bf048a26b20d6c06d001213c40d6806d234218d41239273236a2ff44cf8ba30f7e03b438a8767266216d41fb44f1932e00f41ff44ed80124d4400482b28997002426544eb88122cb226ec8170c4d132e1dc8cbf0d81105e20b89ec895b29341c68960894b00243d344a1a5a21b141b092d486d318dc31a8b2106d10936343824c814329dc050449d9e764fa210ac2150f0500ee262803a8933151c3b9445b8aa6116a23fc00920b1119e1c3849888c7111c32c44558b960ee2229c5550a4d106e33984dc8037149400d42b385662bfa204c63515fd10161c58383125d09162a986350f2a09121f5caa50aed0efe4cf887117450eee34282a51e821be21aac79516622c9457a434987224392159cb2709e62c32158cead0d0a091c37c8b8901aa2e242298c60855318d42a78309093e0f64592855d0abe1154810841a84ab20dc0ac80c4800b0014062424587ba0912126c40d239e10220ebc4c303274f9c0664181898645b2070c15501e23ac407040eb8c76509204dca4b1e36293203ac361118501b604d819300da01d4126818106260c5c2e8805707ce4c2c07582c903ae00743a38fab0a3d075e3e984a50045060604d824d032601b403a81d70cf606020ebd1610eba005403392e11e99060630682350b260954420409b832601b403a8181062e01dc04d80eb85a6165433d81d72592284204dc1810b2a173c0c9831700ee002c02b82ad00ea0ce400486f3013614841d980ea851b302c08542558cf6183411a93df062248540eec4030c8d064e03680750b2a07740c982cf0b9e210c23392c92729064e03a806d03ba093400a8192849b48dc03a8595049902fe05f87f0849b19ec80083ea83bb01d42ca806d03020b3c16a85cf00ee210c1f381d7259219ec04b916b0bfa357420241d7852e206a0c9c5950326129406641ad932e17ba0d2c959035a0e2c3b141939ee24fda0c0c07500da4fe4004836510d6058637580ca827f25741ae82a88257130428a867d0a1900e609b8038824f0d7c4f540d1873a3cb2065c6c10bdd01b603a90e900da317c2cb91dd0562206c9e9863b22da08ec1b2824328b101b662f806c817f0d743ba40bb9d7e5162036c22b0b2e43a403a800920ba3c6405d89a9017e032c036825505920ecc1dd8f1920ba034428b8521027609d43af8c27221651a494e85dd068d034678c81410212063a036c4630766145c0a081091466063c0a9806c81974bbc11582d52276442c40b81c7198d02fe03a90e9001202ec11589a91e320f4c2cb83650de6527c05f831700ee0b4c065816707664be46868143271646d43df847f0ece0d741df40cb862e01dc37982ad01a2032c2548339027e03ac7678123068e023c2ee81a481d712a4641808f0ffe3742068c3a50dc6205c21c8624817f08ac1b282d5017e44ec1da81d7221502ee1158f1920ba165c87480750cf602ec8438181063603441aa91fb073a0d242ee910a81a311d47f791eb0c5502ee03a8009017619ec11583d30b2e0d9406880e506aa0e743308ae3096a064a068c07521d202ec1158f1920ba165c23a80eb01a21482075c0bb00ea43a42cb800908ea20dc1158f1920ba0d940758059093a073c40b81dd1d7e09343f8828d105217ba075d0e90b2e11d4068c12b15c502ee1158f1920ba165c874807500120d94379807b0cf612a406884750176421c18d83af1fde024c0ee81610c761774a2c89850a7d034678c859706aa4e043308eb702c502ee2cb80bb220a145a05dd0e90b2e11d430884a100b2034415982a303ba34642ee80eb024e35ec6c68d691ade02ec37f40d1998e0ed40688f27102e0772250d0e90b2e11d424e81d100ae04fa24ec3b502573c9c09544758cf60e749c083490cc2177429d862487eb11241ae828c83b7076c45343558b2e41741aa86430c8a47ec151862a80eb01d4004800b082901d61fa800906ca01d424e84a1002a269c2c8847489430fd403a8015001212744d3898f0b220d942f7449d87ea01d400483650ce219fc3df872b06a6005444c447393e627bc414927a80eb127400483f508e601d44d382bd06ca11d656a835f0bde2724261847511b2153c46b447386ca002424e82bd131e19b423989a70bdd11ce1b2800907ea127415e898f15aa19fc3df87bd0ece3ab42f7847306520e24422449d80120d4c1ab8c5f13ed))))) (q (q (q (ReplayFast.packedGroup 6 0x19b4a5685cb1fb62cc41a98998804b1e9c027802500aa04740c7818900de05540ccc151013a0b8a08ec055009e0094078809d085218ec1218171076a10c408e8464810f10b4245846480ab013c01285a7010e06240cc83b5041e055c04e8054841f169c027802503be021c0c48199076a051429391b50f7e04843b38779041e3d4c232841d0a4a0d4c27a420f8622202c8bb842d08ca122c31441998ffa43541d582ff28fd021e02780250b4e038c078809d041e0ed40cc8055810e0152107c025009e03c404e8f6704320a94071819883bf143c1a9820e833346d4016c7bf0ece147420740258f4e013c0168189031e01bc03180150b4e3d5c293935f004a0ed438587fd096211940cc815703bd06669a28168804b46d43df8703002a0c042e585ef02a60092016c7a701c6013c00a802d03320ed41c8870b1ece12c42368465030a1f6c2ac914b23224aec01080b083bf077c2324199809e00542d38f570a4e06640a9c83523c6202a016c5a70242013c07180151eae149c33685170cfe1efc3b38153076a1c2c7b387930c960504258846d08ca0614777802d04e61cec29f851d09e9054e28b85a7023e038c02780151eae149c12091070b96066415a852f02a6050413d826f1baa395c72090511bd114be0a0915b10163b7413d826f016e447c70a8e9f1c5615ec5334527883210fc336852724f50666336867f0f7e169c7ab804f002a14740cc452790520d5c4d3451d8ece0d4c1c088448a3305142d3858b0b6e1a141068fcf041d144e0c492e109dd141e18983b489f343548e14429a4ea189c150802285c7205c17143498c86191440b86d100de0d249618168869301bc1f791c8866f10b43a442e38c4e18944318336844310cc91792b902b227a411042a5a45e0a9440b4087886648bc24b808701021b8202ac433245e4424152865d00aa1b82126c24d15c10a9621981530a81093656e81c315bd08660d88219075508a6010821a84471edc114417f854a19942d3898f13860e0c3d441718a321e3206acae105522b6a027c04f019718042d38120809f002406a822306a62cc402793dd02fe032c33691b50bde52b43df87c707a61de43c787a7164e25a459184bf02e22c62111c04f09f2141c0bfc0d50b4e18bc59883530da50356004804f01aa05fc1a993dd236a17bc3de8ead06920ee20bfc0d506a6013c31b8a5706921f843e091b481ab088c027866502fe13e406a417f844605fc214820e82ff46d43e3878f009e2e0c107841516f625ec5a1913506264b3c17140d58bde0354214817e8197149c02789a50196088c00491b5085209341a9850f0bde10dc2008a81081910a614d91690a260de4216839127c618a2126c6650851032e0278009236a032c3de8ead0a5e0d4c1a44135828e158a065d1b50f7e013c33681a501960d4c532850f1fb5032e0d2820f12e24e8a027c009082a093400485a70446032c024804f06a62cc40b992c10cda19948da94ad0f7e1ef41e987a712d22c9c4118ead228612fc27e813516320c4ca188fd2809f088c065824d0b4e012428e86870a6901262619109222e01240af8edf0186013a21fc43f06a6523a126c24d0a4f149c1a98009166219b42d3861b1619149e44d851d8b4e1b4c00485078cda141c7ed424d8446032c004852706a61b2428e85090cda46d47ed824d0f7d149e11180cb0a12199444d8429841e0356004866d236a3f6c3df84290802255ca4d8a428197169c004853106a6149c960853701961a1c06a453780121b240654527844614c41a980090a4e2b92298c00902fe14c429ac5a70da619b45748fda8a63088c219852f21da15647ae863b217914be004817f0a5e2b544bd84f716d603b48da87bf0e2a1d9c19785b508e114be44d85ee81ab19b48da8fdb01aa1ef2295d22b09ae0e02293c39303ff3d7c0ff87da8a4b2dec86b8b6a8a3b18dc2848a568a330a841bc409b948e292c1ed809a8093130c0248f208a231edc41e42ef83de32fa109c4c308660bbca5783d3003a084c2db450f8c6e295a27ec4fd07721ea2286c6870d0a2bbc8e78b048a17518407591c48a1310cc03f90e50cbe06fa21bc437071610dc1c4894c886b0a6c87287cd22d21d220bfc43502fd141e5138ad489f325dc2a884f8850b298c2a882848a07140c2a2854b1389140e62d85511379140628085450a96253a280caab0aa2253227ecab70aa2254a1a4c96916462c9c1fd938706922b9227cc54512e905b64d2896916462c3459392430aba158c0b6858289eb2c8c27a8b0c81ab2b9406a93dc8447169c11144f587b649ba111c22309ea0d4c5ae43e187c248fa111c4f5044513de18f8a1889eb048409881ef0cda18d41ec808489e31074143862a89db08b4948443d81da03a607491b4848f16748b6413180da04c41238331087a13ac4fa838b127513ae1ae8b2c848f04c421e8331048e13ac1ae8afe89d727b41c58932848f091c19884eb06ba13b4278839d22222c642af84f915e913c621e83310d810e1e4af838715b913b61ae8331164d13ae21e813109d60e2c49e44eb866227da265c35d1189114657d835d143d10f6098806d048e0cc414e813f082f005c2f74409946e0d745934355946e0d74978429d89d60d7414e42b1882e0d741a989fa848f04c421e417f958e0e1c4ab41318262005c036800910e9) (ReplayFast.packedGroup 6 0x1ae42598f1d05d6128a019c00d039a19b407f8f3b002e46d43df87bd0f2a3ab401980791022086c00e80e10ff609c41e983911e4e52b42db87db06fa2a8455a4079839a00cc00b91b50f7e03fc79d88110436131c13881cb0722029c3ed4033839a03fc0c492eb1e76169c89681c52262055c29490ed046e15dc8348079092e4f4c019421b81fe07340c48033045a215c9bf8168840718dc5b741cb8f2a0e049e4922a835b18dc1c481ac8333130488b819902ae1c220b0c795070248ac07183d324b6446a085c7950ece136427086532451035e06b813f1079035e2608f3b0cfa11fc09840ab829e0052035cfd307220d1a026c67f0f7e1e54a56922b166100be2d383d3295a2cc40cc83ee801b002400685b103b50036026802f0156035c88883af077a0734006867b1b964bbc16780a5091a4b24948402f81ae080c02680ab039a05ac08f82ad002e042c035851702c201cc01741618a2e09fa017ce151c5635441d7802f261e39d2035c2030b4e005c02680ab01ae042c5719141073a145c1f8822300d639b2085c1cd01fe072c96540d78406169c06b813f0435035e10185a704524aa433d804d04361fac98840ab8406013406b80ab222204c40b0831704f60e441d283ad0f36100c9658017280a4bdc0854161877a19ec6e582d5059e01c49488693091a4b22055c2030b4e035c13d826f002e07bc954810b02c20c5c1638edd22be04ec05581c9102e51fa0b0c2030b4e013406b827b2552042c0b0822907de07bc1378dcb04860744888867b002e0e741d182a50155090e064813a8157169c0558f7704860c1c4b389b5070d05860f7826f002e169c14e8264827f08ec94840d78406013400b80d7027e04c428b81611c5619ec08f82ad1b960b541678e6d00e2404c12b8cd3068a0c1472082dd04761a4c73a848d01a104fe10180d70b4e4aa408585171091035e026813f0262035c0b0c3af0351035e33d8dcb05aa0b3c038834b0cf60e741d186e30572123406b92c9160504fe33d8203009a169c9548229027e058412582c7059a457c11083af076615bc0b381b30f3612349a4827389c61c1a125c5a7040604fc33d8dcb0696092c1589168849701342d38203255207bc33d801707460aac11080a5091a02ac2818f7682c319ec139413f8b4e080c114867b009a005c09f82c722be058426193e7043505860b0859d091a092a09fc203027e169c14e81ef002e3ddc15981d105560ed2159c5a710a20ac60f1821a85570e7436042a5891a029212fc1cd25d603fc809813a8193404c02b80c908d9090e1ae84048407013400b82410626372c101867b046a4ecca2894b7068e07bc02883a304be4a441568517048639041558e57159e1eb212fc313009a52dc11a834707220144a2881ef0cf6372c00b825f048619b433f86a10f7a314c9718c6a84ff169c1f8833f1d11080e116820304fd09ee948823b0e2109ce39a92b704761ec2026c5b10099076e0ed836106be27da111c5a7017e04c40e6829d1eee19b413d86a101c60ca459892ef044609ca13dc5a7053a46d43df87950b72194c3b38f7709b62a2a111c1c50312205c0ab822284e7169c14e91b50f7e1e542dc86530b1616fc3de8ead0ef21d9c0728f7715160f7426d84510652142c57c426f91e60d7436440ab81560d7496042659eee0acc1ae838b05e5097e13185150d32099420180a4839703fc0e54243902e0cf20b0c5a723420582110c4c304bd0866165846a82671b241af89730266223a107c7670e2a1e5433285bb263a0c9426a87b483d7308c618855f1fa64b3c2c1417182e20f8c218846483d301cc62e915c83bf205c003419983a606520bfd3a9160d053e88c865f044104869d48c19160d032e004800481172fec0894005819600143d3402580761d1a002c005009e169c0e68025011603fc79e8da90cda04ec33f80570f7e0c4c3ca83b521aa0b3c0f782030ff60f4c1f693cb078a16fc31591a081170094159802506a619b45b584cd16b90096002804f039a1054039818b062613e428340058f4e013c0128811000900b639893ef01f900160a7804f004a022c0e68369000a00b41da83110632109407291b50bde1efc0bf82b2805b0094090814f009e07341c8839f074200b40e9815901c2008c1509278805b00941b480e5236a17bc3df87bd1d5a05fc4e0876708ba4e1c2864005804a04840a7804f0cda19fc002838f01c605c40e9802c800b0094090814f009e0e441d0819902b200120ccc66d0cfe1ef475687bf06d2039434885ef014e05fe194851c829f013c0128015024346dc159835302fd022e20c843f09e60ac2012c7a7004a013c07f81cd25d606240378121011603840cc408b824200940278f3b0cda03fc0e68189027a19fc3df872b0f2a4bac09d90130b4e1df40ef87fd038a053c1da809d04f609bc0f4852909c61894135863b171e022a0f4cf3b093a197495b41df80de06242d3851307a614a428c81e88243009402780ff039a19b43be81df002a04841e98513225a3cca090c67f0f7e1e54a5685bf16620d4c9e0411d8b3a0b8a042c0a3085a021c0f54025809e00940e687a680ab306425940258f4e013c02a811d01c2009404e8220804b077c01283d30b4e048433691b5010a1efc016832b08f5047602a80250b4e06541f74055809e169c7ab802507a6)) (q (ReplayFast.packedGroup 6 0x17bc0508039115e292452282a908f100e68da87c70f1e1f143a687bf0eae1e541c4838501aa2012019c017236a1efc3d2872b0f2a19b400689bb098600bc3438055039600cc01c805f01320134598828921b2113457f409981f219f44dd84c30e12027421d826a80bf169c33e86d7106e005c88d8173225a2cc41e991a5013216dc0a2880b0caa0dcc1c883b5039e1fcc771823104f9015602a835f14a2153c5244055916e153c4584033801a26ec00b8837005e19b4019403995c2153c56d40338986169c28f93e907da20041e990650aee0134051849705461d82017c009005e00cc01c80550c6e003400b91b50f7e1de402f83bd0136029c5278a4b1282294409a8a44814f0d744ec89dd087a24aa04dc017001a017c8da87c70f1e1efc31b862f04de169c10f81310992026c36c81ff0722444204dc35d13b227844ef84fb0215017e8da87bf0ece18dc137809b06ba0cd44ec80ed12550156019802f007209bc006801700aa0ef402f4055806600bc01c826f001a005c02a866d0bde24b4206835d149a2504528900502f20b6202ac033005e00e4137811f001a005c33691b50bde06b43df87bd125a10341c684ad07f21e543b88c89200a157c78e84b307be12f405c84270dc900e600680330072015203cc1f9005901562d3800d01ae00cc0178017236a015402385ef034a24b421b835d022212b202ac017236a1efc017800d0066130c02a835d13ce072c15785ee80ab01549a3822080bf06942f74047850a0d749ee403d928215445284033807a00cc00b91b50f7e003431b86830a1e2a7430183db021500f62d3800d01ae00cc31b8683005e047c00b803d236a011c5538111155d011e8da87bf0ef218dc34180470c6e169c0f0820d154e393c557403d806600342d3805f007a01247ab405f802e003401985a701ae00bc8da87bf0f2a18dc31786830d0a029c03c805f0a1d029e11a885680f3130c0629149225a0f4c2dd858b0301017e00b811f008e130c0f7832b02621aa402f8857074a072411685b304e1017e00b91b50f7e1cac36f80c5229205140bd81b504e20e440ff8e3b14f1011e4a789450ff2252c3fb8046806700cc017800d002e46d402f89a50bde06942068401086e0ef4585849880bf005c8da87bf0f2a19b4006805f077a13b40d285ef0d9201e40fc80a7138a155454b40a78a9a0fca03cc9970d4216e43a9858b0866052a02fc017001a4ecc8da87bf0e561c543818795034a17bc364899712fa017c4e28555152e07e41c0814d0b7205d43a9858b101a438202fc997236a1ef475687bf0f2a19b42a685511346252435c81f90c761a842dc85790ea500ce2d3800d01ae00bc00b803300be4f741ff405f802e46d43df877900be0e749c0814503aa072c28085ef0716100421b8fe71295017e00b91b50f7e1cac0d293a30a0225fc1c0805f138a05d4255916280bf005c8da87bd1d5a15442a2806b136100ce006802f00664ecc02ac017236a1efc3ca81a50bde25741098b3102e603d411040338986005c8da87bf001a19940e584fc805f00bc0068033007318dc287835d13c500b6332802c806700bc0e6800d002e00cc33691b50f7e1e543b387790072017c2f7807900aa293c52581c314a1015600b800d236a1efc3ca87670cda017c2f780790ef21c0c2d3821f039a05ac08f8385049a0e748af83bd002a0ed4143829f014e15bc02a83010636031c0fa8c89057e033c654900b1c4901e61ae838902fe276202fc86702421a1c3ca835d24560e0417884d7272d00e600b91b50f7e00cc017800d137600e42f7882906ba01f45258051a39e2012023d1b50f8e1e3c3de8ead0cda3f4c2af86b9072a12cc2c09199275500e64dd8017236a1efc3ca866d006600bc0e6800d0b4e02fc01c8473135607d43b585b91662162c022922f032a0d2475f88568073005c8da87bf0f2a00341ae834324560e0426b8a2a8067097c017c033001a005c336802f0d0a1a0c31b850f153a46d43df810b0b6a16bc107402f8cda00cc0068017236a1efc01783bd007217bc40291cf00be06b41b88adc8073098c1de85a70072048407288670f2a073400b8381245607e407183d30d4229c41388a8f00a20e9404280a48073098c276803901e2008c10e8047063201e201cc4ed039a29c409e8039043a0712017c017236a1efc3bc87670f2a07340198241023e003401785ef01de0154081817f014e13fc527417f864e0ca48e841039526307402f8a9509761ac202ac017236a1efc3bc87670cda073408f8339035a0dc41b180a70e3e3d743ed873305d60e6c2138055049a2c7424c8b0681df005c2f791b50f7a1dc43df866d02d6003419c89bb014201f402f912f07be040c1b18a4d0e4240142af86c3097a03ba081c3830652401453a407d950617ba017c017039a00cc006802f10ce145c622817f236a1efc1c080e3027900be019800d069a00cc00b866d039a09040b5811f001a0ce428b87d104360d8c01787230dce2c342a68af100fa040a10dc687002e46d43de8ead0f7e1c0c3ca866d039a07e41c0922b0d4216e407184d70b16063c03182c3058a0a1c180804515c630848a38c2e80d708d403541c584c620d48f18153014a01e602883ba806705ac08f800d002e3cec33691b50f7a3ab401986830c6e07843018aa7103a20641738fd30abe) (q (ReplayFast.packedGroup 6 0x19ec0188ee71c4100a60858063006600e40e685b1001a169c014868502de09dc5208c6f187e2ed4039915d03ee0c7c0c580e301b60cbc0a2809d0e261ddc394856306ea203463340298216018c0198039039a16c4006802d17fe00a4088807322ba07dc07180750a9a2ec43e584590e3216343cc804118d901d65d580d508b21c642c68799187a01062df83d3239100b60858063006600e400681cd0b6229045da81f707063bd40169333011100e60e68f3d294e01d43568039008101d607f85b1001a169c277860f20ca00bc25490851b1e0cac71340419d6e4b82019c0630b6200342d38033008205bc13b8a4118de274461f92df291607dc5da83f70e261c6c3bb87290eda4afc62b867d026a319c21984c90a860d2c0a284aa808301240068033008216c403a8a4125be07dc0164033801a018c08585b1006609b403e40338b4e1a140b782771482522c0fb8033176a0c7c4e88c6f18ce051c2ae80850e260cbc071811b0c1e15bc7168deb2552059a042c77721f63f9c31d851118ad01f6006808500fa199401680fd1dea038c32983d300920d048968c1f025902162d8800d00f307dc5204063801a2cd403c810b01ae036400681cd0b6227942d381e5010a018c099cc6f0a9a30fa088ca390a9a28b2031cb5f0cca00b43d980fd1dea1cc43e780e30e0a162c3b4877f18de31dc61f8089031e070c0318c67101a15f2042c00d0b4e079455c8a9f0a9a021206bc079001a044402085b101ad04466ec93ea81af27942d381e525be00b2042c25d151101e60068b35009216c4085825f0222003402a85b10216035c4f2808500aa169c0f2821f0c1e01e2042c6ed04f202144e841118b62042c12f800d00aa16c42d3821f0216044406b412d976a04864e8846718cd04464f285a70c1e169c0f28079006626fa03cc0790406038c1e9912d068215bc60f8e2c81af27942d381e50cca099c0168ef501c60f4c1a0912d01ad042e085800d0205042e2d8800d148104169168c4307a6107457b4103966a0d6c49440f996520d6c49040ef8ca22c9a074c665033d0366006886e81af2ac44aa8a7d05da2aa206acb0f07ee2eaa068c90d186606dc4d740cf844e1df2012c51f0049031e16882d503c6034205fc347076a4b240c182d0814f15bc60f84a9005e147c74c40a198de1514633409b98de153c60d4099886226e2042c1f907c101f61c589d080eb1f24573838b130d017e5da83831669015602a8a59070a2b9a02ac389070629f2028c8150d7101368e4808502ee3c8201eceef0a7211aa01cc29722bd00ce33d859d104d00be637891d17e5004e884922f008a445c11b81af0fe90036004800d0066143c006802f0066169c1af8012806700cc017800d002e00e409983fe807300e45938033007200f4006802f0242013400b91b50f7e1d9c3e3878f0bde01441c28055270205143bc8b0d0ac62c8a028ca4b00a2293a02acadd15be0146921812d2269013600b88c711920134a0891b4807b00e44dd803d002e46d43df8033001a014452591cf148d01468da87bf0bde0e140288adc809b22ac46183850bdd00f601c8b27007200cc3284039806600bc006801706be00e401e81ad116622d42f7832901d100f643381f90cda46d435087bf0f7a2a3c3ca877907023ab491585b909ae162c32989030a16241201cc033005e003400b89bb007206b445785ee80730d7c00680391166153445b403986be005c0fc8039120a46d43df87950a5500e600b854d0a9e4e2c47c866d0d4224240ff839122c500ce01c8033005e003400b803d27ba013402f8055149e2504336855d036e12ca02fc3f90bdd01560198039002e0034017803d27ba248c2f7404d881617ba01ec35f0816013401e85010bdd01364e289150a9617ba01ec1ad0a8a15444464039806600bc0068017007a00e48da87bf0092013402a805f0a8a17bc1b880751051017e465836113e501564f88361119101361ae835f071217bc4518545114900f6019802f001a005c01e804d14ae0d7c45a88b70a8a15742f787db1e3a22bc1c8849b02e20052026c03d006600bc0068017236a1f1c3c7804d00aa0e7400a817109362c8c59385451eb501560178033009a005c8da87c70f1e1ef475687bf001a0ce402a85ef06e202844618adf10422094a309135233215740dd84270fb60bac85c4055805e00cc0268b270a8a2c8a026c017236a1efc0b081cb105a1f6c1c881d4807b00bc0068017007a01542f78a57005e00349d988ae807b00f4024c39d035100f60198017005e00f4995807c807b0d7c1c485ef11f60c0c2a48914807300e4455836113a500e61ae835f112900ce01781db005e003400b85a7006600e402481a5236a17bc3df879504260134104835f0079013600b91b50f7e1e9426181cb166205cc941841d21b20a24572404980924fe201cc033098600bc00680170b4e26ec01c867d0332054c36b8813009a22f41af8a56809b46d43df84470986072c59887a521ba130c0e58a8315ca20bc57a82890b1a148c3ca872b0f4a16e48eb836d0c3a43640fd81f107a6107423e912d1ff6108c0a281850ea20adc1ba80d90d2d00e6019802f0986147c9f38024806700bc00680170b4e00cc09881ef0dae19ac10e801d020a12048964033805e003400b89bb236a1efc3e287c70f2a1d5c3a6878f0066) (ReplayFast.packedGroup 6 0x3c61d981cf038e45048e185c7052a26e43f3922c81d7165c039918326aa028493f83b3039e071c8e1881703be1a4c84540a1839a0282073c4bb0afd039633a839302c903660af86b481af157498180eb14d5034e642938681a30a1c1608532819b0e2ca4c40c780021b1a05fcb91000a2e2205dc41300f102e6291856e8167073c05240a793020fa40e680ff25d61fec03782072595023e005860d0b2a4d54408407d83621b8a03cc07900122bd203ccbf30002045203bc4bb0ace425203ac59716f20a6c11583cb008a527a031c313042201e2029c20b004501361c9841a80931d241bd40478b2e10d2016c6670615009e82086f71c61004e039844f13665274320400d8f7e1ef43bc8ead0a15000e2198043029e26e40264001801201dc00680270cf6165403e851700060734009923d0b92210400081408027000c0068027002616c40169013008e3f841ce81cd0b2a0b54063818f04163b6c2e3819d01e2061c991404795c60c5c02b402d804e01f428b9413000716c402c8013004e01f433d80b3005a12a428b816b067206a41d78191011e382c7338dd1199a09847f2800305f500b60068027002616c433d859500fa02cc2548517039e014c01685c91e3204240928123008e23da016c00d0b2a19ec01381c700fa16c40e781b5002602cc02485ff005a0ec41d98063068e031411e85dd017e060c05284390fb100b60168075014e039431f40b380e649fc1d8834a80fb00342ca8027002616c403e81cd25d63cf48098c4722da206c27180848143460c0698030804f009c03bc00d016608ec9ca4039a0ba0212013c00d0b2a19ec03b85b10a2e009c14685b1109100c696e8022804f076c01680270abe00e43b3878b020600c203bc00d00ee16548ee407780fa004c00685b1014201dc05d81930d5a139410592dd1352050a03bc00d002601f4050898303a201dc05c40bb810a1e8205cc59522da1ab4105936481430034009867b0142007413980848143033400640858b36082c2e7407d801a075c009800d00fa120c03680a680fb1654105881a805b0d540164075905a307a006c5b1001a01d405d4079a28201b2035c43318e1018e1d881d48097125434740398a3604340738d93257e06ac0688d64805b03e451c4027844a244a009c5b1002600b40138063008e16b401c854d04f6170201cc0130b62009c01683bd001a012c0358039038101ae0138013005a0ef4402841680c70d84093404789962272016c0130b62009c2d68027002616c40ed802d0a9a170400680130b62012c03e825f008d00b601380130b62018c00b800d009600b4402839d03aa3d32016c66f005a2a1a031ca0f06ba2bb2025c873142900b62af85e10fb63d742598f1d0c720bac21380b908ee215442c900e804f2fcc009c02d002616c42044013805a005c2d891b50f7e076c0098663077a018c03580270f5209ec0254027804e0d740858a5680d700b42d88013077a003401c807480c720a4541835d14ad00e603180392521018e87480a12111004e01680170cc60034336867f0f7e1ef43e38ead0f1e01ac03a859500f2145c042804b00c6004c03683f501ae44e463840d78952165433d8475033a171c094819b202653948d88edd0a7607ac0c58bb9077d012e2a6804b06ba2c32009c595086631c423a8012810b005c336867f0f7a3ab4100808480c719b433f87c708aa018c7ed40858cf63cfc1c8834a80f30034016806b00ea005c336867f03b61f1c3c7807d04020c2403c8aff06ba288a03cc201002e19b433f87c70f1e1ef4756825f09060fa428184b30b023cfc0da849b072211b47ef83b480eb13ac51d406b805a19ec11a806b0c1a165403a406b802e19b433f87bd1d5a00340358c5080c7018c48084a7154d018e3198c3b094e314a016cc6f166a19a401680d7001a31d40818ac5071207cc04280630cfa13241de8bb5063e09ec06c81cd07a21654079938918ee0a248cf80791d7503ce02290410492107412840d9987e2b141c4866913a24b7c07e83f70d96306c38e83d30d12010c9c440858206003463a854d0136021461f406398ae2b141c48103001a31d43348063010a03ea050c5c7108e085a016c00d0142035c1208c75166a040c5628c670cd215741c4802d187e15a460d8111077a03649c4885f027e03ca088c00d18ea319c2ae80d7048202840818b35005a2b140f9856f0a2e38a47ac8fb70cf6134c3f6402d805a2cd4562838918ce1574334812b18ae12ec07d825f130227447db816327022ed401493890241042e3198b3081fb18e422d40638cd22b1462b80fd187e0e2425387e30f9e1ae4031938881fb19a45628c57071203ee017824910b9036625c837681af16c452040d58eca1074756912b221502ee0068c748113260403640858482260433d84c32361004e00b81ff002601141c880ba80fb130c33d85952362444c036407987220c045714033885e00ca03ac8410b91018e31d80418b2e48ba01cc59d1d7e03ea019c4cf1d6a41cc29e400d80120032018c8a9147224fc5008a2e805b1d746e5400d801a16c42d3805c80530c7c3398551028e12ec4838e4f0c761dec3c087ab0e5e162ca17400d801a2cd4031803302d60ab4085811f0b6200340e68029077a457c1ce89bb0ade0a5c5718c1f058e0b243c680791c3e37b468d81970d66)))) (q (q (ReplayFast.packedGroup 6 0x42240ec8161242a09a487e80a882c3076425780790f2643f41da93591dba036a0abc59707824dc4a3483ea80d743a48c1843300d604a49e887dd0faa06fa0a9c59721d203f489c910b0a7a04a432186610cf20faa04cc09905b5053e1ec80788267319c0998009164500ce31c849f238e00cc2f740458b4a007415083fd008a4daa002c00515810536027811482930f6c03c40c58aba03120a1c0f30061050627791db091104ae262904480c304ac0304083892e020a068c54b0e521ddc0a380d121c104fe004800282230e4c19086650cea12dc2af8fd302220b7a027c0090482013c12080d8827b0c7419d413380024e9a044c211011104c61e383cf0bf9048633c9214806300c4090892881b3000c06c8114825f0d5c1a78b34820b199c83d40c5818a04143c590f0825b2c044b5806514b101d61088074810f10b4043862482570004440800910660d4c41f40f18cca0812016cf3b005a002479d808b811603c4494402d801600b2093c3af059d04967f982d4824751c401140db89ce3c1a021c2772726004c9c4400d81b60024090812300860004006800b1159048e336861101224b4a021c72b0246043c02141238002198c41182ad0c220484443801511a504861a98009119d045600481148133177404c411b8a92046a08fc5472121000e0018b34800f190c00340af8b4e02ba08dc63117ed04662d081ec822b013c52041119e961f7c2d793c4818b1d9c3bc80c4821b045c278811882170e4c9554109a162198206cc001069e2e42055c0ab00e901ae2cb804503c6036403594371fe2472206cc43302521cf412d85d301b2150a081c58d04a503fe00084a481fb130c88e40fb8b32173a016c009001b00b400640f9859e0a5c011402d823e002401640f3823e03c6018835106b2002459a40ef8002248446c8009119503ae15d832e81b7002404540d3902e1082045c00101962332018c009000200c43d38ad68063010c1af80308087000446f402d80021284097800101e5005e0f7846e801b000425088d10aca2382001c04314ae00b45728017161a000c591854701d6198c0008ad507260c848cf8b31164e165c336800d01a600cc33f4043809e002c075402d802e2c9c075802d1662165c5868003164612e40008ad50ce2010c3df87df0cfe0a041e9845f0eca1ddc285404380022b543388017164e03ac0168b310b2e000c5918b0d0ece117c1e98281001a19fa016c6630c220244593800115aa19c433f87bf005a295c00a882312d100b600b86110122000456a86710cfe1f1c3c787bf0ef21d9c20a800301d6018c0b64003808600b400186fd0122005c5868b2724f619c40008ad48087000c01680eb00da03c422a402d81d6000c03680f101d6005c586800315fe154c036844914ae00b458c84b70002105410387d50116010c2f7408b950609541dc402d94ae000c22480eb002e2c3457f806d164e022c2ac856b0ada000406d8415040e202c0168a830772074c3c2402d8cda154c01692cf1071022e0758017161a000c57f8a57164e132403680ef00021054103808b12d203f403c40ef950644041dc40ab8b2e01fc10594a10876008a021d13700670f4c1404003802e0204593803301d6010431d8597161a000c1e98051163213249e7403381222cc40758447002e2c34331882f1066010c05589690d922c9c8da87bf0f7a208c7568a5701de2b5407d8b19006605743b7403381f200cc8a585591e8e0e443f240fba36a1f1c3c787bd1d5a3f4c2af930925da129c1cb83991e3a46640dc40f982be03bc01987e500a60ebc86a82ce80670f94473842f0066113c859941681df4e048af839d02be057414b87e510760f9401940ab802602aa021cb3101d6005c5868ae500022b54021801314ae38d4593404395ca000456a832101222cc400b86c90d8246d42f783930f7e0dbc7af400d8972003200bc0eb008603bc098801701e308440274017802e013e0008414802f01e4077896900862bfc52b806500f6005c593849f095218346a54017808603bc0988969164e2bfc3318017009e2cb414083d315ea509c24f8211238e295a077c005165a010c00080db082a002c4084043808603ae0028b2c80870fa459380f901de010c59180eb01e103e605380da81df0a44598896901de03c658c814901b503be593855107d20a04331866f0cfe1efc3e388230f1e295ca4e80eb1646157c5008581119e126c47385b281d719bc1f4828110064d8c24d841d1e45036e00087a6818b12e40c6405b8466016a05bc74f0add028629184448133068417e408180022b24099800906a603ba018c00117210016000800480374b7c59a4013802600c42e389b9245a121498d80730062457411c80db00a6113c00985c7137208e491684850102470c258801b076900c6887801301321f5c03982e9228222ec1d9915d0472036c0f487d30b9e0f944d48023052e00c40b481a3264e11a2018cac3051d004e04c8073042a4b748c180a1002622ec9c6878d076207a2009d1830062004c8ae80db0471004e00983b32385004e05087d7230a071c0e7918300624b7404c82c701d6028c17b82f5182e03c422280130faa055c06292910a4202dc50140f389422902078c4b1188503ae95e83b10f19026688780eb01e2457411c80db01320ba4115829905c902662e3809900a5) (q (ReplayFast.packedGroup 6 0x199433a80770cae47141bd877f07221f8c9c3405980b2009609d802100ae19940008009000602c4063858d018a01cc012829706f20ebc09240258042015c33281450002002400180b1018e1634062802501a7157405f80f70cea0c740694025805a529c01240d389723cc492940c5818e15142ae80bf0cea0c7403bc167083e425403b84b902d600b407b40b182a20a6c5bb80d2814715140624059918208e201ec55d02750086010803982b2070401c848f0342061c0c281228073056422580488043004c017801316f2031c0bf8021017200b45bc80130ab2031c0b380f700ce047c871811a80432de40638013007200b401e8001001612a4017817102ce107c74a81a7034a01640518021047e04c202cc491034d00f601c865d005a04640c0803d09ce4fa201cc01316f200e432d80c7005e070c04280b100b2059c03380f6838700bc06383d30cf201620bfc41f02cd01660d881c88073004c01c80130952002c5bc81c322be4e041ce8f4d02aa44740bf85c70c2e20ec16b8ae30a2e0164019417f802600bc2548595221e000c5bc80c7008648dc4e6817f02cd070e009802f16f2031c0e283d30386059a0e2c02f0952002c063816701ee107c0338e81038a236c0d341c982ce01a420f811b0eaa1ddc0b8852c838b107c2318e81034e124409841c3883e046c3aa877702764c0c07b417f883e0a1c0a28ee7034a362c20f817f065a388a0e0c1590346027c09983cd0245068e0ac81a2837f1ddc756859d027605ac0dc841d0e72189202dc05b084102a625b84de802f005c05441bd8e5a043a057c0af00ad06ee2c6800504a506e609d8ea302d506de0a281a0836315142a481648297066c0a581a100da0074a0f41af829e471a0d6c09900d901e620380788357148c26941a98a4615d20d3c523088106962918442826714fc09941a38a8204ca0d0c5430265067e2158132833710cc0994199887204ca0aec15d0265065621d8132832710bc099418f8ad604ca0c6c56d0265057e0af813282b305640994187899e04ca0c2c4d10265060e264813280ef19cc03b40cd8cd20332095c3e7025501462a68050830321a4274417f8a92093a006c669001a31ea0bdc1610aa204ea02dc63b00b504a62ae8604822703ec09482df022504b637a831501f10036006812c81b3003406c405f801a017a021c00d0085026e006809a8037003400d4055801a01520bcc00d25bd00be006802e82ef00341244175801a069a0b9c00d03c900660068018805700340154069801a01a20b8c00d27c905be006827682db003443e416b801a315a0b4c00d1805059e0068c1a82cb00346094163801a271a0b0c00d13a1056e0068b0e82af003451c4153801a2a7a0a0c00d157104ee0068c6e827300345da4129801a2822090c00d1551044e0068a2e81ff003452c40fd801a25aa07dc00d140903de0068c3e81df00349c940df8eee3ab45568f4681b7002400994a70115032e0069388818f003463b40bf801a2e42055c00d1589005e33487310ed21c5c1708017263902a60068c7502920b82053c3e501f5027e5fd81328133130c09940958b3a025404f829f09b902462ac808f875204ca006c00100190226896813280db14f4099406ba50a04ca033c3d700f1018e872829b0c5245a419b405b920e05148864041828a0a1c03391c2807b1ab40a04033833601e200fc03d090e505a006c01f029a0024020803300b60034040806300060d4c2f7800b0b0900360048033001a018e9fe8b30801b0024006835300050036019800d00820534336800b0012007c02d85851fb603fc5c180a71441016e22a806300060e2c50e400d80660534004804100da0844006801507720024020814d006601b40068211002a251c435801f0bdd0036004814d0066010402d801f00da0844035886b01e602242f78947102203bc00688dc811303cc33883531fb6233c408894680d703cc4d381a506a62044467405b806601040a6806d042221ac00f8009010211542f74033801201042cb801f029a01e4530866d0cfe1ef475687bf0ece000c1a98b8307a600cc0408b6b00b64cc423884d902660ca44bd84b50bde018c89082bc8067000c1a98b8301fe198c04483e9102229b45ae8947077200ca00fc14d0012010433180790bfe02441b28281028608441e9800306a629b41c48b83003e151402d8b6b037a023c5ae80338066287202dcaf724de10743b2910b1d5a0d9a02bc009018d0106020800906a602fa020c0cb0489007e099805b25ba002c3ea801f000e10cc0209109048e179404c8121016d007e02d859725ba1f5484480ab003e015c035853d08723bfc330406b816241c202bc05b0016165c96e87d5211202ac12380991e3217dc0908643095201ac03c8577046e096402b80da80d7165c02d92dd0faa422400580a901563c6412380990bee191490a853d0a7e517c387815b1fa203dc9f081d100d502ae3ea875f022651a405880b681531424055405b80b60532035c3b527c23f8409d405b80d6054c99293d100b620ac0a1405ba1d2165c0358153264a06049e880df02ae04a477780a902b603f402d83aa81fb01ac0a980fd21d24c9406f80a902b6165c9e8815702521984387843927c2202c1da813903a20a0c11980a4815343a42cb806b02a64c940c093d101be055c0948eef0872) (ReplayFast.packedGroup 6 0x59c2a98667002204ec01b800100ea02fc015813905be05aa01bc01101ee059c2a986670f9e1db402b808d02d60004015c011001203dc0b385530006008c010813b055a199c3d487df0d121cbc05f831d0cea00ac0c18027027201f401981ef006d009e7e780270d75008607b801102ce154c00480670042015c00280e8804303dc0b385530cce00443e7876d004600240018067004204e400080bf0cea1a2439783931e8200fc0244021801e005c0b0802102d5008e004816701ee008c02b80110cce154c3d98799067e1f3c3b693350005008e063804f00120454005800301ee199c00881670aa61f3c3b686890e5e02ac0008043017e07bc0878023006d010e05580f702ce154c0008593017e0f4c0878139002e3c6c0b5403d8336167485e862b0c760a1c02540358df6031a013c1450ab204ca008c01102ee013c0ba800b0229008607680a88023004402b862f018e03dc0b981490012000c0138139004200040b080bf063a00d417780d8804f004402b862f018e05cc09d8009000603dc0a486830d0a00f40b080a300e6066c234849b005204ec1c98675004e02448a8403d863e11c401a8765000203640f78729017e0c4c9e38f40804f066c0b5813b022204e4031807f21ca197c041806c8023009c0b080f700221a0c34280090006006c01e80170156032c09c8597063e021425c814701a21b7438980eb02f900f6004800b01b1009e0118013001e004407b8043027601a42ae804726061074013822b07a649bc3b28ead0079011e3bf87e3007b1aec014c001017d008e0078138802300440b580230272010c0b080f7096e04ec063863301561a0400080bf0cee443c001801b063a4afc229876503de1ddc34d80330c2a4712011c011018e18cc055816b221e010c09d80f700364afc3b280011d5a1afc05f401182d603dc011813b0052066c885863b00220f4c02840118336442c2cb862b05f2173c01e846b1c62003c0084029827605ac2ad80f70b2e1a0c28b804707a617240ce81bf0f12160403c8028808f05ac78d81bf0ec900a60b880b91d1d008e009868102d6011c88781610272000c02c813b0052165c0cd910b0c56022c011818500da198424b8679016d02160c1814a80b3165c042820b05320162045c3e50432029a043c597033608ac0a5846b0596410203bc165005e06ba038c7130eee06e200fceef08ca007c254403782c202fc0b380f700360e2c18e9385020900ce019815d006d00ce019830f05260b3a019c331000619a4010817b0066058409d838b00ee015c03880ef00d205ac017885c80e3029c03883af06f20dec14b815f004501c616a80f900e2057c0c280a5033e068203bc003004205841c580c70cd205ec31787310ed201dc0b5802d01ee006c0a484e080ef00840bd800302c2031c31780cd0fbe0e2c334855f1fa60e4406c83130e020ed2034c1831f4900ce14d812721c9005e0078016805712e403b8ec0802f04fc01680f702f20c8c1dc817b01b2005c00080bf0cea04ec055802d01ee04fc0bc817b0056032c01984b90aba1adc06a84da807b066c232403382e605dc2cb808f033606340c78fff0cf20422016c033005900e608180c6805b13048818001017e00e401e802d015500f60048fab00ae446c071813d000500b67d5803d00ba3eac01e86790bfe1304004808b010e00b488d84e900761ec439a80f50dea08bc5378069061a07745ad402d8012000c016817b1f56015c01e85ff00020c4c05f816702c20c741c580f10e3a0cbc0f79374810f038c88d406f81fe471c07e406985321e1c02cc2d308c218aa01ec143097e002479d803d00060e2c0b0403d9e7605ec1e98fab00ae1cdc01cc0ad018d00ce28a8142803b007478b81e316fe50ea012c32f009e0c7407d4015802a015c0028003270602fa00ac055004a0ee2007c00f002a01a2018c0bf025e0452007c02102ee016400a80f700fa00cc09f8145071200f40074015804a008402c8033002a05442cb809707d20f5404380c9012a047401c81a900de4bac0188fab02e2079a04bc021012501de3e7877f00ed0096010801500fa015c31b8665004a04fc1c48059027606fc2a287b8812703cc4088030804b002404593211e7601a40108015004a1e1400e85a5012500960ac802507fa1e12049c0230542171431584910bad01f601080aa80ef162c32680d680d300cc09d8021002a00040aa8145027e002477980590aba03dc05f80d30ac619d42c5877f0fc61a3431d842880b3056402c40498156000c1c491a68067008400a8033012e012400391ca809307340a140338042005403b83fd00b200e40c5818901c600cc20e8049012601bc05e81a9036205dc08381710d6e079c01888111e8a3bcc034815302b60e24762403380b200cc55281a88067008400a8077007206240c583fd00b201f406180c1017a0274356827501ba06ac1e183c90a2e00ca04ec021002a02740708142813b040404e86250bb217b460b8283022901f603b8039014a1d240d940598042005403b80590332068c0d08497054d01de431837e80b3008400a802507fa00e40c581890f1a008c1bf809f030a038403e8237034200c405e8623181614140c84039838e02ca012c187032a0682010c039004a443406380590362009409d8021270202fa010c167083e157401080570b1a))) (q (ReplayFast.packedGroup 5 0x19a402b816f00621ee476281fd0f460a2a014c41d0022003c00a8023004e00640638009000605ec0168029033e05c401a848300ae4b341438492806b0044007817b005a07bc00e8ef70d5a00c4a36912701ea147a018c0c70cd2004402b816f0b1a1cc49ea8ec480530044063800f02f600b405083eb006601ac0f7815d02be04b4029805d16be015a013c59d0869008e00480170046005400480030cd2108431d859d00fe0044007949f02f600b40b5813b02ce016c05a819502ea528402940238012000c334800f02f6004401680c701de00643dc80230eee05ac0b383a70131008e07780c7001200540018669001e05ec0008011005a1a2439887b90e3a1e5c3bb816b017e0c7401183a702cd008e0048003002200cc0f7832f01c60364277800b07a602ba00ac0150045006e008802d02d6217409d4015801e002400d803d0029006e008800902e6032c01f8483008a085a00ac13b0012003c1dc817b00021a243d4871d0fbe005402b801b1fa61ae49b7885d0722065c0558379006205b400282870482018475d40158022005432e8009001e0ee400083d50906449c0f780e3004a000a00ac0090002053401f8029165e003c1dc817b0d121c7401380e30029009e0048001029a00fc0148057165e008c008800f077205ec01383d30376031c2ce80450069009e007817b0f72004401684ef011212d40b880df017d008e014814d001e002401f8057165e05ec1dc8043005e010401380230b3a053c0b080050219010e0048b2f00ae050403b8162808305ec008802d10ba048201ac6ad0cc100a60a6801107aa00fc1208009001e0ee40bd802d0002245c0b5813b02da000c05580bf02c2059c2af866918be29ac31d81ef022e00a401a403f802205dc1ea8172807b19a40014037809e00ae008802d0226055a014c0650f9e29ac7dc811708221d6c1cc861900c2115a013c17b0046053c01c81f900dd008e008802d02d221740b24021805a02640cd80b7033606b200dc011005a05aa008c0110033002400bc00300be0e2c1c4807d02c1004600c800f0276020407b866700221f3c3b6801702d64afc07183330035005e07b86670102004409d87b90032000405f80170aba12e406f40178032005c00080bf010203dc33380110d121c74007803303de0024001801b2705006609f813901ee00640b0813b0cce020400887b90eee04d43e7876d0f521f7c344872f02f24afc000816b017e060c01340198272020401080f70cce0044344872f003201cc00080bf1e8201047e740198272008c0008018804703dc3338011027600840148321072619d4072803c80430534010802301ee) (q (ReplayFast.packedGroup 4 0x32c00184f700260f4c1f481bb00ad004e0bd8011000e032c33486890e3a0224071832f03de120c02b81f901550036002817b001e0024005805502ee12a4017807b001a006a002c00b0022024c0088099005a4fa41e9800f0012002c00083e900ae001c0638139015602fc00281bc8017002400980170015004e0bd809b01b60042005c00f0002004400580150026001c0b7401380220264016801307d226cca4e946d010e007c28f81930b650056008802d005e04ec09c816b009a02fa005c00f000200240018669002a015c0058036802b00240018669002a00bc00d401580220054003c0070041005600480030cd2003c3dc87a30d121cbc398800109ee004404c80c70b1a16f40f781f700560c4c16782870c3e04e420e81b721c1003e0008009002200b4007817b002a000c01180270032009400e8033035a07bc11b8edf1e46119402b816f07a600e200ec0c7002219a4007817b003a120c02b816f0b1a1cc4008802d02d6039c05f401d802200b40b880c7001e05ec0f7801d003e015c0b7803916be04ec05d8fc6803f004401683e905221cfc00f851f025616ca012c011001e005401180270032002400182ad02f60dac000802d083a3bbc01483b7098a00ec067877d0326038c09b817128ce00c41ea848303de01c40124031818e) (ReplayFast.packedGroup 2 0x11005a05ac0038005001e00040048003001604ec05f854507f604a40858015036a051411c81608017003c000800900aa001c002813b0cd202fc072803f069e0452003c00f027100160078001001200440058055000a05ec0068007018e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36154 : (runProg 6 (evenMask 217) (s36154,get4 s36154 0) p36154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h56 h63 h64 h66 h69 h75 h89 h94 h96 h100 h115 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36154 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4090,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,Z5098,Z887,Z887⟩,⟨(R u115 Z1805 115),Z5717,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨Z2680,Z7467,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4723 u56 56) u120 120) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1020 u92 92),(R (R Z5251 u100 100) u112 112),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1996 7),(R Z6727 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3188 62),Z7803,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z482,Z4859,Z482,Z482⟩,⟨Z1182,(R Z5371 u124 124),Z1182,Z1182⟩,⟨Z2217,(R Z6911 u75 75),Z2217,Z2217⟩,Z3521⟩,⟨⟨Z679,(R Z4972 u112 112),Z679,Z679⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z5490 u112 112),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R (R Z2475 u44 44) u64 64),Z7147,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4257,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,Z5142,Z917,Z917⟩,⟨Z1885,Z5757,Z1885,Z1885⟩,⟨Z2761,Z7543,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z331 71),Z4759,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1067,Z5277,Z1067,Z1067⟩,⟨Z2045,Z6788,Z2045,Z2045⟩,⟨Z3337,(R Z7851 u44 44),Z3337,Z3337⟩⟩,⟨⟨Z547,(R (R Z4887 u112 112) u124 124),Z547,Z547⟩,⟨(R u57 Z1248 57),Z5393,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z6975,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3582⟩,⟨⟨(R u7 Z722 7),(R Z5010 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1582 96),(R (R Z5530 u100 100) u124 124),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 (R u115 Z2548 115) 121),(R (R Z7198 u44 44) u75 75),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,Z3799⟩⟩,⟨⟨⟨Z141,(R Z4362 u124 124),Z141,Z141⟩,⟨Z970,(R (R (R Z5190 u56 56) u120 120) u124 124),Z970,Z970⟩,⟨(R Z1921 u69 69),(R Z5789 u112 112),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R Z2848 u51 51) u56 56),(R Z7628 u44 44),(R (R Z2848 u51 51) u56 56),(R (R Z2848 u51 51) u56 56)⟩⟩,⟨⟨(R u71 Z363 71),Z4784,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1100,(R (R Z5307 u56 56) u120 120),Z1100,Z1100⟩,⟨(R u121 Z2112 121),Z6861,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3390⟩,⟨⟨(R (R Z597 u75 75) u92 92),Z4921,(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R u28 Z1349 28),Z5427,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7022,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3642⟩,⟨⟨(R Z783 u32 32),(R Z5036 u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1692 65),(R (R Z5661 u100 100) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2589,(R Z7266 u75 75),Z2589,Z2589⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4578 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z987 28),Z5212,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1957,(R (R Z5825 u56 56) u120 120),Z1957,Z1957⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7714 u44 44),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z436 u75 75) u89 89),(R Z4811 u124 124),(R (R Z436 u75 75) u89 89),(R (R Z436 u75 75) u89 89)⟩,⟨(R u7 Z1141 7),(R Z5333 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2162 u44 44),Z6889,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3454⟩,⟨⟨(R Z646 u69 69),Z4943,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u28 Z1414 28),Z5464,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2408,Z7075,Z2408,Z2408⟩,Z3694⟩,⟨⟨(R u65 Z840 65),Z5069,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,(R (R Z5685 u100 100) u124 124),Z1735,Z1735⟩,⟨(R u115 Z2648 115),(R Z7373 u44 44),(R u115 Z2648 115),(R u115 Z2648 115)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4130,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z895,(R Z5113 u124 124),Z895,Z895⟩,⟨Z1821,(R (R Z5729 u56 56) u120 120),Z1821,Z1821⟩,⟨(R (R Z2689 u51 51) u56 56),Z7473,(R (R Z2689 u51 51) u56 56),(R (R Z2689 u51 51) u56 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4739 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1032,(R (R Z5256 u100 100) u124 124),Z1032,Z1032⟩,⟨(R u71 Z2012 71),Z6741,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7813 u44 44),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z490 u66 66),Z4864,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5376,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2226,Z6920,Z2226,Z2226⟩,Z3545⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4992 u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u62 Z1518 62),(R (R Z5496 u56 56) u120 120),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2480 u44 44) u64 64),Z7157,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4274,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u51 51),Z5151,(R Z942 u51 51),(R Z942 u51 51)⟩,⟨Z1898,Z5764,Z1898,Z1898⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7561 u44 44),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4766 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1074 u69 69),(R Z5283 u124 124),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6803,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3357⟩,⟨⟨(R u28 Z554 28),(R (R (R Z4901 u56 56) u120 120) u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1300 28),(R (R Z5401 u112 112) u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2310,Z6983,Z2310,Z2310⟩,Z3589⟩,⟨⟨(R u71 Z739 71),Z5015,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1591,(R (R Z5548 u56 56) u120 120),Z1591,Z1591⟩,⟨Z2561,(R Z7204 u75 75),Z2561,Z2561⟩,Z3818⟩⟩,⟨⟨⟨Z163,(R Z4470 u100 100),Z163,Z163⟩,⟨Z974,Z5197,Z974,Z974⟩,⟨Z1925,(R Z5796 u112 112),Z1925,Z1925⟩,⟨(R u57 Z2935 57),(R Z7639 u44 44),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4791,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1105,(R Z5315 u100 100),Z1105,Z1105⟩,⟨(R u121 Z2121 121),Z6867,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3425⟩,⟨⟨Z615,Z4927,Z615,Z615⟩,⟨(R (R Z1389 u89 89) u92 92),(R Z5446 u100 100),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u62 Z2356 62),Z7028,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3649⟩,⟨⟨(R u96 Z790 96),Z5043,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u65 Z1700 65),(R Z5668 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z7274 u44 44) u75 75),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3866⟩⟩,⟨⟨⟨Z269,(R Z4614 u124 124),Z269,Z269⟩,⟨Z997,Z5216,Z997,Z997⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R (R Z5840 u56 56) u112 112) u120 120),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7726,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z453,(R Z4824 u124 124),Z453,Z453⟩,⟨(R u7 Z1148 7),(R Z5352 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6894,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3472⟩,⟨⟨(R Z651 u69 69),(R (R Z4949 u56 56) u120 120),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R u28 Z1420 28) u32 32),Z5469,(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨Z2423,(R Z7091 u44 44),Z2423,Z2423⟩,Z3710⟩,⟨⟨(R u65 Z853 65),Z5074,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1755,Z1755⟩,⟨(R u115 Z2655 115),(R Z7393 u44 44),(R u115 Z2655 115),(R u115 Z2655 115)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4166,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z903,(R Z5130 u100 100),Z903,Z903⟩,⟨Z1828,(R (R (R Z5735 u56 56) u112 112) u120 120),Z1828,Z1828⟩,⟨Z2719,Z7482,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4748 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1049,(R Z5266 u124 124),Z1049,Z1049⟩,⟨(R u71 Z2019 71),(R Z6756 u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7828 u44 44),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z503,(R Z4869 u112 112),Z503,Z503⟩,⟨(R u96 Z1213 96),Z5382,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2240 u75 75),Z6938,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3551⟩,⟨⟨Z705,(R Z4998 u100 100),Z705,Z705⟩,⟨Z1553,(R (R (R Z5506 u56 56) u120 120) u124 124),Z1553,Z1553⟩,⟨(R u57 Z2524 57),Z7166,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4302 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z948,(R Z5165 u112 112),Z948,Z948⟩,⟨Z1903,(R (R (R Z5771 u56 56) u112 112) u120 120),Z1903,Z1903⟩,⟨(R u62 Z2780 62),Z7586,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4773,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1078,(R Z5290 u124 124),Z1078,Z1078⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6816,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3375⟩,⟨⟨(R u28 Z563 28),(R Z4909 u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R Z5412 u56 56) u120 120),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,⟨(R Z2319 u61 61),(R Z6988 u44 44),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3602⟩,⟨⟨(R u71 Z751 71),Z5021,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5570 u112 112) u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2572,(R Z7231 u75 75),Z2572,Z2572⟩,Z3830⟩⟩,⟨⟨⟨Z184,(R Z4490 u100 100),Z184,Z184⟩,⟨(R u28 Z978 28),(R Z5201 u112 112),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1936,(R (R Z5804 u56 56) u120 120),Z1936,Z1936⟩,⟨(R u57 Z2941 57),Z7672,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z386,(R Z4797 u124 124),Z386,Z386⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5320 u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),(R Z6878 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3441⟩,⟨⟨Z628,Z4933,Z628,Z628⟩,⟨(R u28 Z1397 28),(R (R (R Z5451 u56 56) u100 100) u120 120),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u62 Z2364 62),(R Z7032 u44 44),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3665⟩,⟨⟨(R u96 Z801 96),(R (R (R Z5054 u56 56) u120 120) u124 124),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1706,(R (R Z5673 u100 100) u112 112),Z1706,Z1706⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z7283 u44 44) u75 75),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3875⟩⟩,⟨⟨⟨Z289,(R Z4642 u124 124),Z289,Z289⟩,⟨Z1003,(R Z5223 u100 100),Z1003,Z1003⟩,⟨(R u7 Z1981 7),(R (R Z5857 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),(R Z7787 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z467,(R (R Z4842 u100 100) u112 112),Z467,Z467⟩,⟨(R u71 Z1163 71),(R (R Z5356 u100 100) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6898,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3493⟩,⟨⟨Z655,Z4956,Z655,Z655⟩,⟨(R Z1469 u61 61),(R (R Z5478 u56 56) u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2449 u112 112),Z7117,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3716⟩,⟨⟨Z871,Z5080,Z871,Z871⟩,⟨(R (R Z1764 u66 66) u100 100),(R (R Z5703 u100 100) u124 124),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R u115 Z2659 115),Z7433,(R u115 Z2659 115),(R u115 Z2659 115)⟩,(R (R Z4038 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4241 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z913 u66 66),(R (R (R Z5135 u56 56) u100 100) u120 120),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1837,(R Z5748 u124 124),Z1837,Z1837⟩,⟨Z2735,(R Z7497 u44 44),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z327 71),Z4753,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1056,Z5271,Z1056,Z1056⟩,⟨Z2024,(R Z6761 u75 75),Z2024,Z2024⟩,⟨Z3322,(R Z7843 u44 44),Z3322,Z3322⟩⟩,⟨⟨Z517,(R (R Z4880 u56 56) u120 120),Z517,Z517⟩,⟨(R u96 Z1225 96),(R (R Z5387 u56 56) u120 120),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R (R Z2290 u100 100) u112 112),(R Z6955 u44 44),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3568⟩,⟨⟨(R u7 Z714 7),(R Z5005 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1572 63),(R (R Z5525 u100 100) u112 112),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u121 Z2541 121),(R Z7185 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4330,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u115 Z956 115),(R (R Z5176 u112 112) u124 124),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨Z1911,(R Z5777 u124 124),Z1911,Z1911⟩,⟨(R u62 Z2792 62),(R Z7614 u44 44),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4778,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1088,(R (R Z5296 u112 112) u124 124),Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z6856,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3384⟩,⟨⟨Z590,(R Z4914 u112 112),Z590,Z590⟩,⟨Z1341,Z5420,Z1341,Z1341⟩,⟨Z2336,Z7015,Z2336,Z2336⟩,Z3611⟩,⟨⟨Z773,(R Z5029 u112 112),Z773,Z773⟩,⟨(R u1 Z1663 1),(R Z5655 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,(R Z7247 u75 75),Z2582,Z2582⟩,Z3840⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R (R (R Z4503 u56 56) u100 100) u120 120),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z982,(R Z5206 u124 124),Z982,Z982⟩,⟨Z1949,(R Z5819 u112 112),Z1949,Z1949⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7684 u44 44),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4806 u112 112),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1132 7),(R Z5328 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2157 u44 44),Z6885,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3447⟩,⟨⟨Z635,Z4938,Z635,Z635⟩,⟨(R u28 Z1404 28),(R Z5457 u112 112),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2401,(R (R Z7049 u44 44) u75 75),Z2401,Z2401⟩,Z3675⟩,⟨⟨(R u1 Z817 1),Z5063,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,(R (R Z5678 u100 100) u124 124),Z1724,Z1724⟩,⟨(R u115 Z2644 115),(R Z7303 u44 44),(R u115 Z2644 115),(R u115 Z2644 115)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z4682 u56 56) u120 120),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1012,Z5231,Z1012,Z1012⟩,⟨(R u7 Z1990 7),Z6029,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u115 Z3058 115) 121),Z7798,(R u121 (R u115 Z3058 115) 121),(R u121 (R u115 Z3058 115) 121)⟩⟩,⟨⟨Z473,Z4849,Z473,Z473⟩,⟨(R u71 Z1171 71),Z5365,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2209,(R Z6905 u75 75),Z2209,Z2209⟩,Z3503⟩,⟨⟨Z664,Z4962,Z664,Z664⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5484,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R Z2453 u127 127),Z7123,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3735⟩,⟨⟨Z882,(R Z5090 u100 100),Z882,Z882⟩,⟨(R Z1789 u51 51),Z5711,(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨(R u115 Z2663 115),(R Z7440 u44 44),(R u115 Z2663 115),(R u115 Z2663 115)⟩,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4110 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z891,(R (R Z5099 u56 56) u120 120),Z891,Z891⟩,⟨(R u115 Z1808 115),(R Z5723 u124 124),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨Z2681,Z7469,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z309 7),Z4734,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1021 u92 92),(R Z5252 u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1997 7),(R Z6731 u75 75),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z3191 62),(R Z7808 u44 44),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z485,Z4860,Z485,Z485⟩,⟨(R Z1203 u32 32),Z5373,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2220,(R Z6912 u75 75),Z2220,Z2220⟩,Z3528⟩,⟨⟨Z680,Z4975,Z680,Z680⟩,⟨(R u62 Z1507 62),(R (R (R Z5491 u56 56) u112 112) u120 120),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2477 u44 44) u64 64),Z7149,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3754⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4258,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z938,(R (R Z5145 u56 56) u120 120),Z938,Z938⟩,⟨Z1893,(R (R Z5758 u56 56) u120 120),Z1893,Z1893⟩,⟨Z2764,Z7552,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z332 71),Z4760,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1070 u69 69),Z5279,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2048,(R Z6789 u44 44),Z2048,Z2048⟩,Z3351⟩,⟨⟨(R u28 Z549 28),Z4890,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1288,(R (R Z5394 u56 56) u120 120),Z1288,Z1288⟩,⟨Z2295,Z6977,Z2295,Z2295⟩,Z3583⟩,⟨⟨(R u7 Z723 7),Z5012,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1584 96),(R (R Z5539 u56 56) u120 120),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 Z2550 121),(R Z7199 u75 75),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3801⟩⟩,⟨⟨⟨Z160,Z4382,Z160,Z160⟩,⟨Z971,Z5193,Z971,Z971⟩,⟨(R Z1922 u69 69),Z5790,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u115 Z2863 115),Z7635,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨(R u71 Z364 71),Z4785,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1101,(R Z5308 u124 124),Z1101,Z1101⟩,⟨(R u121 Z2115 121),Z6864,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3413⟩,⟨⟨(R Z598 u92 92),Z4922,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1358,(R (R Z5428 u56 56) u120 120),Z1358,Z1358⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7023 u44 44),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3644⟩,⟨⟨(R Z784 u32 32),(R Z5038 u112 112),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1694 65),(R Z5664 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2590,(R Z7267 u75 75),Z2590,Z2590⟩,Z3861⟩⟩,⟨⟨⟨Z247,(R Z4582 u124 124),Z247,Z247⟩,⟨(R u28 Z988 28),Z5213,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1963,(R (R Z5832 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7717,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z440,Z4816,Z440,Z440⟩,⟨(R u7 Z1143 7),Z5336,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2164,Z6890,Z2164,Z2164⟩,Z3469⟩,⟨⟨(R Z647 u69 69),Z4944,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R u28 Z1415 28) u32 32),Z5465,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u63 Z2409 63),Z7077,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3696⟩,⟨⟨(R u65 Z843 65),(R (R Z5070 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R (R Z5687 u100 100) u112 112),Z1743,Z1743⟩,⟨(R u115 Z2649 115),(R Z7379 u44 44),(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4142 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R Z5127 u100 100),Z897,Z897⟩,⟨Z1822,(R Z5730 u124 124),Z1822,Z1822⟩,⟨(R (R Z2691 u51 51) u56 56),(R Z7479 u44 44),(R (R Z2691 u51 51) u56 56),(R (R Z2691 u51 51) u56 56)⟩⟩,⟨⟨(R u7 Z315 7),Z4741,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1044,Z5258,Z1044,Z1044⟩,⟨(R u71 Z2013 71),Z6743,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z3231 63),(R Z7823 u44 44),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z491 u66 66),(R (R Z4865 u56 56) u120 120),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5378,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2237 u75 75),Z6927,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3546⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4994 u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u62 Z1519 62),(R Z5497 u124 124),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2507,Z7158,Z2507,Z2507⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4278,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z943 u51 51),(R (R Z5154 u56 56) u120 120),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1899,(R (R Z5765 u56 56) u120 120),Z1899,Z1899⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7562 u44 44),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4768,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1075 u69 69),(R Z5285 u112 112),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6807,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3359⟩,⟨⟨Z557,Z4904,Z557,Z557⟩,⟨(R u28 Z1302 28),Z5404,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2313,Z6984,Z2313,Z2313⟩,Z3591⟩,⟨⟨(R u71 Z740 71),Z5017,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1605 u127 127),(R Z5549 u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2563,(R (R Z7223 u44 44) u75 75),Z2563,Z2563⟩,Z3823⟩⟩,⟨⟨⟨Z164,(R Z4474 u100 100),Z164,Z164⟩,⟨(R u28 Z975 28),Z5198,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1928,(R (R (R Z5799 u56 56) u112 112) u120 120),Z1928,Z1928⟩,⟨(R u57 Z2936 57),Z7668,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4792 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1108,Z5316,Z1108,Z1108⟩,⟨(R u121 Z2123 121),(R Z6870 u44 44),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3427⟩,⟨⟨Z620,Z4928,Z620,Z620⟩,⟨(R (R (R Z1390 u75 75) u89 89) u92 92),(R (R Z5447 u100 100) u112 112),(R (R (R Z1390 u75 75) u89 89) u92 92),(R (R (R Z1390 u75 75) u89 89) u92 92)⟩,⟨(R u62 Z2358 62),Z7029,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3651⟩,⟨⟨Z795,(R (R Z5044 u56 56) u120 120),Z795,Z795⟩,⟨(R u65 Z1701 65),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7275 u75 75),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3868⟩⟩,⟨⟨⟨Z270,(R (R Z4637 u56 56) u120 120),Z270,Z270⟩,⟨Z999,Z5218,Z999,Z999⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R (R Z5847 u56 56) u112 112) u120 120),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3018,(R Z7727 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z456,(R Z4839 u100 100),Z456,Z456⟩,⟨(R u7 Z1149 7),(R Z5353 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6895,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3473⟩,⟨⟨Z652,(R Z4950 u124 124),Z652,Z652⟩,⟨Z1447,(R (R Z5470 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2438,Z7107,Z2438,Z2438⟩,Z3712⟩,⟨⟨(R u65 Z856 65),(R Z5076 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1760 u66 66) u100 100),(R (R (R Z5695 u56 56) u100 100) u120 120),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R u115 Z2656 115),Z7395,(R u115 Z2656 115),(R u115 Z2656 115)⟩,(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4178 u56 56) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z905,(R (R Z5131 u100 100) u112 112),Z905,Z905⟩,⟨Z1830,(R (R Z5736 u112 112) u124 124),Z1830,Z1830⟩,⟨Z2723,(R Z7483 u44 44),Z2723,Z2723⟩⟩,⟨⟨(R u71 Z320 71),(R Z4749 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1051,Z5268,Z1051,Z1051⟩,⟨(R u71 Z2021 71),(R Z6757 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3318,(R Z7829 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z506,(R Z4874 u124 124),Z506,Z506⟩,⟨(R u96 Z1219 96),(R Z5383 u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2241 u75 75),Z6939,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3563⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1566 63),(R Z5521 u100 100),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2525 57),(R Z7167 u44 44),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4303 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u115 Z950 115),(R (R Z5169 u56 56) u120 120),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z1905,(R (R Z5772 u112 112) u124 124),Z1905,Z1905⟩,⟨(R u62 Z2781 62),(R Z7601 u44 44),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4774,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1079,(R Z5292 u112 112),Z1079,Z1079⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z6825 u44 44),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3376⟩,⟨⟨Z583,Z4910,Z583,Z583⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R Z5413 u124 124),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,⟨(R Z2320 u61 61),Z6991,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3606⟩,⟨⟨(R Z754 u75 75),Z5023,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5574 u56 56) u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2576,(R Z7237 u75 75),Z2576,Z2576⟩,Z3833⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4498 u100 100),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u28 Z979 28),Z5202,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1937,(R (R Z5811 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u57 Z2945 57),Z7681,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z387,Z4799,Z387,Z387⟩,⟨(R (R Z1127 u94 94) u118 118),Z5321,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2131,(R Z6879 u44 44),Z2131,Z2131⟩,Z3443⟩,⟨⟨Z629,(R (R Z4934 u56 56) u120 120),Z629,Z629⟩,⟨(R u28 Z1398 28),(R (R Z5452 u100 100) u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 Z2365 62),(R Z7033 u44 44),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3670⟩,⟨⟨(R Z806 u112 112),Z5057,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1712,(R Z5674 u100 100),Z1712,Z1712⟩,⟨(R u115 Z2640 115),(R (R Z7287 u44 44) u75 75),(R u115 Z2640 115),(R u115 Z2640 115)⟩,Z3876⟩⟩,⟨⟨⟨Z293,(R (R (R Z4662 u56 56) u112 112) u120 120),Z293,Z293⟩,⟨Z1006,Z5225,Z1006,Z1006⟩,⟨(R u7 Z1984 7),(R Z5858 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7791 u44 44),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z469,(R Z4843 u100 100),Z469,Z469⟩,⟨(R u71 Z1165 71),(R Z5357 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2189,Z6899,Z2189,Z2189⟩,Z3498⟩,⟨⟨Z657,Z4957,Z657,Z657⟩,⟨(R Z1470 u61 61),(R Z5479 u124 124),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2450 u112 112) u127 127),Z7119,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3719⟩,⟨⟨Z875,(R Z5081 u112 112),Z875,Z875⟩,⟨Z1765,(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124),Z1765,Z1765⟩,⟨(R u115 Z2660 115),Z7435,(R u115 Z2660 115),(R u115 Z2660 115)⟩,(R Z4042 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4242 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z914 u66 66),(R (R Z5136 u100 100) u124 124),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R Z1839 u44 44),(R (R (R Z5750 u56 56) u120 120) u124 124),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2740 u61 61),(R Z7508 u44 44),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4754,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1058,Z5273,Z1058,Z1058⟩,⟨Z2030,(R Z6775 u44 44),Z2030,Z2030⟩,⟨Z3323,(R Z7844 u44 44),Z3323,Z3323⟩⟩,⟨⟨Z518,(R Z4881 u124 124),Z518,Z518⟩,⟨(R Z1231 u120 120),(R Z5388 u124 124),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R Z2291 u112 112) u124 124),Z6956,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3569⟩,⟨⟨(R u7 Z716 7),Z5006,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1574 u32 32),(R Z5526 u100 100),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2542 121),(R Z7194 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4334,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u115 Z958 115),(R (R Z5180 u56 56) u120 120),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1914,(R (R Z5783 u56 56) u120 120),Z1914,Z1914⟩,⟨Z2825,Z7615,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z344 7),Z4780,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1095,Z5299,Z1095,Z1095⟩,⟨(R u57 Z2095 57),Z6858,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3385⟩,⟨⟨(R (R Z593 u75 75) u92 92),Z4915,(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R u28 Z1344 28),Z5421,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2339,Z7017,Z2339,Z2339⟩,Z3613⟩,⟨⟨Z776,Z5032,Z776,Z776⟩,⟨(R u1 Z1672 1),(R (R Z5656 u100 100) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2584,(R (R Z7261 u44 44) u75 75),Z2584,Z2584⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4506 u100 100) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z983,Z5208,Z983,Z983⟩,⟨Z1950,(R (R (R Z5820 u56 56) u112 112) u120 120),Z1950,Z1950⟩,⟨(R u121 Z2955 121),(R Z7701 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4807,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1135 7),Z5329,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2159 u44 44),Z6886,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3449⟩,⟨⟨Z638,(R Z4940 u100 100),Z638,Z638⟩,⟨(R u28 Z1408 28),Z5460,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2402,(R Z7052 u75 75),Z2402,Z2402⟩,Z3677⟩,⟨⟨(R u1 Z823 1),Z5064,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,(R (R Z5680 u100 100) u112 112),Z1726,Z1726⟩,⟨(R u115 Z2645 115),Z7332,(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z4710 u56 56) u120 120),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1015,(R (R Z5232 u56 56) u120 120),Z1015,Z1015⟩,⟨(R u7 Z1992 7),Z6081,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u115 Z3059 115) 121),(R Z7799 u44 44),(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨Z476,Z4851,Z476,Z476⟩,⟨(R u71 Z1172 71),(R Z5366 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2210 u44 44),(R Z6906 u75 75),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3505⟩,⟨⟨Z675,(R (R Z4963 u56 56) u120 120),Z675,Z675⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z5485 u56 56) u120 120),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨Z2458,(R Z7124 u44 44),Z2458,Z2458⟩,Z3737⟩,⟨⟨Z883,Z5091,Z883,Z883⟩,⟨(R Z1790 u51 51),Z5713,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u115 Z2664 115),Z7443,(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4114 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z892,(R Z5100 u124 124),Z892,Z892⟩,⟨(R Z1813 u100 100),(R Z5725 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2682,(R Z7470 u44 44),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z310 7),Z4735,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1022 u92 92),(R Z5254 u100 100),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2007 71),Z6733,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z3192 62),Z7810,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z487 u66 66),(R Z4861 u112 112),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R Z1205 u56 56),Z5374,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2221,(R (R Z6913 u44 44) u75 75),Z2221,Z2221⟩,Z3531⟩,⟨⟨Z683,(R (R Z4976 u56 56) u120 120),Z683,Z683⟩,⟨(R u62 Z1509 62),(R (R Z5492 u112 112) u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2478 u64 64),Z7151,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4259,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u51 51),Z5149,(R Z940 u51 51),(R Z940 u51 51)⟩,⟨Z1895,(R Z5759 u124 124),Z1895,Z1895⟩,⟨(R (R Z2766 u118 118) u125 125),Z7558,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4761 u112 112),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1072 u69 69),Z5281,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z2053 u56 56),Z6790,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3353⟩,⟨⟨Z551,(R (R Z4891 u56 56) u120 120),Z551,Z551⟩,⟨(R u28 Z1291 28),(R Z5395 u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2304,(R Z6978 u44 44),Z2304,Z2304⟩,Z3585⟩,⟨⟨(R u7 Z725 7),Z5013,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 Z1585 96),Z5543,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u121 Z2551 121),(R Z7201 u75 75),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3803⟩⟩,⟨⟨⟨Z161,Z4386,Z161,Z161⟩,⟨(R u28 Z972 28),Z5194,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1923 u69 69),(R (R Z5793 u56 56) u120 120),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u115 Z2864 115),Z7636,(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4787 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1102,(R (R (R Z5310 u56 56) u120 120) u124 124),Z1102,Z1102⟩,⟨(R u121 Z2117 121),(R Z6865 u44 44),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3422⟩,⟨⟨Z599,Z4923,Z599,Z599⟩,⟨Z1385,(R Z5443 u100 100),Z1385,Z1385⟩,⟨(R u62 Z2351 62),Z7024,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3645⟩,⟨⟨Z785,(R (R (R Z5039 u56 56) u112 112) u120 120),Z785,Z785⟩,⟨(R u65 Z1695 65),(R (R Z5665 u100 100) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2596,(R (R Z7268 u44 44) u75 75),Z2596,Z2596⟩,Z3862⟩⟩,⟨⟨⟨Z267,Z4590,Z267,Z267⟩,⟨Z989,Z5214,Z989,Z989⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5833 u124 124),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7719 u44 44),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z450,Z4820,Z450,Z450⟩,⟨(R u7 Z1145 7),(R (R Z5337 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,Z6892,Z2171,Z2171⟩,Z3470⟩,⟨⟨(R Z649 u69 69),(R Z4945 u112 112),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R u28 Z1417 28) u32 32),(R Z5466 u112 112),(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨(R u63 Z2411 63),(R Z7078 u44 44),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3707⟩,⟨⟨(R u65 Z847 65),(R Z5071 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1744,(R (R Z5689 u100 100) u112 112),Z1744,Z1744⟩,⟨(R u115 Z2651 115),(R Z7388 u44 44),(R u115 Z2651 115),(R u115 Z2651 115)⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4150,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z899,(R Z5128 u100 100),Z899,Z899⟩,⟨Z1824,(R Z5732 u112 112),Z1824,Z1824⟩,⟨(R u115 Z2696 115),Z7480,(R u115 Z2696 115),(R u115 Z2696 115)⟩⟩,⟨⟨(R u7 Z316 7),Z4743,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1046,(R Z5261 u112 112),Z1046,Z1046⟩,⟨(R u71 Z2016 71),(R Z6744 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7825,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z492 u66 66),(R Z4866 u124 124),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1209,(R (R Z5379 u56 56) u120 120),Z1209,Z1209⟩,⟨(R Z2238 u75 75),(R Z6928 u44 44),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3547⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4995 u100 100) u112 112),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u62 Z1520 62),(R (R Z5503 u56 56) u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u57 Z2512 57),(R Z7163 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4282,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z945,(R Z5155 u124 124),Z945,Z945⟩,⟨Z1900,(R Z5766 u124 124),Z1900,Z1900⟩,⟨(R Z2771 u125 125),Z7564,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4769,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1076,Z5288,Z1076,Z1076⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6814 u44 44),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3372⟩,⟨⟨(R u28 Z558 28),Z4905,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1305,(R (R Z5405 u56 56) u120 120),Z1305,Z1305⟩,⟨(R Z2316 u61 61),Z6985,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3593⟩,⟨⟨(R u71 Z745 71),(R (R Z5018 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u96 Z1640 96),(R Z5559 u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2564,(R Z7224 u75 75),Z2564,Z2564⟩,Z3824⟩⟩,⟨⟨⟨Z165,(R Z4478 u100 100),Z165,Z165⟩,⟨Z976,Z5199,Z976,Z976⟩,⟨Z1929,(R (R Z5800 u112 112) u124 124),Z1929,Z1929⟩,⟨(R u57 Z2939 57),(R Z7669 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4793,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1114,Z5317,Z1114,Z1114⟩,⟨(R u121 Z2125 121),(R Z6874 u44 44),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3428⟩,⟨⟨Z625,Z4929,Z625,Z625⟩,⟨(R (R (R Z1391 u75 75) u89 89) u92 92),(R Z5448 u100 100),(R (R (R Z1391 u75 75) u89 89) u92 92),(R (R (R Z1391 u75 75) u89 89) u92 92)⟩,⟨(R u62 Z2360 62),Z7030,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3656⟩,⟨⟨(R u96 Z796 96),(R (R Z5051 u56 56) u120 120),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u65 Z1703 65),(R (R Z5670 u100 100) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2610 u122 122),(R Z7277 u75 75),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3873⟩⟩,⟨⟨⟨Z287,(R (R Z4638 u56 56) u120 120),Z287,Z287⟩,⟨Z1000,(R (R Z5219 u56 56) u120 120),Z1000,Z1000⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5848 u112 112) u124 124),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7728 u44 44),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z459,(R Z4840 u100 100),Z459,Z459⟩,⟨(R u71 Z1158 71),(R Z5354 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2186 u122 122),Z6896,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3475⟩,⟨⟨Z653,Z4952,Z653,Z653⟩,⟨Z1455,(R Z5471 u124 124),Z1455,Z1455⟩,⟨Z2440,Z7111,Z2440,Z2440⟩,Z3713⟩,⟨⟨(R Z859 u89 89),Z5077,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R (R Z1761 u66 66) u100 100),(R (R Z5696 u100 100) u124 124),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R u115 Z2657 115),Z7408,(R u115 Z2657 115),(R u115 Z2657 115)⟩,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4179 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,(R Z5132 u100 100),Z908,Z908⟩,⟨Z1831,(R (R Z5740 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2725,(R Z7484 u44 44),Z2725,Z2725⟩⟩,⟨⟨(R u71 Z321 71),Z4751,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1053,Z5269,Z1053,Z1053⟩,⟨(R u71 Z2022 71),(R Z6759 u75 75),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3319,Z7834,Z3319,Z3319⟩⟩,⟨⟨Z514,(R Z4876 u112 112),Z514,Z514⟩,⟨Z1220,Z5384,Z1220,Z1220⟩,⟨Z2272,Z6941,Z2272,Z2272⟩,Z3564⟩,⟨⟨(R u7 Z710 7),(R (R Z5000 u100 100) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 Z1568 63),(R Z5522 u100 100),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u121 (R u115 Z2535 115) 121),(R Z7168 u44 44),(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4306 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u115 Z952 115),(R Z5174 u112 112),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z1908,Z5775,Z1908,Z1908⟩,⟨(R u62 Z2789 62),Z7602,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4776,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1081,(R Z5294 u112 112),Z1081,Z1081⟩,⟨Z2083,(R Z6835 u44 44),Z2083,Z2083⟩,Z3378⟩,⟨⟨Z585,Z4911,Z585,Z585⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z5415 u56 56) u120 120) u124 124),(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,⟨Z2332,Z7011,Z2332,Z2332⟩,Z3609⟩,⟨⟨Z758,Z5025,Z758,Z758⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R (R (R Z5584 u56 56) u120 120) u124 124),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2579,(R Z7241 u75 75),Z2579,Z2579⟩,Z3835⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R (R (R Z4501 u56 56) u100 100) u120 120),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z980,Z5204,Z980,Z980⟩,⟨Z1945,(R Z5812 u124 124),Z1945,Z1945⟩,⟨(R u57 Z2946 57),(R Z7682 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4801 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5324 u56 56) u120 120),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2145,(R Z6880 u44 44),Z2145,Z2145⟩,Z3445⟩,⟨⟨Z631,(R Z4935 u124 124),Z631,Z631⟩,⟨(R u28 Z1402 28),Z5454,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u62 Z2367 62),(R Z7038 u75 75),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3671⟩,⟨⟨Z811,Z5059,Z811,Z811⟩,⟨Z1715,(R Z5676 u100 100),Z1715,Z1715⟩,⟨(R u115 Z2642 115),(R (R Z7288 u44 44) u75 75),(R u115 Z2642 115),(R u115 Z2642 115)⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z4665 u112 112) u124 124),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1008,Z5226,Z1008,Z1008⟩,⟨(R u7 Z1986 7),(R (R (R Z5860 u56 56) u120 120) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7792 u44 44),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z470,(R (R (R Z4846 u56 56) u100 100) u120 120),Z470,Z470⟩,⟨(R u71 Z1167 71),(R (R (R Z5360 u56 56) u100 100) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2204,Z6900,Z2204,Z2204⟩,Z3500⟩,⟨⟨Z659,Z4958,Z659,Z659⟩,⟨(R Z1472 u61 61),(R Z5481 u112 112),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7120,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3722⟩,⟨⟨Z877,Z5082,Z877,Z877⟩,⟨Z1787,Z5709,Z1787,Z1787⟩,⟨(R u115 Z2661 115),Z7436,(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4243 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z915 u66 66),Z5138,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1871,Z5753,Z1871,Z1871⟩,⟨(R Z2741 u61 61),(R Z7518 u44 44),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4756 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1060,(R (R Z5274 u56 56) u120 120),Z1060,Z1060⟩,⟨Z2035,Z6785,Z2035,Z2035⟩,⟨Z3326,(R Z7845 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z519,(R Z4883 u112 112),Z519,Z519⟩,⟨(R u57 Z1239 57),(R Z5390 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6971,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3570⟩,⟨⟨(R u7 Z719 7),Z5008,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1580 96),(R Z5528 u100 100),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 (R u115 Z2544 115) 121),(R Z7195 u75 75),(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4358 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u115 Z961 115),(R Z5181 u124 124),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R Z1919 u69 69),(R Z5784 u124 124),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u63 Z2839 63),(R Z7623 u44 44),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4781 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1098,(R (R Z5300 u56 56) u120 120),Z1098,Z1098⟩,⟨(R u57 Z2099 57),(R Z6859 u44 44),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3386⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R (R Z4918 u56 56) u120 120),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R u28 Z1346 28),(R Z5424 u112 112),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7018 u44 44),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3620⟩,⟨⟨(R Z779 u32 32),(R (R Z5033 u56 56) u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u1 Z1675 1),(R Z5657 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2585,(R Z7262 u75 75),Z2585,Z2585⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4541 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z984 28),(R Z5210 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1951,(R (R Z5821 u112 112) u124 124),Z1951,Z1951⟩,⟨(R u121 Z2956 121),(R Z7708 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4809,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1137 7),Z5330,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2160 u44 44),Z6887,(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3451⟩,⟨⟨Z641,Z4941,Z641,Z641⟩,⟨(R u28 Z1409 28),(R (R Z5461 u56 56) u120 120),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u63 Z2404 63),(R Z7064 u44 44),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3689⟩,⟨⟨(R u1 Z825 1),Z5065,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1729,(R Z5681 u100 100),Z1729,Z1729⟩,⟨(R u115 Z2646 115),(R Z7349 u44 44),(R u115 Z2646 115),(R u115 Z2646 115)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R (R Z4721 u56 56) u120 120) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1017 u92 92),(R Z5233 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1993 7),(R Z6085 u44 44),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3060 121),Z7801,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z478,(R Z4852 u112 112),Z478,Z478⟩,⟨(R u71 Z1174 71),Z5369,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2212 u44 44),(R Z6909 u75 75),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3506⟩,⟨⟨Z677,Z4969,Z677,Z677⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5486 u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2463,Z7127,Z2463,Z2463⟩,Z3738⟩,⟨⟨Z884,Z5092,Z884,Z884⟩,⟨(R Z1791 u51 51),(R (R Z5714 u56 56) u120 120),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u115 Z2665 115),(R Z7464 u44 44),(R u115 Z2665 115),(R u115 Z2665 115)⟩,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4126,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z894,(R (R Z5112 u56 56) u120 120),Z894,Z894⟩,⟨Z1819,Z5728,Z1819,Z1819⟩,⟨Z2686,Z7471,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z312 7),Z4736,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1023,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1023,Z1023⟩,⟨(R u71 Z2010 71),Z6740,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z3193 62),(R Z7812 u44 44),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z488 u66 66),Z4862,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5375 u112 112),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2223,(R Z6916 u75 75),Z2223,Z2223⟩,Z3534⟩,⟨⟨Z689,(R Z4977 u124 124),Z689,Z689⟩,⟨(R u62 Z1510 62),Z5495,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7153,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4266 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z941 u51 51),(R Z5150 u112 112),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨Z1897,(R Z5761 u112 112),Z1897,Z1897⟩,⟨(R (R Z2767 u118 118) u125 125),Z7559,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z334,(R (R Z4765 u56 56) u120 120),Z334,Z334⟩,⟨(R Z1073 u69 69),(R (R Z5282 u56 56) u120 120),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z2055 u56 56),(R Z6802 u44 44),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3355⟩,⟨⟨(R u28 Z552 28),(R (R Z4898 u56 56) u120 120),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1299 28),(R (R (R Z5400 u56 56) u112 112) u120 120),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2308,Z6981,Z2308,Z2308⟩,Z3586⟩,⟨⟨(R u71 Z733 71),(R Z5014 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1590,(R Z5544 u112 112),Z1590,Z1590⟩,⟨Z2560,(R Z7203 u75 75),Z2560,Z2560⟩,Z3806⟩⟩,⟨⟨⟨Z162,(R Z4414 u124 124),Z162,Z162⟩,⟨Z973,(R Z5196 u100 100),Z973,Z973⟩,⟨Z1924,(R Z5794 u124 124),Z1924,Z1924⟩,⟨(R (R Z2875 u120 120) u127 127),Z7638,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4789,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1103,Z5313,Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z6866,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3424⟩,⟨⟨Z609,(R Z4925 u100 100),Z609,Z609⟩,⟨(R (R (R Z1388 u75 75) u89 89) u92 92),(R Z5444 u100 100),(R (R (R Z1388 u75 75) u89 89) u92 92),(R (R (R Z1388 u75 75) u89 89) u92 92)⟩,⟨(R u62 Z2354 62),(R Z7027 u44 44),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3647⟩,⟨⟨(R u96 Z787 96),(R (R Z5040 u112 112) u124 124),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u65 Z1698 65),(R Z5666 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,(R Z7273 u75 75),Z2602,Z2602⟩,Z3863⟩⟩,⟨⟨⟨Z268,(R (R Z4610 u56 56) u120 120),Z268,Z268⟩,⟨(R u28 Z990 28),(R Z5215 u112 112),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1973 u118 118),(R (R (R Z5835 u56 56) u120 120) u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7723 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z452,Z4822,Z452,Z452⟩,⟨(R u7 Z1146 7),(R Z5338 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,Z6893,Z2177,Z2177⟩,Z3471⟩,⟨⟨(R Z650 u69 69),Z4948,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R u28 Z1419 28) u32 32),Z5467,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u63 Z2413 63),Z7081,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3708⟩,⟨⟨(R u65 Z849 65),Z5073,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120),Z1746,Z1746⟩,⟨(R u115 Z2652 115),(R Z7392 u44 44),(R u115 Z2652 115),(R u115 Z2652 115)⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4154,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z901,(R Z5129 u100 100),Z901,Z901⟩,⟨Z1825,(R Z5734 u112 112),Z1825,Z1825⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),Z7481,(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4744 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1047,(R (R Z5265 u56 56) u120 120),Z1047,Z1047⟩,⟨(R u71 Z2018 71),(R Z6749 u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7827 u44 44),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z500,Z4868,Z500,Z500⟩,⟨(R u96 Z1210 96),(R Z5380 u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2239 u75 75),Z6935,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3550⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4996 u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1521 u32 32),(R Z5504 u124 124),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u57 Z2515 57),Z7165,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4301 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u115 Z947 115),(R Z5163 u124 124),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨Z1902,(R Z5770 u112 112),Z1902,Z1902⟩,⟨(R u62 Z2777 62),(R Z7584 u44 44),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4770,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1077,(R (R Z5289 u56 56) u120 120),Z1077,Z1077⟩,⟨(R (R Z2080 u112 112) u120 120),Z6815,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3373⟩,⟨⟨(R u28 Z560 28),Z4907,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1313,(R Z5406 u124 124),Z1313,Z1313⟩,⟨(R Z2318 u61 61),Z6987,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3596⟩,⟨⟨(R u71 Z746 71),(R Z5019 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R (R Z5569 u56 56) u112 112) u120 120),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2566,(R Z7227 u75 75),Z2566,Z2566⟩,Z3825⟩⟩,⟨⟨⟨Z166,(R Z4482 u100 100),Z166,Z166⟩,⟨Z977,Z5200,Z977,Z977⟩,⟨Z1931,Z5803,Z1931,Z1931⟩,⟨(R u57 Z2940 57),Z7670,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4796 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5319,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2126 121),Z6876,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3430⟩,⟨⟨Z626,(R Z4930 u112 112),Z626,Z626⟩,⟨(R u28 Z1396 28),(R Z5450 u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 Z2362 62),(R Z7031 u44 44),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3663⟩,⟨⟨(R u96 Z798 96),(R Z5052 u124 124),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u65 Z1704 65),(R Z5672 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7278 u75 75),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3874⟩⟩,⟨⟨⟨Z288,(R (R Z4639 u56 56) u120 120),Z288,Z288⟩,⟨Z1002,(R Z5220 u124 124),Z1002,Z1002⟩,⟨Z1977,(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),Z1977,Z1977⟩,⟨(R u57 Z3021 57),(R Z7729 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z461,(R Z4841 u100 100),Z461,Z461⟩,⟨(R u71 Z1161 71),(R Z5355 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6897 u44 44),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3489⟩,⟨⟨Z654,Z4955,Z654,Z654⟩,⟨Z1461,Z5475,Z1461,Z1461⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z7114 u44 44),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3715⟩,⟨⟨Z864,Z5078,Z864,Z864⟩,⟨(R (R Z1762 u66 66) u100 100),(R (R (R Z5702 u56 56) u100 100) u120 120),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R u115 Z2658 115),Z7423,(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4238,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z911 u66 66),(R Z5134 u100 100),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1834,(R (R Z5747 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2731,(R Z7485 u44 44),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z322 71),Z4752,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1054,(R Z5270 u112 112),Z1054,Z1054⟩,⟨(R u71 Z2023 71),(R (R Z6760 u44 44) u75 75),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3321,(R Z7838 u44 44),Z3321,Z3321⟩⟩,⟨⟨Z515,Z4877,Z515,Z515⟩,⟨(R u96 Z1222 96),Z5386,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z6942 u44 44),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3566⟩,⟨⟨(R u7 Z713 7),Z5002,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 Z1571 63),(R Z5524 u100 100),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u121 Z2538 121),(R Z7179 u75 75),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z954,(R (R (R Z5175 u56 56) u112 112) u120 120),Z954,Z954⟩,⟨Z1909,(R (R Z5776 u56 56) u120 120),Z1909,Z1909⟩,⟨(R u62 Z2790 62),(R Z7608 u44 44),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4777 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1082,(R (R (R Z5295 u56 56) u112 112) u120 120),Z1082,Z1082⟩,⟨(R u57 Z2086 57),Z6837,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3382⟩,⟨⟨Z587,Z4913,Z587,Z587⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5419 u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2334,(R Z7012 u44 44),Z2334,Z2334⟩,Z3610⟩,⟨⟨Z771,(R (R Z5026 u56 56) u120 120),Z771,Z771⟩,⟨Z1659,(R Z5653 u100 100),Z1659,Z1659⟩,⟨Z2581,(R (R Z7244 u44 44) u75 75),Z2581,Z2581⟩,Z3837⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R (R (R Z4502 u56 56) u100 100) u120 120),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R u28 Z981 28),(R (R Z5205 u56 56) u120 120),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1948,(R (R (R Z5814 u56 56) u120 120) u124 124),Z1948,Z1948⟩,⟨(R u57 Z2947 57),(R Z7683 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4802,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1129,(R Z5325 u124 124),Z1129,Z1129⟩,⟨Z2154,(R Z6884 u75 75),Z2154,Z2154⟩,Z3446⟩,⟨⟨Z632,Z4937,Z632,Z632⟩,⟨(R u28 Z1403 28),Z5456,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u62 Z2368 62),(R Z7046 u75 75),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3672⟩,⟨⟨(R u1 Z814 1),(R Z5061 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,(R (R (R Z5677 u56 56) u100 100) u120 120),Z1723,Z1723⟩,⟨(R u115 Z2643 115),(R (R Z7289 u44 44) u75 75),(R u115 Z2643 115),(R u115 Z2643 115)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z4667 u112 112) u124 124),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1009,(R Z5228 u112 112),Z1009,Z1009⟩,⟨(R u7 Z1987 7),(R (R (R Z5869 u56 56) u120 120) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),(R Z7793 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z472,(R (R Z4847 u100 100) u124 124),Z472,Z472⟩,⟨(R u71 Z1169 71),Z5363,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,(R Z6903 u75 75),Z2207,Z2207⟩,Z3501⟩,⟨⟨Z663,(R Z4959 u112 112),Z663,Z663⟩,⟨Z1487,Z5482,Z1487,Z1487⟩,⟨(R (R Z2452 u112 112) u127 127),Z7121,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3733⟩,⟨⟨Z879,(R (R Z5085 u56 56) u120 120),Z879,Z879⟩,⟨(R Z1788 u51 51),(R Z5710 u112 112),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u115 Z2662 115),Z7437,(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4254,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z916 u66 66),(R Z5141 u112 112),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1879,(R Z5754 u112 112),Z1879,Z1879⟩,⟨(R Z2744 u61 61),Z7536,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z4758,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1064,(R Z5275 u124 124),Z1064,Z1064⟩,⟨Z2041,Z6786,Z2041,Z2041⟩,⟨Z3328,(R Z7849 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z546,(R (R (R Z4886 u56 56) u112 112) u120 120),Z546,Z546⟩,⟨(R u57 Z1242 57),Z5391,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),Z6974,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3581⟩,⟨⟨(R u7 Z720 7),(R (R Z5009 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1581 96),(R (R (R Z5529 u56 56) u100 100) u120 120),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 (R u115 Z2547 115) 121),(R Z7197 u75 75),(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,Z3795⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4359 u56 56) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z964,(R (R Z5187 u56 56) u120 120),Z964,Z964⟩,⟨(R Z1920 u69 69),(R (R (R Z5786 u56 56) u120 120) u124 124),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u63 Z2840 63),(R Z7627 u44 44),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4782 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1099,(R Z5301 u124 124),Z1099,Z1099⟩,⟨(R u57 Z2102 57),Z6860,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3388⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R Z4919 u124 124),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R u28 Z1347 28),Z5425,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7021,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3632⟩,⟨⟨(R Z781 u32 32),(R Z5034 u124 124),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u65 Z1689 65),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2586,(R Z7265 u75 75),Z2586,Z2586⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4558,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z986,Z5211,Z986,Z986⟩,⟨Z1954,Z5824,Z1954,Z1954⟩,⟨(R u121 Z2961 121),Z7713,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4810 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1139 7),Z5332,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2161,Z6888,Z2161,Z2161⟩,Z3452⟩,⟨⟨Z644,Z4942,Z644,Z644⟩,⟨(R u28 Z1410 28),(R Z5462 u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u63 Z2407 63),Z7074,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3691⟩,⟨⟨(R u1 Z827 1),(R Z5066 u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1732,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1732,Z1732⟩,⟨(R u115 Z2647 115),Z7367,(R u115 Z2647 115),(R u115 Z2647 115)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R (R Z4722 u56 56) u120 120) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1018 u92 92),(R Z5250 u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1995 7),Z6713,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7802,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z479,(R (R Z4856 u56 56) u120 120),Z479,Z479⟩,⟨(R u71 Z1175 71),(R (R Z5370 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2216,(R Z6910 u75 75),Z2216,Z2216⟩,Z3519⟩,⟨⟨Z678,Z4971,Z678,Z678⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z5488 u112 112),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2469,Z7145,Z2469,Z2469⟩,Z3739⟩,⟨⟨Z886,(R Z5095 u112 112),Z886,Z886⟩,⟨(R u115 Z1803 115),(R Z5715 u124 124),(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨Z2666,Z7465,Z2666,Z2666⟩,Z4086⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36154 ok36154)
