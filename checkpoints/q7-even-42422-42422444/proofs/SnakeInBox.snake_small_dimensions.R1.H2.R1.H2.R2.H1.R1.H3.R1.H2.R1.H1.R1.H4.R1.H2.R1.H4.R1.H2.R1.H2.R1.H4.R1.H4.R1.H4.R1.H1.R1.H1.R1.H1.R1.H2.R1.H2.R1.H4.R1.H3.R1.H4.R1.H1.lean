import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s38188 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 127555698245674) (lf 90117)) (node (lf 12953329823) (lf 8412490000317058220056) (lf 12953329823) (lf 12953329823)) (node (lf 106115557105825) (lf 9150620988537844842550) (lf 106115557105825) (lf 106115557105825)) (node (lf 195719848542276) (lf 7231889363602151653384) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 110511187370117) (lf 109960223064075) (lf 110511187370117) (lf 110511187370117)) (node (lf 1035927981531652230) (lf 126450682724392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1477224663142154308) (lf 8486484168583169130568) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 17114718439) (lf 828755799320117260) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940553) (lf 116557292929076) (lf 14026940553) (lf 14026940553)) (node (lf 105564995944592) (lf 8264961094718503436332) (lf 105564995944592) (lf 105564995944592)) (node (lf 12396644407632502259728) (lf 134705744805900) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 69826438225983) (lf 8781532965983954173972) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12416393365) (lf 1035937874518523976) (lf 12416393365) (lf 12416393365)) (node (lf 103916399583387) (lf 1008916274136809524) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711753881) (lf 134705745477726) (lf 16711753881) (lf 16711753881)) (node (lf 3326231) (lf 891809493980594208) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1138823) (lf 3244369) (lf 1071965574777389126) (lf 1138823)) (node (lf 6644097059) (lf 7084387477402337886232) (lf 6644097059) (lf 6644097059)) (node (lf 6644359235) (lf 8412670162993851039802) (lf 6644359235) (lf 6644359235)) (node (lf 13208400242012121219142) (lf 999900281473581064) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1663115) (lf 1008889888475185176) (lf 1663115) (lf 1663115)) (node (lf 11745452195) (lf 1008908577555300392) (lf 11745452195) (lf 11745452195)) (node (lf 128106595131529) (lf 8412724220483030745172) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023669) (lf 792716007721582612) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 864791188308672523) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 9150449846254446313516) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728659) (lf 134702523744288) (lf 1728659) (lf 1728659)) (node (lf 1153061708313116862) (lf 828752501456273430) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 120409073901723) (lf 1117009265149542484) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356244535) (lf 1026943867054456884) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 6051198663690790535176) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 8781532972581023940640) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3359079) (lf 999913478834339920) (lf 1409392645)) (node (lf 29139809902597) (lf 8486403077401597247512) (lf 29139809902597) (lf 29139809902597)) (node (lf 125907571876035) (lf 9372062984415078187066) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143297191) (lf 1044957168468213768) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647185) (lf 123154362794024) (lf 647185) (lf 647185)) (node (lf 103915728511141) (lf 1144024264971190312) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027415693) (lf 9371972930014716657754) (lf 14027415693) (lf 14027415693)) (node (lf 8121147495) (lf 8191075026037589147668) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256524826167014998022) (lf 954865384644313146) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 135802102669479) (lf 9150566939844758159404) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827015) (lf 134705745002532) (lf 1827015) (lf 1827015)) (node (lf 3326211) (lf 999900282413105174) (lf 3326211) (lf 3326211))) (node (node (lf 103364428988556) (lf 1117015861950873696) (lf 103364428988556) (lf 103364428988556)) (node (lf 106115691372703) (lf 7379562420672666271798) (lf 106115691372703) (lf 106115691372703)) (node (lf 140202699612367) (lf 7305586267904576503816) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440941) (lf 891813892295540772) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 30239321546787) (lf 864785690750451752) (lf 30239321546787) (lf 30239321546787)) (node (lf 98531217785703672605851654) (lf 8412724209487914467392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080077512) (lf 8781316788803793485836) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1695903) (lf 954857684640038923) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 1144039658134208552) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 1103469878763061256) (lf 6375989319) (lf 6375989319)) (node (lf 25233924214) (lf 855780696156258324) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143619751945) (lf 981890277923356683) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184537) (lf 1144014369366392884) (lf 136902151184537) (lf 136902151184537)) (node (lf 2040021) (lf 134706147754094) (lf 2040021) (lf 2040021)) (node (lf 3260685) (lf 7453223280784909303834) (lf 3260685) (lf 3260685))) (node (node (lf 14966595743) (lf 837753097467265048) (lf 14966595743) (lf 14966595743)) (node (lf 9371806279240076607646) (lf 8412670160794827784246) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15101206689) (lf 7453205256490795139080) (lf 15101206689) (lf 15101206689)) (node (lf 3522875) (lf 855785095410728998) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155659) (lf 3227975) (lf 114361558761552) (lf 155659)) (node (lf 12953329817) (lf 837753097467363352) (lf 12953329817) (lf 12953329817)) (node (lf 141300197630113) (lf 7822284280641524072506) (lf 141300197630113) (lf 141300197630113)) (node (lf 195719848296484) (lf 101166882029576) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 900799099506311300) (lf 83572212170776) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 162730472685576) (lf 900819985864507432) (lf 162730472685576) (lf 162730472685576)) (node (lf 128106595147973) (lf 8486511190180933402696) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114718383) (lf 891809492638416908) (lf 17114718383) (lf 17114718383))) (node (node (lf 7674638256168252833928) (lf 123154362794036) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3557187619) (lf 7379535393577343860780) (lf 3557187619) (lf 3557187619)) (node (lf 14027399313) (lf 1103489670777962516) (lf 14027399313) (lf 14027399313)) (node (lf 1720444884026638398) (lf 1044943975133790228) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12416393353) (lf 1144024264971190279) (lf 12416393353) (lf 12416393353)) (node (lf 855787295844221098) (lf 1144024264971190324) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 52232909905995) (lf 5903588682303826657288) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162395) (lf 882806692772347936) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3277151) (lf 936853188446388286) (lf 1204363)) (node (lf 15235063971) (lf 8264979098121896673304) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 8265123232001670463546) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643239) (lf 7674701293364533772296) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 9887652990688889487364) (lf 1116976279532273688) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1417261) (lf 900825483422728232) (lf 1417261) (lf 1417261)) (node (lf 15638012041) (lf 8486529211176512684116) (lf 15638012041) (lf 15638012041)) (node (lf 2023651) (lf 7674521155976508391444) (lf 2023651) (lf 2023651))) (node (node (lf 46732801155093) (lf 954863185889493046) (lf 46732801155093) (lf 46732801155093)) (node (lf 30239992635415) (lf 8412616112101741101100) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933445) (lf 1103496268653133856) (lf 5704933445) (lf 5704933445)) (node (lf 17249067201) (lf 7010510428015306260502) (lf 17249067201) (lf 17249067201))) (node (node (lf 10805797005) (lf 1026940568519524363) (lf 10805797005) (lf 10805797005)) (node (lf 35738356211759) (lf 1035953265466703924) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913288357932668928030) (lf 7010429355525432049672) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3309863) (lf 1044946174962384928) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 7305793463174249873470) (lf 4630683653)) (node (lf 55528894341157) (lf 8486484142194890063896) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295834821) (lf 9150485886046581620800) (lf 14295834821) (lf 14295834821)) (node (lf 8781695141208057757862) (lf 6051198665889813790732) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187979) (lf 126453166161960) (lf 1187979) (lf 1187979)) (node (lf 846773498580123812) (lf 1035944469373550632) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114362766885004) (lf 8486529217773582450784) (lf 114362766885004) (lf 114362766885004)) (node (lf 7986798647) (lf 7305649324896429572116) (lf 7986798647) (lf 7986798647))) (node (node (lf 100615582834835) (lf 981886979388424203) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 9150593961442522431532) (lf 105015642742935) (lf 105015642742935)) (node (lf 1630359) (lf 1103490771497566246) (lf 1630359) (lf 1630359)) (node (lf 3514795) (lf 8781505945485701529622) (lf 3514795) (lf 3514795))) (node (node (lf 2214846487) (lf 1035953265466703883) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309487) (lf 8412580088802280210486) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 828747002958528520) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 7674728330355460833316) (lf 3391797) (lf 3391797)))) (node (node (node (lf 581639) (lf 3506553) (lf 581639) (lf 581639)) (node (lf 30239724199971) (lf 1008900880973791272) (lf 30239724199971) (lf 30239724199971)) (node (lf 113812943986883) (lf 8486529200181396406336) (lf 113812943986883) (lf 113812943986883)) (node (lf 15235375275) (lf 1044917586317459468) (lf 15235375275) (lf 15235375275))) (node (node (lf 1140957193) (lf 1026915279751708683) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 900814488306352172) (lf 12819226795) (lf 12819226795)) (node (lf 14027448519) (lf 1103486371437723656) (lf 14027448519) (lf 14027448519)) (node (lf 16712130793) (lf 936845489449074708) (lf 16712130793) (lf 16712130793))) (node (node (lf 101715094462613) (lf 1035933474257109003) (lf 101715094462613) (lf 101715094462613)) (node (lf 136351858475160) (lf 1035930175722176564) (lf 136351858475160) (lf 136351858475160)) (node (lf 1843353) (lf 134704134553680) (lf 1843353) (lf 1843353)) (node (lf 3211535) (lf 999900282681540634) (lf 3211535) (lf 3211535))) (node (node (lf 12819095703) (lf 981868287690604568) (lf 12819095703) (lf 12819095703)) (node (lf 21475368992) (lf 8265123229802647207990) (lf 21475368992) (lf 21475368992)) (node (lf 1859683) (lf 828752500516749320) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 936849888703545382) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548883) (lf 3408201) (lf 891817191635730494) (lf 548883)) (node (lf 15101075617) (lf 981868287690702872) (lf 15101075617) (lf 15101075617)) (node (lf 9445602264933595480224) (lf 7822320309438543102010) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108474179749) (lf 909823890879496200) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1138699) (lf 837753097467133959) (lf 1138699) (lf 1138699)) (node (lf 10994466657705893576714) (lf 1026920777309929512) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912455614601) (lf 9150611991234194735176) (lf 114912455614601) (lf 114912455614601)) (node (lf 3014766) (lf 999900281742016524) (lf 3014766) (lf 3014766))) (node (node (lf 1812127763) (lf 126450682724363) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 8486340038001930223660) (lf 12282388643) (lf 12282388643)) (node (lf 6107603027) (lf 134701986791446) (lf 6107603027) (lf 6107603027)) (node (lf 141304358756543) (lf 1044949472692011028) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10404368998033136959498) (lf 981901276328181844) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 855786745484361882) (lf 1035944469373550644) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120410684874907) (lf 7231754255613330292744) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293467) (lf 127555698163744) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 3440993) (lf 999906881764573252) (lf 1597587)) (node (lf 12013887651) (lf 9371783742546483036184) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 8412724206189379584058) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 7674737322161552801800) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187981) (lf 100064618266664) (lf 1187981) (lf 1187981)) (node (lf 164929764409356) (lf 1026926274868150312) (lf 164929764409356) (lf 164929764409356)) (node (lf 14698537163) (lf 9371981933915436531796) (lf 14698537163) (lf 14698537163)) (node (lf 1859763) (lf 7453178241490100633620) (lf 1859763) (lf 1859763))) (node (node (lf 14295408787) (lf 1008906381418037302) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503578662) (lf 8265096202707324796972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916741) (lf 1103473179177041956) (lf 14295916741) (lf 14295916741)) (node (lf 1157564758855778496) (lf 855780696290476054) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 12684845197) (lf 1117012563415990362) (lf 12684845197) (lf 12684845197)) (node (lf 96114251527134608856891438) (lf 1144040757645852724) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 140202833862875) (lf 7674512142180183867400) (lf 140202833862875) (lf 140202833862875)) (node (lf 3457321) (lf 828753601907441700) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221568645) (lf 3408241) (lf 7674737355146901635140) (lf 13221568645)) (node (lf 94569074278532) (lf 9150593950447406153752) (lf 94569074278532) (lf 94569074278532)) (node (lf 15369674949) (lf 8412670166292385923136) (lf 15369674949) (lf 15369674949)) (node (lf 136904835916005) (lf 828743704692031500) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695889) (lf 139646432772103) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 1026940568519524392) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 9372063005305799114848) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 792724803814735892) (lf 16712130743) (lf 16712130743))) (node (node (lf 100615985488019) (lf 1026922976333217803) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 9150620983040286703660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14161600663) (lf 134701986955306) (lf 14161600663) (lf 14161600663)) (node (lf 3211529) (lf 1044942875756363798) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 1117019160485757030) (lf 4228112411) (lf 4228112411)) (node (lf 140200551866527) (lf 8043681236124437119030) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510223393) (lf 7674539163777948139528) (lf 6510223393) (lf 6510223393)) (node (lf 3522869) (lf 1044949473765752868) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 88859811120682653817520134) (lf 100059182432296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503794375) (lf 9372062987713613070400) (lf 15503794375) (lf 15503794375)) (node (lf 15168258218) (lf 828750301761896460) (lf 15168258218) (lf 15168258218))) (node (node (lf 5435957257) (lf 100059182432267) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 1026915279751774252) (lf 16040583343) (lf 16040583343)) (node (lf 14966972619) (lf 1103496267042521096) (lf 14966972619) (lf 14966972619)) (node (lf 17249018041) (lf 909828289731313684) (lf 17249018041) (lf 17249018041))) (node (node (lf 10805780631) (lf 1144019866924613643) (lf 10805780631) (lf 10805780631)) (node (lf 34638576050203) (lf 981890277923356724) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101239497) (lf 134705745215550) (lf 15101239497) (lf 15101239497)) (node (lf 3326223) (lf 828752502127362080) (lf 3326223) (lf 3326223))) (node (node (lf 1318945) (lf 1143997876691861528) (lf 1318945) (lf 1318945)) (node (lf 106115691389105) (lf 9371927874227233570870) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 828753600028393480) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 7305793449980110340134) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 999906881227702340) (lf 1138821)) (node (lf 2617548835) (lf 1116976278525083672) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 9150485882748046737466) (lf 4765294659) (lf 4765294659)) (node (lf 1099005867796758692) (lf 882806691161735176) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 614411) (lf 864774695634010123) (lf 614411) (lf 614411)) (node (lf 102815948431523) (lf 864793387331960872) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027399365) (lf 8412697198885266473044) (lf 14027399365) (lf 14027399365)) (node (lf 974899) (lf 8781532961585907662860) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 139647037456436) (lf 14161191059) (lf 14161191059)) (node (lf 837769598262853778) (lf 7822284272944942678060) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14295916739) (lf 1103490770423824406) (lf 14295916739) (lf 14295916739)) (node (lf 140203773386943) (lf 792721505414021142) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14698143899) (lf 1035944471588290644) (lf 14698143899) (lf 14698143899)) (node (lf 12953559213) (lf 1026940568519524404) (lf 12953559213) (lf 12953559213)) (node (lf 120410617757850) (lf 1044912088490803208) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244321) (lf 7305793446681575456800) (lf 3244321) (lf 3244321)))) (node (node (node (lf 872488965) (lf 3391845) (lf 127556637884486) (lf 872488965)) (node (lf 55528894275619) (lf 7822320290746845429784) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953868501719538221060) (lf 8486529196882861523002) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407143526567) (lf 7674755336560062316552) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11610988677) (lf 109960223064104) (lf 11610988677) (lf 11610988677)) (node (lf 103915728511147) (lf 981894675969933352) (lf 103915728511147) (lf 103915728511147)) (node (lf 1794251) (lf 9150593986731289870426) (lf 1794251) (lf 1794251)) (node (lf 2007269) (lf 828750302298767380) (lf 2007269) (lf 2007269))) (node (node (lf 954846693886673028) (lf 1116992772475125814) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107957911) (lf 9371900847131911159852) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098995421161226388) (lf 1103489671851704356) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227907) (lf 999895884366594070) (lf 3227907) (lf 3227907))) (node (node (lf 12684796045) (lf 1026943869403299936) (lf 12684796045) (lf 12684796045)) (node (lf 106115691405487) (lf 8043618185729653817398) (lf 106115691405487) (lf 106115691405487)) (node (lf 140202833862815) (lf 5903633718300100444168) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260715) (lf 891809494249029668) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074183301) (lf 3539313) (lf 1044949475913236548) (lf 11074183301)) (node (lf 1026915284114751620) (lf 9372062965723380514840) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670170696942895236) (lf 8265123235300205346880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136355080093924) (lf 7453151215494289850380) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1302663) (lf 864785690750451723) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 1035951066443415592) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 9372063008604333998182) (lf 7449747535) (lf 7449747535)) (node (lf 2023655) (lf 7674593213570546450452) (lf 2023655) (lf 2023655))) (node (node (lf 1253401) (lf 1116994970222805003) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 981884780365135924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577519767) (lf 134703463399494) (lf 16577519767) (lf 16577519767)) (node (lf 3326217) (lf 7674755344256643710998) (lf 3326217) (lf 3326217))) (node (node (lf 6375858207) (lf 1144050653854679160) (lf 6375858207) (lf 6375858207)) (node (lf 9371810785588751548590) (lf 9150485880549023481910) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15101321377) (lf 792721504474497032) (lf 15101321377) (lf 15101321377)) (node (lf 3359035) (lf 909823892892762150) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79790579942186610048679940) (lf 3441023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 116553870114856) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 9150539933640156676168) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927759) (lf 7674584201973245181964) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456909) (lf 105557411659787) (lf 11879456909) (lf 11879456909)) (node (lf 105564995961004) (lf 6863008545114027376684) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040845519) (lf 1103463281961631756) (lf 16040845519) (lf 16040845519)) (node (lf 2105533) (lf 1044939577087213588) (lf 2105533) (lf 2105533))) (node (node (lf 88520954912905) (lf 981894679258415176) (lf 88520954912905) (lf 88520954912905)) (node (lf 1414162721943142426) (lf 1116998268757737524) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14295834777) (lf 1103496271203270726) (lf 14295834777) (lf 14295834777)) (node (lf 3211543) (lf 1044926383752790048) (lf 3211543) (lf 3211543))) (node (node (lf 10625756950164884619280) (lf 7379472332187444281368) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 141300197744817) (lf 9371954895824997842998) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007331) (lf 7674593206973476683784) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 1044943976341749798) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 104465954111550) (lf 155653)) (node (lf 15100813471) (lf 9150359763266782461976) (lf 15100813471) (lf 15100813471)) (node (lf 106115288670369) (lf 9371981917422762115126) (lf 106115288670369) (lf 106115288670369)) (node (lf 195719848542244) (lf 7305676339897124077576) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 110511187435657) (lf 123154362793995) (lf 110511187435657) (lf 110511187435657)) (node (lf 8486322024707295297670) (lf 136347495333928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1477224663142137864) (lf 9150566955237920948296) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16040911055) (lf 101166882062348) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879587985) (lf 116553870114827) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 8412535047308448284716) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 1103473178103300116) (lf 14027448521) (lf 14027448521)) (node (lf 1720444884563640414) (lf 7453376399873705295892) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 101715631349897) (lf 1035937872303685643) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015911276715) (lf 1026930672914726964) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117015867118911640) (lf 134706148212846) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3408153) (lf 936845490254381088) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1204359) (lf 3342673) (lf 127557308907600) (lf 1204359)) (node (lf 11208532131) (lf 7379535382582227583000) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 8486457139288823463994) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219110) (lf 127555697967112) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1155085) (lf 1026904286984699928) (lf 1155085) (lf 1155085)) (node (lf 12550791339) (lf 1026922976333217832) (lf 12550791339) (lf 12550791339)) (node (lf 15638077641) (lf 8486511196778003169364) (lf 15638077641) (lf 15638077641)) (node (lf 2007267) (lf 828744804740546580) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 900819990092513334) (lf 14161240211) (lf 14161240211)) (node (lf 169328347742228) (lf 7822320301741961707564) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698569923) (lf 1103486373048336416) (lf 14698569923) (lf 14698569923)) (node (lf 1148553160883421374) (lf 7674584207470803320854) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 120409073868947) (lf 1144030862645379156) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244527) (lf 1035951066443415604) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825498701915) (lf 6124985639985762959368) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211559) (lf 7674737335355692335136) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3424615) (lf 127557308973136) (lf 2483134469)) (node (lf 55528894308389) (lf 9150485864056349065240) (lf 55528894308389) (lf 55528894308389)) (node (lf 14295802051) (lf 7822320312737077985344) (lf 14295802051) (lf 14295802051)) (node (lf 135805189808295) (lf 5534689831825006821388) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385055) (lf 123154631229480) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 981901273039798312) (lf 97318390243469) (lf 97318390243469)) (node (lf 13624713357) (lf 9150621008329054142554) (lf 13624713357) (lf 13624713357)) (node (lf 8121147447) (lf 1044923084412551188) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632912558071889926) (lf 954865381221548043) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015642841255) (lf 9371927868729675431980) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023647) (lf 134701986922534) (lf 2023647) (lf 2023647)) (node (lf 3350935) (lf 127555698081814) (lf 3350935) (lf 3350935))) (node (node (lf 103364831641740) (lf 1117015860944044043) (lf 103364831641740) (lf 103364831641740)) (node (lf 140200686117047) (lf 7822284278442500816950) (lf 140200686117047) (lf 140200686117047)) (node (lf 17114587343) (lf 7674521149379438624776) (lf 17114587343) (lf 17114587343)) (node (lf 3457325) (lf 936849888569327652) (lf 3457325) (lf 3457325)))) (node (node (node (lf 73735) (lf 3424633) (lf 73735) (lf 73735)) (node (lf 30239724216359) (lf 900814488306286632) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736542807803314182) (lf 8486511185782886891584) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040878283) (lf 792716007184711692) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695919) (lf 981879282806915083) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 1117019159478976552) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 1103473177297993736) (lf 7449731143) (lf 7449731143)) (node (lf 25233924214) (lf 882802293920530452) (lf 25233924214) (lf 25233924214))) (node (node (lf 1261021641035644936) (lf 1008911878707740736) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105565532897432) (lf 900822184887795764) (lf 105565532897432) (lf 105565532897432)) (node (lf 1745049) (lf 134702926594110) (lf 1745049) (lf 1745049)) (node (lf 3293453) (lf 828753601236353050) (lf 3293453) (lf 3293453))) (node (node (lf 10671579287) (lf 864774695634141208) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 8486457137089800208438) (lf 1581121) (lf 1581121)) (node (lf 17248821409) (lf 7674566185375712411656) (lf 17248821409) (lf 17248821409)) (node (lf 3162431) (lf 882806693175001126) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 286731) (lf 3260743) (lf 122058140155998) (lf 286731)) (node (lf 15100813465) (lf 864774695634239512) (lf 15100813465) (lf 15100813465)) (node (lf 7121298999747529801888) (lf 8265006138411358617658) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108474425541) (lf 855780695350951944) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 900803497552822404) (lf 83571943833624) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 162730472669192) (lf 954863182198259752) (lf 162730472669192) (lf 162730472669192)) (node (lf 110514274869385) (lf 9150593976835685220424) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203773452495) (lf 127555161128972) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1204243) (lf 123154631229492) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 7822257251347178405932) (lf 3557187603) (lf 3557187603)) (node (lf 15101206673) (lf 1103490770289606676) (lf 15101206673) (lf 15101206673)) (node (lf 141304358953151) (lf 8781541973183208931348) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 6789122479188201341064) (lf 1144024265575612488) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855787295844221082) (lf 981901273039798324) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 52232909840411) (lf 6272523563778688778248) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 891813892027105312) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3318163) (lf 127556101013566) (lf 1335435)) (node (lf 11476983971) (lf 8412553050711841521688) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 8412697184591615311930) (lf 13624729795) (lf 13624729795)) (node (lf 135805726957799) (lf 8191237149027105013768) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1206988890464952330) (lf 1116976279800709144) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 24741897609229) (lf 954868679756480552) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560226109437932765320) (lf 9150611997831264501844) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2023635) (lf 8191029990041315360788) (lf 2023635) (lf 2023635))) (node (node (lf 10182981044251920580612) (lf 981884780365135883) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638307581975) (lf 9150485875051465343020) (lf 34638307581975) (lf 34638307581975)) (node (lf 46734814781461) (lf 1103503965234642976) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018081) (lf 7674593214670058078230) (lf 17249018081) (lf 17249018081))) (node (node (lf 12684894363) (lf 1035947770123173978) (lf 12684894363) (lf 12684894363)) (node (lf 69823350956087) (lf 1117018059967332404) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913288357382577569822) (lf 7231790284410349322248) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326247) (lf 1044949473497317408) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3309935) (lf 8191237178713918963774) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 9150566928849641881624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369576645) (lf 9371846814931498893376) (lf 15369576645) (lf 15369576645)) (node (lf 9076843046387410583718) (lf 6124985642184786214924) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187975) (lf 136348502523944) (lf 1187975) (lf 1187975)) (node (lf 846773498580123788) (lf 1117009263874179112) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13960298636) (lf 9150612004428334268512) (lf 13960298636) (lf 13960298636)) (node (lf 17114800375) (lf 7674584206371291693076) (lf 17114800375) (lf 17114800375))) (node (node (lf 10268893331) (lf 981886982677020730) (lf 10268893331) (lf 10268893331)) (node (lf 135802505322663) (lf 9371954890327439704108) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023575) (lf 1103496269055787046) (lf 2023575) (lf 2023575)) (node (lf 3547567) (lf 7305793441184017317910) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 1117018059967332363) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309471) (lf 9150449851752004452406) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510338129) (lf 7231817306008113594376) (lf 6510338129) (lf 6510338129)) (node (lf 3424565) (lf 7674737337554715590692) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122439) (lf 3539321) (lf 1122439) (lf 1122439)) (node (lf 56628540203047) (lf 1035922479140667432) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512067) (lf 9150611986836148224064) (lf 13490512067) (lf 13490512067)) (node (lf 15973761226) (lf 6272586616372495335436) (lf 15973761226) (lf 15973761226))) (node (node (lf 2214731789) (lf 1035922479140667403) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 954857684640104492) (lf 16040452267) (lf 16040452267)) (node (lf 14966989007) (lf 1103489669972656136) (lf 14966989007) (lf 14966989007)) (node (lf 16712130745) (lf 127555161194516) (lf 16712130745) (lf 16712130745))) (node (node (lf 10268893333) (lf 1116998269764829248) (lf 10268893333) (lf 10268893333)) (node (lf 1116998273120780440) (lf 1116994970222805044) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 2040009) (lf 134705074077790) (lf 2040009) (lf 2040009)) (node (lf 3244303) (lf 7305793443383040573466) (lf 3244303) (lf 3244303))) (node (node (lf 14966579351) (lf 1008889885857480728) (lf 14966579351) (lf 14966579351)) (node (lf 106115691421881) (lf 8412697182392592056374) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913040483) (lf 7674584199774221926408) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 999900283486847014) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548899) (lf 3457353) (lf 127556100948030) (lf 548899)) (node (lf 123708011454609) (lf 1008889885857579032) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933327044768) (lf 8043681238323460374586) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1099005867797004484) (lf 936845488643768328) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 106507) (lf 837753102634795032) (lf 106507) (lf 106507)) (node (lf 10994520702000933650442) (lf 1035927976698888232) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15638012103) (lf 9371972920119112007752) (lf 15638012103) (lf 15638012103)) (node (lf 24696963152) (lf 127555697999884) (lf 24696963152) (lf 24696963152))) (node (node (lf 10134659219) (lf 136348502523956) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 9150422824656682041388) (lf 12282388627) (lf 12282388627)) (node (lf 5704933395) (lf 134702523662358) (lf 5704933395) (lf 5704933395)) (node (lf 140204310388959) (lf 8781587009179482718228) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85232590957989897410068490) (lf 1008922873824018516) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559227) (lf 1117009263874179124) (lf 12953559227) (lf 12953559227)) (node (lf 122060489244874) (lf 7305541231908302716936) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326235) (lf 1071957877122252832) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597603) (lf 3490145) (lf 127556503666756) (lf 1597603)) (node (lf 15235113123) (lf 7379562404179991855128) (lf 15235113123) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 8486511182484352008250) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 8191246156226359771144) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11611021453) (lf 102258474024971) (lf 11611021453) (lf 11611021453)) (node (lf 1351104630041640972) (lf 1116998268757737512) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695947) (lf 9372062998708729348180) (lf 1695947) (lf 1695947)) (node (lf 1728691) (lf 7674539170375017906196) (lf 1728691) (lf 1728691))) (node (node (lf 10268876933) (lf 1026920777309929483) (lf 10268876933) (lf 10268876933)) (node (lf 11437512784544503578646) (lf 8412670155297269645356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916693) (lf 134701986906148) (lf 14295916693) (lf 14295916693)) (node (lf 3162371) (lf 882802294054748182) (lf 3162371) (lf 3162371))) (node (node (lf 10805747853) (lf 1117012562409111563) (lf 10805747853) (lf 10805747853)) (node (lf 96114251527134608588390430) (lf 1144050653250650164) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025195679) (lf 8191020976244990836744) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522857) (lf 1044926384021225508) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10000375941) (lf 3441009) (lf 8191246189211708604484) (lf 10000375941)) (node (lf 125355869642914) (lf 8486529178191163850776) (lf 125355869642914) (lf 125355869642914)) (node (lf 14295801989) (lf 8486457142587358347328) (lf 14295801989) (lf 14295801989)) (node (lf 128108608659657) (lf 7010429357724455305228) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1302667) (lf 94561490010123) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 1117012562409111592) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 9150621013826612281444) (lf 5436465227) (lf 5436465227)) (node (lf 17114783975) (lf 828753600833699860) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282159251) (lf 1035930177937129530) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 9372062976718496792620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577716423) (lf 16443179184) (lf 16577716423) (lf 16577716423)) (node (lf 3227913) (lf 7674737329858134196246) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 1117019159478976523) (lf 6375596059) (lf 6375596059)) (node (lf 140200551833775) (lf 8265042165009354391606) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401457250336) (lf 8191047997842755108872) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359031) (lf 828755801064947750) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 102258474123304) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503777987) (lf 8043735289215570313288) (lf 15503777987) (lf 15503777987)) (node (lf 130857051963562) (lf 6272631652368769122316) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5436088337) (lf 102263641554996) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783085) (lf 1035922479140732972) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714443) (lf 1103503963624030216) (lf 16040714443) (lf 16040714443)) (node (lf 16712016057) (lf 936849887495585812) (lf 16712016057) (lf 16712016057))) (node (node (lf 101715094462601) (lf 954873081225707592) (lf 101715094462601) (lf 101715094462601)) (node (lf 1414164371814629418) (lf 1008911876090232884) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16711950549) (lf 1103490773510832196) (lf 16711950549) (lf 16711950549)) (node (lf 3195157) (lf 1044925284241145888) (lf 3195157) (lf 3195157))) (node (node (lf 53328528744465) (lf 774702702281457688) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115691389089) (lf 8412724203990356328502) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789603) (lf 7010510420318724866056) (lf 15369789603) (lf 15369789603)) (node (lf 3440961) (lf 7674728331454972461094) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 936857585956028486) (lf 1204357)) (node (lf 2885984291) (lf 1143997876691959832) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 9371846811632964010042) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 891813890416492552) (lf 1892455) (lf 1892455))) (node (node (lf 1155211) (lf 900803497418096664) (lf 1155211) (lf 1155211)) (node (lf 11611234467) (lf 900822184887795752) (lf 11611234467) (lf 11611234467)) (node (lf 114912455598217) (lf 8486484175180238897236) (lf 114912455598217) (lf 114912455598217)) (node (lf 811059) (lf 7674737324360576057356) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 139646432870411) (lf 10403111059) (lf 10403111059)) (node (lf 29140480991253) (lf 8043645201829859950636) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916691) (lf 134705744887830) (lf 14295916691) (lf 14295916691)) (node (lf 1153061708850118878) (lf 828750302432985110) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 12550627475) (lf 1035944469373550603) (lf 12550627475) (lf 12550627475)) (node (lf 1581245) (lf 1035947767908483124) (lf 1581245) (lf 1581245)) (node (lf 794715) (lf 5534689829625983565832) (lf 794715) (lf 794715)) (node (lf 3277089) (lf 7674728328156437577760) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409359877) (lf 3424613) (lf 936859785516154954) (lf 1409359877)) (node (lf 29140078370853) (lf 8043681219631762702360) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940559313576148996) (lf 9150611983537613340730) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 127008828350631) (lf 8191291192222633558024) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1417357) (lf 109960491499560) (lf 1417357) (lf 1417357)) (node (lf 97318390292621) (lf 1008916274136809512) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698537163) (lf 9371954915616207143002) (lf 14698537163) (lf 14698537163)) (node (lf 2007253) (lf 7231844334202947633172) (lf 2007253) (lf 2007253))) (node (node (lf 1237015) (lf 864793392096739386) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 8265123224305089069100) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827027) (lf 1103490771363348516) (lf 1827027) (lf 1827027)) (node (lf 3252619) (lf 882806692101259286) (lf 3252619) (lf 3252619))) (node (node (lf 87971266199692) (lf 1026943869671735392) (lf 87971266199692) (lf 87971266199692)) (node (lf 106115691405471) (lf 8264979114614571089974) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967070927) (lf 792716006916276232) (lf 14967070927) (lf 14967070927)) (node (lf 3309867) (lf 909823892758544420) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3359091) (lf 1044949476047454278) (lf 13221666949)) (node (lf 125355869642884) (lf 94561490010152) (lf 125355869642884) (lf 125355869642884)) (node (lf 56629748359235) (lf 8412697187890150195264) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108541542600) (lf 7674512144379207122956) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1433735) (lf 900814492534374444) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 1117015860944044072) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 1103458883646619656) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 8191102047635353419796) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768341) (lf 1144016568389681163) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719513) (lf 1008906378532012084) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108007568218308758) (lf 134703731834954) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3178765) (lf 8191291199919214952470) (lf 3178765) (lf 3178765))) (node (node (lf 10805829787) (lf 1144050653250650123) (lf 10805829787) (lf 10805829787)) (node (lf 9371810785588751548574) (lf 9371846809433940754486) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 141302345490641) (lf 828750301493461000) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391803) (lf 936845490657034278) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79791760533807327459983364) (lf 3539327) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 819750800901554310) (lf 119852807651368) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 40136939708425) (lf 9371900862525073948744) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523735119) (lf 828753600296828940) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940557) (lf 105562444922932) (lf 14026940557) (lf 14026940557)) (node (lf 97318457409680) (lf 7379517379178834346028) (lf 97318457409680) (lf 97318457409680)) (node (lf 1712209) (lf 1103473177566429196) (lf 1712209) (lf 1712209)) (node (lf 2007229) (lf 7305793440084505690132) (lf 2007229) (lf 2007229))) (node (node (lf 10805780629) (lf 1008916276754251848) (lf 10805780629) (lf 10805780629)) (node (lf 11584834533905444192282) (lf 1144019866924613684) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16711950537) (lf 134705745281094) (lf 16711950537) (lf 16711950537)) (node (lf 3227927) (lf 101166882226208) (lf 3227927) (lf 3227927))) (node (node (lf 10625756967207516225552) (lf 7822194189957278826520) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 141300197744801) (lf 8486529194683838267446) (lf 141300197744801) (lf 141300197744801)) (node (lf 1859779) (lf 1044926382142177288) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 8191291208715307974694) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 107764488994884) (lf 286725)) (node (lf 106113677910169) (lf 9371720692151699734552) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197695665) (lf 9372062982216054931510) (lf 141300197695665) (lf 141300197695665)) (node (lf 1603336999258325028) (lf 7674611221371986198536) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 684626317392527492) (lf 126452897726475) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 22542605918217) (lf 139646432870440) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 9371927884122838220872) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911023) (lf 855780695619387404) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027071633) (lf 119852807651339) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 9150404810258172526636) (lf 3691421747) (lf 3691421747)) (node (lf 15101206735) (lf 134701986775060) (lf 15101206735) (lf 15101206735)) (node (lf 1720444884563640382) (lf 7674737328758622568468) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805780617) (lf 1117002667811340360) (lf 10805780617) (lf 10805780617)) (node (lf 105015911276699) (lf 1035937872303685684) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 5460866824533992112136) (lf 1794139) (lf 1794139)) (node (lf 3424537) (lf 127555161292832) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335431) (lf 3391829) (lf 130857454403694) (lf 1335431)) (node (lf 11476967587) (lf 7822257240352062128152) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 9150539925943575281722) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777123) (lf 1071957875511640072) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 9887652990688889487364) (lf 1026904287253135384) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550758563) (lf 1116994970222805032) (lf 12550758563) (lf 12550758563)) (node (lf 14027399305) (lf 9150593983432754987092) (lf 14027399305) (lf 14027399305)) (node (lf 2007251) (lf 7231799298206673846292) (lf 2007251) (lf 2007251))) (node (node (lf 7748434236364146507923) (lf 954863185621057590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 8043681230626878980140) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 1103489671583268896) (lf 14698569875) (lf 14698569875)) (node (lf 17249067257) (lf 1044925283570057238) (lf 17249067257) (lf 17249067257))) (node (node (lf 8043618172539877081226) (lf 1144030862041055243) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244511) (lf 1117015860944044084) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825498701855) (lf 792714907404632072) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227943) (lf 1044943975939096608) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3457383) (lf 127558248497246) (lf 4630618117)) (node (lf 55528088969221) (lf 9371846792941266337816) (lf 55528088969221) (lf 55528088969221)) (node (lf 15369543875) (lf 8043681241621995257920) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394310) (lf 5682263784414951669772) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647215) (lf 125353654517800) (lf 647215) (lf 647215)) (node (lf 103915728511117) (lf 1008922871206674472) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027366541) (lf 9371981937213971415130) (lf 14027366541) (lf 14027366541)) (node (lf 8523800679) (lf 8781370836397368541204) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256632915856673923078) (lf 954865384912748602) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015642841239) (lf 8412724198492798189612) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826967) (lf 134702523793446) (lf 1826967) (lf 1826967)) (node (lf 3449251) (lf 1071957876451164182) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 1117015862219309152) (lf 1302559) (lf 1302559)) (node (lf 140200686117039) (lf 8043645207327418089526) (lf 140200686117039) (lf 140200686117039)) (node (lf 17114587295) (lf 1044917586049024008) (lf 17114587295) (lf 17114587295)) (node (lf 3522861) (lf 127555698196516) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 954857684640038952) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027736546106405347334) (lf 9150593972437638709312) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040878251) (lf 7305586270103599759372) (lf 16040878251) (lf 16040878251))) (node (node (lf 7600842271574581133446) (lf 1008900883591462956) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 819749693805723692) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 134701986676744) (lf 7449862223) (lf 7449862223)) (node (lf 25233924214) (lf 891809493175287828) (lf 25233924214) (lf 25233924214))) (node (node (lf 1261025489527668744) (lf 1026926274868150283) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 136352328261814) (lf 954865381221548084) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843401) (lf 134703329247300) (lf 1843401) (lf 1843401)) (node (lf 3326221) (lf 7453250302382673575962) (lf 3326221) (lf 3326221))) (node (node (lf 12819095707) (lf 900803493189976088) (lf 12819095707) (lf 12819095707)) (node (lf 21475369022) (lf 9150539923744552026166) (lf 21475369022) (lf 21475369022)) (node (lf 141302345375905) (lf 1044923083607244808) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211583) (lf 891813892429758502) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548875) (lf 3293511) (lf 15570763952) (lf 548875)) (node (lf 12953329809) (lf 900803493190074392) (lf 12953329809) (lf 12953329809)) (node (lf 9445602264933595545776) (lf 8412580091001303466042) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108474425509) (lf 882802293115224072) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 900803498022609030) (lf 83572212269080) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1400875) (lf 981884780365135912) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 9371954905720602493000) (lf 14027399367) (lf 14027399367)) (node (lf 1144045712428351662) (lf 891813890684928012) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1543675923) (lf 125351036878859) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 8043618180232095678508) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322158224) (lf 134705744871444) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141304358887647) (lf 8191264177221939052564) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1269787) (lf 1144024264971190283) (lf 1269787) (lf 1269787)) (node (lf 855787295844155546) (lf 1008922871206674484) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066907) (lf 792710509358055432) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 936849888300892192) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3342687) (lf 891820490707484740) (lf 1597579)) (node (lf 12013854883) (lf 8486340027006813945880) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 9150566947541339553850) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 1044942874816839688) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9731940485) (lf 1143997877296545816) (lf 9731940485) (lf 9731940485)) (node (lf 164929764409380) (lf 981890277923356712) (lf 164929764409380) (lf 164929764409380)) (node (lf 1486230763019452426) (lf 9371972926716181774420) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2023603) (lf 1044917586854330388) (lf 2023603) (lf 2023603))) (node (node (lf 10268876947) (lf 981884783653765174) (lf 10268876947) (lf 10268876947)) (node (lf 65425170161703) (lf 9371846803936382615596) (lf 65425170161703) (lf 65425170161703)) (node (lf 5704818709) (lf 134705744969760) (lf 5704818709) (lf 5704818709)) (node (lf 17249018049) (lf 7305676347593705472022) (lf 17249018049) (lf 17249018049))) (node (node (lf 10403094669) (lf 1035947767908483083) (lf 10403094669) (lf 10403094669)) (node (lf 69823216705591) (lf 1144039658134208564) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321435) (lf 7305577260705321746440) (lf 15101321435) (lf 15101321435)) (node (lf 3408169) (lf 8781587015776552484896) (lf 3408169) (lf 3408169)))) (node (node (node (lf 10000343173) (lf 3342703) (lf 7674737351848366751806) (lf 10000343173)) (node (lf 125905692565667) (lf 9371927857734559154200) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490495621) (lf 8043735284817523802176) (lf 13490495621) (lf 13490495621)) (node (lf 9076870068535266164902) (lf 6272559594774731063308) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1302673) (lf 136347495235595) (lf 1302673) (lf 1302673)) (node (lf 846771849111306380) (lf 1144030862041055272) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13557596300) (lf 9371972933313251541088) (lf 13557596300) (lf 13557596300)) (node (lf 16712130791) (lf 8191093040436098662420) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671562903) (lf 1008908580172857402) (lf 10671562903) (lf 10671562903)) (node (lf 135802505322647) (lf 9150611975841031946284) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967005383) (lf 1103503965637296166) (lf 14967005383) (lf 14967005383)) (node (lf 3383707) (lf 7674728322658879438870) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 1117018061242564708) (lf 6375612447) (lf 6375612447)) (node (lf 140200551866551) (lf 9371810780636921724982) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510338081) (lf 7305604282303086018568) (lf 6510338081) (lf 6510338081)) (node (lf 3473717) (lf 1044943976207532068) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 1116987273641295912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127007083520195) (lf 9371972915721065496640) (lf 127007083520195) (lf 127007083520195)) (node (lf 15973761194) (lf 7453178237092054122508) (lf 15973761194) (lf 15973761194))) (node (node (lf 5435957261) (lf 1116987273641295883) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 981879282806980652) (lf 12819226791) (lf 12819226791)) (node (lf 16040730831) (lf 1103490769484300296) (lf 16040730831) (lf 16040730831)) (node (lf 17249018089) (lf 855785094202769428) (lf 17249018089) (lf 17249018089))) (node (node (lf 88520954929289) (lf 1116998268757737483) (lf 88520954929289) (lf 88520954929289)) (node (lf 136352328261784) (lf 900825483422728244) (lf 136352328261784) (lf 136352328261784)) (node (lf 1646745) (lf 16443572408) (lf 1646745) (lf 1646745)) (node (lf 3260687) (lf 7674737332057157451802) (lf 3260687) (lf 3260687))) (node (node (lf 14966841503) (lf 1026904284635398168) (lf 14966841503) (lf 14966841503)) (node (lf 106115691421873) (lf 8486484158687564480566) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504023779) (lf 1044925282630533128) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 127555698212902) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490121) (lf 891820490170613828) (lf 77978150488493595035746308)) (node (lf 8265006124671624741008) (lf 1026904284635496472) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602263833815416992) (lf 8265042167208377647162) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1099005867797004452) (lf 127555161096200) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 221195) (lf 837753097467133963) (lf 221195) (lf 221195)) (node (lf 102816082665643) (lf 1116992771199516712) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490512009) (lf 9150620998433449492552) (lf 13490512009) (lf 13490512009)) (node (lf 3014736) (lf 7453340366678639755276) (lf 3014736) (lf 3014736))) (node (node (lf 10403094675) (lf 136347495333899) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 9371783753541599313964) (lf 12550824099) (lf 12550824099)) (node (lf 1745107) (lf 1103486372377247766) (lf 1745107) (lf 1745107)) (node (lf 140204310388927) (lf 1044957169273520148) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10671579283) (lf 1008922874092453972) (lf 10671579283) (lf 10671579283)) (node (lf 12685107373) (lf 1144030862041055284) (lf 12685107373) (lf 12685107373)) (node (lf 122060489244826) (lf 7674476113383164837896) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178785) (lf 7305766425083811184672) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 936857586492899398) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 7822284261949826400280) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 9150593969139103825978) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 1044943974328483848) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11610988677) (lf 105562176487464) (lf 11610988677) (lf 11610988677)) (node (lf 164929764360204) (lf 1144019866924613672) (lf 164929764360204) (lf 164929764360204)) (node (lf 14698504387) (lf 8412724223781565628506) (lf 14698504387) (lf 14698504387)) (node (lf 1108019663920054450) (lf 8191048004439824875540) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14295441557) (lf 1116992772206690358) (lf 14295441557) (lf 14295441557)) (node (lf 105015777091763) (lf 8486457131592242069548) (lf 105015777091763) (lf 105015777091763)) (node (lf 117112149942421) (lf 134702523777060) (lf 117112149942421) (lf 117112149942421)) (node (lf 3187075) (lf 891809493309505558) (lf 3187075) (lf 3187075))) (node (node (lf 12684894357) (lf 1117012563684425818) (lf 12684894357) (lf 12684894357)) (node (lf 96114251522628260181950494) (lf 7379535399074901999670) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17114603743) (lf 1044916486537379848) (lf 17114603743) (lf 17114603743)) (node (lf 3162411) (lf 7453250307880231714852) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 1044943978355015748) (lf 11074117765)) (node (lf 1026915284114751620) (lf 9150611964845915668504) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369543813) (lf 9150539929242110165056) (lf 15369543813) (lf 15369543813)) (node (lf 136904835915977) (lf 7231790286609372577804) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433739) (lf 819749693805658123) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 1144034160575987752) (lf 4228243499) (lf 4228243499)) (node (lf 5436465223) (lf 9371981942711529554020) (lf 5436465223) (lf 5436465223)) (node (lf 2089207) (lf 7010510426915794632724) (lf 2089207) (lf 2089207))) (node (node (lf 12282224791) (lf 1035930175722176523) (lf 12282224791) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 900819985864507444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14966907031) (lf 134702926528574) (lf 14966907031) (lf 14966907031)) (node (lf 3260681) (lf 8191246163922941165590) (lf 3260681) (lf 3260681))) (node (node (lf 4228112407) (lf 1117019160754192486) (lf 4228112407) (lf 4228112407)) (node (lf 140200551833759) (lf 8412616117599299239990) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321425) (lf 6051252706886319079432) (lf 15101321425) (lf 15101321425)) (node (lf 3424567) (lf 101166882275366) (lf 3424567) (lf 3424567)))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 22541666230281) (lf 22541666230281)) (node (lf 100617059360931) (lf 105557411659816) (lf 100617059360931) (lf 100617059360931)) (node (lf 8486430125394151096454) (lf 8265096218100487585864) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 828752500785184780) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 102258474123275) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 1116987273641361452) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972615) (lf 134705744773128) (lf 14966972615) (lf 14966972615)) (node (lf 9445854497302812360888) (lf 127555698065428) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10268893321) (lf 981894675969933319) (lf 10268893321) (lf 10268893321)) (node (lf 1414164371814629402) (lf 1026926274868150324) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101239449) (lf 1103496271069052996) (lf 15101239449) (lf 15101239449)) (node (lf 3227925) (lf 792724804620042272) (lf 3227925) (lf 3227925))) (node (node (lf 53330676293657) (lf 6715389545532692463640) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744825) (lf 8486511180285328752694) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892579) (lf 7231871349203642138632) (lf 1892579) (lf 1892579)) (node (lf 3473729) (lf 8191237165519779430438) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 999907980739330118) (lf 1335429)) (node (lf 2886000675) (lf 7379517368183718068248) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 8043735281518988918842) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 909828288926007304) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1269899) (lf 954846692946640920) (lf 1269899) (lf 1269899)) (node (lf 12550774955) (lf 954865381221548072) (lf 12550774955) (lf 12550774955)) (node (lf 15638012101) (lf 9150566961834990714964) (lf 15638012101) (lf 15638012101)) (node (lf 679987) (lf 1044949472155140108) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 837769590141796363) (lf 12013723795) (lf 12013723795)) (node (lf 169328347856932) (lf 8265006130714777223212) (lf 169328347856932) (lf 169328347856932)) (node (lf 1794259) (lf 1103512760656707606) (lf 1794259) (lf 1794259)) (node (lf 1153061708850118846) (lf 7674566193072293806102) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14698111123) (lf 1117009264881107028) (lf 14698111123) (lf 14698111123)) (node (lf 1548461) (lf 1117012562409111604) (lf 1548461) (lf 1548461)) (node (lf 745557) (lf 5682263782215928414216) (lf 745557) (lf 745557)) (node (lf 3326241) (lf 8191237162221244547104) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2483101701) (lf 3457381) (lf 999910180299456586) (lf 2483101701)) (node (lf 24741763391493) (lf 8265042148516679974936) (lf 24741763391493) (lf 24741763391493)) (node (lf 11953940565910847266820) (lf 9371972912422530613306) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 135805726941383) (lf 1044949471886704648) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253969) (lf 116557292929064) (lf 253969) (lf 253969)) (node (lf 103915460059301) (lf 1026930672914726952) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504387) (lf 8486529214475047567450) (lf 14698504387) (lf 14698504387)) (node (lf 2023543) (lf 7305631310497920057364) (lf 2023543) (lf 2023543))) (node (node (lf 30238650343447) (lf 864793387331960843) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091735) (lf 8412697176895033917484) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728711) (lf 1103496268921569316) (lf 1728711) (lf 1728711)) (node (lf 3260675) (lf 891813891356016662) (lf 3260675) (lf 3260675))) (node (node (lf 103364831690900) (lf 1035951068658057312) (lf 103364831690900) (lf 103364831690900)) (node (lf 140200686117051) (lf 8412553067204515938358) (lf 140200686117051) (lf 140200686117051)) (node (lf 17114587355) (lf 828744803935240200) (lf 17114587355) (lf 17114587355)) (node (lf 3375405) (lf 936845490522816548) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 8191291228506517274698) (lf 13221798021)) (node (lf 1368103) (lf 819749693805658152) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 9150566950839874437184) (lf 56630151028807) (lf 56630151028807)) (node (lf 1117020816129425608) (lf 8191020978444014092300) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695879) (lf 900814492802809900) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 1144037459110920232) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 1103463281693196296) (lf 6375989323) (lf 6375989323)) (node (lf 2023607) (lf 1044926382947483668) (lf 2023607) (lf 2023607))) (node (node (lf 13745439023113) (lf 900825487650652224) (lf 13745439023113) (lf 13745439023113)) (node (lf 136902151184567) (lf 1026920777309929524) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843413) (lf 134704134488144) (lf 1843413) (lf 1843413)) (node (lf 3195149) (lf 1044949472826228758) (lf 3195149) (lf 3195149))) (node (node (lf 10805829783) (lf 774702701744554008) (lf 10805829783) (lf 10805829783)) (node (lf 9371810785588751483038) (lf 8043735279319965663286) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123710025113761) (lf 7231844327605877866504) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440955) (lf 127555161341990) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760605864921497911300) (lf 83571943604235) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 123151745187880) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 8265123239698251857992) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523735087) (lf 7305658327697637818380) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715081) (lf 109960223064116) (lf 10805715081) (lf 10805715081)) (node (lf 864788446912544912) (lf 7822239236948668891180) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223433) (lf 134701986709516) (lf 6510223433) (lf 6510223433)) (node (lf 17181868220) (lf 7674728321559367811092) (lf 17181868220) (lf 17181868220))) (node (node (lf 101715094446217) (lf 1026930675263766600) (lf 101715094446217) (lf 101715094446217)) (node (lf 105016045559979) (lf 954873077803057204) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101141145) (lf 134705745313866) (lf 15101141145) (lf 15101141145)) (node (lf 3277079) (lf 855780696961564704) (lf 3277079) (lf 3277079))) (node (node (lf 87046201075363972919787536) (lf 8043555118842196099096) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115557171377) (lf 9150611981338590085174) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859747) (lf 792727002032717832) (lf 1859747) (lf 1859747)) (node (lf 3178821) (lf 1044949473899970598) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 108864000622662) (lf 548869)) (node (lf 10805780625) (lf 819738698689445912) (lf 10805780625) (lf 10805780625)) (node (lf 141300197695649) (lf 7379562422871689527354) (lf 141300197695649) (lf 141300197695649)) (node (lf 1603336999258325028) (lf 1044928581165465608) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7379382255801213173892) (lf 83571943735320) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 162730472685604) (lf 864791188308672552) (lf 162730472685604) (lf 162730472685604)) (node (lf 13490512069) (lf 8412724213885960978504) (lf 13490512069) (lf 13490512069)) (node (lf 17114718415) (lf 882802293383659532) (lf 17114718415) (lf 17114718415))) (node (node (lf 14027202705) (lf 119856096297012) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 9371765739143089799212) (lf 3959857203) (lf 3959857203)) (node (lf 15101206729) (lf 134702523645972) (lf 15101206729) (lf 15101206729)) (node (lf 1720444884563509310) (lf 8191246162823429537812) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12416458905) (lf 1117002668079775816) (lf 12416458905) (lf 12416458905)) (node (lf 105015911211163) (lf 1117002666804314164) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087579) (lf 5682227753418909384712) (lf 6376087579) (lf 6376087579)) (node (lf 3490073) (lf 855785095008075808) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597575) (lf 3211615) (lf 891817192172601406) (lf 1597575)) (node (lf 12013838499) (lf 8043618169236979400728) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 9371900854828492554298) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643271) (lf 7305766411889671651336) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1206973497100812292) (lf 1035911486239457304) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 6862972516324592599178) (lf 1144016568389681192) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128107132035209) (lf 9371954912317672259668) (lf 128107132035209) (lf 128107132035209)) (node (lf 2007219) (lf 7305586274501646270484) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 954863182198259723) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 8265042159511796252716) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 1103490771094913056) (lf 1744981) (lf 1744981)) (node (lf 17249067233) (lf 828753600967917590) (lf 17249067233) (lf 17249067233))) (node (node (lf 10805797013) (lf 1008926172627337306) (lf 10805797013) (lf 10805797013)) (node (lf 69823350956091) (lf 1144037459110920244) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913153249393756454942) (lf 828743704423596040) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260711) (lf 8781541979780278698016) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3162479) (lf 130857454469230) (lf 2483200005)) (node (lf 29140078338053) (lf 9150539907251877609496) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377182403) (lf 8412616123096857378880) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394278) (lf 5903624713299868942348) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81605370723245044590002182) (lf 126450682626059) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 1026937269984591912) (lf 103915460010125) (lf 103915460010125)) (node (lf 13960298692) (lf 9372063002007264231514) (lf 13960298692) (lf 13960298692)) (node (lf 8523800631) (lf 792723704303091732) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256632915856606773254) (lf 981886982408585274) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 100617327796375) (lf 8486511174787770613804) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023623) (lf 1103489671985922086) (lf 2023623) (lf 2023623)) (node (lf 3482023) (lf 7305766419586253045782) (lf 3482023) (lf 3482023))) (node (node (lf 2214846491) (lf 1144037459715145824) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117023) (lf 8265006136212335362102) (lf 140200686117023) (lf 140200686117023)) (node (lf 9371954918371161129118) (lf 5903651732698609958920) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375413) (lf 7305766427282834440228) (lf 3375413) (lf 3375413)))) (node (node (node (lf 319495) (lf 3473785) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 981879282806915112) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736546106338197510) (lf 9371954901322555981888) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040681643) (lf 7674521151578461880332) (lf 16040681643) (lf 16040681643))) (node (node (lf 1187857) (lf 1026915282100977708) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 864785690750517292) (lf 11745452199) (lf 11745452199)) (node (lf 14027448523) (lf 134702523547656) (lf 14027448523) (lf 14027448523)) (node (lf 3080313) (lf 909823891684802580) (lf 3080313) (lf 3080313))) (node (node (lf 84122774184073) (lf 1035933476472012864) (lf 84122774184073) (lf 84122774184073)) (node (lf 1116998273120780440) (lf 1008908577555300404) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 2040033) (lf 134703463465030) (lf 2040033) (lf 2040033)) (node (lf 3162383) (lf 936849887898239002) (lf 3162383) (lf 3162383))) (node (node (lf 14966579355) (lf 954846689523728408) (lf 14966579355) (lf 14966579355)) (node (lf 175926223028256) (lf 9371900852629469298742) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564843680) (lf 792723703497785352) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244351) (lf 909828290939273254) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 130854233178222) (lf 286739)) (node (lf 15100813457) (lf 954846689523826712) (lf 15100813457) (lf 15100813457)) (node (lf 9445602264933595545760) (lf 9150449853951027707962) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 125909316706469) (lf 891809492369981448) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 900803498022609028) (lf 819738704125280280) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 90067113590792198824411146) (lf 1008906378532012072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107132035271) (lf 8486529204579442917448) (lf 128107132035271) (lf 128107132035271)) (node (lf 24696963152) (lf 936849886958714892) (lf 24696963152) (lf 24696963152))) (node (node (lf 1812111379) (lf 126452897726516) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 8264979109117012951084) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 1103469879702585366) (lf 1728595) (lf 1728595)) (node (lf 141304358887615) (lf 8191291198819703324692) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10404224882845061103626) (lf 981901276059746388) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 846779546229620890) (lf 1026937269984591924) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245001371) (lf 828739306377019400) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 999900283084193824) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3408225) (lf 936856486981271620) (lf 1335443)) (node (lf 15235080355) (lf 9150422813661565763608) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 9371927876426256826426) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777063) (lf 8781532959386884407304) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11611021453) (lf 9060122664) (lf 11611021453) (lf 11611021453)) (node (lf 1351104630041640972) (lf 1008911876090232872) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12175256455500754599946) (lf 9150621005030519259220) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859795) (lf 828747003763834900) (lf 1859795) (lf 1859795))) (node (node (lf 117108257235091) (lf 1008906381149601846) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633159703) (lf 8043735273822407524396) (lf 65424633159703) (lf 65424633159703)) (node (lf 1531270608053633044) (lf 1103512761327796256) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17248821441) (lf 101166882144278) (lf 17248821441) (lf 17248821441))) (node (node (lf 12684845205) (lf 1035947770391609434) (lf 12684845205) (lf 12684845205)) (node (lf 96111964126363120197550110) (lf 1117019159478976564) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195727) (lf 7453151213295266594824) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424553) (lf 1044957170078826528) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11074084997) (lf 3375473) (lf 1044943977952362558) (lf 11074084997)) (node (lf 125905692565637) (lf 8486511163792654336024) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907571875973) (lf 8265096213702441074752) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870067985174806694) (lf 792714907673067532) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 136348770959400) (lf 1433745) (lf 1433745)) (node (lf 846773498580074636) (lf 1008926169741606952) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13960249484) (lf 9150621011627589025888) (lf 13960249484) (lf 13960249484)) (node (lf 2040055) (lf 1044925283435839508) (lf 2040055) (lf 2040055))) (node (node (lf 12282175639) (lf 1008908580441292858) (lf 12282175639) (lf 12282175639)) (node (lf 7010591510958326464662) (lf 9371972904725949218860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967005335) (lf 134705745018918) (lf 14967005335) (lf 14967005335)) (node (lf 3178761) (lf 8191237156723686408214) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 1144039658134208523) (lf 2080595991) (lf 2080595991)) (node (lf 140200551866543) (lf 7822320307239519846454) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332689952801) (lf 7453178234893030866952) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506485) (lf 8191291207615796346916) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 1144008871808172072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893181639) (lf 9150620994035402981440) (lf 13893181639) (lf 13893181639)) (node (lf 15973564586) (lf 792721504742932492) (lf 15973564586) (lf 15973564586))) (node (node (lf 2214731785) (lf 1116987274916986924) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 1008900880973856812) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 1103492968507588616) (lf 13893198023) (lf 13893198023)) (node (lf 141303956185273) (lf 891813891221798932) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101715631349911) (lf 1144019867529101376) (lf 101715631349911) (lf 101715631349911)) (node (lf 1531963) (lf 954868679756480564) (lf 1531963) (lf 1531963)) (node (lf 2039961) (lf 134706147819630) (lf 2039961) (lf 2039961)) (node (lf 3293455) (lf 792723705108398112) (lf 3293455) (lf 3293455))) (node (node (lf 8191210140627843104918) (lf 1116976278524985368) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691421857) (lf 9150566945342316298294) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876195) (lf 792724803009429512) (lf 1876195) (lf 1876195)) (node (lf 3375425) (lf 1071957877524906022) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 936856486444400708) (lf 1106053)) (node (lf 1335331) (lf 1035911484024455192) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 8412616119798322495546) (lf 1597507) (lf 1597507)) (node (lf 1099004218327990436) (lf 855785093397463048) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 352267) (lf 864774700399067160) (lf 352267) (lf 352267)) (node (lf 11745468587) (lf 1144014369366392872) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 9372062992111659581512) (lf 128106595147913) (lf 128106595147913)) (node (lf 974947) (lf 7674728317161321299980) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 136348770959412) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 7379562415175108132908) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 1103489670912180246) (lf 14698586323) (lf 14698586323)) (node (lf 140204310257855) (lf 7305604289999667413014) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12550660251) (lf 1026937269984591883) (lf 12550660251) (lf 12550660251)) (node (lf 1548475) (lf 1008926169741606964) (lf 1548475) (lf 1548475)) (node (lf 122060489179290) (lf 8190984947447971807240) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211553) (lf 7674701306558673305632) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1089541) (lf 3375461) (lf 999907981276201030) (lf 1089541)) (node (lf 1351717) (lf 9150449835259330035736) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 9371954898024021098554) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 8781541966586139164680) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155205) (lf 105557411561483) (lf 1155205) (lf 1155205)) (node (lf 97318390292645) (lf 954873077803057192) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663171) (lf 8486511200076538052698) (lf 1663171) (lf 1663171)) (node (lf 2040053) (lf 792721505279803412) (lf 2040053) (lf 2040053))) (node (node (lf 14295408773) (lf 1116992771199516683) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957927) (lf 9150539918246993887276) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295802005) (lf 1103486373316771876) (lf 14295802005) (lf 14295802005)) (node (lf 3195139) (lf 936845489583292438) (lf 3195139) (lf 3195139))) (node (node (lf 12684894349) (lf 1144034160575987723) (lf 12684894349) (lf 12684894349)) (node (lf 106115691405495) (lf 7822257256844736544822) (lf 106115691405495) (lf 106115691405495)) (node (lf 140202833862863) (lf 8781316786604770230280) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195179) (lf 101166882258980) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 8191291225207982391364) (lf 13221601413)) (node (lf 125355399856260) (lf 9150620972045170425880) (lf 125355399856260) (lf 125355399856260)) (node (lf 125908377182341) (lf 9371900858127027437632) (lf 125908377182341) (lf 125908377182341)) (node (lf 1117020816129425608) (lf 7305577262904345001996) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695883) (lf 837764092583575563) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 1026943867054456872) (lf 7449468971) (lf 7449468971)) (node (lf 6376005711) (lf 9372063007504822370404) (lf 6376005711) (lf 6376005711)) (node (lf 17114783927) (lf 7305658332095684329492) (lf 17114783927) (lf 17114783927))) (node (node (lf 6715326495144419672198) (lf 1116994971229945914) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 954863182198259764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577716375) (lf 134703329181764) (lf 16577716375) (lf 16577716375)) (node (lf 3293449) (lf 1044943975268007958) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 1144040757645852683) (lf 6375596055) (lf 6375596055)) (node (lf 7084410014100092207262) (lf 8486403093894271664182) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 17248821471) (lf 6125039683181291503624) (lf 17248821471) (lf 17248821471)) (node (lf 3522871) (lf 891809494383247398) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40134926082057) (lf 3408255) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875298467) (lf 109955995041832) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646665) (lf 8412670170690432434248) (lf 1646665) (lf 1646665)) (node (lf 8523735143) (lf 7305649320498383061004) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715085) (lf 105562176487476) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 1144008871808237612) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714439) (lf 1103512759717183496) (lf 16040714439) (lf 16040714439)) (node (lf 2105589) (lf 7305766418486741418004) (lf 2105589) (lf 2105589))) (node (node (lf 12416393367) (lf 981894678989979720) (lf 12416393367) (lf 12416393367)) (node (lf 1414164371814563866) (lf 1035933474257109044) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16711852233) (lf 134705745264708) (lf 16711852233) (lf 16711852233)) (node (lf 3162391) (lf 828753601639006240) (lf 3162391) (lf 3162391))) (node (node (lf 10625612834976808763408) (lf 7084324427007554584600) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691323553) (lf 9150593966940080570422) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007363) (lf 7305658325498614562824) (lf 15504007363) (lf 15504007363)) (node (lf 3506497) (lf 7674737338654227218470) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 127556637818950) (lf 1597573)) (node (lf 3422871587) (lf 9150404799263056248856) (lf 3422871587) (lf 3422871587)) (node (lf 5570617411) (lf 8265096210403906191418) (lf 5570617411) (lf 5570617411)) (node (lf 65427854647335) (lf 936849886690279432) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1400971) (lf 981868290710913048) (lf 1400971) (lf 1400971)) (node (lf 102816082649251) (lf 981886979388424232) (lf 102816082649251) (lf 102816082649251)) (node (lf 13490495625) (lf 9371927890719907987540) (lf 13490495625) (lf 13490495625)) (node (lf 1666396739890462770) (lf 8781587004781436207116) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161207443) (lf 864791193073483830) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856916) (lf 8412580083304722071596) (lf 169328347856916) (lf 169328347856916)) (node (lf 1728707) (lf 1103473178908606496) (lf 1728707) (lf 1728707)) (node (lf 1153061708849987774) (lf 1044923084546768918) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 14698373275) (lf 1117009263874179083) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 1144034160575987764) (lf 1564735) (lf 1564735)) (node (lf 794709) (lf 5903624711100845686792) (lf 794709) (lf 794709)) (node (lf 3309861) (lf 1044942876427452448) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3539301) (lf 127556906319946) (lf 4630585349)) (node (lf 55528357437477) (lf 8412616101106624823320) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490495683) (lf 9150620990736868098106) (lf 13490495683) (lf 13490495683)) (node (lf 135805726941351) (lf 8781587002582412951560) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385041) (lf 116553870016523) (lf 385041) (lf 385041)) (node (lf 95119232770189) (lf 1117002666804314152) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027415749) (lf 9150612001129799385178) (lf 14027415749) (lf 14027415749)) (node (lf 8523817079) (lf 7674566191972782178324) (lf 8523817079) (lf 8523817079))) (node (node (lf 84022336846697872777953286) (lf 900822189115768890) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107859607) (lf 8486484153190006341676) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728663) (lf 1103503965503078436) (lf 1728663) (lf 1728663)) (node (lf 3318163) (lf 936849887629803542) (lf 3318163) (lf 3318163))) (node (node (lf 103364831690892) (lf 1035951066443415563) (lf 103364831690892) (lf 103364831690892)) (node (lf 106115691372719) (lf 9150422830154240180278) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967070879) (lf 7231799291609604079624) (lf 14967070879) (lf 14967070879)) (node (lf 3391789) (lf 127555161325604) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 1044957173300052048) (lf 7231862348606289805445)) (node (lf 25841275035683) (lf 837764092583575592) (lf 25841275035683) (lf 25841275035683)) (node (lf 12027628456416746422278) (lf 9371927879724791709760) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136355080093896) (lf 1044916486805815308) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433759) (lf 954857688062918700) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 1117018059967332392) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 1103464381204840456) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 7453250299084138692628) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768329) (lf 954868679756480523) (lf 18143619768329) (lf 18143619768329)) (node (lf 136901614297241) (lf 1116992771199516724) (lf 136901614297241) (lf 136901614297241)) (node (lf 1745097) (lf 16443572400) (lf 1745097) (lf 1745097)) (node (lf 3244301) (lf 1044957169407737878) (lf 3244301) (lf 3244301))) (node (node (lf 12819112095) (lf 83566373699608) (lf 12819112095) (lf 12819112095)) (node (lf 9371810785588483047582) (lf 8265096208204882935862) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17248821457) (lf 7305631303900850290696) (lf 17248821457) (lf 17248821457)) (node (lf 3473723) (lf 1071953479478394918) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79791760605869320014209030) (lf 100064618266635) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1035927981061849222) (lf 125351036878888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 8412697192288196706376) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503584176538181550126) (lf 7674593209172499939340) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879456905) (lf 109960491499572) (lf 11879456905) (lf 11879456905)) (node (lf 105564995960976) (lf 8043600165833586163756) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436416017) (lf 134702523580428) (lf 5436416017) (lf 5436416017)) (node (lf 2089087) (lf 8191237155624174780436) (lf 2089087) (lf 2089087))) (node (node (lf 10268876937) (lf 1026930675532202056) (lf 10268876937) (lf 10268876937)) (node (lf 105016045559963) (lf 981894675969933364) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711950489) (lf 134705745363024) (lf 16711950489) (lf 16711950489)) (node (lf 3293463) (lf 882802294725836832) (lf 3293463) (lf 3293463))) (node (node (lf 10805829785) (lf 8264916047727113371672) (lf 10805829785) (lf 10805829785)) (node (lf 106115557171361) (lf 9371972910223507357750) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876069) (lf 828755799051681800) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 101166882308138) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p38188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac0278088818f1db406351d3820e13a407251d1820e13ac07240a98e8602a20b3c15700364522042c1670109023e07f8175011d473e17282fe9013025c39d476b818e1dac42e880923494736402874ea397018c04c8735234d472642c87fb0ff20fa28e3c78b100d471608881cf0e75470e35f90dea2d745ac0fe51c1883a12ba8dfc4f90ab543d616990f4a37b041c8dc51bb900e20664378818a373027c16f80e4a33b18748ce4767818e1d9c3b5886d10ba1d3c404807b000e117a8dbc06f05c203928dac47f0a0146be0e88095235d46ce06880e305f546c619587a8a35f0444195873aa35b00e405451ab81a20bfa8d3c4d300c610748d351a980c6469e23e8460a34b018c23e8464a1f343e406351a38bc214323b8c771018d1c0638085aa8283018c0af8140a343033406f82faa33f1d4c410519d8e6a11928b6c15f22d9466e3b380c684b7096c13751998de60d9a88fc063050a00f403c50ff87c60bfa3d4c063223e20ac3d4826d001e001487f511f80c61d5c3bf911ea32f018c0af8144a32b1c041d947e990921fa28c9c0cd01be0bfa8c8c2a905ed463e3bd878c8f7720ac3dd480190ba20028c6c25723170894165480f8fda203a8c4c3f105fd1d0e3a180c6a30f015415f9185844a09423b4c769018d442e1b880c72216063a40fc0c70a02207c3b35183a2ba0fa28c0d13b03ed45fe1f88358a2fb1d4c3af428f86e20a3a878c06f21e145ee17183dca2f30a1c3d88866a2ef0ba417182c88f9321c43e45175822a070a8b9c3a707c945c61f487f90dce1fec435516f90ee1f6e43887daa2db018c07781c903ee04fc8b5c77b0f311ee642487b8a2b703e48ad51698de60db28b3c10305fd459641187ed0ec91d8e3dd882b0ec5458e07c82c305ed458617082fea2bf08240de515d90c61fca8adc2c305f54566170827aa2af1f343d8c8570f6143ce06390f300f545560c0840ea1e30b84878486390ca218a3b7c76f018d454e86f831e904b21c44125151860e0c7a8a7c30706e9435e1f287d9a1ae1f628a6c3070639452e0f283e0a1c30c341d6837490e721d443990e08e9b0c1c1ba874d0fb1452607e816d0109451e27680e4a28b13e42e35143844609428a0c06d03d20cf40ab5135860e44d2884c2910f6f031c88487b68f6b21b43da513f843a1874139513d90ba1e9289dc7990ea721743a9513980ca050289bc15f03ed1cee032873aa26b0c748678374a26721d43ec5131820a178410a512f81c20f8286fd0df0dc51f263e4831c8ebb21bc3ae512da0d220da891c86f0f6d1e8603391228e871d9c436875a8e7f012c02681c08e6b203c06387430ee109163d087a90e6a1cfc3a7880d048944ae3b580c6848b091403e5129818e11843b5912790ba2022892c7a910562032891c21d04dd448620e8466a23f01e4001813ea23b028488dc4e701c92bc657880c68eef1ddc063477b90ba1dea578c77b10ba1daa3bbc76d215204fa39dc0c70ed61cec3bd8146848b001c230424190da1dda11ec23d048a0904578510380ca440a88cc1590109445e032803d01de057c88ac079018e43ce879874ea22721243c750fba1f61e82888c1cf027d443e43687a0a21b01ac042478b90de1e2a402c86d1009442e3c5910990de1da2883c3f707b944163ca81f8a1f343e43b7510382224406063876b0e761dec0a0477d8efa21243d350ff827e01e487ec77721f721b43a7477390de1dca87cc26d21ef1cfc3d4425b8f52031c39f876e84a7094c00e825a834b02740d250f5843a09b20d2c11b034943ce4368766a1e3088c13d408b80d6022a42ac53702711d1e3a38854a1df007c01982508937014424d50ed81fe0bea835c09d03490f6e35f906a87b30f6c06f83d88faf1b741ad814f06220d4a3a5c74b0fad433e86787d8a1d708b411786b4a18b0e6c86250e9a1a6439e3a68872a1cb053c1aa50e38162133a870c6bf0e0d437e43090dd90e21f223a2c8630e8a1fcc1f2474d8e9a217c37250db8d7e1b9286cd0a10069435e3a687eea1ab167c59950d38d8e1c1a868c7ef0fa721d43e947cb8f960f9c3a287f2a19f21d43e350cd88e610ca865c305063d1e1e365871c8e931d243c350c990ca1f2a863c0b1041e06fa862c20d016206fa861c6a320fd430617482a6a17f114426350bd8972131a85dc6c707560cc285cc227044a0e3a15ec225057a0a9a85bc5550a9a049285ac06b01fe0212859c395071d1f8e43687e2a1631ca4857c3990df942b603886d908e942ae40590a990921df2853c475214b189c31886b4a147035c06e8034a143089c11486b4a13f1bcc0c38582a13b01ac0828185094a021a84dc4f901c9426607e806b030a127c043509782f6160a2eec5dd212b13ac286509380d603fc044509180d61284044508f8206100c17f508d8a02201440fc86d103d422e172868c8bcb179437e45db8bb61bf2844c72f0df912162748071090a108c23a449b80d6040424d8088a10f01ac080849b010d42163529083873a1bf2840c6a520ff0e6c37e507d84560a9a83dc6e30c0641e6430883990e220e283bc6a50df941d635986ab03c607941a95073816e1be4285820f099e41c602d81c2a0df046409181bca0db1afc327867520d71b8c382885f20d321d443950678d861b92832c5190a3600d2831c6990639418618683a106e5) (ReplayFast.packedGroup 6 0x26b425c8597258e164a463c0950126025c2ce88c6a58f1aac38f81e50e360bc434392c581ca142c10785e6a5870a7433652c1812a024c04b859f118f266c35d86fd073a0e5c48888eb12aa0c1c1bc88c70fbd4afe0c081bc918f1f0c159823b118d4af61cb8954a5770a741c452b992aa4ade48892b5860e0de21bdc30d075a0dea8a5c2e9070e452a959c6d50e454ac6033880d224e43dc895800b04dd4abe04d80f701c94ab600d8250a55743141cd80e5013606fa919c1f724660292954c05904ad4a9e3ae8806a54b1184951d1cd00f93a1616e8e84a543019442b90ab028d4a7e020806501d60294426929d84821d6a94dc6b904ad4a662fa866aa52f00fc23d8461252b473403d45bb8b764a4e28e8592a523029491981f8a51f03fc848c05121214a360ea832b027d4a2e28e85ad0b251d8e169821d0ec54a26076804501494a1e02792858952022287cc09500ce0b640e890f8a50707741fb8214a503178c37e527f894a023293ec0cd05f549ee08382faa4f302ec0df5277807a01f28f3c5fd23cd18f631b863d0d6949d616286fc885b10bc21686b4a217025c16a910a8f6f025c16a83710f6d49ce17183f124c949c693884018812100437e527181760c02937c4e908e949b61f682fca4d7086488f9269a1f609b2933c495010d499608382fea4c7122423a526187fa1bf292fc6d50e4e16d438f525d807211fc92dc07b24b345f405350d1a1a20f92904c0ff2411495e0b9914100364432882c241220949562f78612a4130134904524587ba0f7c1cb9244a4a70b9417b525185ca0bea927c3f7249b0b8c8b3524b85ae44aa924c7290e39491e1fc86fca48b0c3c1c7524387e20b8c17f52418776039291fc2e303da474284dc1ed213548f6346923b8bea19c291cc41908bd48de0fc9235814e48ce3ae8796a46310a422c520f89f2483a84dc2f1213548be2f78670a45b1dd43af522b8ee604aa89dd13b03f1483e38c920ea45300e40748762a44f0c1c1b95225893e022a911c31d244343743f883e4a43f428412b521d858e1bf290dc3f506d9486630d865ea42f0fd437e51e1a3c21d3a90ac8350ee21d3c407807d2427001c22f5211906a4412907c2f10d1948362ea850ca41742e412847118e221bf2904c17d2219463e89c918f032147fe8ff83d6a40f0094128520586de0f5a901d0a104b1480627b842308e947fe178871aa3fb106423051fb83d247e60898156a3ef073c0889138845309441148670a3eb108c2448458a3e71c6417883dea3e3184422c51ef8b92160a8f0c241028147762118458a3a71eec1484763814a1d8c14851cb8ebe47063bd9138885310a421386b4a36b01e487e9110a35f0bc438783dea35b1c9c36a85b50e3546a6120913882f303f40bc804d22191e9e3d390a9028d466e379865ea27f1b741ac43578dba0d421a7c34f0d5a0d5a892d12508c144860888146a22f1d4c3f340a9812602a212dc06704b51d36361874ca14f01c4853487589b6472a122c069048921c60e4911690df0b548f0428f812e0a3a436c0f12369219604c91c08e031394380485d85b246ba42dc069227d215e26e9120909b07248ee484b80e2474a0a0c1c90281212626a91a8908f024c8d6484580b2094203ec06300f901e6031807880f7018c03d407f80c601fa136c06704d90a4604b8290832302540c84193812a064a231c06908c511860348460814b024c05244ad813212b222fc06908bd119e034846688cb01a4232427180ce09c2139c06704e509be033826e828f01940a3414380ca050a0a2c065028904fe032813e814f024c05340ab812602aa149c097052512be04c84ae810b01b4042484390ca210a3eac8650fa91ebe43287ae8f0b21943c2483b90ca20ea3dfc8710f7d1ce642e87388eeb21743ba483590da466a399c86d0e65205e43688468ff721b440b47f98ff61fe23f0c7fb0fc11f463fd87d08f8b1fec3e247b38ff61eca419c8351065205641a88149083215c422481390ae204a41ec85710791a7e43a869e905b21d442047ed8fda2132415c7ed1059208e3f6882290071fb440148299056212a3cfc82b0f3d1ffe42488288f3721243cd473790de1cda3a0c86f0ffd1a7e42d869e802b1d0400a473d8e7a005239cc73900291cde39b80148e671ccc00a518181de018c8c050f580ce43d2888c11100ca44420c7c1c7031d47b607a804b221945660379158a183027c86042bd813e0af22eec1050bb9185635c861484f701bc13d428380de0a0a13fc06f04fd09f6037827c850301bc14042a7813e0a9a83ec09f20f911d6038847482af01b40ab408780d6021a046c06b0119184e35c86128c331ae430c46178d72185a29cc6bb0a71022603580888deb1adc37a5093809e424a84cc051213147ae39386fca29301b40259148a303460403c51e9855209420c7c095021e063a8f3c5fb0069479639886fca3c71f343e1c8570f85059e03681dd02da059a8f0c09703a20dc48f0818ea15f1cbc8575119809603d40359118a3c31e3c14947eb8b8e1ee628e85988f1f1ee43c747a590561faa209c7a510ba1f9a205c4130df2102a40ec7ed103942d602790b4810b0134042478990da1e228efc4ed09954776086815b027d476e07c82fea3b302740f391d0a3af0b8417d51d58446095a3dbc7b70525421e02890868edb)) (q (ReplayFast.packedGroup 6 0x14491253d19002206a9e7d0a308e94f3627b8474a79718d499e53c98dae1c722c6c58d20d54f1e875827aa78b0e5c37e41938b16064a890c1cf22414f0e03281d70edd10c628f84310d694f0606580c9084a016c01a53bf85a609ca9dec4b10b75463e0e7811102b6463a9ddc0f501114ee622b80590c2d4ede0fa93b5a5821b9a109c2130a16179a9d9c39d276306fc0e1811520d54ebe10185e693a70e4c4e953ad80de09f401580e4a757218441c8600a7530e4c37e53a78da61c6a9d2c6c10dc14e8e28a93a18dba1ad29cfc04d01154d7636b83c326b94e7628e859312aa156a9cdc1df26114e6625c84cc934f17b44d353978966132a9cac39d272702ec16553918142027c91d53519be23f8c23d8fe49e5f20ec42949c584ce3fb24d0c5ed132311c432549458e5a1bd2494c929128a24b44a7494b9e5e3f541959002928b167c2cd894526d6252a494c92d125226444d089c526d6166c4da49a1925226444e2859f1341269e3298612932b0e7c38e49918ac24d444c889950b3a269a4c8c561132110be217855aa71f0b4c41a4931805609ea494c92912614e0e050809f245e026c0168019270524c649689310d8624b41cd809b013a0704093890b21bf437c8a8538d8e521bf2494c92913224dac04d809d07360704093859b120e4e1c83349918b3e166c9a88990a7171a3433953898cea1c129c3c86121ba45429c2c12922a54e0e26684cb0a0e11629c0c4490a194dfe04d809f05954df6301937b907a1f329b9c09b013a0702496c39b013602749b949298b3e24b44945379875a0f6a9b3d37126cd4dde43090dd22994dd6050809d0b62165a9b9c211037d4dc61cd936f8e5a1adc37e536d813600a400c809d02720702496d36b0b3624b29b5c0a1013a4da628b8598a6cf0e6c04d809d037e4d961048368a6c700640158250a6c3026c04f82cca6bf00e403c535d8e521c7a312c6250d694d6e1cc809b0032027c01590b125360b329acc2cb01aa032417f53578bda1ad29aac0190056095a3a5c74b10d54d4e28684caa6a3028404e87b8a69f026c04e820b037d4d3604d809d037d4d2e91e866ea693035406482faa68f0b9c115827ca68b43f409f534385c24cf29a0c6f7267f08c411986b4a67b088c13e51bb89b6107423391bb095d1cce03382190e65498e2119262a677137c20e861d08cd4ce630e8464a66f026426e8834a66b0b640ec912aa6671b14382533182064cbe0ef80e4a65b040c995c1e101c94ca616f82faa64f0b7c15b9325844a0a9a991cf8b200e409c0ef82e307ee0f5a990c40307e64042439c87310bd41e630490790dc54c7e98480e5013a0e3a98cd31906d54c76348931b8e8e219a98cc1df26314a5694a845ea633159c10a531789ee1c6a951c10501ee396a31bc4d508fa4a8c232442f8a8210bc38d863708e94c561f98325030e0d8a989c039014d4c462c584aea61f016409c530d8eb60292985c0f109a64402984c09f05d20392983c10d02223912982c12120d544060329100a6070174980c61104ad4be602e8034a5e31c9c38d52d781fa061404352bd8bee1b6c35a52b985ea0e6405982caa56f038c068827d003a02224aac4ef12a92bc60e48af1028943a60f2838705d20f5a180c38721810be618080cf05f1275e86487f293a70edc187838893930eb487449bf8176070a4d6c2e307c1266e27c908a930717ac30148c7918e274c97889bf0b3e15844cd4955885611d2488c69b0c0d23ae3a38694918f4be447589c91072244446389d70d7e1b7c04992f1137e167c4cd85150a7210d430086e10bd2219c22487471306195c27e868f0cea19ac26184bf1d3923ae96b88610f7e1f6c4d689bf0d7223ac4aa86fc92d3145c29c4955a56e4af2475c8c713ae025404b872f12d24bfc47592b912aa0dde1d38376a573221404880950126025c95c52ff8126025c15849ad922226b42cf899aa5db1afc2f784b90b264bb433549ad8b3626b428b92fd88a214e297dc14f25ef1b742ad52f58dba0d4a976c6750b421c0a973c30507560cca488d2e7135a24444cd92ed0a1e1abc292852325ea272497b92f990c24b5a97bc127110a02443ed8825256e14bc4aa8435072e067c30b8059217200d297ad2ed0a1e24444cd859f137e4b9c4d6812725ae2184412852f086a10dc4c1850721794bb697389ad118e275c35f92ed10c21b82976c7db256e4bb2979c4510c2d4bc697389ad25df12e4945491192224b9c4d68517024e4b5c43090dd22a24bb64aa92eb833e4ba625c8598a5cf166c2ce89bf0aba266a972c7dd21924542971c6dd029e0d4a970c29d21654b7e2f7866aa56f025404b92b6a5bb084420752db8972164a96cc5f300694b5e46390db13ad4b5635c86fca57317bc05d86f9053a19c41668e6b096e093c126819b0069231e95c87dd1076218c463872513a61c9c4df859f13364b5421a845113921b8434b8600a5ab231c39389bf0b3626b42cf899b0a2e4ae43ee886321921c944e98539024e2444968831ea5a704dc29c52cf8be617c401a52b9a5724b3c2de89aca5734ae496789aca5a31a6437252cf918e1c9c2cd89bea59b145c2c952b9918e1c9c4df8095012e167c4cd85170b2a067c95c52cb833e4b2628e8594a58f0e5437e52c1a2ba0f9a101c20f04060392463d2c1137e16d44428091118e) (q (ReplayFast.packedGroup 6 0x3d4ca34c28502be221a7e4d42708ee15dc81481810b061aec27e80dd019601c40128fc908f651a4422836d07321bf4202850d203551a606e80cb00e214347e54fc9a84e11dc2bb9029288a13f406e80cb1f92509c23b857720525114a344fc98a1a3f22a34c0dd01960094422850d2891519e2f58600a3630b648d8546588ee15dc06e80cb288a519c23d9464a8cf037406580710a1a416aa32c50d20b1518e453859f026a2662a13c4fd08ee037406594270a1a3c42326d0dd0645192632686a90c91509e27e847701ba032c03894270a1a3c12a13c4fd08ee11ec9ee8efd284e11442bb8660a88703640659442a84f11dc23d93dd1dfa01bc76c91f11d960a14a134d09804e005c35d86b908b23422814c4fd08ee037406590290a1a3bca814c4fd205205eca30c4770aee01c42c1853728bf4f74a2e502988ee15dc036902902b24fc423d85830a6e3cec0af8f88a05313f423b857701ba032c03890290b0614dc286945ca06740cc23d9038a8bb40d4820c47b205d40a627e847700de01b40138023002e00942b1945908f6516c6b490411fd23cfc7c6902f2086150c29d80ef039211648f8860b1f861ad488f874f048205040a28111064a0cac7b38319070a40a2a2dc47727b947c6013801723e14fb69f593eca8b3037406580710a1a40d29efc61127bd515e30882c304a951560498039014e1d7c3ad87530ef620d403c8263027d514e120813ea8a3057c7cc4f6ba09221747b552fd8a2a4bf2a27c6bf0e05513625c866a858b0b1417b544b86560b6457854498176133a39ac73508cd511e1f98214a88b060429b8582a887061c10a5441839e440aa1fc0d900464f14835543581b603641f583dea8670e6c09a8366a7f71f2443053e1848645329c3d3870dcd48b61248608a33b03640658159042a3ae27abc0a7245a04aa375c06b012602646c784c31c3915de9fd86eb1eae1bcc2bb80db0196467417f93e0a33b036c065806b08fa0bfc7044f879d9e386a374c4fd125d15dea1a8f570dd21bcc37580d9019601bc0368023002e056410a8eb9024e3e1c1a7835502720e7c1878577127e2574a0188fd0f9645427c3c56b01b21bac0658159042a3d5c37993fb00e201bc036806b00c22204a0189231f163ddc6ed8f1b1f1e135419580f1027a3e1c8f98f9305b646727abc6eb27f650cc2b585611ead50f60358e22a87701ac6da4f5781b2032c0ac821500d6008c00b813928763d5ca1b943902b636d2a1dc02302b2005c09c80d901960854a018973287623f2952c013000a4a92a1dc1291d8550e6036806b1b893d5e038806d08fa3d5c0af8fa4a86f01ac6f25433a7f650cca1ac56f2869501e1cb9406a86b15ac44d46eb8ade1bac9fd856b285e226aa19c56f285d1bae39686b70046005c0ac86eb0de6158409c8eb92863507437e541980d6386277cc0711df211f423f8efa9df301c40358dad08f236aa75cc06d00d63ae2767c47d08fe40b24a2c74f100a117a458d2a7014d1bae457856b0dd522be368835d12891bae0ac872d27f601ac01180171d9e50c4458847d0dd622bc2b081391df222f2375c06d116211f40358dc508f238b43758027002e50649f284590a6e36d470a815b08063792a0cc06b116201bc23e94191bf522c6038806b1c6a0564038806f00da01dc7fc88b11ead50c636786f49dbb11f47204ecf924605640378023002e1b3c2b0897311fa04e40948edd11fa22e400b802504ce26049f2897d04ae090c767542f89fa2282135d11f0e9e09ac41a5223860a488aa0cc4fd28314a5e20c9296a85b01c4a15c06f1fad50a62cd898e9fb701bc7ed54278b3e22f2a12c59f1331508e2cf8924a843260c9bd831ca83f0e7c1ac5419925e099c4de5415925e26f413388c09d733a8c75c8da700da01aca09c15b1b793ae60368ea300d6376a751ceb902be05847514eb99d72057478d53fba82615ac9fd94148f4f1e9c13953fd8046005c09c53fba7f6506437993dd27fa3eac036815f1eb94fee06c85610a8605640658023002e08549ee93fb283e04e4779541f80da01ac70f93ff82ba3cfa9fdc1590de60d749fd93fea82b1584a0a541d81b2032ca0dc39b042950562b5941527ba4102a0cc0dd019614349f45415a8261bcca0a541782ba057c760541582b201ac011801702723904a0a815d1e2950560368f5ea82715bc450856127cd504633b8702a81f0f8c9fc540d8756434ca05c3e528131fe443d49bf873a26faa03c19f0379501686e831ea80725ec44d81f512b950060af81611d514ffe45788870046005c45e813902523c429fec06b1c793be60948db491630d7445888870de6008c00b815f02ba0cac2b081391d860fcc77c53fb80d6005c0128fd104ae4f9471e806f00ee248c4c082671ff94fe606d80cb05fd4fde1de839308214fd6445914d1125239e11d824311cd23ce4a088f30252224a9f9c06f00da0f3418783589fa301bc0358e3d1ffa0a147e853f180e201b40358f3d1c364fbe0af8f8aa7db01bc7ea53eb850a3eda9f4c06d00d63cfc70f815f1f194f9e2cf889ca7cb01c403785ed0c954f8e038806b1c360a147e053e180e2401a9efc017004a095a9eec0dd019614329edc4a901194f663aa880b08fa117c003807a848b091413753d78242045c0de53d584324f4e16d826e81eb012c07a8086a44b) (ReplayFast.packedGroup 6 0x38a481b485580e2008c00b8db328b90cd634e8845066a11dc038806f00da009c00b8855132617542ec85d71dfe03bc78781810aea3c5422c86b90dfa06bc7598f3f1ece3fa4088904323e236747e14eb388ee03bc038806f00da11f479e90391fca07248f88eb31f813c56767902e9e1f211434e8f0d8aba4ff277fc0711db23b0476dcf8d08fa3e2a76ccf9908fa3e6a4c9c9931db211f476d8eff1e0f14dc9fe4eff830205ec7c74edba0ae17847ce4ed980e2414c81b8ec18a6e38a24c9c0710046005c4c99053206e3ad629b8db3830204e24c9c85508ee11f44c985df0aba36ca748d04b24e640626d9cdb3206238a60c093fc9b6703bc037806d00c2009c00b84590d7212fc26293fd0dfa06040d78f691fd63d0481e8e910222073c6d9499381de01bc03690571eb63fec82f8537039247c47598fce90ab008c00b815910aa01c4036899308fa414c7a585d928a1264e4c990571e9a17640af8f9a932717542f08f4f02be3e7234ec845066a15dc4e08eb51d8226f436086e110c243744128ed908fa11ec71494610ac6264c297869d063e242276cceb50aee211423b80dd019601ac76c8ec10aee3b2e23b865e9d833ad419a85771382220c422847701ba032c038806f00da01ac0308027002e3b2c76d8ec1086a511429b94691c4236f484b858308b21b646ed81590c1614343278e1f09fe19d426a944b1c2e0f6c38c89c69d830cd44228eb51db615dc23b8ec09db73b2c2bb847701ba032c0358ed99db238b423c850d1c793b6623b806b288a388a765c47701ba032c23e8ecb28ca14348214ecb88fa15dc23b80dd019601bc76594450a6e47c428688c11fd20a147e14ecb88fa11dc06e80cb00e21434a2e8e29830238a275ac8451d6a3b2c2bb847700e201ac2c181811c363b3ca2c4ecb9d960cd42b18e289d973ad42bb8eca9d9b11dc3304ecb80e201ac23b8e351d830374065850d002e00947f9944904a13ad619a88450a6e15dc23b807100de51147f2903923e24f8c4604eab8d320c7a702c86121ba432a6f5c32b20992116755884500e201ac6d683351c520cd442280711c0a3c14755856300e201ac6d68f091df201bc76b847723e237ac7644eab908a01c40358dad1c0a3c1478480f11df23c1c0368ea700de3b5c19a84770bb23af40e4815f1d5615d48f88ec91d6744ec88f4eab80d601c46d6806d1d4e3c1c2ec8ebd02be157444e85ad1c73167444f4e0580e221147838d098baa516a422c47701ba032c422847d1a123c449068f149a13211419a84771a124f7423d847d1c0a3bf2714c8a100ee2302702ce0527be3b2a702c06f1db237ae14288c09a1311dc422847b08fa34226e8c0d9004641ac1cb84c5038536ce26d94549a133424037806d00c215746d98f0f1db63aac77f85690bc2177c8f88ec1282e12fc76680ef223e21f49458f0d007a08643a8943f083a3ad408887369b671574684806f00da16b42ea8ea91db23bf48f885d90bae3b2ca1f8ebf1d6603bca0081111b3b478488f4845908a159c2bb4845a8760cd40358db3108a15a44e0888302b201bc6d1806d1b3633746d3847701b603640308027002e21bc9ee8db11df213542b1909f08b214ec2a18d9f0c161ad40e480f328962bc488183291b520c946ce8db70e320e141f0484580d601bc6d1806d1b3633746d3853b0a8621142da85ad0bb217542eb8d9f1b62072407984d510de50fc37e8d9d012a044442e873b1b520c94a1a484580d6369c23b89c128b636c4a1d84d51ba237ac90c8883108a26f26f5c0d9019601ac0798d9f1b4a100c10a4dd180da01ac6cd80d9019607540e48da9288e367a422c06b1b4e21bc0378da300da366c66e8061065221146db83030c4921be035806f1b46036c06582d91b5246246d242218442087c34f4845a256449c23380110842107c39d832f10610ca630e82db2256449c23380110842107c39d832f065220c6370869f10bd1cd621a85e90c1618044dc433580d6172427e8fc9066a516c6d846499016449c854912b001244e219ac5c91f9213f423b80dd019601c403583350a1a38c219ad0291f9213f423b883128e20cd439a861d0c910cd623b857701ba0364065806f00da01ac0118017004a14346788e3b1bf2370c6f58e3f261e14cc2a18e3d04ae21141b683690cbe1834858861b0d6a171c19a85851c5246ec71c858f0cce37447028111043a21ba3c2d46d0df91cd606e80cb00de01ac2868df88c9319d42bb84fd1f9240a423b80dd019601c4037806b002e009416d86490a1a38ec6f582570cbe150c306864e8c93138c33a94710aee13f47e4878508ee01c4037806d00d601846e2864903925114a3188851c5a07cc20c8734906313f47e4847701ba032c0358181106151c606e80cb08ee01ac7e484fd1063143470f478580d6174c41888630f0a0594a37818102f6376aa37c6e7115140a67e4847701ba032c2869028a8d717b430a546980de01ac6f894451be9509e0c0836c902b1b9c241881510d140a603584fd1c3e08dc23b8577288a38f47f9c6610cbe17b430b4fc989fa11dc2bb806f00da40a4a13944503023f24a35847b28de4f747f994691e9951be2bb944501ba036c065850d1f36423c80b546b8302037406d80cb00e251ac2868fa3211e406aa36c39b06d951ae06e80cb00e201bc036850d1fee)))) (q (q (ReplayFast.packedGroup 6 0x1bc29784811fca3b5c6b98ff88903120401f852f066a168423b80711d523adc2e485e10bbe3aec0e685731ace1bf403680711e7a03bc00b8025073a3a9412893e28ae7177c03887851af63c2437e818127fa15cca3647858bbe036c03887851a1649947724d0b9a1636dc77247858de606047ad87849d7701c475e8f8b1ae63e9275bd45b1d53120423f852f066a168423b8071206a3c146b9905a9d4b057c89d80789ae71bcc0c0807100da008c00b81390a66197c288c6d90ab5120629781af066a01c48168efb1ae6120475285111f3206d60da92808a2301c4816905109ae3bec0c0806d1e96057c2884ea580e2414426b80f1030201b47a58ea51db2173c0af88a09d4b01c40378ff100da3d2c06c80cb042a0fcc0d38f6a890311dc06e80cb09021432714c5ed0c2512060d7852f00e201b47a585e11f32057c27d902d1df6060482a84810de6204c454882590ce1b9a297c8250a5e056423e847b035e38a4412852f08f606bc03685e11d523a940af8eba9d53209429781591e192096297815908fa11ec0d7847700da3aa44128eb702be4f747a64eb79eb6036406593dd1f3606d410a84070df93aa623b807128bd14be23e847b066a06bc23b80dd019601c475b852f28ba143427085690a2114be23b81af08f611f429781810ad22092714cf0d1df920969ee8efc8a5f0cd423b81af08f611f475b84e101ba032c288850d1dfa06bc23d847d01ba032c23b833509c23adc288850d20b2144e2d08e291d5114460eb85c90ace1574454889d0dce2184412852f0a261444760d1390b4e20ac3c04e2980e201b436c855b0a6638a275bc0dd019601b479d8d171e9a3a947a886f3030222a428686e70bbe218486e888b22a24f144494eb58bc23e22754c6f31d9509ae2ad86dd06d106be0d78023002e3ad41354db980da01ac0e681d71b7113fe037806b1bf203cc6eb426b835e11dc34e80db019613fc760826b1e2217847758db71b5f26fc17e4da9900e368640c84ac84d70cd413581af09fe3b042e484e108ee01ac7548db11b5e13142f08d851b3e03ac6d4855d23e23682754c1af066a09ac27f8ec108ee1a747598ea91c9e13147744ea988ee1a7475486f31d663ba425f85e101d211dc330865f0c22186c03780611da23adc7738ec702be215c8e6911e9d5311dc34e80db00da3aa42ef86fd07fa3a82760c4ff035e11dc34e93dd1dd23ace9fc8db7880a498227fc33504d613840d7847700d611f46da8eb308a213fc2e485cf213e367a27fc06b1b5e18446d084ff1b5136be04980991b0a130c6d74da980d601bc6d1821910de01b46cd81d700c244ac3b8913d105616a46db8273065636947778da89b6f1bfc06e80db00d6186c33b868d1b6d3ace135847d035e01ac6da8ea78de63b32135c1af066a01c41358eb31e0a01c40358dad1e123bc4379806d1d4e075c26b80f100de3b5c23b80611d8244ac3a9913d0cc2184476482850432447c438826d02b23af4192832b06ce0fcc77b4f079056169a781c21904d93bc603780711dae0b647728ef71ddf0fc49fc4ec180e2024c04c8e5709863c0a759cec1035d3abe33b86209c8301c403686af0d52156a135c1af066a516c76080710bc209ac75e4dd181b2008c1cb906a84d701ac0388dad00da3a9c0af80ef03ae17242628e57007248da0d7cdd1035e11dc13593dd0ad24ff26e8c1af08ee12fc035833501ba032c0368ef10a1a17840c58eb92516374444f858b1d5d09ae0d7847704d537262f093dc84d70374065855d0a1906be038806b035e14dc6d38eef08fa3bca0d7c06b066a11dc037806d00c2390427081af1de6387c79f8fe903ae410c8f88eb31f864fa47c6803d050a03bc03c874f100a09040a28141001200441358466835f0cd47208477002e01ac011847d287a369c7598ddb01e6173c0d78569027106be0358eb31bb601b46de81d70dd601bc6f884e10d3a018478386fd27fa06bc0ac856f1b92512c4e08111065244e41ed8781105616a2783c06b00da36f40378df100c21bb42c189c102b20ca4a258e2507b6385c38789c69c830cd40388eef206a3acc7c585cf1c813ace0bd8f069c8301ac0388e1b27e23acc7c54e3b906a44043a7800300f135e66bc847f1ae5380612483231b974dec30447a185a61e824c9c28524d521ce43990da87fb0ff493248458d021c7234ec027002e1aec35c8458866b1a74422806b066a264c2ea85df1c4239040358cf320fe1bcca134993866a211403589931b9638ec710847903023c1c7154dcb908a1a7419a899301b6032c037806d00d617642eb8f1508f2372c0ac81811be236f46738ddb0dfa06bc6e481111c020b4c16c8dff1c2e382415c926c9c0311e40358e190dd603cc0368dbd039213548804dcb80d638046e58f071c313806037806b1e0e37d26e5cf5b1e9e1bf43798dcb1c013d6e01180171eb5380606d806b004a4ff429b839d072e0a9c7004f4f80d63c1c7164dcb89aa01ac7a78f671b9603b40798d8919c249d26e5c2d3012e01b40358023002e04e435d85370dfa36fc0d794331b960c948e24f6781b6032c17d4f5b8d7604e27a7c06b1e0e383278ac33500d6211434e88551c3d3c3e0cf830f07153bfe36b93f293270cd434e884500d601c470d885583023c3219ac69d108a0cd42ae847b08fe10d403888550baa) (q (ReplayFast.packedGroup 6 0x1bc7f2877921521dcc3aa812b223e149c8f88fc090ff01b40388f3d00de3f94030834f204e0b64195887f0eed258e6bc807108ee0b140368f3d1b9240d40378fe50b4215dc27e89c112c60e7c195834f125d258e038900703e2409c1fb93b512c535e60d7818f058a36c4038806d1af2057479a4d79831e06bc1628db100e235e46e193df1b3e1bcc0c3803b00da373407880790e9e09046ee8f35021a4a349909011288637442ec8325203a075c09f4ddd80e236c4a154dd187e60d9a6e6c2c508ee01c46e48db12035370e6d88071203d35e6162818f00e211dc6bc8dc91b7135e616281af024e11dc6bc81f3213d35e60c78071058a36fc6bc85e30dfa0ffc6d784ce9b7f11dc6e44db9a0aa11fc82d4db188064fe26d7d4430bc61dd60db86fc858b01c41628f8b1f0201c46938eb289031c9437e42c580e201b424082c50eea072479a477580e2406c0c781af02c203bc01d847708fe13f40fc87990ea61dd403c8d9f00e201b480a901f1e6a47c46cac10d0a4e04aa162c2c5031e03bc0d7803b00e2049c06d806f00da36c427e8daf1ace3f9479e8d9503923a940e193e32112458a6d7c1af024e036c0658db907e236ba6dcc477035e063c6d8847f1b8636fc086940f1b71370e038806f1a923aca6dfc07100da34647594db982c203bc01d8071039245b40fb918106561e641429049209e1dd47e38db38256149c8f84db18902063c0d7807100de01b481a8ff71ea604349fc83e307e237ac8b64d09821a4782162c18f035e058416284810df2179c2e480ef007601c40368db11a1201e43aa879b03f207240e38f169a130e6c1ce80db019634226d8c5ad1ba136ae83588e58b1e132a19ac3a710e50b162408d9511ca06bc09381bb11ca1bec37c818f035e0cd46d584fd1182367c6db82c49b570584077803b01b60364038806f00da3fdc7a98f6d1f9607241429181236a0f8c1cb832506560f5c82648e5831e01c40d888e51d3613f4744806f00e239f437d80db019636dc46082f7050a0b0473b4d958902063c0d78161024e01c4036806b206a062ca1748e5835e06c4472818f02c200ec6ca84fd00e2036c065839d07360bdc80d4d95839203bc06d80cb25223a94154839b1a130bdc6ca8d9e91cb01c40368f3d1ea6399427e80db00e201b40128397073a0a9c4728f2d055636aa240c481039201b403881cd1a123d52240c47701ba032c240850c9b5b1dec086884d04c21ce26d5c6fb00e236546c98fb89b4704340a042c581b6032c1624d9f80e250b46cdc2851f7112060c781af02c203bc09384810f321d4c06d80cb00e2005c01289bf05f60944a16911f1f71365600b92069b27036c0658db705ed12062e4818f035e058407781f8831f01c403581af01b6032c6768e1b0902377c6ca8d9b1c62063c0758d931c1e177c6db82c4831f1724035807100da37040ad8ced031e177a6cdc5c900d601c40368dc1039204340ad91390ef61e6407981f89b2b01ac038806d1b8206bc70d84811bbe0724086815b22721dec3cc847727ba38c407984fd03f1221604b821d0e6d21be020879781d6029a240c481288601ac03884031c1d1206038806b0bc201b46e085d91c66075c03580711c62176471984d70bc601bc6fb8ced01b6018401286fd036e0e5c1ce8d93054e024c02080ed014e380c1bfd38f0eb5063e035807100da37040e4810d00de37dc06d80d900c207e43cc87970ef61e2c426928d064a389c1f583d706de0dfc0c78dcc866b005c012921d04a10ca602080eb1ead0b1e3578538835f11dc06e80cb058e14340d7426b8b0607ce28a8538835f12040d7807100d607cc70d8e1908f2387a0f9c1af090235cc43782c7066a168423b807100da01ac0c086f304d6160c2998d910ab61b6436a8d9503e638dc71885cf137a19dc4e341f3835e12044378d7303021bcc23b83350b4201c403682c70b0614cc2ad86d90daa36541358d911b7201bc03584e110aa07cc23c85cf1bea38bc30e89bc83e701bc03580611bf238fc30e89bd114e274444281f30651365606e80db0d193646038806b1bba378c23c8dde9ae701c40358e350f0b38b423c8e3c84d70cd42d0806d090206bc4378181058e11dc03886f3213e14cc135452f9b2a11e46c845139c1a11e470942c7890206bc19a807100d60b1c29787850a26377c0da8dac8a271e1403585131b5606d46ee451380d635cc2f08d9f0a2637926b9c4790f0a01ac43781b51bc514be1638481035e01c40358e1b1c32376c23c85e11c3d0b1e29785c9090206bc19a807100d607341638ce71b4e386c70c84790832387c6858d731b1e06e42ef4d738eca03ac02280a69a1701ac0388e1b09c2037406d880f1056119c2d4861b0c3a1bfc3468e24858f120419a847700e201ac1638dad1c6a16846b945df8bbe1bf266ec07100de1b64325485580da01ac6df84791b850b1e19a81af09021e1416386fd0bbe2154437c06b1df236c23c2c06b0046005c35d8db319b90b1e036806b058e366c6e281810de651b2163c4e1039a168423b806b1a160b1c3c286fb00d6018400b80250de635cc6c2886f04a2024c07590af018e0db41b290a902b20c940a242c7802e009416382509a1711dc68586f31fe5342e035878590aa36d22b9cdb724c914be240806f00d637c442a8da289030cd42d0847700e2) (ReplayFast.packedGroup 6 0x156a060c159030e336c2e485d519de106402481c900d6130413080c109c248dc6cb426180de01ac0308def04c23632677c06b1c19336e0358dd8910b04ac3758d7519b614bc0c7818702b206bc0358cef1b0e136c20e8e0d00d63764024810d00de01ac03081c91c1637bc946832b05b21de43bb8737110a03ac10c8dfd1b1a461c6f34d8780d63842677c6eb0a5e01ac6778e10857b0df415e4cef831e04ac375818702b206bc06d80d900d6018426d841d19de0fac26681b11b0e0f5c1928da10ef221348888dc69b0f1bec37c93c499df1bac6ba852f00d6516c67285de99b7336c6c3809908ee0374065806b098233bc6c54cdb9b0e024c23b80dd019601ac66d8d8b8bbe14326c3c0950126025c06d806b004a363c6c38d8b07020e741534d8f812a026403581b10982373a6bac12b0dd601ac29785129ae70c94874452f8dd6063c0c38159025606bc23b806b0e6636446b981c90de63d9c9fc8ff305520f8c161852f0082342e07592329a13037406d80cb0de64994286866105f61ae4857477381b601ac67085728e6b0724086910510fe4a3474846eb8dd61cce23b856927b91bae095847d08f606bc0c7818702b211dc1bf87170dd61cd4077847708f611f41bf87731a12447c399477388ee11ec23e837f0ee6408c1618d928ee711dc23d847d06fe4f7c75990168dd711ec23e86eb0ee63a5c9ef8e9c8ee703bc01d8017004a368c3bc875d23d20292375c10d0dd603bc23e806f1cfe367473c46eb88ee11ec23e837f0dd61cd67598fda8dd711dc23d847d06fe00ec08686eb0e673acc7de471788ee11ec23e837f1d663e0a375c219050a024c074911f0e9e090488787332272116c061826e8dd30a147de437f8d3a35d2197d22b0ef1097e3598358831f06bc093818f1d7201ac095847700da097c6de847d1b924ffa12fc1af031e057412f806b035e049c0c78eb9025611dca0c84791b92387a12fc32f00d6063c0d7815d19ce049c75c812b08ee372470f84d504be46742f185d91c42075c37586fd00de01ac6f880db00c200940db839d072e363c15380ed014e0dfc6ff425f80d6063c0d7815d08ee049c75c8dc91c3e097c0c781af024e084475c425f80de01ac0c781af02ba37c467381271d720564036941d04be1bf2197c06f00d6063c0d7815d1be2339c0938eb902b20364065806d008201246c78e19036e131437e8e1f0bc6085412fc3fb069e385c19586e8831f04ac0d7806b002e00940c7825f1c3e11e4a1e8e191c120cbc02080471b1e515c6f4432f8e2e01ac0c78477035e01b46de810d04be387c09584791c32382419787790ee61d74685943d00de37c467380db0196018439a91f11bd2086439b841d1c3a130c2008d8f01da4644052473580d601b46ca8dbc8e2f063c035812b04be387c23c86eb1c310cbe685818f00d604ac12f8e1f08f23864a1e81af00da36f4086806f1be201c49468e1710fe38842ec84fd0aee270443989c70e321c5c712861d137a193c358873506aa20f44978867065e1b82685c18f00d6097c70f81af00da36f40868ddb039203cc27e91c100d601b46de81c904d31e640fc425f80d601b40c78dbd00de37c4095825f1c32106413487811b7e376c0e4945b0b9217546858e2084d311dc6e4806b031e06bc0368dbd021a376c0e4913884bf11dc06e80cb04be1432130c041012604340e4879701d61d7c3ad877b0e7220d4134813e84bf06bc035818f098a363c020806d1b7a04342f08ddb0392472c3cb418f831e03a4095847d08f6097c8049005098a3a0a12fc18f01de03a4095847b08ee0374065825f0a1a09842628eb484c31784738425f80e204ac23e818f01de3b6c6b480db0196100417f418f825611f4038806f031e097ca2e8fe92086447c9ef8fc284bf04ac23d847701ba036c065825f1aca09848024263a15e143212fc1af0076063c03c847704be098c9ef93ec84c71a7406e80db01960986932850d215e0bea12fc25f097e40fa12fc12b031e06bc0378fed201a447c7e2806d1e86043401d807908ee018404c84db083a097c3bc8dc91f2221340e48dad04c644aa12fc06d1e8601bc7f680db0196018439b888504c2097c8008777056e07240ea82f71f220fdc815418f825611f4038874f0ff6063c8199043097e40fc162c4db083a12b20c7c751031e0b146cf81af025611f43ae803b0986029c7474d9f835e04ac23e806d1e7e04340378fe90ea21dcc3a7803b08ee40ec04c841d0e6636cc7e142c59b7e0b140d7806d0e9e0904095847d1f1a3cfc6bcc1c912c7043489c42c588ee0374065850d0eaa1e6c03685c90baa0b1478d8f41039a07e2162c1af0e9e090408682c51f1e21fe0eb9138858b34240d7418f8e9e0904095847d08f606bc036902f1e7604340c785e102823e220c7c12b08f611f4a2d902e825711dc06e80cb00e2063c1628d7902563b3c43f412b80e235e4095903890ff468c81a412b835e01b40388d791e7a063c0ae806f1fca0b1423b8017004a372481a80f102561d3c88f93011f8104ae6bc818f035e01b40388f3d02ba043423b82c51b9240d4078812b0bb240dc0eb84d710fe0e7c2f18d6703e2090409f8325278a4c8a095cd79031e06bc03680711e7a05740868963206e075c89c818f1af201c423b81af00760b140368f3d02ba372481a80f1021a))) (q (ReplayFast.packedGroup 6 0x4ac00a802700da063c0d7812700de00ec23e8f5d1e561bcc0608f1d280203bc110857523e23c8c88f874f0ea21fec3ae87971cce130c1628f5884430054095806d08fa11dc013869d031e14bc79b40c180da36c479b402780da215423d847d1e9900560c7812b004e11ec23e801504424164379847706fe03042979016844311dc6e4847701ba032c28681af004e0574095847b002a063c23b806f0b92175411081c901de0cbc39a8ff4865f17240d7802702ba04ac060810d09c221fc2ae8781113a20ac6c342219f3e34247bf4027802a03040d7818f025601ac013815b065e08842f087731bb108860d7812b031e030400a802702b60cbc038806d1b22176413081af0256063c0608015004e056c110806b0a5e144a197c12708ee09ac110c47700d61bcc3c284fb08b9009e00a80c1031e04ac0d78477004e0cbc1108582865f049c0f9422188ee01ac37993dd0f09009e06080270ace22a2013c0c1002a06bc086812b0aba2274013847909aa16742e4806b113e16b471581d71d81009e06080150dce219c409886121ba217c0d7855d113a21f4086812b00de01ac030848308320124295843711461ae419788ad0d7e08846fc85df0baa009a110d06904421cf4854887f251a1c1a197c0c10aba227421b88a30d72005439385b50dfa009e7208d890c2d0056060818f035e10d400a845b0de6009c0ad88a9102a063c22d86f3018206bc013815b0392043423b803b07fe160c293832f22710ffe2e4802701de06bc0c7845b0de603040ad81c9021a44e43bd879903fa0f8c1b64027831e116c3798015018206bc23b807100de009c00b83ff0a1e1624454853108b217b436c864f0dce19d443387470d2514c60c7845b0de603040d780150a1e1624298450f831e116c00a8477018206bc6e493df0a1e057406d8887211e1ba47ed450f88ee063c6e4801501b601ac8478e1287ff063c23b869d01821c0c1ff86eb0aba11dc00a843508b606bc0ae84831026219c037818f1b9201ac6fc86f30256143c30f86e1133a04a448943ff88ee063c34e870308b61bcc00a8435018206bc45488a70d821b84433886910d6204c41987f9090600ec2e685e30dfa0ffc1f488968e07063c22d86f3002a10d4060812b035e11dc2c488a9114e1b04370886710d2204c4198483007617342ae8717113a12fc9458e388b9b043445085830ba6149c197887e8b1311dc035815d1bc634246ec445b802a11dc0d785cd08b6057422e450f933204a4487445d80d638f46e48de488b7116c2b0845b018222742b3859f1141116e060887d0b9a005423b8435035e04340958027002e22a438184590b0622746ba86e510ce217c4098cef115a362c9f288a708b61174241803b0a1e075c0ea88728a1f1724037806122721de43c0882b0e6e143c6e484bf0baa3de47d78fa9044216242d3450f80e201bc0368ffd1f5608842ec850f0ab5362e06088a9004e005c23b870308b235d434e85830dca218486e85cd002a1aa430a8d890bbe1bf42f18faa8e0703042e680150a6306bc086807100da14c42ae88a128de218443487db1066174c2d081d710fe166c2ad8779113e1b7436a878b2596223c456819121c2224a2e6c015086a03040d7810d024e11dc06e80cb002e00940ad81c90e0617242e6858328de219c89c881321521d5497e8483007603bc03c825727023f422e6c7030b9217342bb4d89846e0e5c9fa4703835e056c06088a10ace06bc0ad80c1114211dc0e4810d0256009c00b88a90aba116444e91390f0220ac6ba870309c2361e2ce85a69aeb1af436093e5114d1c0e23b80c1035e056c454855d113a009c00b845910fa072400a8435021a04ac372886710be204c8348cef115a1c1c38184e305ba4404077848299df01b436a85b527ca4e7471c4733a1ce1c0a27fc041246d00560d7801502b613f407981c919b50056095847d08ee03040d7818f024e005427f94370de6160c97e812b08fa063c753943689ff5074399869d0df9005627f812b08fa11dc34e80c1031e06bc03580150bc633bc6cc82111b5d33be34e86f300d61bf429783ff1b5e363200ac06b08fa3624261806f1bae11dca1b86f309f6198485f80148dd7507439986fc89ff06bc095818f018213fc23e84770d3a1bac2288d75283a50dc3798cee9aeb1bf4378873319df11f476694368e67101ca2146eb835e04ac0c780c10aba13fa297cdb706d913fe076804108fa11dc34e810d00d613fc29786f30dd63acc6ec46eb80d6178c2ec86fd07fe06ac05383670ebe0c943bd9121028e075c6e9452f88ee1a7423e84ff01da024c26a80db00de01ac0308025286e37ec2f185d90dfa3b740eb839d072e029c153875b271e381a27fc4770b061bcc3789431286d03060d7818f0dd6030439984fb030e14bc27f84fd00d601bc0c38dd70392056466dc10d220a44e2297c569025606bc0c786eb018214bc39984d5030e056408680610ac615bc00a81c901e613f489c888313821deca25879903fa22163a286e6802b11dc26a810d00d601846f09437013210748f88dd5008e086400a881d09591cce39984770d3a01ac7598e128a5f11dc060869d031e3acc375818f030e01ac6ec80c109861bac0358d8d039205640d7810d19b50306375818f035e04ac2978d75110a0304a2d4cdba39621ba130c6a50d42) (q (ReplayFast.packedGroup 6 0x1a5207bc1bd038203dc10a509f85d61c7283ec433006941e633286b4a0bf1ca41de871ea0af1acc35583cd06a5415635f9152a0a7157c2865051841a1042827c6dd1b194136a058704a09708ec18e5049a63a436a81fc6770d1d40f635c93c4a0773b741d5940aa06f049c97e5033824e454a818d0a104a140be251850ca05b15843985029861e0f341c55027861e0f341c4502384763d7a80ec4fd112d406633a8690a02f0924805c6bf20153da63928f68a0230924911500ba1b641ec430869b0f9139f673e86e69ffb0e7c7dd4ffb8492090c5344ff9997e166c6654ff78492090c5364ff5816e114c2674ff197e6166c5f54a6b848629aa7edc24914cd3f5e35883889fa30c3c6e94fcf84762b5a38bc6d90e2d3f2e9be83229f930c3c1e483889f8f145c7e1c05d00b214e25efd0c91ebd2f765ee859b17bd2cbe597859b16613f0611d82ac9f7b07c470e4fbb8e8a1b8a7dcc2491f570eac9114fa98492090c5304fa580ba11627cfc59d0b3e2e5a7cec59d1f37167c65d4f9984762b1a7c7c24314dd3e36368835d06a120b6416885e9f1717ac360907a9f13186430a845525b13e0e9bd83229ef71b6c1aa45918b221ad27bcc6dd26ad3db605182b48a5b0c8c18e852d12213d367a690669ed707c41f44f698d961c6a7b3c2491ebf0c1418e4dad872e36b27aec39326dd3d6e08382f69eb30e4c18783b707153d5e1828f509eab147497b4f53873e0f927a8c23706393d3e1e686d70e3d36666cc871e9e9b0c149fd4f4b8bda3d0636c86b49e77139c2864f399cfa1b92796c0e107bd3cae36a86b49e47114c9694f1d87324dba78dc7251bf13c6600a898492bb00544ae4f179fe6186278ac2e91e2307941ee4f0d8fb63c260c692b49dfb00c400f81389df300bc8354c4f8b36313a778c50901c93bbe094831e9dd71adc39586fc9dd3147c01a4ee7a3061b9276ec6c707561c120ffc1ff01c93b6e093818d03813b660cb81be9d930f347644ed78e521c6a765c6d90c9d3b2636b87229d83470c8a84ebb8da6193a75bc233044a1852708ce911c2221e275ac44b134d3abe33b83da9d5308dc30b4ea7820a1432752d3fb0dcd3a7643186e69d2f21843734e298ca238a2748c6c5282139fe8048f7b0b9e402a73ec64d10c139e601a83171cef148435a4e71873e21ca734c05d04ad399e4eb83e89ccb007c12b4e3f8d421bf271cc1db082138de17a82ce9c674ad4867914c9c630e9c61d4e2f8896185a715c05d099d389e2848e21889a133a702ce0520cd387696090669c27115412786169c23218c86d4e0d8cee4cca705c1db01c9381e22a84ce95e3019457848fd802a23f2701c43720f137fe36786b49bfb0b7c17f4dfb8d9e1b543984973802a25ca6fcc6cb0e3d37de6968d810b9e35fa6fac3ad21c245bc3824def8cee4de26f5c6bf0d862d826f3c0ef1d49272636389c89bc7074488547b783a21eda27fc0eb09fd37863628eae9bbf03c49ec4ddd80ce4cd231bc0f10c6d375e0eb92a090eb03c443a481589f620526eac1032505064e0e981929ba71aec9d14dd189c64ce26e7c0ed014d373617193309b9301040524dc781da4972147c2d5051d370e26d88648e030764380485b85ae216a42bc06910ad095602e82548b1306142c4453183ce14c26dfc2e5211d36f607f91d69b730eac8694db383da47ca6d8c0ff24ad2136032884c908f03a44234d898e5236222c6c1e70b190dfe314837e857b0ba415e404b80964eea3c3c7250f0d36be173907c848b18741224dad833e1654359838e9b47025404b92b49b3f13e46cec2eb01c9366e7dd82851c21366635683889b2f09241594d95824e0c8a6c9c2110bcd36460cf87328c8b19442a086449b1f088c13d4d8d861e0d426c5c2430c0536261e193c89b0f08fc4c14d7585c20a0268bc02f0036095a3b3c7670002003494a4d098daa4922677c22304fd228e41a800d08bd22862f78614912f1a54443d31b0dcd21f6359835490d343f403d485587e64c62421c04f2285118e20c8462848b4a941224831843a4efa415c7270e3d205623e8db890271b6c2f686448f0b03fc17f47738c121cf679786908b1b048c2c6473582ea129407a4255856e184411282548e67145c2ca47178d6a10a4381c5f900691bae35f87328dd30f841ef8393071d1a7631693cc8d271bb437e461f8246164483545cd9b363f5a2c4c0fd27b514c6278858f0b8d14be08d91408a5717ec25b866a8a271b64322450f83d20f7a22ec29d0591116e33b870510f21f5442183310d36188a1ffc20907361ca4207437f8d521a8c35790eb065f0b8413e42c588321354944875f224e117a110c0510942021a0c7c0ff27b504ae36085eb27561b8a060c5eb1061009e30e93d2802b009c0368015031e04ac23b822108f611f416293dd01810886035801500da337c0c78eb31b7506be3ad87fb095903067598f36804f00540c7812b035e009c11080c0858b01b434e8d16844317542f0847700da088416281cd1ebe342479c42c580da0b12110c5e100da11dc11082c59e3e342478c422188f611dc0368221058a3d446848f32858b01b42628e691a12398a110c16101de00ec2e49236818301b40358015004e063c23b8dc500d601b46848dba804f01b400a806b018211dc0c7812b004e1a74a1c86f30ad214bc6dd40c188ee) (ReplayFast.packedGroup 6 0x36bc32754eda96e0beaa75c3a7209953a604d80a1099949be4aa926f098d530ea449492a3cb027404d80c901a64792922c6ab0d5a0492010c397013a027c06980d5248a0082103c0cd040e530aa73c3a716c536ee0b0815b1b75539635886a906a5538e3c58750a9c30e6c10881c28b77164c2cc85bb03ce0392a6fc6db0c95450e8819142a9bb145c28d906aa9b74dcc09a9104a28741948a18034a9b317cc1268614a9af076c83554d5838606fc08a930ea9a70c4c83554a5a94a31c2a68c1df0375447e01a819b223d507e0cd8124a827507c7dd52a18dba4a82751cffd2431376e2d692c89b4f3a8c6ed94131b4d1c5e28a8716a97f0c1ca5f54a184765282a67c5151e45533614692269cef1b6473b54cb813a027c1c754c9874e5282a63d2611739531637c81c29df33be415354c3a0d606faa54c0a1295153060f6838aa97f0e9c1ba4b1d9632167c58e54bd86a248641b654bba9124e82a2bc19d28ad4e8628e93a0a9731fac2cb54b785be0b9433654b59c0e4612a59c2df054d52462f78615292252c602e86129b9f01146e754af9eb20da2a56c1e30236055aa55c1e520d54ab601792aca953109401a420f8bde083a3e5c7cb0639529e176827c832b06540de81dd02494b9e36392e6a94b31041d08c04a9470e9c1f354a187ca275c8a6549f833216528a1c131072e066c09281bd02e2450aa41c6db29121ad2a37d46f290552761d38bb4a93700ec03d549984760a1a936c23b2299329e9368ca6a92f0d5408f86b4a92b033c06683dca9271b7473b54918bde19c48c28614a9130c44a44548f86721ad2a46c54b291714fc35a420f841e19b2a44c3130069521e00a88b8a90b0bbc13e5451a8a203daa41cc0f075a2f2aa40c19d0b3151fe36e852106261ad2a3ec5a10dd505360a681eea1cb1b74872547b8176132aa3cc14f069d4bee97d8582a8ef0e9c1b953eb9faa4fac7045475863210a23b3c0690ecd51ce02d8138a8e330241d68bc2a8df0eac1d38bbea8db06642cc5469874e0dcc8b78708822f045c08c86b4a8cb03440708214a8c71944366864a83ff081c0ff546183be0f72a28c1e10379487628f8432a3cb08540dd50bba6ee436a349c2672175083e2f7820f0c2a0934309805d0ce21094050839d09864e5417282ff0196040c01a89bf022a06fa107d451041e0e7435c86110d2638a48f246938bde19c4279868d041e0b941ce82cb0d721a4c90e545f843a1edaa2ec3a71c194876398921c841f17bc3389447041d516e05781bea8b3080c07280af2765515e2928594a3031b8c86d9180a8ab0e9c1ed420f81764e5425c82e505fe033410793b2a8a30e7416682c9015e473a911c3a12445511ea2385ef053a19c4050866d073a02ec7099395096e0b34172824d05fe032c0818035033606faa25c56d06d1511e35c90af053a17bc338866d09e64ae4a2386ad01420e7405d8e13272a12dc16690b12206422c9f286530c221434267524187724902a23c39d071240f41fc9394a87f0b9438e4fcb84923f2aa1ec59d168550ee36c86469b97372c18e48db802a236aa1cc19f0b3150de06780cd07bd50d65a88249175d50ce17183dea86316745cf542f879a497aa16c24928573a9434d8824a84f0eac1f24887910e1a42a0ec23f055950661de925ea82f16b4965541184162152a07c39707a2065c1c5540183020da29ffc57f06c5427e1e7909f07114fee285850501c9433622190cca7eb1b6435a87038bee1c0a9f9c19f07154fc62218538904b20943014ac38b3e2b0a9f6c6950ba20fa29f4c15906d54f8e3df87f0a7bf332c9ecc59f195545968b28500a7a71fec3ad4825907a20929dfc5c30e354eee82880e4a757167465a53a380ee0a2a59dcb3b0b3a2cc295fc83f10721fe442883e51f3b4afc3484ca79f3a329a9c7c0b703853bbe1828eee9f1f09247c753818b3e2e527edc2431fb52f7e1248bdea64309249904f8f9f1e2bda9b4c24905592cbe2cf8b2ea6af092491682b30f8a20fa64cc59f0b3632629a9c59f0b3631ca9a6c23f13bd47268e48694a6731a54985d30b07c94cd607e81c29bf31c943c384f91bf105a60b4816f03793bc62818ef0a663067c9b453239ebe08ec55e5321860a508298dc1bd037e4c660298138a6171d1c3fa46458bda1912971c5a11ed14b66369871ca57f19d41cf8786a54b147c795446b8a3e11ac21952a18a3e1ad25c5d1e10b3e166c5c552918b4215da941c057038149d611d8ad4a4db166c2cf8c9ea4d70c0c7a84187830e4afa924c5ed2491264636c8990a4c308ec569525d85de09ea92bc35b25c549262388512a46707d41f4522b8daa417a8f0d1e1171948660a7913ea09f0edc8274f798d723de2903c5bd259547ce2228616a3e316742cf8be8a3d31b0c3608be29c0f02dc70351cb8d8e1c12652d1cb1949116e363845aa3c316745cb51d78e6240f28e5c59f0b3a32e28c0c6c1176132968c08ca4a38b167c2ce8c58a387026c05080c901ae4d4a44dc0151135008604e8021223d47068818388a303166c64e48eb8dc223ac433516d820a438a601c6bf0d861b046014f6d9eda133a8b1c59b16fd450e1cb80f7071644ee0ef81bca23f0e2c1c6809f2205444604e809f0719442e28a8f2aa20b032406982152699440e18a83170069439e04c930aa19f0ef420750bf89fa))))) (q (q (q (ReplayFast.packedGroup 6 0x12cc33551dda3ba35eaac4c47d1af5244635386fb299624a23e4c83912221f22ac3c0f11ab9050e0868142843f086410f831c84e308641428270ab0b1ae435b86611ad93fee53e8ba1047e2bba7e7cffb1f9e2d12ac1c69b0639560635c86b70cb155fe35c86b70cc155f60cf8f58a777540c9dd51cda39a4b8aabdc29d13a547766bb805d23b955e616d8d60aaef004c13747fd900a1ff2abac0ed116322c497155738eba029aab8c1d512c555be6b684891ac955b608182ceaad703c494a5569844a538a8eec6b90d764772ab3ca1904922952ab2ca5702522ebaab1c6fb03fe039407c81c2aac31b6c1ac555f8ab6157c9e6555da8763b2c2388660aab717d433654f9848642ea8abd157293137e61de8df91e361e1c1c9872929f2433aaacc5f50d0219b2aabc6bb21055556a91864eaaa7049c9c3499587ca19d44ca4299853242caaa8c6750d1d553e121942aaa9b1a046c446458c8a3da2a61d4c3006953de27c94f693a31b542e2871e8e970eb436189d10e96436aa60c4f909e24a6290dc1e72981274613389d09c2b38547ee82851f7d37060318dc08de31bc490d4dc180ca01a46e0502189aa1364810554b8a7e4f1aaa4c0330056009400e839723814aa611192a8aa8f1aec37e55458b46513a9e8c41b095a4f4421d5543875a0c341b945918b220e3aa7dc09f05d653ea122c4e30489550620191ceaa7f072c07987708d9b1b2413386ccaa7b41841d090d6aa771ca4a7a871e95072b7c541824914d92d7611d823f17552c0ea9d8b5d04762c0aa9dc243047e2b92498c93101c954e601e807a86830a0413e834121d554de34282a10cd954d61cd81beaa674cfc153550f8c22543aa98d33f21813a8601c807a86eb0c341ba4dbb9d4236ec6d24e6b812e0254735552f89b2138c74d5475806600c4a3a516b839254b48b5813eaa5b056c728552b8086029a93fc10124fd54a6027861304ad549e1ce8eeaaa4b17b43288614aa4708ac173827aaa43363c02780cf2219547e07b81dd037954760268138aa3703f410a5519801a004c12d540ba8163832a8bc2e52356422aa8ac49d2335544e1778280aa2304a4a02550f80ba09622fbc5f708e6192a413c28d0cdd169e2d381910f16209a797c68f1e5e1802a86c2050782102a896ce0d225a260aa85c35b0412102aa71c05d2951518e2de9292a887187481c511b83b60274082911aa20f077c88354158076043c077819129c601ea999c1d712c54c7604f82e701c94b8e26d841d08bd4aee08781c7032108ce15382330cd543ce1fd83ef0df941660eb8146a06721bc94e884c9d4305840af8ea0a04b17bc3364de59bca1fc280fc2432841406e1d183e4a0171d5403d4f498bea4b0a7a3c19f0d660e2a794c19f1def0e5c1c54e1b89c60864a834de58fb6453a4e8c30d0661271e0c690e0938311ec82c49b980e201bc0368f491e5218747a349b18fb60dca4bdc97b13621b3c2af8f18936325ec36c80151362157c4c049b18dba25ec4d880150d7a157c4918305137240cc0f949b98abe10d400a8451025625f24d8c55f11f926662cf899c92f71b5436c86dd0d9e150c4bd89d11226267401180171e3215b44548139025226642ce92cb1361266649a89d901b60364038806f12ae0f848a883ad0f8e3b5477b90690c3a4cca4bdc97b04ca167c480497b84ca1b74a1186bd0db225ec372886121ba00544cc89810ada3bbc453497b8d7a0994372885f20d2150c36a894d134619dc74893790b462504965898e929b167c13249098daa01c4036851d0b7a156a460c15d02b63792412cdf10c3a386a132c26511811b3618683a106610996484894d002a25ec80d88250ca626e412186cd13820994340900b138d406e36689c1129a099433a86d32092271a80ac3952575209636689c112122534038806f0c964f942f489b904862092366c01512f62534038806f0aee1b3432a85a11c82192a4dec5ed00e201bca31494d929a26f41328fdf8cea1b04754d31d0dc50996132894d938200542b5897a925f1d1c348426584ca542c4de86c10dc6217c3e98883138e362449794151d520cc4186894d077a3422754c265073e3422441c67720910b1e163861689574b0c14e8fd684cb542c06580db05fe220c4de901f09563aa44e0865f0d821b8c433874704c93aa680f85770b423da44e386770de6403a255c9bd0196036c17f806f1fbe19dc4e384ab13824b8c2bb44ab937a1b0437188670e8e1ec400a897b0196036c17f901f110612ac4dc85ef04ca0a1c24e8ea884cb005480f807100da01ac0308265204a401c7078f352042128ca21849d0cf2406c7c0901501e207240af803f21e5409630e8690a03f01c40379025203e18747ee44ab8dbe01c403585ff0256196444b843509f612aaa85c07100de17d476555098c8252126bcc15b1af1433e39490cea4e302ec2664d938e5e364a22ec39508b937260758dc88eef01943bb40fb81f649c2324c0650c9119163668644aa0f18748928026a52b11fc01f807a9bbf057c6ef847d2152050400880032529541604a94409ccf399c8a8550385ea0bcc07254f38e4e53caa80c04d010d53fe3b887ed0cfd53f62dc85e6a9f704148a352c1a5821b8aa7cc40d29ef0b9499654f5878e0f1407254f38b62179a867c393219d38de0578e36a9e3014404554ef8cda) (ReplayFast.packedGroup 6 0x144c23b85891c8e129c72d80f32ba15816b02861b019a397c31786351cc2395cb1593db82b24f6ab15c0cd2122395419285891c8e037cb158e5b094e02347288e4f06b64992b15c4e3083203cc23c962b08c2394c40581e503da42a498390591cb9581606680df04fa00748d8c0890c6712a472f454d838a037c6c28633267a09f49a382811c9258bc72683252c0a398404b82d71c9e390c728963f067649942a68e5b1c8e46c407881db260e1dda319ce5f1b0a018c0e280cd01be186c31786350c66398472b84e32c82390c0f481e303ba394c7228e4705ba025407792970ed239548919643051f09eca9182171c9a0a3c15482fb1c9d590e06c80d319f209dcb02834702a210a47245641819a037c72782ff2c7f3944727840307e21534723563d81be584413e562f9cbe58bc727563b8f02203c23256398ffe202aabbd5772c62391aabbce5f01be33e40af8e431ca255dc725833f050209ec319853f21d555deb1b815f1c86152472b80ef038a018c0f48e5305ba078c7228095225644f489396391ba2119c03b9576ac731874b19563183ba58c4721563789c6139472b96358a823972b19c5491cad58c60af8e471ca2037c8478e4eaa73128c8d14871864a548c72682d7012e037c13d82231c9208bc00e82810cea07140668871011257f423b8e5709c657440798e5b094e144a438cd8510e2397c27186351cad153672f8d8501de394c0e280df00c633e42a683251b1e09eca9182811ca23924117822d1c9a18d4319862f0d6a395c7308e4f09c6581c3a9953908fa396c93283fd080a41da2a6ce5f1b0a03bc72980df19f24c0c727962f1cc20b74b158e570c6a09f49a38e4d0a9a025c72e84e515e158be06680df0c5e494417f93472c5b0e64166562b838a0b74271864915e2025c9e5c00d1c9a119c30d9346a607397c6c280ef01be088c9e5933d1cae186c3178e6109c64a5c9818e54ac530adc17d5627864a09ea6d9c2d71cc2393cb088db2ac4b0b747278e61020e13b48db56238c364692b10d5231c994c061119300ac3f0b849a182812c0a3922b0ec4d3083612b2b0dc6671c995866004813e8b13162472f561783aa019419587a722561cec89e800f04e51e9e004800b0f4d448616882e105c6392c729821d065609cc3be9120a51f086c169828504dd465e0838e5b09aa135c9478e56a1f743ec03e4db381fe36140818e47020e396c07380cf1b66392cb0b91b104f943f687e9196ac2f039c07f8d85020e396c0818e471b66392c06796191cae585c13e56198206391c07f8d85020e396c0738ddeac2f039c07f8d85020e396c0818e471b6657f472551b199f2135426b8e570a9a39726d9c09702be07241698285132621c48d8832509ae13647288e531cba39841f88db2ac2b05640af961382ae390ab08c62f1cbd583e2468e5aac1b125c31a92b708e9582eade8e5eac1301ac07f80e4ac0f025c16a912aa37b0b4c72791bd1c99581614292f99ca20cfc725442988524be2b01ce51067e390aadece4f095256f472850ffa1fe07f2b00c4791caa014423b9411011557fe1f88e50abfb33e4117822d0aa557ee078807cabf30cfc72855f789c61192afac175210d57ce19d8e508917122cadb55a1864a54be72690e91c8950460c48e50848b11f4122528f8aaa3972892c1731ca136c6893846482e736c4723816f02e6393a6d8c1c71c8a05dca564173a95a39140e381d11c8e394c08194111ba9059e72f817308ee4a3c72a8497094e395ca97861d083244940b3417381fe57c40464167a51e395407f809705b6019c30e885b09c6106419281671c8e39446d881731ca6023423b84a708c2568472d55f182e63942315c61d0832138c23346258c561892244c4890d3957be1ce80af0385275e1f289d7209557b628a955e9c632b341d38a9c981b38c46354bc997fe31b41d08c3c977b2ef45e483ad18192ef61d583a71779154e2a3853d0d6915362a6855321d55296a3794a4abd7419c5ff55e9978e0eb4605513781de44daaf3c56d06d957361ca95ccabcb156435a55e38ebe1dec6bc52fb8dee1adc35d86a50bce4bea8eac6b923a9578600f8474abbf04343bb55dd8d6e0db467f55db8d6e0db468355d9a68e4d0c16655d786da4bd2aeac6b706da339aae9c6b706ca35b2ae8d1010c92573e008845ea7ff3f147f682851c451bd69ff86f4ab9b42cc0f28388ab972d6c580824917e5572635886650dd1571e1d383ab177557162e394b901c9570e0c4927eab830404a80549d87565272adfca751f522ac2716c47d08f238b2adec0ff2b77062404655b981fe56de02880889e8314547a055b58142027c04e83910d661662ad9c09b013a54d2ad8c45129d152e606b80d301420274a5c55af8726532aad6c3c324bd3bb60ae8eec9dab057476a55aba24e4b8aad4d1c3089653a2ad3c30f2995569606a80d312520f5a9c5c0d701aa028404f938aab4714dc22c55a1901e54faacfc09f013a471aacec09f013a0e541c651c787260e3242bc857238e064aacdc5f50d6956660198031063155562f69554858f11441635597872a0aec171838f03ca03929ddc39d277556561048135137d12c6179950327f612c42655593813e028491755918be60934979558999ea56246bf558f85e219b28bed17d108d477623e847f23b956362d092daab17)) (q (ReplayFast.packedGroup 6 0x1e2c725802300520544730801301ce07840728e5b09d213ac2738e571cba39642c5933b2c721c02009ce61023639140e8878b1c96019c04a81251e0e1ffc3b7912b21ee449c0a585491cae18743158dd108ce395423b80130842107c12d8273065a0c9ca788e510d3e361442f80770dc2397c3798a569e0f1b6408f811d19f2566a3ffc11d023613942718e5d216e395a3c5d5f90f15190e31d86430d691e4e3148e5e824b04943c99115062633e416e82d51cc2393433294928f270494168878b805e09ea2d5c47d2c023612092ce4b05a6393416c8e530ffe0e1c01880290046006c88182db1cc200bc67c86650b5639742908e790aae04922d5ce4b05a6393416d8e610cce396416c8e530ffe0e1c722836f1c9e00a43c580231b9a391c2d58e5b018a030c08585cf0b16064c78387928fff392c727815100520b443c582d91ca6008c07282d31c9a0b6c730802f19f2430433282f528fe0f5a3c5c0231c9616ac72d82d31c9a393c16c8e5305b6398405f82d10216054467c84f91cba1e2c3ff83e1220e0f7419283131c8e0f8c1f886650b9e525c1a6916b1c851ffe16d8e6109e6396427b8e57083a13e472e82d31c9a0b6472980c502160dbc1c38e450b16064c3c9881d095d1e2e16d86871cc116ae16d8e6102a213b48de452f8e2a41e2287c2d109ae16840a88cf90a5e0cf48a08e450216047429085490a96395c35a847d0a1e39642c592e3100e202c3c587ff032616ac1b786ff07c1143e19e82d11c9e0fc428786631ed20daa0b9c1d902e60cf472951898cb2397a8a3c1d50ea601940f096071c9a1d3c004883505b2392cb089346a1fb07540af884921fa37760f08cf900f611f472b8e5f06fe154a424c1d500ca07840008007000600f409f8e490f021dec9a1880f0c36212472b86411cc236fe26c82dd225521a672981d903963974723810310d121c60338e4d012e394c3a78753106a377472e8e5110d3394c0ea8e4303a2391408d81cb1c8e05440b9816f08060ce410a81ab071216b4835454d85be153242ec2f101fe46223dbc2e5228d1dae0b891308c9319240ec81cd1ca6391caff924c8c9311f40f084e300d20b5c04b80c7106a1dc4854874f101e19243b5861d1c964d0c6ba8e49064a00f403e961f1c86573c82c476b812e0b5c271806903c21daa324c06903c21dc440796228c7f0b5c14845138c36144c72582e105fe0bec2c4c3992bb1144eade8d850c3613540f0806902a2187473084f905ca422c90786ff1ca6144c8dc80e51c9a027410e87b71c89144e16c806d1c8607541958e511b7e4fe472383e302be0ecc3f387e90ef6586406343fd8c92117a0f5d0f71061054642e851308ee0ff472d81e103d6395c0a88e4b01c211fc72a8e5f24c6150430d862d0a9239747308e430c7e55dc16d96172a0a394c0f28e448a270ff472d851309ae39740f585411cad144e2898d852822144c6c281eb1cae125443845138b12391c1fe8e5b03c205447258513012a00040048e4503c607947218e5302be21a494645138a26397a3dac8230a01144e0f58e570a2639843168e510926466a289c3fd1cb607840f58e5702a2392c03381c52aee0b6c895875300f6000c88085128b130ff472d81e102a2392c0e2858903ba076c0ef8d851c8639149838e53012a0b6419596310eed078607880f303c116a62498e5e851f025c04c828f1c9907ae0a88e4b0f6a390c0f48e5305b207140f18e45012a0ff472d81dd1c8e03cc0f58e5d00ce4a146c2847d09aa031c3ff912b224e173c07080df236216a2942c7b51c8618cc0ba8870a4f711e491c51b188ca374437f861b0d1a3982438c0cd01191ed61fe8e5b0f6a391c26a80f31bbe21766c280cd1cbe12a4add8e508f6b0ff472d84d502a2392c2c481db03be36147228e5301e2217231fc4e10c7e395a34ed5c31ca118fe27284dd1cc23964215869c87fb397c67c8e511c9e128c07080cd0a1a037c1fe85de8a9b0adc93d45138a92390a147c6671cb1078672385891b0905462a681511b0a57e428941518a9a037c67c81512aee3984728833f050218fcaa5415182a215340ee8e4701de078c72281e91ca6078406680df00f21d3c3da828f2bf215320a8c54d01be03640698cf9007a00fc7248e55044609f413d86db068e0544214454d90e2033472f93db0a994456af98e528a9b144c2a68e611c86033406f91151cae58ac30d827d003a4a1288ac0df1b1f57f431a827c90e315347308e431b0a55dcb20454dac7a033400e91b110e215347214871819a391c72895411c9d15362a68e612c7a088cb17454d9b0a057cb1b854d007a4c0c724454d82be078443880ef038a153403c800926891536abb806303c207140778871236a445472282dd03ca394a289c0df04f6033400e910d0ada02220f0c0cd01be078472185130a9a363c13d801d2be244326c7c1e12c05144e0f08e43019a037c0ac85131b0a443400e95f904f5144e0f08e4301be55dc7308e512c5e0cfc6c741e181be144c19296051b0a1534abb815f00ee3984723962f03b60784111933d260e3974a84861b1cae4164270963a8a27033406f827b003a088c2898159221a3614abb962f1cc1144e06f827b00661534289960d1cbd144e06f82812c22395c06f827b003a03342a680892a46393404b822f0502071473084e305ae) (q (ReplayFast.packedGroup 6 0x9c72581d700ca04941a0873b2c0e4f2a1a0c11d1c8a048c67c8e4f05c20d0430d832e8297009c7258325002601d42d0811d1c8a048c017851104fd009e0098e43004e0cac2108e52804f393c03a8e570296398430e80270026390c0eb812502160cbc3d3873a884310847238e4f00ea395c0a58e610c3a009c2d0811d1c8a004c7218125021605441928e5107e243a41ef8e4d1ed2025c25780ef0f0a3612257c1d727d24402210ce4f00ea395c0a58e610c3a1084013c0131c86042c16f82e31c9a394c195802720b110860098e43084207841978e5b0656155c729442180ea395c0a58e610c3a393c0098e43024a107eb0b8e531ca20fc48b3414b9c9e004c72181d7023a3914092810b02a20b940a5828f0e76107c192832b1c8e394c1fb819b07ad107e72782e50296004c72181d7024a042c880873b02be54b41958d8510ba394a1b8c1590c66022a0b3d2b12a32119a08ece4f023a39840098e43012a01d472b8125004600a40a882e50296059c07296090206041c6c28e471cb6057c26a944082cf047473080131c86073c04a80751cae019409284d109e613b43b88e591cb6203c20e85ab08bd0476727816700ea395c08e8e4b0c3a004c72182df224239320b3c0751cae0474725861d0026390c0858023005205441b8816701ce078419780e51cb6393c19584eb09ce394c7288e5d1cb20fc4902885682cf393c0098e43023a392c0b38e510656394c03a8e5709c6073c092809500ca1dbc41483710c3a05441f8841f07bd059e03a81671cad0dc603a8e5709c60474725861d0026390c0e78095024a042c192873b065f01d472b80131c86042c011802902a2039c0f080e51cb613ac2738e5d1bae396208ec02f023a0cbc727411d805e04741768327abe609ea08ec013031a4914017811d03c2396c727915905c21a74932831306a6361420180ef1c8d047672f86290c5e047403a8e571cc2059e27180131c8602540e7810b024a1cea08ec3252a4619b203ac0131c8601d40098e43023a0dc47258e510656394c19381670c360c9403281250062006c011802902a233e41c88e4f10960fc472d83df07ae078437f86d32206397c313862d0d6a39840918e45012a53fa1c8c2e31c9d0dc60b386351cbd0d36a91955a864f059c08e80131c86397c31a862d1c96398419584d91ca6393c2ab8e5a82df004c72180230052054419341678062059c23a816f2c1d0c9e91f81071ca646dc1958e4a82df58d40f0803102ce11d40098e4303ae135c0b784951b0905be018816708ea11dc0098e43024a042c0b79139220242a4000900a82df047419280131c86057c7288e4702de392c19593151ca505be017827e82cf047419280131c860494085801b005e038c06884d109ea13bc27482831cba396472d8e4b03ae02640f0832b1ca6394488081590b52021c42a8d8502be391a08ec0131c860494085811d09a213d427784e91cba396472d81d70132078439d411d9c9e047472d80310b5211d4011802902a2041c3db91b92ab50476b1a81e1006216a423a861b0a42004c7218125021633e40eb84d70e7602543d38e451c960484321407583ae58d2013c77d1061004e00980271cc20b947274027869a004c08d8e45012a047c08e812519f2393c16f82e11c9a392c193802702ce36147288e5f00ea429472b40759c96019c0a884e30ed207840778e5b1c8e100c3b54027864e1e8c0098e4f05c2392c033811b1c8a0b8c72982df1c9a0dc410e811d07220d3404a81250ffe1da42108e570c3a009c0b38e511b0a03bc03a8e4702de28b2210c0131c9e0b847258067069a046c7228095024a0c9c3ff876903c2396c071803108ea123c72f4327823639140098e4f05c6394c16f8e4d06e20b84725821d024a0c9a1a6c11b1c8a074c0c94013895e047c08e803119f2397c0098e570926429a009c0290046054425780e501ce004c729878b1c96019c08d8e45012a04941a68e610c3a138c7278dcd1c8e071c728876f067a0fc44149437083f1bfc33f434d895e397c0098e53023e047467c8625069a3934346811d023e14ba1a6c11b023a047c2578029004605440728cf90f16392c72f8625083e039c0098e5300ce391404a8125051a0d3435a85590e3239740e98771103a10843318e588ab30544374833d1ca10d3638a834d0dd1155e9398e50895f03440098e531c9e57fc17f41938a8a3972009c78b1c96019c08d8e45012a04940e880130296064c26884f709f213cc3b88e571cba396440e84218b1621920c9c013023e047467c81930c4a397a193d1230525064e00981930296046c722878b1c96047408f841f00ce33e42ab86b50cca10820c9c0130296046c7228095024a07443c58e4b00ce047408f841f0ee220741939113021633e472e862b1cb2162c0c983711c9a199435a84af083a156472b462b9c8a019c3338421a8be393220fccf9083e397427084dd1cae396433195e4883f33e42aa8e57083e136c72c43278026052c08d8e4503a21e2c7258067012a047c08e81250062031c1938e5d084213542aa8e56884300c408e811f0026046c72281d1012a04943c58e4b00ce052c0638029004605441938e5d1cb64744727441f8d1a198c196c7130d690c9e67c84d709c2395c31e960f2799052e011802902a2039c0f080e509da396a009c11b1c8a) (ReplayFast.packedGroup 6 0x86404c93d505b643dc20f825a858339440f58e5b03c2393c00380710496397cb058d8500c60544726809705a61e8489e90f705ce0b0407284d109ea1dbc72e841f82e64f0c72142c181420b0446442e79c9a025c0f0960b1b0a018c17282e31cc2394c4348dbe8583189c3168672848b107c72741eb9c9e054472f800709d207ac725852100e246e4726821d091e14340a38e6104960be415482450f46448c31f424585f2582c6c2928f1062392419282c11ca23bac1b241eb85c218d49d640078a4218cc0038e572c1636140f58e59097e395423d8e57000e07ac72c84bf1caa10640a38e6109c6092cb058d8500c6118424291270aae091417f8e531c8e0b7c07782e6848b001c72f85592c16361467c828505f2392416085e5205d07ae72b8007028e398427185590496582c6c2841d03d603bc723824508c2201c89182ff05f20b7c1548e4d043a18fa242c4e32a0e386c10e8e490a9a3932122c477234507ae04c8007028e398416d8e5709c6582c6c280630aae0bfc17c8e5105be0aa44348e4d0ede08748e940078ab2395c12581511cb6001c72c81eb1c9a027c8dc91b71c9616ac0368e432c163614122887505b216a2122c1c903aa12120f5ce570496582c6c28e5b000e39648d3880d21ee18ac0f58e4b05a620c41228875064a449472141eb851a001c2ac8e5f02a20dfc0f586728c57001c72c8e571cb618ac319d1611c9518ae146824b2c1636148d38807224608741698875239e394473088690c7e0b8c8c840079cae396c26a960b1b0a11f40f085590496018c00385ab1c9a0bfc72882e31ca621a46d896068b5705449fc91b8800f15640a880a1236e392c72b824b000e398417280e500da390cb0d824589aa582c6c281e100c60a3472883f11ca621a41959607227a20c2003c4d52c16361423e81e10496018c009815105b609141428e491ca2100c1f88e471ca6072c20f8e4d10e2581c893913d08c2216c00383252c2a01ea2d4d5ff1ca50916b058d8503c209122c4d52321e20b322b9c32f1c8d148667c85208ab3038c67c82ff0a4336dc728451388fa57ea242c5211ca5092e2ac8e4b0c36092c8e78e610c3a395c2d489550a26396c24284cc8a27397c12591cf1cc21564725861d1cae186c2d489551cb2582c6c285131caa498c07182fe8a27137c01f847f27a217fc32d424b8ab2392c30d8e5f0496494417d8e6105be187472b85a90cb62554917424b9cbe092c28984931cad144e12584770ab2392c17985891cb607841548e5f2c16361430e84d50a2639842b98e4d0cce0adc72c8e49050a00f48e6807c8ae739740f0960b1b0a018c04b82d3043a57fc72981d92211092e2ac8e4b05e6162472d82a90c36397cb058d850cbe196c2ff85731cae187423e85131cc2092c72482b72bfe3c6c84584f3245d092e1428219007a57ec125879f0ead15ce72f861b0cb605444aa85730b5613dc73045ab8cea4b7a2b9c0710ae603922c4c61b1cbe05440a38e610c3a395c274884b091e15ce01684748ab3186c1709343268e156472d92652c5a0bea2acc61b1cbe4d1c72685591cc20d2c72b960b1b0a19242898e5c8ab30b84928858905fd0d2e170834a84e309c401e90fa8a5f43ac13e452187ee391a257c0512219122604492b72bc110867278e49083f0b7cb14439185f60aa431f437189aa11e48fe434b9b1e397a1a0c15f2c050cde6ba81031c8e041c72d832f9ca20c9419f833b066e390c87e8e52864f17bc30b42e79c9a072cb03428f82ee055c29f854b291d051e0a38e4e83d70bbc31793ac82df041427695388297108c244414799f20b942b98e50824b0b84193411d839a4cda03ac1070f6d009e0138e4f1ca233e47594027804e054472782e523a1009e009802b003200b40508e591cbe136c72b862d091e4f3a009ccf900ea395c08e8e450242048c00984e309c2136c26a8e611cba396472d86630d6a1c4c2ea8530802704747228023004e39740a380131cb647647274013824a004c72341258052008c0b78e61004e3974a7b8e4e8027051c0b78e61051e009c72e814b00ea395c0098e43024a042c00d81c91bbe44041b88d8482df009c72e81470296047472280751cae004c72181250216006c011802902a2393c8ec8e5b02de391c0e48ddf1b0a582407f84f1221a39640ac8099220105be0a380271cba393c0098e4305ce392c0a5812500ea395c30e841e828f0b9c72580751cae004c7218125028e0cbc730861d2c2e0e44729414781c60b9c72580271cba01d472b80131c86042c05e81e11cb6393c0b782e505be051c7308e4d0efe18740f5432f85ce392c0098e43024a042c17882eb1ca639340ea832b10110b9e17382e11c9d0b9e08e8e45024600c400d8023005200bc67c827b04fa1e4ca41414b804600a40a880e703c203942758e5a804f00bc0138e4b02960bb4b1380271c96052c17680131c86075c03a8e57023a39140918121024a042c0178cf920b21e0440782e70e76025c04c800d1c9a3964233861b050619a41a586b485cf00bc197414b804e392c017814b05ce393c170832f865e186c13e42e79ca60d0403a8e570216004c721814b20b21e04407877b004e392c0eb811d1c8a04840328125005e1cecb03800d1c9a119c173861b25ea0a0a1a0c0751cae042c0098e43029641643c0880f0ef6)))) (q (q (ReplayFast.packedGroup 6 0x141c267432f9e7e3bcc0ae8e1e86570e4c20742e783ce41aa160c30f29a50ae6a42866c85271cbc1cd92dc852317d42f7865684f71adc368872d115e3e341a9840d06fe522a136c5eb1e5d092e037824a84b7041c84a4255a3c60c72116c675204908aeaa190e105221e3c0c84193825a26fa0b9c29d0ce1059e9cc8443006a17f41528151897219c20a3c03520ca4fc209ec0b708a61332092c3972a8d031635886a906a101e626b81d910690136178932e804f0e6c2084013809a499a007c1e529a1002e34684f30ce1001604d8397000900260778dde800f03e415d9328800b02dc88f400389664a62000c005064a002472580011c86000c0038e4f21e239246d99620800b393c0048e4b000600047218007001e394c0028e4d1b6639241118124800b003c72980091c9600140008e432c1636140b38e4702be001c073822b001639148da8037007a392415b8250801f001c0838e5b0012392c00280011c86582c6c281671c8e057c00180c50186039c16e88491cc201e43a7914728a5002eaf78300801339440b3800305b2394c72783f105a6393417c82b903850016001960b1b0a001472582d905a60a147278e531c9a392472883f1032500160b38e470006031400380c92c1636140a880051ca658947278e5b065e08b2002c003018a0012001c003000e09540048e5709ae58d2004c4d509c6138472d8e61004e3972001c00f0006392c002d5f30002390c00380e7019e582c6c282811c9e397c08381030c6a396c7238ddf1cad000e00480011c86001472482190006004c3a7910f04da3944007800701ce582c6c2806302be04f4723883507e6002a009c0051c92582c6c2803d00060004721800701ce01e40af81471c8d001600180011c86001c065960b1b0a004c004815f1c8e4a8c12d874f02e6395400287ab21ee203c13d809701323934ab48e5884f7582c6c280070002390c0af8e472546039c9e18e5d0a82395c23e92130a25001600180070002390cb058d850012057c72392a304b61d3c0b98e5500ba00140078e5107e6056413683252332397a002d60b1b0a05cc72a8007019603240098217000a00d428984231cad096e007960b1b0a000472180091ca2057c72383f30006001c073806319f2443c0058835027a073c0eb90f51c8a397472682bd070e1c44a4a400b812e02540058e4d1c8a35cc13641eb839244da004ce4f0006003c0008e43000e039cb058d850206391c0e487a91ca20c941f88009012e0254a9740098002390c00381031c8e0724073960b1b0a018c71d4003801e0004721800701ce582c6c28063050a393c72f8e491ca2041c08183f11cb6391c0af81c9001220d43a781eb00064402004c0011c86001c0818e470392582c6c2815f012e0254ad0800883d7001c07380d101960324b058d85002633e494a807b1caa11f4308805d1cae47d437992630846158c1b594890e2d003e0008e43000e039c068960b1b0a018c72981d51c9e041c0818e5b1c8e057c0f58e4b0656264c72f800f1c9107ae72781eb1ca608b6b058d8521e2392401e80070002390c0818e4702be041c72d81d501ce018c8ac9523045a3934b0387531bb90916067827a83d707ac7258245000e095672d81071c9d09161228e4e8497088c2144245800e582c6c281030ae507ae19280011c86394c0ea800701ce0344b058d8500c607ac4c98e491cbe393c0838e5b001f002441a912b0eee1d3c89e8003001e4a5403d82731caa11f430d92631cad002600381071cb6000472180e72c16361404b80091c9a04fc12a90a91caa1d5494a41ebac1636140008e4302be059c72341e18ad60db20b3c007028f040c7274001800e039cb058d8500c6004c0a88e4f020e040c72d8e47000220140f081472c2a0d047288e4b067a15247298e5703960b6423e88a2828f051c0b38e4a83c3001c8cb8e4e83270adc17c4147abf2393c003960b1b0a059c72583370db2051a0b3d633000220140038e4f0206391c0838e5b01ce582c6c2847d09aa37449718e611cb2199c72682d30ece07340c94147800220140038e4f020e396c067960b1b0a33e419b861b278e154472b9197234900060038e4f2c16361467c80011c960cdc36c853f21d6456497c80018e9e582c6c28001050a397c7248e510026054467c86f3051e18342fa91888003001c72781031c8e041c72d80e72c1636142a485451cae397423e84d5039a01fc000815905b239442878e528003001c073960b1b0a018c0b381471cb611f490a80010a2505ce01f847f2bf504f6192801302a2056409e9612828f18740a38e60800f393c00381730696392a0b9c1eb1cb6393c003807102a205cc0f084d909a6398472c82e5014203920f0c2c102e6091472682d3012e582c6c28e5103d6396c0f08e4f000e01c4125806302a244ac89e8831064a096c73082e5239e4d9c072425b9c9e092c1228e4d05a607ac72d81e12c16361403182c1012e44ac89e88310ede1eec3b887ed043a096c171867f05260eb472942c1848a3944727924310d105ce1228e4d043a0b4cb058d851ca207ac72d81e11c9e001c03180e309a213d427b8e5d1cc2096c0b981d71c85096e04b876f0f760e42122d60b1b0a09141428420848b07ac72d81e11c9e001c038824b02a2394416091b9048a134427a84ef09ee392472e8e591cc2) (q (ReplayFast.packedGroup 6 0x442430d8159064a040479f804b05523cc47428e9f1d3205fc12b8ec50c2204347d08cb5027d3a660a4804b0a763cfc02780890202088c122832505523a7c067933d0c3605fc19282570c223b8494f884d1d3232d665a87809dc3000478090b706e13a7e7d68e9f02fe4a7c7894e859e6201ac02781490112033c99e853b0192088c1229109055218a419290931e7e012c8ea834305ba3a147be929f02fe3b82798c1490a763d1416e8175009e052404480cf267a01ac0648223048a4424314909323aa3cc41a1c3430c713d160a4853b02ea06247a25107809e05241118245029e14ea1fed10702890036ae8800d07f93e5e0e481d51f2d449608a82c18b1e0b02736c093013239b2160c2c106970d2c8355123a0ca14e288fc419224918e695094c28293127c11186392246447c88a8223009e01ac677827d0292095c06a92cf2a51447e8918639223e33bc11194a7093e0624a729528a23f448c88f512580d2138c89451238c72020c94351218a4a148c01a511f893e088c88ac04f04ae17b4a944639809e4434067933d093e088c88a862f0c7254a288ad11f0912445288fd521009e4434067933d0446125c12b5115809e4434067933d093e088c31d95289dcb4a7c77251098446204c12b510789c658ea87ec2a9108543ee0278256a1ef17bc87acec310c943c60b984f32585436602a8256a1a317f414d866c9ddb3bb470b50c1872a0a7416544978ca6204a244c4972c1a18d40198489019e09f285bd2a72511367e04f8d9ea14b0334070850ca13717ac1218604a12b4ddc3704a6987260e22122c24501112996534859f14c93e3e7c78a85047e090c57b507d825a06ea83cd04728863fb2339c0d70976165c2cc909b0d5e19ca828c71d29ee1c7a81ac1070a1940be14e9024a017090c38b50098dae16c44154f9389724a626f2c18d1bc93e36450844b0cbd3e1e32f92548d9b0e8486886cc9f0752dc9324f75889649527b7c69928093da6a4e8c1a9e83077c4e84f3f81fa1db2797d489006a17f46e94f1faa9e2aaa6f2cde507cd3c1e225832687bb0bc41ee4db19b620f9a774d43117293b0e34292989d671b7c1b24eab80ba18448fa4ea181d24d7a735c39f276939862cf8c569cbf0a343364e5d959a167c56e4e5b87420dd272ccec311823c7a5e4c3a72815271e07a94f124fe133a372c6c7075a21cc37285a110c24b243ed89c685ab0b6416a8fd2977b2ef45e44e578b864c5a72ac3ad21a5377e0e38dde9baf07646eb450f8626143a396c1c70e59394e35d8f409ca30e6c8284e4f81d654aa71bc39b1c6d393608388ae9c97135493d44858b921212009c17f00251dae0ee876a9c9317e4a9b4e4781d23a822fbc6d90bed3916037931c9c870d6ca864021805a00822a6c4a50a9938ee0498e6a834b078c0d242c588f20b12713c397223d16ee28e85ba81831b04060402180320082109c72f0425386e0568e269b3b19ac33884f71b39379e02c90d89bbf03ac0fc4ddd840a102a6ecc397073a52ca6ebc2dd23290fb61f6924690fb1aac43e4dd19f0e40d26e5c5071b67112c263428185da0a026d8d15d21b5363e27d86949b0b17fc32c4d73841a1052388c7290e2133e63e182b4996b203c1b8423584ee08d262cc5ed25e52fb635f8be98dc621ac5cbc7f9284d2cbe92f804d235928b61e993c8935f0924a1049939f263d140af8e24919312d422284cc915f13b428648a3897219c433786af0e1a164a2e0c5c10d0e3b5a438c5bb097603942dfc5bf293d21a6340929890cb19c433582eb0d19217633b826c90b714dc380485780b6568a42ac103042921261528234905314dca39481d9f06260a297c35306aa0bb4297480d9eee3c9c0af8df08e231c4438f48098e8e40623ffc3bd0e22417a3f6c5c9165d13d6684866d073e13d23ddc5bd0f6f147496d47ab8d2a1ea63a387cc8f4f092441c90dd2b06180a34bc5e90d2e4e24336479f82a21abc9744793aa9e2a6a3c7cc270b3e30da3c5cc250b3e30d23bfc1370a6e41f23bec35b21c91dbe397907e8eaf005478c83db13151cf626a8dde8e7707240fc472d82c2505238bc3071b951c5631795128d171a2c38d47118e52103c20694f70e391c0602d8efd08b11ba60e48de68d7b00bc0198f8908b11a7e02b92308d3b1cbc9d44663a3fe1c7a32dc3a1075a312a324c4dd2621190e0df8053037918fe02c8055038118ce08c8ee88c5719d4375460da8de30122d9c67109860b322d5c5b3293d16a601982a705d614aa2b9c5fd02a11566704900908fe40122abcf6f1bb20a147ba454d82fe570229dc04f0115148633b873d1b0d144e14e83950599143e7ac89d3076e046c9a38358891f45e4371441f88a614e21a0c485083e0d043618be91b1231643608cb7091e2b3c35e87230b8a4f2437c86990d2e1b9c430886b107243743fc850f172e362c18f83e9196a049c0f88f79058206f2287c41f0682123c35e853b0e4513d61468372891f121420f83410d862fa46c48c59073e2212242c41f068246b2230c39d0379107e35f841e8843090c56a43418d7e0d0420fccbb0d7e2e7c35f8ad50d321b9c43090dd20962d0c2ae8c9f1d56049c0948a4d0723082c4df437fa6161a421a5c39707110d0636086c30d021a2434389af17da32dc4d585b50e4e497c1ea92c4867b0284278932a866f) (ReplayFast.packedGroup 6 0x1b403580230b9a1cdc2ab8027073e0f0c1db906b0a3a4bdc2d08dbb11011cde030806f00da1bf4353917f0e6d1736030806f00da173420283f9069d1736030872901ba0364038806f00da01ac73185cd07ea0d6435986b1061e4c1497b85850a62219430d91bb1b363f62310c0610736005c0118139263625ec06d80cb00e201bc036806b004a0bec12886211c2a222c45a841106b21ca435992f70a62127426348b5831a018406c807100da008c1cf83c3076e41ac479851d226a4bdc47385311b65222e037806b1d8e36941428ed0910322a443988ac8eaf01841cc8017004a4a6c37e473780de01b435386a106a9188606d80cb05f601bc036806b002e009444582511b76155a2e6c07100de01ac2e68e0e8aef1aec8f5456f8afa0da22b5c01500e201b42bb897b0b4215ac2ad89730a3a07862ce897680c315bc0309169004a005c0f0862100de01ac06580db05ee1bd61288e1483c301ac06d80cb05fe0784030856f00da0db437a8f8511ee36ea37ac06101b2032ca93821483c315bc03081e111351bce1cb8f0e8d97135422f4621802a22e4310856b11951a4e1d083e48c4315bc36f806106d90c2641c90dd2b06362a030c56d0d26005445a807100de01b445c88fd00c2090c4be83090db617b432786750c420e7cab0830f127e0e9c71e898a8c430dfc45a43098ade1a4c1af8f19002a22e447e80610cbe0054121897d046e22d4037806d0c2a51ac35886a913020d643608ffc80c315bc34988fd06be3c6400a88b9064a005c01286cb0de626049d286c110c2219c41c90dd10820c748a6869b06060c24185893f1dfe262c03088a104a21cdc31086f50c451cde33a902e8deb005477f898100de18743ab839f2431018600a88b911fa2204038806f00da01ac0308017004a25f412b909b1f9a37b47d98f25007e10644b787370ef24162379c0150db64f94aa7897c8d9722d42b7869311fa0d7c78c865f0db63a94037806d06061a64a094693802a15b44ae89850de6036c065806f00d622e434982ff1c291a4e00a89230de623f418288b9116a005c012823704ae3d7c4de87c713021f4c36482670d260cc44c5839f0d961c9478d86f525211bce379856e9c5b0e7405d82ce817b02f403d49678e4e4b624aeceb30adf259c716856f12ba22722b7c56d0add39ae48494289c5b25ac2b7496f8c3a1baa4b5c5651299259e0ac856f0046005c4ae81390aca46724aec55f0add24ee038806f00da21f497b456f92ce247c01180170ade25cc49d81388adf22d42b78f19002a15742b1940312b9259e2b78f19116a07c400a895d92ce2574491496780de01b4735834e92bb460c833493b8ad2253248fc06d00d6062c6d3889a91ef15849fe456f8ad6036c06582ff01b215bc2b3826527ba15dc10a85a11cfd22d64ae88b50ad625aa45ac8f71cde259c71680db019601bc036806b116a0bfc9d293eb10c2217c11b90dd20d2453449d8e85123e0d3c77f839f1c1a25ba742cf5f11ed39be7378e2d01b6032c17f900c9cdf036c0658017004a194c45a82ff04ae38b4731c06f00d64faa71ec07100de17d43408eba9c6b513435792da9c5b25742b595e68c5701c4037862b1d95382e106945a996b0a941c749c180b64a0a426c29d25c20e3435386b1061e07b437e91af25851ffe1c983bd22221ffa421d4f50e211dde3bb8e3d1382416a40ac66b0ce20baca994777902a38b471a4645861a0c1c5ad463b8de63eda2f9c6810c8914ee35d81170a6a379a272c5f304461852004d0452072138481c8f9120863d0c0048e2289133f3c7fd4343813a382a122c4d909ca137c82e414987ae3b5c1f040c380d6013c11191d50292022412280c9019e4cf406184890c76445421194c28187030c0a481890a75030e1118149009e0224067933d018618bc122853b029e0d0c79f8f91009e0944154832500963d0c94f8e92868705240278089019e4cf4061862f0a7605fc77a40c3829214ec0bf884d0292012c29d80c303123a32061ccb5109a210c061804f02920224067933d00d614ec0648223048a44243148159064a039c79f91d50126398c75e8fa7021a13643bb81d506863e52731ccb5109a210c032804f0292088c1228089019e4cf4884930101860c9407381c920663c2c77d84d9008a43f40544cb5909a210c0278149011214ec1118245064a040479f804b1d363e8c0bf8f0521fa4a7a426c1490a76062402781490112033c99e8223048a4424025810126022134747804f02920224067933d00d614ec0648223048a44248ea8f3f01ce0404192862901864c04421884d02fe05640498cb51d7e3eb408684e30eee0d0c7cb4cb58126052429d8f3f02b2088c0278245064a022408080e7009632d427190fd1d3d32d60e48777021a3bca426c8430186013c0a48089019e4cf429d8223048a186c07390931e7e012c027817f02b20c9412b85ff1cc600047378e87196a2132731c4d501261ff47bf8ee30392577a421c04f02920224067933d04460914884861b0202424c0258843220e398c79b82570c223ccc6e792a706e11ff6022847908320dc43fe843a9087052429d910703123cf209fc1750a75030e02781490a76088c122832521263cfc02580c310860aa409f81751e6904fe7c08e8902fe3b92061c8430186013c0a48089019e4cf429d8223048a))) (q (ReplayFast.packedGroup 6 0x5479749b9802a379a4d5c01520a119ce00a8672934700546ce499d802a37e24ccc015165d21c600a88708e230054388477f802a1dfa19ec01506791af600a86bc8c670054319498f802a4eba381c0150e05262e00a93f4800b00540024985802a4472214c0150851260600a94e280eb005403a404d802a01320a3c015028d25f600a959689630054258497b802a4eea4bcc015290525de00a92ce92e70054ae2496f802a39e24b5c0152ac5257600a953a92af0054a7d4953802a4702498c0151261253600a950292970054a7a4947802a446a4a0c01529ed24fe00a8e2683ff00540ff45bb802a16ea49dc015228524d600a94a8924b0054a5d4923802a490248fc01527f5246600a948892270054a2c490f802a3bc2484c0152205240600a8f8891fb00549cd48f7802a46e2479c0152659239e00a930891bf005498f48db802a3732465c015255d080e00a8202917b005495548b9802a4762456c01523a1039600a80e4806b005401a489f802a419239bc89f01821cdc454c6b71151227e456889e916b17ec95248ad8d6e0304454c7252789227e0609207113e16742cf8c7c914f08b4961489f802a030490387270b6a497c7a7839f079e0f442ce8979188a320c5e893fb1f7a179a060c7bb018122763d388509137005405d89bf289249c488d81c09127418472d888f851a222e0c6879e910316f49ae484d8302070a40ec3a10fd71b0c7dd42078162081a3c9c79316c514a62fa94ee81830304294856726a631d227ac68109e915fe06f80cd05f6390a294c0c10eae167463f8b7f164a167c63e82490afe28ec094881d0a511d5e35b872521050306060873798ee31e45be954f156d188605d82cc81831bd4310859d19060304294cc810d02167c39b40c18a52030239bd1ad18f914a6294812a81832dfc18380c08deb167463f46f1802a1c441e388432a0635ca315cc110c43167460945cd872a21322b5c29d1fae05ca2abc457277214e2288c053083d059e00a816708a64e6224bc3971e8e50e2197c32f070e4ba21a7c4f90fd50cbe25c81510cde17d490742bf90a21a42132c6b5045b00548f341e18d023d2206ec5b125e1036e146822c81b31a049d340cba1024b6a038c3c307fd01be0cd907c80db535c0e1406b8676548a030c1031bf9005603085670029018600a85610ad5009627e832e802f106421c4015802e00542af896b1179008e2d08e70802f521c00ac0251e3201ac13280db004a0054036815900c2008c00b83690272084448f406b81b6009400a815923dd005600a802500da248c833886121ba01ac46d902311f901ae012855d01ba032c035850d08a25122035c025002a25f4030839900da248c833886110721b0c330806b046e41ec4c185e919ba2602035c06100de01ac9ff8e15080a551a036c02501b6078400a806100e201b428a92f70b4203641cf83c310e6262a06cc0db002a009436e80d9127e01b40f080710aba099428a92f700de0d3c1ac83030d6223f415f89090b3625da15fc5a10a2a0054012898b0c5642eca7c9055046e25f409385392a2a18520f0c01502b225cc36e80d9127e160c0f0925f131623f435f825f8252437a0f0c01500c20e7c1e1898b10e6168428881e081b7009444d856901b60094132859f12e5036e012856311350366030806f00da0c3c1db8358804b157c2b28265057e009406d80d91dfe508a06cc06104ca037406c825f0b8e067c7ac942284bf099412f942281b7036c2b282650b3e39ac4d140db8aca09944cc8565057e0094833885f20d2036c36386ff00c2082406e80d900de01b42d085c70e0e067c1cf94af1dee252c353840081b7159413280250b364b2c2cf898e804b018415f82090aca09949f38557092e0afc030806f00da25ac4d1894121b6218486e80db10e627241cf8925069e100c2038025120238b4183904b11bd036e4b582bf092e268c2e680db1249097e030807100de01b412f45cd80c201c4037806d0b42097e49d86dd25ee0fcc12f451180e201b47aa40db8aca09942d0807100da168c06d83ad128e14744bd855a81b7159413285a30b42036c06c8497064a0f842ab82bf00e201bc03583db0cea14444a392c91c82069c765895304ce26e476a8df28a23159413285570b46419c42f87d30b42036c06c8497064a0f8436182bf00d60c3419985cd1dda069c72092c90a21173615f832526ca01822abc061057e08242ab8403080e173222dc26708b517364ce88a90046005c09c8025122604a44454557892e018415f806f00da01ac2ab8935069e0fdc1fd802527d5155e4ab89d900c2036c06c806f00da0c941d683e11ac610044a544978aca09944a68e6a857f01841cd80d90046005c15f856d263604e41b48eb9115222744478497115a2424867906a804b005c012875704a11446038806f0e960eb44d586d920d9125e038806d0b3a227ca03851d11261d2c4e488a70b42144215fc56d0046005c09c82bf0946036c065806f00d6005c01289bf05f61bd215fc0610736005c01181390386159498d897b04ca037406d80d900e201bc03680250c42155c11b929b04ae1d5c15f90b113a641ac28e92f70b4214c491e84970b9a0d6418186f1284a266437386c110c2425486e88f306411bc648989191c22243a2e6c39f0de23ae4440455780c20e6c06c807100de) (q (ReplayFast.packedGroup 6 0x50ac11b842e86e70ccc198822b188e0eac1b98c770e6631fc6c885a110e51cce115837318ee161e2cd855d190d0dce2cf859d190e505c63f43338662003c6498c4b1c7a218443590dd0ff22e24a1690cb19122cb2198cbd5001e2f6c115833115f6405c5aa433197b61afc75486750cee3d245eb42fd897a19aa11cc39d24f108ae11c822b19222f640078c97170e30641988c8305fa1f1c6f942fd875a41a489990d30b420bf41ba43318b36157464542fd831a1cca115c239001e0bf41b985870e9a1e4c1d6830d0d8638f49bc887310c2217c33e85a10fb61f4caa190e106660cc40c681d30222087411547939712553c560474d9cc62f6a2c3c39b001e324c5ea8b83075a1d347608873031a049c2d081bd0e66084463f859b190d0dce3c98c1685fb08e4007865b05fa38f4430885f0fb61f4c3f58bcf0d860c341ba837306660cc40c682d3039e044410e8c0710e61684115c73310e60dd42c38b7f202e08aa603c6c31712312c8a9942d1c3a049c59681f108c12f3e71e88610fb62f6c5aa8e0f202e3b048a781f115f6049c0c684608fd7196c5da87eb180d1b962d18c868c571cbc1088026872319d4aae4239847230645ec800f192e0eb43638c790722320c72087e11bb50e462ce8c7884733044007839118f631dc5e78b7d075a436c3a6942b202e3b049bc887310c2074c2c38239021e19f43ed822a87233044721862b0dca0e42447c7db21c2223caa14e6b851a1e7a721ce4318220e44731cb5529f22a22721cc1107222f541d68def191e1bd41ed8c8d8cea3e4a1c8c00f19262f6c5c486c3061a454ca1681270252167c5968a4507223232608c00f182e30445da8b6318361b1c182901722a62c242cf8127025230544df820b1445390643d87051c1a19d47c98c949bb743840c6859f1bb6322a713c5f502a118ae0078e270c56390c1d68e4118f5390e36186e110c21f6c00783751c8631ec63989c98b0e2722721c30d0d861b8443087db06e60a340078e4126f219d42ce8def2ab63202720c59d190938f637190db0d862f6a713cbcf0b3a2f42707cbdb17b236c45e04dfd8d061a14072465b9bfa196c5e046e9807a1ba232dcdfd0cb6301a6fecf69074252745ed442d885a429a6fcc6bb20fd37ce9f08abe908b1b4c4224de78a2a262a6e6c4fb2aa136ee37c871c8c7b1b4c31e4db3832e25326d2c5c301c935ce11d823f1705267639483f7135503061e195a51295003e060800f0d170e6c35d938c8cc71b542e1868a80db01b40e0453b878a244a007c0c10ac203042b18d73001e311c6248b17285a2db2007c0c1001e35cc29d8da701823694331899c9b4f12e49984da5992228fc64381f51dce1b043618c8f17aa17d47e84d73801e0e5c6b9829d204d35ce0078367017635ca6cfcd8f289135ce15485132182078414e90b52686195c8008e231fda1d8e749803901d21d8a644c12706c12c9e1248716801f003c2b080c0801f030429d800f130e25fca6d88ff073a50b446e400f8182158c0074837897221a2007c0c10a2a003a39bcb81285a2c9a007c53b0182003c6b987370262049c29b85bd106e367a39bc6bb0a7210d42de899d0b7a1b543318c89073a17d439b86b49ae714ec06085631ae51cdea2881e70b7a4c12331c6e710c2366c3d38b270b362c92007c737001d0d867b589be801f003c36b853b01821aec28a8d731e460d8409381310a6e20dc9018d9f018204c428a8f23001e1b5c35d9293096a246401a898b21d60db43314d9f933a366ca1693871611366e8b18b80906f0e7405d9449214a44c40df87bb20d50d8628a8f2327e2246435d86b50bd214e421a83610c020e744df80bb106e20f40e0913310ce06340ed86e7042a30645c38103060e0de41469394991304ac644859b190135ce6488c47190e28fc66ec6e703ea460a45ac3072841003e00787378ac60302310c59b190510be1ce862085fb305c6488c47103a2f52007c0c10daa145406086bb001e04c409b82fd006a43ac4dc8367024e19842174663824e195c217d39f27fe2a6c53b9387157d0bf635d82edab3222d2007c36701821aec29c86d528ea35cc21786b105da1be41ce871b0cc61c7c17880cd03d23d0400782fd0ab6557c07a814b0c8238546d389e485db14ec06086d50a7231f466e8d9b0e6e0bb4391814b1b3b0be480642ed84b60f5c17882ed2ab91cde36a8d9d0c7b1a04391442f81821b5435d86b50c7a1be4331871f01c207a4217463d818214ec35d85390daa51d46cf8c7d19ba366c31e92b3073e0d8439b4d9f8daa1aec1ce8c7d19ba366c31e92b31b3b096c8bb83d69b371b54aaf84752566038c07083d69ae742847344cdd8ab631f6a56951e933b320c2cd8c8a8e6f32446238c87276e28fa29dc55d01810ffe5c38f8b17090d8635d85390d6a10d42f48601107e20f43e888670dce30645c3914d04922caa12dc1e5227503060608737077a567c12d899d06c231f212dc53b01821cdc66e83bd07261ca49e2820907fe1a9c350841114d2503c82f871d04b6001c59790e3288a070a66ec53b0b0531f61de83930e524f1435386a114d2503c82f871d165e083472881070162438c38081c28a770304a0c8736802b005429d4c75802a448a597c0151b3d0d0e00a83429087005442149d9802a44823ffc0150ffd18e600a8638937b) (ReplayFast.packedGroup 6 0x15a41b44ed592123b5267cccf90f9916ce1ca829d0b650cb625c944d02a20a6c01a89d90b324b6c090832c9d4345f4750509b8aba1cc24b7c6d912dd425619388a10dbe127432f507d853616ca836c90f099d41963409024a0c312cc072505d855a4f8c1f2505b888a3c5a82cd5592a6218f2343c6890d0e039282ac4b925d2165c357870d28994146357866a9f1b3e341934f7384fe3cfc2724f25a36658226f6cf731e4a057c6f643d78e4e1a04aad80d912ce0a5c1eb5041923e132a81cc5091c3d40ce22a86169e233c44a3081be981b303466b4ffd89e61c6a1ebc5b907ad16a611685a900690bf6797809f045a0bf401a4c07a6d6301a7fdc4f910c93f6633b8690996f167c6184c099816167c6044c8f991e328e65b859d194530de61b95c72bd1301e1168c069faf4ef425c88649f9f111401a4fcd886a519a7dec5a11f6719d471a46478bea19b46d786469f5b0e240f2838e9f531cc410181be9df3033405890c7099612e477c4e59a95a06f26dac5d50bc207bc48f48c19cb223046da4f818bfa3e0279dcf3b09993e061168f81013e3cba7d3c19f0a4612f42cc4f2d81c63cb2767c6b31d9d319e2fd85a98b523dfa61bcc3718ce0e845fc4fa3819e03443464f81845a199406a8f809f430a8c7bf4469885611a44324f31a8e20e9c1d58bb698f719c4798866a88eb11d49e6895501c631ea7cbc62f0cd93e5636a8687277d3e261538f349f0317ec79790a30d193dfe25b86709efb1024a9a4f439c463e440af8f429ed713f42e94f69a7223d1a7aad1c304593d3e8d990348c4f05ac2ad45538c4e154a756c4c30cd20b2a72cce5902c2057c7564f478bea0cc273bc5530c950cc673b833100693d162fa8e528eef131c4aa87769e83008c55f4dc589d21432460c8c11b893cfea91871520493cde6f88fe508fa3fa279ac00b0cd93cce08194ec9e630bac1534f2f8cda19bc050822c9c3f016c22c4e199f6239ec1558fd288f7401c802847b1c1137466e88e192082387a78dce23208611f481c4ecf8d6210ca70ccecf08f2386278cc0e3225d132605084c89e27529c1aa4f0f882a103c4d682e324f936464bb8d90905b20b43714f0b8406190a782c0f31e092c0657e859f16013c160e592109d0b3a1473e4f01875a383277fc09f01364d6277dc2c708a256441278c749deb012c6f84ef3846e3d32762cb8f0b3e2e82743c127046e3b12650c6531d0d32666508c9927552bae575859f15dd3bc65b2859f16cd3bb68118aac9dcb0a34aa14ee384863d7a770ca8f0b3e2a2a76ac5ed1ca526264c487b52a7d3b4653e859f14f12abe557859f15553b1e8118aaa9d8b26fc75fce2d00c210ba75ec55f0cc13aee04680f5273e4cd275cc137026225da49ad449126a51ea6d2cfa92b7e08fc57345c58b8a3692737d42d15f9382eada8e6e868f1ab41a340c1877a030235ec3991c1500ae01586bc9d6711dc8ee473d81de1cf2480ce0f1201268632989a0823314d408c456b872a15aa72bc6d51cad324e0078c9287ab1c9c1ea4e0f8be2383a736c0951cd91dfe28c93f086bb14cc3bf427b86ba09ea4bec2f12b91169e04d897c83a7074c2d348718a3a21c235ec01d0d7909c6142827082cf4dac0b34953a222254a74fc47324393a6e10181bc80bf02dc02f4e99995a167c6664c1f90d61fe44338747132b26543484bf397c2167c5f94b45a1aa2d1260ecc1d0b36307a5eed1f117b9328664c8ca091bf0f441e788de9d1f34242e1894a9d1b0844a7081152a69118609a84609d13167c56b4e879342497492441639746167c5c8413b8276058a742c12712d139fe85c8e7983ca46ba738c19b006906860d08e710b2e1acc90d4e7183421662630cc610b3e3142730ce6118cd39be1cb890927e5268636c89a080471b7c0114e6386d20a4a6f3c6bb1bcd26c64d888769c871afc3824e418d7247aa71ec18d014654d270ec6c3060a4e120bdc17b22a92cee1ce92d48fdb1fb459d4e0f888a184a13ed34704f9047e08f83529be7015402c81c283ff07fc0e14ddb806a25dc9504ad988a2184a08cc11928e5183e307863884fb09f417082c895932b642cf8ac887d70fac90b4d9b8d7217bca3f42b9a68e0ae21eec1e507b9364648c8dd287ab1b5c1ea85b90e3d323e2cd859f193516fe28e85be8faf1f5c13e4c7b846619ba614c39b038530467ed8a7a980f1aec28b86b487a70f4c07243cb87920f2c07243478d660d1c2ad4bd7873a0b3234fc4c70d3e132a5e7c59d0b3e30a23f5c6af0aa2537a3e9d35d09f23622038c35b00e11e4e21f84c686570edc19547378b5e12ec2c94703879a1bca372c27729bd147e27c897a89573c8c24bc13100690f061e080e486e70e5425543318a3e262a011c37306621b941158023092e405c2ae8da71b35125e2ae87370b36369c59240238e0612e49658023092d1c0e3a690170e051d365be859d16fd1c0e59183ff8b3a2c92198c22b06621b94381829d085e08dca1583fe8e67158c1b44703a7220a747a492b90e051b965ea837304560cc40078e3d10c243745c186e526462ca2372c00f1c7a25fc14e92b90dca323c7a487038d061a1449180e5032e471a372c85f20d2219c3a38e91207e168427d8dad1b261b9463f4373801e1e4c64943338e062424729433186e60ccc198822b17da2db480b8b17053a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36cc860418180de1b7c0bb85ff017626fc15483e3038a0604601c66114d312742519448830305640c08f9120563a4c0bf81cb1a1600e471141c5937e02eca9a811505520e6c1f194d528e604e4a56951d06d2160c2178e3724e2512401b8297130a07142518f911e86342c74944b1a2c6167c8918b3887c30404871406f82ee0e6c36f85ff07c201bc104936d0b060d3c35185fb0bfa43cc49f844d14d10d3e36f820906d208341008f330dd21964806406f87c217fc12981770dbe01bc35786a30bea41c497583eb0cb20e7c1dc90ed1f8a448424488730b463042037c06f27224e2a037c3e1069e01bc1cd8197030e12c2037c39b069e04cc1f08c030dd202c40378b110cea221a588c52b162219b2601c39b07c20d3c0998c03228a033c0588fa31e6a01bc2958b11854a00d21a7c3e10dbe05dc1cd85ff06d2160c258834f0cb21ba405890c51c36070c0cd81388dd337f458a434f84a63f141a78488896346841dd840a869f3e441cd81a1069e41142e79043121e52dc80643e182ee24a41f090a3231217d437443e1925205dc1cd83e1218617f42fa8e8d026616a409681bd033a1ba2099c133271d0f864948c6702ee17fc6f784b11bd63c641f08e6289632c44258892918ce17fc0bb839b1bde12e4a268ec30d0637ac17d8dfd1cc6079c0c3840a9bd712e40588c29273240e42654b1182ee300c37188610fb637bc25c944d02a2219427c828d09da165c85e818d086a37aca1692b5162112c6494817707361b7c1b48ee91bde3c3c20581512342001c258507187361ac4a6585fd0bf6001449f907114d1129e26684c7094e03d2534c5fd0bf61ac453480050cd213328a2cb1520c319d47544b158cda19ac1519060869f171c8a2958a834312e4a2692cb033e06841a74b11962a220c58851898d5e12e496d92e903524e6426584990bb9428e106820102ee37bc7cfc4b9289a05446fe8b2f12ae21942cb81a9272d3ba60bb8ee91d1a430a774c3e11bde12e40a8914b0b2d398e25c944d1cc637f44324e8d82ee17d437486af09724ba4a36819d096202dc1164def9bde3bc4653918917b9398e25c81990b2d1ba63748defa85a1fb26f5c12b02c51ba66538f9f1bde2f72150c4c10ce231ec33582a109da37f434644b1a98a084ea9a811528e605ee9cc906a82ef05dc2ff892d0e5e0e6c37e86a102f616dc2dc8213019e02c428590e329c23a34820805b28e612dc2be8458842703043438d0882f724b46c982130a0a25720bbc6df02f605da197c211017654d40f3892d0962163c9ca862b05d241020bdc0bb0e5e430c10895351d1a26fc842892d233605ec0f383e120d612c4315417b8e5e0e6c96d94ab02f6398a0bbcdeb0dce21843d3872f0dbe17fc84081770dd2168419790a28dd31cbc861839b0dfa24b46c982130a0e141433089231ada18ac1b48181234252dc4b541778e5e0e6c37e85ff04a608442e48f0f06d215f40c481770cc2346c6968cf51a82090c3744deb9bd61cbc36f91c1210216848e790a3073e3ba2851d0a30525473e39790c307361bf449682111e1e0f841b4862b234246cca5b817b12d50cbe1cf832f10e650f459c4ee990e60cbc77443e183da0f84174958ea383364c27d88ea9ccb00cc73251bd8d0e0dca8ddc6970c05458e8b18ba6a34f469c49f51a5a95a055c18b8ef696c346945b048fd8d0e562a026cf19009a23f433651b987b63eb67de88728b4f10d430240b3872a0a7428980b901663dfc04d890912a63eb446f8687096619ba22ec395053a11742898f7f013602e448489531e5a169a8dbc51322fa02e448451b5817211628d8cedd1f7a36e28d3c2a512a5466e9c190af0d4e1a8c8cd51a5a85a2c1a8cec6751e9115ae25c81730ad61abc197519b853a40548789199a572248a8cbc6a32321465628b9191a89a4b6c33a947ca313436c43087db26f2550c33a8e5e9bdf2e446f78b6490930c544245183861e45f21e9c72707aa1b5c343871b279216dc1e9517f851a50728becf53202945de33a955aa2d717d44bc43d783c20f5a8b4c28d28ed378681f84791bc11f5e3eb9478a2c750b45a551618e4e53f2424c5fd1091226e1ce889a846b17e411a4fa18bf63e827bfc5fb1efd1bc61cc86f086bb04c41ae41ffa6e607fa197c32f259544960f39124a1ef038c87b467381a219ca2d3c0f90b4d45763948f94a2b30e6c0bd94e0a23b30a4a00840e9daf1b5476b50ed8cb24474876900ca23b196488e510b8d76442a8aac6812359454e3408966a28f11742898e37013602d46d9892321e21ac4116819b25c1450e3618be686570d6c1954db3853a15ac8e3837309e636ca8a0c29d258657346fe8f34a2771aec85751378d32214486e904aa25f157c5c05129a6f648b2891d42d172944865378ae1285a2a1288ec28127fd08be117866ca23735046a7828519e944561788410a2234dac28b8978a2130e5c813510782a614ba881d593064e366c2234eb984ee0d626c8c6af1d7214e2223c457088e364287ec01b026e01b20c5c35b0412062a11ac3110469156e19880350d6611cc2ad427584ea3cd20c5c14f031543ae1e186d70e21437e108872f07363c3a86ac2a512752b3e1cd86b927192b16562859d159d42e653a8a7322e62a1285bd379214f036caa145bf8b7e38dc1ce93bd10e2253414b82c8a147) (ReplayFast.packedGroup 6 0x1db408084ce805b02d487e4019803200b422c94e892d714ac01a48fd879a3632457c3b71b19210e1cb8ff51086469a3c9c4b70f250f161cb83c49087110c25b84c6903b08b4a26470d88b2387c9c746eb88b249ba2ecc0b71c55170e05b8e208a6b03ac91b4367801214d4331839d1dfe02ec1b385ff103a1bac2f185e10bb2551c8428d171cca5124a3d930f25b63e9422684b30b8601b2375c0bb073a535435d85710bbe1c3229ac6df001220741b585ff0dd614d240ec56906cd1ffe14d842e8eef37f4001470d899e096642d81c28453096411282288dd715941b346e983360e3a24ccfa718cd10367fd866a870712dc01a436780121b7c2ff840d06ce0e0c1ce91050cc6345c73284990cc2160c6b695570a2a1cc479186d5214200d224cc0bb0dd212e49cc849928f51ba63318d170176157c1ce94d5261e0704036819710aa4302331c0bb073a3afc2178e2d137e06fc14b829b24ca045417f84cb2782133a17ec4b92aae04f4966873120aa228c386819d05360bf22e1c29d21823dfc46d89528707002436f85ff081a0d9c1c185358cc236721c1c55f0705147e34090590a8214a2284d207034111d679c812913ed10362b1840d0dbe00241b285ff180635b423a90830972518c3984475881a00245ee8b8b081f3d347438e04881b158c1c1c383097210344348474881b002436f86e710c21f6c2ff825306ca19647e2848908ea167c903840d081d12c66278c4c88eb00240d084b123723cc42cf8c3683430e5c97586af034111ae35d85171b4e12e479192e925b60674116944d0e262052207c86b0ff2219c3a38b6f27da2e32206d42d00122c742ff840d0b3e572c40e8b0e881b2c2c4498e6e878b04cc0bd8b1087071fb4a168b8a869f12dc21f85fb08d5084e28e9190809b1424871401587361ca471f868b002a1ffc4ce804c83cb17d4374404d840208340f2839b2186013420641e587361ca48618e3f11fa210a0bdc19b025a06f200ad0cf12520052060c1e503da06fc261859680df12cc27684c6802b0e6c39490cf0dfa103c20a90c321020b8c1e38213002a0f14017812d18f612cc4b540158e52430c86288fd1179002603786bb018242bc03786bb018202ec373886110720024100820d002a10d422491c308024e547168297046e03943029397096617a4276866a802b002403780c124e25124273855f1d4d002603786bb018242c405d9595073656cc4df858f2a6a04c4a56817b0892110c29a80352aae08b414d90d1272a4ae4217867109e639348458405010e005411385310c4a42b4004417b80de03044df81310736163cad99271289212dc01a829b21a24e542af8e4c818305ec03786bb073617fc06090f32b3e0d3c35785fb1e46469a1a7c6bb21e6567c1a740c182f6083410482110402030403786bb07361b7c2ff8929070611242218453010e008c28f86fd080e14542d484750bea1b647a28f9f102a4c1426181c088eb195c23a8f1a8b53177426284bf1d4e4b6c03680e309da00bc153866e8a3f0e0c29b806e870701bc0f9817b0422083403781b3099a133c259905283df13a4753417b8dbe05ec397806f0d764f142ba80c106d2437a0bdc39b00de163cad980c10dbe17fc2b1855f0a2a008c0bd81ef088624248d38f451b560ee41c18f352296215c0de43838d5208b41c1941e83df157c2b181f307c204c41168b1103de3d1448484b71d3d07be2368fa3115d05ee060806f0d760e6c3738861107217fc28a86df02f610d430085e90bd607bc36c8f45102a4f5c25c84c30a6e01b20f7c39b0abe158c32b8fd70a6e070c0de80f5295a2304527859b149105ee060806f0d760e6c37e855f0bfe008c28a85630b1e56cc36f81f3024e04c411685a907c205ec87190bd099e131c28f81ad096611b436c8e4926820394797867507b61bac1cf85a103de15241b48dd088db195c3bb417ba14a11b40d6817a88db0e6c0df90c505410f861f0808688d311b4234458f826e4e3a28fcb6122c638142cd8b9e87071aec0988137045a3cd415283830303227c1324177867a3ff2060c68b00df1b7c2ff817700de03044d68169a6b60e6c3948e3f21621a9c0b490c3210a02ec4df9535022a0f140c08410878b52aca26871925b505a6394839b077a503c84f905f0a3e1c72060c06f0e520e6c36f85ff01820824106936d06d21bf471f8d6d1086198c32c40c180de1ca41cd86fd0dbe163c20a83691a120ef4ad283c7078a05a42e180c1109b02c442645c38b864ef472b81a504c105a61cd8729082a431445e81690b8a395c130458f8bfe01bc68483bd2b4a0f1c1e2872907361b7c1f886fd210238fc6b68def01a202c486280ff020e33fc3308d6921c6132c2c781c3022a51ca2c7cce702b225ac08a8dc72ade41ac2c786269bdf0f1417d4daba3f63962109c3bd078e084c05888fd0181084e1cd8213038534260378729073610446d580b105f60b946844dab87361b7c03787292239060671f871f0e3a079c17288ad1b5501be0c0806f02ee1b7c2ff89ac9b6719646b649ad873608249b682010b0626b4179894d121e12cca3d49ad81764e54716829b052e095c226906c830301bc05d9535135a1a8c0c0914b07da4e52685ce65137126b603780bb2a6a02741cd85ff030207948a59395257210bc17989ad1be6095c1139140838b)) (q (ReplayFast.packedGroup 6 0x8f435c86fd0dba0e4c1878fa52b5e143c45784071bb637cc84a423d8726274c152830f02323e94abd8f59076e09ec32c8253047a35047e286fd080e1b74287835903c63504838828e847b04641c989d3054a0c3c7d283b7227e1b74abd825304f6046432c833d07261bf44e982a5061e3e941db836f07c622bc1ad8db7080e3f74809832505b208f41d781d9039615147d7423d84a60c943f387e5227a1d747818e15047a3e148f687971d150cf61c989d3054a0c3c08c8fa5054656bcabd8f59076e0c9437b8d711a9e38e416c833d0fce44f4781911b1e4a357a19ec3b71ae21a8c4e982a306de0f8c19283af076207640e586ff1b0234b4206820d067910c608c957b04f610c435c86591507094c6a0895792ae2a0a465cfa320a510c61c989d3054a0c3c08c8fa5209e1bf420383b70dba0d640aa850f051e0edc8384119861e0edc92b89d305460c3cad7957b1eb20edc1c9843102321bdc94c8e390d0637f470d88cb0821386e0038107099504662fa843113a60a941c992990dfa1a0c36d830f0d6a56bc7ac89d307260cc470d88af20ea391410681189c37101c08cd38f016e04642664b5d800e070a218cf59061e17d44e995af0862199c0cb8b1492af416c5ae8ff715e910c636d830f2b5e0edc1c9827b12ae1bdc3978431234e386c106858f0b05255e4e98f59076e0e4c37e86bb0726066c728820d000e041c0e19473099d232e4ab88cb099538e68d08e38a0b72b7c5ae8b4ca0ab1b7c82d5027872e0f34814902703363e8c15290529bb71ae46ed505392ee47cc49f50378bde18e27ccc237206e39f22d9c5ef0b660c9a497d26d125e1f32799c26722ae408a75cc92f0fe936ee3d382be9b0b0e7c5c64c1b84865322602cea9226e1a4241dc243055a1f04864883b20961a6c6c54bfda04e0f346dd46ab8d661aac75c4b3381fa424258fcb89229a306a400d4e716d90816127824d00690536102814c887701a404c84db2255106623c875f1002449c20c83710876186c6c249ad838606fc08a951c927326b4adf8b7504762c7a250c4a129e1222e5998f99171d116626584c7016e116242dc5150c1b1aec791916a8b53330c5f7826715a5112602a8059003637cc31f806d0546251a150c3bd0389068601281a084db2f942cf8bf68343414c5f74025a5de0a845fb8509111630143068bcb03422c145af859f17ca11246fc85a9004a3cca0d0cbf720da0a8421a888b180a41540d08bfd097251ec27d826d18024a6427680bb0a1218345e5855f0ac637e4753885b2989222e5fb89390b3e2f9434582fd08d50a863dd92ef097249c42849399016202dc85e89390a3a51b467f85f5054106863dd888b17961834a0b81a091171eec25c922f0bde1ae43b781a10a3a4ba452786d9033a1ad499f83188e131a6c8b486968c1b0f8c3068c05177e1c242d087b68e1341545af830728d21c2414688770fb6222ca5f506d8b3e2f9282fd22f21ee4c92464d26b221512ae05d88c90a2e3becac884aaa0b31cbc96a50538b36414c5fb50558cea19dc7c98c00a0a716742ae8be48b5310d42288e0117f911260518435089211442618bd917fa13f442e935718020a3491d40258aba2fdc1cd8b05127208341008025014606cc0f98435089211445ec8bfd0d1613f4602885d26ae300414685f5133900962ae8bf70d7608241008a1f20a60704a5694dd0a72112484c8bd90b521bf42038024a0a7069c2ae8bf70b362fbc28b92e8a08b0e7481a82cea07f1eec67f5039856e094a15cd08d06e109d69a38275057140c6269886c8ffb0dc4403875d251208fc3fe4ffd852e0b327fdc0e323553e5e0e18f9703813fd642a80df22cd3f6ea328ea69faf0a04a8987868f4703a4ab987a29f8f1be4a6281c103b6546a02fc13700bd3e9e276868c8c33114430c484baace280a327c84b0c9d24067f284e11fd5064e707819312013e969a394a707112406a6c8035049e24027d1c455064d3e7e36e8919220e00d27cbc1db10a9047e08f86b49f2312e4a4849b193621c122e5d03f0b963a4240ac51d10293db62f78f34902b1ae42f788149e67049ca624f1b8a2e3c6a798c4511e2d3c6e35d8fc720613c6633a8f0f8bde51324d1c4ef13453ba63058d909d87184c30a805d0c713a362fa8daf1f2d168e64985a318fd3a1e22284551231022632e808927fd396617c8e589cdf090c5714e598cc23efa562cadb0b3e2b2a561cac50b362b0a72bc42f1c5a10d416f9265289139367308aaf0a423926629859f18c529ae5358af29c7b17fc244859f1c9208fc71e4e4994ca090c5754c1198223f6c11f8aec9c7b092453c49ff93fe277412189f29c431f343e387c322660ad471e914e84f70c3c1db839304f537be09b89c10a7136ae25984c69b4f16746614da599a2167c6594d09889a02dc9cc470d98ce0e6c25c801d016e31ec9cc84cb0d5e1c342ee92da88d311a425b843298cb17d423984b718c933fe7eb92e9033a3e02632c4430865313e06780b109724102626c4b724e130de5d2859f1725300e62a859f18c92e36187901496c313ec7b648158972205247ec6d711f92d2e18783cd2029017e229805e949f4b6c25c840c920f242c2cd890693ff09249a649fb93f6167c4ff4a499696167c59c44b1a38a12c24fbd381174d26b62ff8da4933b37f433641018096) (q (ReplayFast.packedGroup 6 0x160410a47738cc608942b947499786167c5e3470797ce167c5fc46cf8c06180411b8e568b1b16340df45cd8fda12c43ab8ca70b9a1b3c1cf83ab171a2f72367cca7003e326405d8513053a08dc1f287f10fde20e483491ba8b9b1adc3f6839d0eae1bf465380bb096217041d385cd0b3e166c1f2940b0fea326c3a386910cea198c367955a8b9b12c43f685c10eae329c1d386b7073a1bf405d866328161b3c65191770b991b3e1ce82971e224c9c80186ef202517363f684b10eae329c2e083a7003e32641ce80bb059a4e5411b912d194617d4a5b801f19324994a2484350ee517065e78c1c8b5b2d1c2cf8b348aef02dc22a84cc8adf2c2c2cf8b0e8a1f1b1c1d68705111e21da27fc86320cd0ca612982f91f7d0c2e825832306161fe43d983e507d20ca4145432d8476214442988590f7e43743d787f9056a412c191828b07ca0fa4185832982c2072c194859f09fd0c365b7859f16e5083e3f68c9909622e2c5ee8fb9194d04b625991df25bd048648c8356803f0e7400f89bf24f204540904123a8f622e42c9401f803e04841078193025a048ca24850f24a9048e35c801f0bde048408b820f0262112c3679096824304842f78e132b2608143ff803482431114626401f841e007c1ce80bb0382076cac9820f0bde384c35c86fd288e064c0908731065a01b498281231e55083eac986b9073a064c05d91eb0bca083c9cb8297040504861ce80bb0382564c35c85ef061a048c0908dfe803f02ec0198031003e383c222893522da29a479d450f94d23f6a186c193040a3afa0c9c6b9216202ec1ce85ef2b26143c56c861503260c34a6a8401041a08049ca829701ca12cc9cb8fa725bd143e2f78e132b260e7428789bf24f204542b7842f064e0a6c7e7456fab26184462682048a1f1ae4200820d040238b49ca8611052e49c44c29448861b564c2f780bb073a1ae456c861503265354200820d04024e541d787771c8a50ea0c9c20903250a561168a4e834317346d640c58342333c0628c3f0b36142466141a183420314a0b8c3e818b0c340628c6f052a30041d082fd175d106e3fc8c8886430e74057956d2bdd0a5614a839f061a2ebc0628c6f05fb0bf4093922122a10bf605d839d137e07040f88de4852b0a5466c8321195e0c3414a8cd9018a0e742bb8ccf05fa1f92186c29519b22ebc0628c6f16a20c346699435229a1f3486e87c30e8e1fc415683e9056a488c1f2828d03e2028c600839f2032105636b93c90e461be4a62866f224a06fa186cb51052a33640628c6f061a0e7c1d08c01064232bc2288baf13aa36449798237229a1f343e18747056a1a5405184fb099d0c862cf859d199e4024661430d975e031463783e50fe243743ed9151229a489c0938237051a0b1c65785ef02a2369a14acbaf018a31bc1d383e529921fc486e87db22a2489c8a78127031a0a3411b842f286a334c163879f082904ee1d380bb22e61fc486e87db22a23b6c8a740c5818a04ec19082f30c56333c1868c3f052a0e6420d838c864303141868c3f02760c841dc44ab8ade0a4a230c90f0b8624d2190c0c5061a30fc09d89d50e520c840cb829d238d0ee680a829d0d623cd2190c97b01a246f2062c30d187e04ec1dc83bd018a0c84669441b833e1f92190c29d1ed903161868c3f077a0ee409d89d50bfe0a7479a86af0d621a8c35485fd2166031433a866f0ede451c0cd8ccf1302342c29c87ce818b0c3461f85e9077a33640628c010d8e0e7c5d7870510ee20e46c58ae2861b04ec18689d5064232bc2188ccf09561f92190c13b061a1ae41cc90890b590c36190830d08290c861868cc3027644ec287430d82760c3465783992a8e1ca43cb430d975e04ec1cc80c513aa0c3466c87291c7e17043788369027608240b4430d82760e640628c010d8e0eb419087e1061a43840939565031a457a190c87b0e0a3ef4383430d99a60314600830d0fa239bc19044159b4e32ba195d023047633e20d0ccc30aba106a09dc13b0656068209dcccf13aa166c2cf8cc3195e145c791846b19fd031620a872f199e046461f813b175e082457180c52a160e7c3248b5108c2063489a82371c59118623087ce8c930c1c11d8e212095031620a813b06b60fe432482e505c20b7c062866c8c9310541fc813b06b61f5a20ac13b06b608241cd84150c92333c3a485790f9f167c6574749999e325432f84fd1ada410c8418f4e8c9315a409dcbaf0fce32bc09d85ad8b3e333a09dc649023230fc8a887cf0e9222bc661864914ae1b742d68ae30aca32549ce8077027522be20d87e78aba37e466787290b36330c3cbc5171e4633fa324c649199e1e5c3f2c59b19851e5e0939565195e25a428b8453207d1926ab2855d195d143e2cd8cce88631cbc1cd92d486570844397839b2a8e4b548618baf19a60cac05d8169233654d461f818d15c6090c89a8e33073e0a3431594b71e690cae2b2839b0e5e4b5466994350656319caa38caf0dfa325470f843704a634e2195c39b0e5e551c65794171b4d06865d782110e5e0e6c0e189bf01462d44aa392d5195e334ca1a82b50f8243247af914d0646068461f832b2ac9106e2ce8cae876303bc90843afa72237f2177c62f05de4cf219ec41b0c924f4c053428f82fe20a213dc0972495074e2c581d2847b0834072411988620e4c4e982a50232) (ReplayFast.packedGroup 6 0x9244c1883f0fa2453495f8c08861b30dc0b18ec5061a08a495f898282c70ecc0b1883717150ece03883b3049215bc64780c50d6e1c94214914d0e2e1f3421a87c303631bf49cc80a3036239ac6cb4429991e1424214456f8ade163428483cd0d021e1c652458d906e17022b7c071049245343e687c32ab20a349b443b3993220dc2b741918dce21ac3fc88670e8e21843df80710eee50b436b813b032212c464c86b92b52307c348869507d217bc1f286f90cea13ec0f8839f0cda14ac3918e07051a469c48c82b10d6a028c2c6419180e217343bb86d70dfe161428486c90e1a219c3a388610fb6437409d8c0922a24ad491381d1021e06443c887a507660b7434846c982761b2455747778f762e2a386c86110ce21ac60f87bf0e8e1fe437c82b10d221a541f483e5014619d427d81f1073e06fc47287228b9b1b7c36b85cd17161b9c38682370eee08a2386c8610f7e0c340388b8b055a1b2614688a3183d0c3609d830c8b9b04ec038823b0b5a12c428487e1181116b611d830b0dc64e9434c904b0f9a1ec43e1949905160ab415a883100721e8a185c23b10c221ac3df90dd06160ad22c0c39f0f9a20243c344998d920eac33b904c845301c41548e3d0912167c445413b8b5a08a424c813b00e20aa42848581066a3974768942d21763a2444545818b5a08a424c85810276173464690488e07101c0de46658aee24922dfc4b920bd126609d8071055212622c0c13b00e20aa424c85808adf33242cf8ca889331ca45678499097215bc06590c3210219ac338946d165d16061148665027652e42df80710552142419a8ac90d8212e40ce8581045a0544371840d051a21842cb87db031a4ad47684665827601c4154850904521b7c25c905f1f1916fe2d6813b00e20aa428482290b7e1bfc82494b90cea06742c0881c8b7f16b409d8509045204ec3328e9911022fcc833886121ba16fc762466580e2553c11f8f8b02c5173674c954f13ed16fe038954f24da0eba2d6c13b1e32221c114c22926e230da175cb5b0b3e2d5a114c13b073608a49b782918a121e2a114c13b045201c49b88f0f0cea24bc562422984524dc49ef4229827601c41548509093212e42b78581045204ec1cd819d00e209241488d410dfa1ca4a5c822d289a0bac0a845819a121c32148c13b07364dbc0ce8581013e0baca2682911a1208b22c0c19d02a21e7c35786b10d461aa4148809d1a120992175c13b013e0bac438456f841a37aa214cc230b3e30ca19acaa10b3e2a720c9cbb70b3e2eea09dcac302764dc4652413b971601c411d88af19322b3c65390bb1e9a170408c8bdc80e30cd42148ca5027601c40c988af193110a609d80710176064c1cd84b9033a4e642b7947b2972048c27685bf0dfa10a40a885ad0b0116fe05d939903261a8c0a885bf0b5b0a6c7344581897243d4a3d80bb1c5a38dc7be88b91cc510a635886a90bfa1994214842e824702ec9cc819d09725134868866f0d5e1ac435186a9052e4ba40918429059d15be0b490b126b6083410086a30d0e51321d7ccb7184101c619a813b0fda1734284856f00e22c040048b45159e292478786750a1d01c63f685090ade0cd42e6813b073601c41ad89fb14ca2bac373954f270e219c42f8b45024e04a43a390690d722b3c5988b390dfa172c20385ad185206f478780b103320eba038c13b00e216045244071873601c49b690ea8b030cd42e687ed209219d433b8f930b590cd69b8813a84db07041468f088343067c14e81a082771604136813b066909b61368581066a1c0c2cf87e716de553c557426d8b020cd438187d706ce300c13687b30a1232923ebc581066a1f5c09dcca502761eec6d2413b994a14243c58c03073a04ec61b47d78b020cd444787d709621c0c05d890f273220dc21a812b18c5243e2588e610e62412484186750d465132447c703061e0a7444748af9716553c561488f873a10bc1c78237033e50ac5c547d78b020cd438187d71de22216aa78aa08faf160419a870301760e744428b8b285608dc3eb48858b020cd444287030836198c11b8f8b106e2e8a442c87b08362e9a43dd0db074e1d12381c01f18c24f7c43d88850e0630c420d8ba08e07007c64c839d033e1c0c37992791d320e7c0f88db088371b9c9c3841b10d5221643d801f18c232645f9850918621e5c5d0487b803e318464c859f10f62fcc2848c210f2e2e3a43dc59f003e4f7c6308c990dce2214435839f0ff21bcc1b08c21024e4e1c5c747e7912e1f962e891708fc30c1c75247d7885e1f3c146812706c2070478687f08f9f45443e39133060e0e74217828d06f2399c0c681f124f11ece3c58c370f2f0e8417e46cd93b2520401a4335866a16043f685090b9a1b345a28aeb0ade0c1c75282370eef20dc7c646cd8b9a2bacaa78a64866b16042e687ed0a1215bc58e8a49074e0cd42d08fb307b50cd62c085cd0fda14242b783351639173659b859f169116062c085cd0a1215bc58e8a650eee2c041d086cd07ca16b43f890dd15d63b8c7af8b45046e54923bbc581163a173457585090ade1ddc11b8e3d168a54942d687bb179229223bbc6d10a1215bc8a694c90f9a437452487470fe21c944ca47738d6e4e820cec19d0a4a4ba22c0c5cd0eae52e405d8663003e345c7328773006a01741ce8df30bb2041479d863f0332)))) (q (q (ReplayFast.packedGroup 6 0x3f8c4808fe50226351429f854b068a39ec029826481130d3c03981f1061a24047f281e902c23b4c406811301de056407c8d4503261b7429f948d054e39ec04d8053131625dc98c88290abe15847f19351007e48e4407875900fa342c04442a79ec624047f28feb039a03bc01c8113012a018c07c882906ba3f8c91c833d100e449c1538fe6869f01cc0f8830d12023fac0e681611da620340778159035a39ec7f28039069e3f9c1ae88b0869f024c0f1811300c603e4414835d1fc648e44039127054f1d748958dcf05a226147f441e980e607c41868feb039a0584769880d022603bc031815903d239ec04988291fc60d742a48fe512020a9c077834e854f0b4489591272471029604982a70cce0aa47f780a505ba1d0a1aec113105201cc2a49350869f10541a2c03901f248e4403875d014a0aa417d8fd483d301cc0f8830d1fd607340b08ed3101a044c077806302b20d140f481e31ec615244808fe5012a3f8407080df00a6026c35886b301f211241188035082e0d7422f912722560b747ea8fef0576494c1539371052648ac333834f0b06433434644499fca3f4c6f196070022449c22f835d9e6e13149a8434580a6026c358830d101a044c0ac8193068a0c4409085491fc206b409c84171fca24047b1853706ba02549a8845f224e581c8958fd305ba08a2216d1651b9d10a624f817f273d05262a08fe4820f134c7f340ff8852140207cc0ff02923f9407c80d1019e0324083842d1eed0ece1d9875e885b23cc7ea442990420ece8938e4a820f37c40838fe90a8a1cf479341498a8203e60a480f883ff124c2a3853d085905267f581071fd2173c1d940f99fd607fc7f280f91cf605241d9cf7702063f520a4c429020e3fa426b814901ce0ecc03981f10292041c7f491270ea6391c0ac880d02c23b4c0898e4b082b20a47f143b390421402114c6671fdd07fe0ff8e7b01f303e47ea41ff9fd610a47ea8103020e3fa426b814901ce07fc3da875883ff01cc0a482291c8d05267f683b3020e03440a4862d01fe07fa1d8c7fb2c3905261d981071fd2039c0688d451fde136420a8feb08923f8c93184230aa618c42a48f2700ca075c07f8df11faa03e40818e7b1eee203404985cf19b63b4c02d81491fc20b741d84149819a033c064890912320522224c1071fd211fc214c0ff1be110562a083b3820e3cdc07fc0ff1fa9041e0838fd4866b1d74437430d8a8a2032175c5411fd508a62a4880c841f0e1c7e941ff9be23fa479b847f24c63f8a0c9cf771be220340b091f91da5058e272925c8277343437e407180e21eec0c9407182c604ec03884b103fe17041d0820f171507fe09d819302c60c944548ca506ce326411481ff204908a60c9816311523294361906083ff0a94151903d0bde564c35c83970a5619ac25982291212469c01a940f21d21c2c46f8117016207fc07b42299f461124703419382c604ec03881930a1212c465383ab0d8e08a464c849907ca413464787f10cea17d456187bf22fe19b2114c1630326142465386c7027612c41d580210d7217bc81e87310932413464786750ca238a429590251d6e11544b7419382c604ec0c982eb04520a447308e9911263c3c40487de845308a4175c19302c604ec2588ca70b8232641d086c72a7a036c826420fa9422b0a0c9c13b02c60c9403882a90bfe064c107429189720eb428786751c6a19bc2d0828d21a645bcaa14193832608a60b1813b18121e3ca1394092361064e0b1813b032639841d090d71125064e0b1850f0cea19dc71a8f9304521684a06416382c60bac0b1807117ba14240c98307061a3b84a50823b20960e9c3e6870709721f0c41b82ad05220a344d7922f17e50c360b1813b0e910a460b18be30b3e2fd2114c13b1c91058e0b1813b00e20c342588ca715860a441148ca485232b0c03882a902760be419a85c10d6e4f145c5823b0522094c7db86ef06510a465618071171608ec35b93c5072e569c09d84b1055217bc1d9835f0dde383c92a94911142130c02e92ad29aa2c448d381f10cea0e7c14887ca87672b0c0388b8b027612c480683af0ca219dc64743af865a1a4219ac13b096201c41d394a117150c36284813b061a397419a8aaf22e61fd43f7874720d21a44a2e86751f262b22186c13b097201c418683af1cc227dc11d914d065a1f3434887c30cea209c15643af861a01c4154850918ce04ec1d783b318c208fc7268f930bea19d40a88691051a21443df82ac8767067425c9173074e1fd499c874709f61a4485e84590cea11347c98f8128990ebe03882a90a12319ca5c84b90aee246478786750bde04ec824869110b21fe48b9877318050c3625c80710552142463394b90f1e0c341d786b90bde1992186c0710a1214842148f930cea36ec77842918d324132114c5ad1715064611d94c882c706443bb81630d7204ec03882290e4a4f141488c090b820cd4196830c85231ae439293c50dae01c41548291102a2b0a148c07124da1f343a38291061b40647874291827601c42588f9d294108a6038822904762b12114cca5052204ec601841500e1058e0388163061a08a465293df0522092445a42298d6e1c949e283b3075e08a4038813b18c210568a687cd21ba1f0c3a387f1055a0ad434883e907ca0a34051867503e20e7c20a43b38d6e1c949e2813b00e2) (q (ReplayFast.packedGroup 6 0x4c76980111fc60124030810702434d440a0410780263b4c0088fe30092041a08dc18524fd044e43f8781101e48e2008c4c3002239ea085d1cd00f501067f480ed00263b4c0208061021637c498981410ebe3cdc3bd81118a8200e47f5410b82163fa40098ed3213248947bb81751e4e03b4020811082173fa47f1811302163f92089c3b31b9d04460438d78821703b40098ed30082041e2a08feb0072021eab987788073004c76980610a9200e2008c011093a3fb2008c0131da6018400881070a8215247f58f2703ae258c3bc90a90eba1d547238df12132042a008c011097e3fa2008c087002237c2043c0ed02220482008c4c31cf604447f284d501f2014404380131da6018484c81751eee3c9c43781c900221d6a088c4fb00263b4c79b84c32132489473d8f7702ea21bcaf18f26820f150423b80f91fd60444adb8106822311dc27780f9097e130c7f48e7b01da135c0888f272b6e046a088c09300263b4c03080f9021a075c880896305a21de41a1875d021721bc7bb41079be2004c769803b00c23d8c25f84c31fd2046c73d80ed1e4e044c053408d9e4e02160098ed31af20cd43bc404580263b4c260803f1cf61d7c3ae809301d61dec0428f63008a152403c408580c247dc793817524fd01160098ed3008a151403ccd791e4d01167f2806900263b4c03080f91fd624040e6876912c60b4479381e3130900fe0098ed3098221bc73d4039a6663c9a015c495030a023200bd56b233e40c2009c0170b9201840098e7b00a606cc0d68f771ec6071c0158fe300723fa407981f90f321d4cab58df102fe0a9a01cc0131cf606e400b8d450bbd00ae0098e7b098a004c73d81b31eee06b47b181c7002e17240308fe901e607e43ce8823005610a479b8038805703e4015848b1be100ae0098e7b03663ddc0d68f63038e005c2e480611fd203cc0fc879d104600ac01cc4c3020e1402015c0730846004c73d81b31eee06b47b181c7002e17240308fe901e607e43cd81b900a6026c23b80851fda14dc2eb88571d5600fc93c802b0069004e00b80131fc600e47b181150ad220a201cc0791eee01146f8803901d2005c2e48061246a377a042c5e70a823cda03cc0451be200e400b8061034e3d8c03c8f270bc2046c0a040798222073c03091a91be200e4074875b014d011600984291fc5004e00980e901d6042c6f84013802e172407c80851e4e01142a6801300f23fa47f2847709aa10b2022c0450b9201846f88dc71fd217847bb92350e75021600b85c900c203e40b585451fd602146f88dc71fd217847bb81cd03f21e643a9835d1c8d050672380e924b10046402824108be004489c412180c200e492d4113a53a47da03cc17f2a01005e00b8070807f35143058547022d00ae3b080ef00c6025407c8fb10056393c0a58e7b1faa3fbc26284c305f6091416880c6802f157c2b180791fd214dc7f181130a4e018407c8a3d2a0237c401f956b0e9e1d441208741002e10e421e8fe5002217fc0078541148a15247f585a522723c9a089c0f908f211fc7f280131be102969718fe480f3149c030854d0a6e37c47f1803f00f202947f29351002e200c3ac8e47036639ea052c48d03dd01e67f1854d1be203e403c8f768113107426d89451c8d01e60778079011237149a8408981de00fc030807b0e9e1d441208741002e10e47f280110a9205047934079807e018423b848d00f63f943a88741002d01860448f7700c23fa42f080a51cf607a46f8803901d203e403c850d09a213a42738fe51fce029c20e81ae821705e47bb40a580c23fa40448f77016e029484e8df0814b01847f480891eee06cc7698d4502ba3c9c085876a80f301847f484a31fd9018603080891eee056407c81b31da601e46f8815d1e4e077405282151a8a042e2008fd4814b01840448f77036e35149404079a232018673d80891eee01e40ed8f63014a3c9c08881df1fc23f54069830d00ca03b41008de300c23f4a03cc0791fc63f540528f2701123ddc0ac8d45244a37c40ae8ed3021606d442a410b9faa02247bb84091a8a41fa052c5491cf602247bb81dd02b2044c8fc8ed300823f540ab8029061a006c07684fb01f23f9403480a51fce55d423b80871e6d02960448f7703ba05648fc8ed3008252b47b18157021600bc07c81211fc207446f18fd305be4694052412183ba055c01482e307ee236c6ea8f2d0daa1c9c0bb41139fda39ec03c8fe31faa044c769804101da024c27d80891eee056407c82211be2018c2a4853f0a8a3f9479b8feb120255d47f380a1084a0cf49278fe10242076416a805d106a3864986433d9cf63b4c02086dd01123ddc0ee815901f2351416f88f7267e13cc19e834507ee37541c391ad28c10d167f08d8d03b2029219ecdd90381044e03c8fe302b2044a160d3551a15046e2a48f368227044c41440799cf610d427d81e91faa13240448f77061a37c40ac8d4500f20aa49448765104621b42e484011fe901e60ac80891eee493c7f0830d1be2018c076809301f2373c3ad87fb05f6468416882df106a01e40ea81d11fd658747938f631fce046c16094ac861b136426b8fef12823faa153c0f9221902260448df103d305647f6818f1fa9064e8f68e7a811307c4039880d0a9207a403981f1061a0584769880d02b2022406f80d3022603bc414807326a2) (ReplayFast.packedGroup 6 0x1162bc8070808316c406e82f1105500fe39482fb129650fa01ccf211bd2057c7b8402b8abe01c200bce8f1dad004e2b38070801b00440158df1002e00347f38061091a121c7f48fe32ad60ec43a74011807e3fac0098fe3005637c400b80111eee018407c803921521d54ab58fe909d2468a01fc541002d004e0098ed3005637c4031801700223ddc0068fe70132018407c8fed02963fbc26f803f1fd203c42a085491fd63c9c01c810d03ae1de43bd90e71b7e09ec3ae82d11fc23f4c7ea83f705ee0aa415d88471cf500fe6a280f9002e13a40068fe71fda052c7f784df00223ddc0098ed3007e3c9c2aa8feb0a1a17242f2804103563d8a020c10f03a500fe2628e7b007e041c7f5403f805637c407480131da600ec03081d7010e258a015c017002200ac7bb401780223ddc00b8041007e05b493f403f808200447bb801703ba004c76980f91a8a37c401d804526a23fb40b885e1226205bca0d83e31fde00fc2628e7b014e15140e090f30eb63faca568fe10fc60c946eb403f81d200fa022c041001a3f9c7f280111eee01846a280891cf603ec7ea4041808a00447bb80411cf606dc0d484771e6e1cfc96b404580223ddc0208e7b1fd2005c02380f10089011e0068fe71fca4b8c407875900223ddc0208e7b002e004c7698061293601168a48df0802f00347f38fe5083a136c022800d1fce3f94793804925c611dc20e84db002e004c769810d00d200447bb809900c203e46a2814323ee55c41928f631fc21db47d88047095a206c39c821704363f4c874830107ee0fbc1fd8775059d01260068fe7083a136c6d440179e4e3f940068fe700263b4c0308df10076012400b92e28093004c7698f27021a00347f38fe5083a136c03084771e6e041c7f5887f008b36843bc40179016203c8548759017a258a008c045008239ec00b801100c63bd2008c011008a3fa42e780f3001a3f9c26e81cd0132018490880491e4e01942a48017008a010473d8fe500f23cdc0ba80f480f300347f3841d224e01143658fe880cb01140088fe90b9e03cc0e6806104d10126168804500223fa42e780f3039a018407c8fd500921dec3cc90fe8093004c6bc8ed2802f00440228fe90b9e00347f3806100923f940328fe3002e12546f840658092121c7f2404988ee00347f3841d002201147f485cf01e613742808821224e1b2a022c011039a00347f380131da601840468fe3009202140228477094a12346f88fe501de01ec3a9843a808b00440098ed3008a39ec437875f0eba1dec05f80391fc90116042808d002207340068fe700263b4c0328fe5008a10ec07f877b00f24d42032c085001a3f9c00884dd039a02642a480391e4e42a403280a5018d03fe0428011039a00347f380452b5610ea05fc085001a3f9c00884dd039a026403480450ed101e639a8078814b03bc77a4085817e004c769808d1fc601240068fe700c2021479380a51be215247f29351021502960428f271faa05d40c78fec810b02347f180131da600446bc80a51be2021473d804b00263b4c086800d1fce137403084770922044c7f240a5a1521d543bd8799017e0b440098ed3011a3f8c0248011039a018407c807300f64d4423b84e90a1a172405281fc811b00440e680131da601840888f271af21dec3cc808d05a202fc07f408d8022044479380131da604340468477001a3f9c26e81cd0132018488080ef1faa56e46f84111811a11dc0068fe7002213740e68d45093637c407781111ec6078c7f6854902363f942c2841d034a047421d912708ce186c32f86ed2789047604e80f905a203942768fef05ba0b5c1078fe0823715247f2849b02223d8c0f8811b001a3f9c24d8df101de018c00884dd039a02643b488191b85046e0f1809d002603e416880e509da3fbc16b8fd51fa649941cd8b5c822337c407780131da6018c0068fe7002213740e6809900c2162c95d91130f12031c3ca82d101ff07dc052c3e324ca3f52046c0ff1ec6027404681e3014a57d46f840a5801a3f9c00880131da6018407c8063007603bc03d874f100a047416880e509d20292046c08d007d03fe008800d1fce004c769858b0e5a4aec6f8878d210e1dec0ba8078807f131473d40119fd6150401f80110222010407f8f3682233fac01f810781f213ac90640ff809639ea008c0111fd5011607580ef1dea39ea008c5411fca00347f3801300223b4a01fc5411fca00347f380131da611dc008c54525c6046c793400d801a00fc175400d801a39ec0838f7700263b4c02080111fc601240308045024237c201fc1071eee003473d804100721de43ae803e801b041c7bb800d1fd607342608fe901fe0036006814881ff041c7bb80f300c23fac0888140801b041c7bb800d1ec6071c04a80ff02ae13047f480a100c203e40ae82d101ca07b47f082dd04520b520aec4d500d203cc2e89210801b03fc0ab84c11fd200447f1847909aa041c7bb80f30142018407c81e701ca0b442a28f270392003207fc4c11fd200447f1847909aa041c7bb80f31fd6173c07f415789823fa40838f7701e601842788feb022207340a0c5cf03f1046e8558d78822304443ca4107820e39ec2608fe900223f8c03081110e9e55ac6f88185023504460088fe3100a090472581111fc9046e0c98107820e046c020402b81f200aa083cdf101d2))) (q (ReplayFast.packedGroup 6 0x6ae0d581df036a1cac35b93c48357077c64881ab0369077e0f181df182d078e11580fb0ace08aa0efcc93074e077c64886bf1f75077e64981b52a4e2ca455e8d7329922e0a0dcc567192106d61f181b5061e321c4bf80710b361aec63f819f0a2e4cc41cb93c51bf63c8c25a838f268224ea0dacc871706324c4bf8c17074e01c42cd8c7f0a2e0bf4791819d18ce26f20d5cc930d7e1b8c43587f9061e06ac1cf83b707ca311a0d5c97f072e3ca477b8197071231fc2ce8c7710860a8c48f41a7805a06bc0dc8ba5034e2d6c0048ba10d7206ac5d181df032629f43a581b483bf06e45d2802d034e00245d09447035d06ae0168ba5034e00245d08b5b035e419c43087db288e00b40048ba10bde064c32281ab09ea2e9a0d5c193005a00245d090b716b5069e5d2802d035e06ac5d1801f034e2e820d5c02d035e186c0d5801f174106e60d78f1d005906d68588ba6805b01c40f181df036a2e8c0d7890b106e0e7434081b903c21834868802d113d078e0f18ba101f60d9c5d241e383be06d45d181af0bda384c35c86d312161a040dc90d1006a045c77d807083bf06bc038902d2aad06d630d802b036a2e8407d807103bb11447c341b5836a20f443380fb274a2e920dac0710ac2519c21a81af174a4e9443387471b3d06be0d780fb174906be0d78ba3036a01c40d78ba30d822bbc2f781dba5e608dc0ebc6e303a7218443387bf03a31d1c0e7c2ad01b61a420e6c9b925f9071e0d781ab001106d60da8ba0835f071c5d08367038e1b7c5d081af0091071e0e68ba7038e1afc37188670f620c9c4d38237170229f414580771426068c2b191e0839b556414685ed15de01c49798237055a3a743e041c788a201c20dcc6810a5506ae5d181ab1fbe36220d5cba32302219c3a38f8b0dbe06ac21a8d9f0bfe12220d3c6df035e1b7c1cd890b02e2069c038802d0d761454632916a834f2e940d38070836f12e47c98dcd28f5069e35d90b1174e220c0d38ba2836b12247c541af974a05c40d78ba30bd606ac9d2886700e221043a3868b174e378489741af921601c4633885a835704ac5d241a98d7242c20d2c6d50d760bb4af641a38bde05441128f912a1e461c9cc419380e2157c03881a50ac2064c11b8f308327158461a81a3034a42540d48b670ac230d40d18c330d821b8443090dd063a0c0c0d2824d049e064c35c894f206d06a65b38561186a30545508193034630cc36086e110c24374587904b0606219c3d882870516097403b8a2903521df460541a994521b04370886121ba412c1818ea28347158461a86e710c21efc2b08c35034a17b4979823708a2007c5878b61112d064e2b08c35034a2eec36186e110c243740d18c330bda064c97941a38ac22d9c0d18aa0834f17d48ca41a581f630d45b388851861068e61a81a50012068c61841a5986a2eec133861b06ca3d3400682431ee630c20d1cc351776186c7799094832708dc7af8b6682ef4ce455940418daa05dca799375008214742d5891e82ff0db4789417981da10b20bbd28b235a4dd4279820309e64dd4067899882eb247c4c7416f8d0e229a0b6c11906da23f20b5c57b00e105262b0801280230d8c7eb8267002103e639493f6818f03e450c80c7142a05ac0b640f98ac203e403840fb8ac201c2063c0fb143605241b380c70b9201c441b816f142d052650883670b36031a07dc367018e1724446859b00e2042c50840c7942622340ba8a11018e286c1ea8c4f07a5031e509817514221b7c0638177141603ec0a48a0882ef1b7c063817514221cbc1cc90af20ee465a0bac59d0aba283a0b7c367111a04ac21a810d1422166c509810707a504369cc851712d206b497440e9983e1b9a063ca1901d2282c86d8861107227cc08680c7142d04362fa810d0d764654508859b0ede284a086ca0f00e21674397810d142103a60748a1881f7286450580fb07b6436c33a885f1e9241a47068a1681d3436c42f906901d228442ce859b02de283a074c6bf01d23eea0b8c119001105be2ae8a1282db283444b84fd1426157444b8a0d09fa284c07cca0f25de03e20b5ceb5142e1b0437088670e8e3c1c00f8691112e19d427d94b52049059e19c836882bb52c430a41578c223b3c102414b8be2185a0a4c3a71f5a51520a1c6dd2979050614f8fc882431ae47a5411d960629c452e82491521046e7c78ae1169e08ec5d6406993fe01a2089c9571f89044637e86a70711030622a84450d720e5c9e28509033e2424705820b0e4e431c1c78f2d0182239a087cad908a256c46c8410da1024642085c517033a4654791822c820f142c87140ff84ce003207dc39f07560e9c5038b8d141103e62ce8a1081d303e407d8a070756282c28e80e881f712e4187851d0f721b7406e81a302ce144460340f994120e9c505851d25b64dc42d08a19289e19d47c98e91142d03a608c8f5d143200249768a1481bb4bbc03840c79b0e277a01fd1b3007d02fe3ed80bd873a02ec136842e814f1b044168622814b027c0508670811b02d41654089904a3892043c3ab2099021626a82b880f346b403840498092011c44b893905f201e43f2848880f315942b4866106da4032034ca01142a08ec4f640658ada1982030c0f3103d012612982f91f6e579c72c404784a6255c17c8e591f6e0db42be82f904a6255c7db836d1cb2) (q (ReplayFast.packedGroup 6 0xe7402b9361028d015e01486b1014a145429c802906220c4c22382568053015c2b18029025e374c2fe85150a72017428a85390aba0e7405d91e5137e051c0ca913110aa3ab426540578ac2158c0148f450dba0e7428a86bb26c2015c0bf826480af15842af8563025e15746e9826b073a4d8402b85131ffa2f5c334839d064216ec87e40298ac615840978dd30bf617bc2fe8f450dba0e7428a86bb0abe0ecc014801b02a6345c13e865d01163e7c1ac83f107e60c021d9c12f1ba617bc2fe85150766095c02e8538876704bc36e839d0a2a1aec9b0841f04c904be6e985ef0bfa3d1436e839d0a2a1aec09783b30ac615741f78db707da0b0413e835087df17ec2fe839d026e0ede882803487670e7428a86bb26fe04dc132412f825e3d142b086bb0a2a374c0bf81530bde17f436e839d07660d64954827c87670fac297417f82a60c4c01786dd02fe575a1d8c6b91d0e183a122c44f0882246435c84710ca617b41228330875f0da43884017a2ba1b544ae80170d121712013c201004d0d8e68386fc86bb1064944434f844643621a2c92307150d0ea918d7505910cf68948f66867310c40384335887e11a2186c8db13550c0670a88c103610bee8a6819285ef066c7bf93c5045a254c73c866c85d71fc442893ec85af084c16b856703250b7e83e803485af084c2e480fa84270b7c51585ef05ae28c451782eb0326166c1098a2685d70bdc51292ef05d50bde16f8a2b145e0b5c518855d0a2a064c86d885f20d24bb42cd8a2685bf28bc16f80c685af28bc06382d705be28aa16bca2f1d3a0b5a175c59d144d0b5e42987f3112a22445678a2107d21a4434a83e509b20b742e88f048023031c0088a4305ae062c16fd54f03610b5e2f782d7046e4bcc51c80710b3a4bbc51d42d78d7200445218f4d143a06443f982d70dfa0b7c52286bf2176288c08c8a3303ae0f946c289f885bf1ca43938a330fce28f216bc011148606443e082d70fa221ac9d290db14822914aac828d073a0ab44fc42d78022290c8a6831d14461a641ca81d713f106468648863010f4b4418e4011a6e228cc0638191060a004452283ab0362275c4fc83ab0d8e126404383e5148219d43f885f51e9219b43ed8ee5144500460c8800f0be629041928011036106460638a3305ae27e416f819103620e5c511926d0b0252820c8c2df05ae031c0c8839714450b7e51982d713f2287436880c705be29140c88a23061e06c4175818b05ee290433b83ae85ef17bc35b86512a4a0574a4891850b2228ec775859b14790bae11d82f90bfe094c31d83288323064452242df8d6e120216bc2d7001e1c9459d42d7836229140638a3305be062c60d82d7072a288a16fca4505be08dca64944714450b7ea9285b314822f2451142d79466031c60d8a231dd628f42cd850914750b561d691ca8573172403841b185a2159c0d889f105720b4444489eb0b3627a43ab846a836306c42b082d0836309b416880710e56279c35b859d13d2420c03489dd018e27b49e289e1060e0c743e687c7107a1f0c834913326e206c44f18435074e1c2430342b993ce0ae403842d184da031c4f689ef285601a411b866304da27b49b889ef02e227841b380c711120b444f880bfa1b642ec7608861046e049c05f42d18e5205a46c483c30fa60804344897a84db09b42ae82d08573010415c42d184da279c97782b98b3a27a2136c0710ac201c414f823713de01c406386e710c2437413642a7846e049c163429f8c32316413dc55f0cbd09b66ca84510abe09aa046c39d011909a63618ea882c71c540b1424f8a2a31920bdc39702f509162fc86e484831b5c5fe4229a82e1422110d5b11df5000e3418002836b26340da421b8db2156a10bc50b1df1085604f90d4841f1ca437841fd8e5e45620fcc6bb222107de2fa8f8083df158c03841ed83da03ec07441ed8ace03a20f4c3a70e1103a60f480e903f107a60f480e9803e298c53b8abf285a062c0748abb00e2166c2288ab91e2e08dc74240e981d229dc55f942d0862062a074c1f715762afc55481fd03da2b040078727003e0db417c900d0cbe1b4c07441ed83ee2aec55f81ef03162aa435f88bb21b623ac82481ed10d613ec33a8a9b0ff2381c29583971ea6469a0fec1f70ad22aea0fcc1ef031507a60c581e900e107de55f87e7155107be2ff800f15822afc0f7872f14ee405c531839920ee551c37e8ab70d4616748c88ab883df2afc2ff800f1582157455b859d157207b4a0b8a9a83db21ec55441e98bfe3d0453b85ff001e2b0455f901714c6436c43087db21ba06e408c8a9b2176078e8a881df846e049c05e41b98e62555a0c8c9f9146606444f241b581e626220d5cbdb03162a240d5801f15f608ec0da856117b106ae00f8afb047606ac5e094c9176a0e5c0da8bd91dd601c20dac6bf03ad06ae00f8afb04761ae49b88bd9217601c434e8bb4831706e40c580131921062e0dc8c770dea324c35f81b517aa06e463b81ab188e2e0c0ef8c171d82097c0938a3f073608240e1804b0315077e0da8bd5035655f462341b99926158464881b912fe042a0dcc58718fd06d60da8c87064a008c0dc41b58b9201c419280230ac232420d5c1b5190e06ac5ea81df192650342d092cb0b4506d65c181ab0046324439586b719262f541d581df060a2af44eb92c71651) (ReplayFast.packedGroup 6 0x105e04880950132025c7b28671022a08b220ac09109860c9c11a802f092d08d620a81a4814f0c1434d81a501220b1c0538235098631d4017841586ce24ca11ac099012e3ed418d8ede814f024c04b8e7306360002017c1a5012200bc42485fd046a2c4412e88c70cea029a18fc3c10182069414c90dd07c61b7c18f8127058e01221f9c09107cf0a9473843dd8d660c0c18f81270efe107c48443c1818221ac3fc90dd01220a747bf91b7018208dc191831d024e0c0c80a839f07ce07c44df42218b6608dc191812704410a663ed83c107ba0a644a1856b07e6511c4cb43f3878221ac3fc83f287bb0f0443587f921ba069404980970b3a0f7420a823706ee26a4157811106460a741ca8367024e3f2405d9395137e423c7404377846e15ac1bb856b09721f6c86e8839063a071434d85a724e110562ce83ef13520fce0d280c10222460c1b343ef81820f8c25c80bb1c5a0e74a3d8ffd24c90dde3ed80c1012a025c47a837704d6246a1eec01f07810e0e1c188d30b3a238c3ed8da30452235a1e0c7db07060f021e8c2b111d10ece33a896700e10dee02980708183069406086e68533368c48141c5921a368c4a841118fb60abc0e28da3022107163ed89431b460aba088c59d1291030643087db0182069414c8009076607140d48729073224346d18951077a0a7408841c590c20ecc0d2800910be41a43ed809107a224cc4e786c306f6254414e83dd073e02ec0e243dd8e0a38341ee437b812a025c1bd43dd8cea556c46343d1803e0eca1dbc22112850ece0d2800910c21f6c1d988e911aa17bc1db92f30783234c4708da30b3a235c11488e2876f218486e82371ebe234a1d9c86107071efc97f43218ede01c2157c9030b3a241214cc8610f7e024c04b82b110c2030414c87db055e0464430832100b61f6c6d1894300e21f6c6d1859d1292069485780410d4a1a8c8c8895a8643069402d89030b3a241403890af00821a94351919112350abe0d2817111ae368c469429990c20abc3df8093012e0a6400f82b38562234a14cc861055e04643ed8da30f7e22cc00f88d704760a62157c7db121a368c08c89508533024c04b82ae818323e406088d90126025c13e88610f7e0e0c15940c18182069413e885f20d20a644b88321171a0e7c1ed8e0d076d0c8613e88610fb60c8214cc27d10c21f6c0608b4b064109f637381a4818323e449081a50122024c04b829911b209f44b285ef09fe1f043ee82b3064208dc19392f31c0a257c094859d113203044b04299834a248436186e310c21f6c19081a112c2167402d895e84fb024c04b829884d7010403841a5829209f41d987bd226606940a4896d04d6025404b804113b60ddca0b8958876705241d992ff11d90ece0d283b30342052413ec27d13650ede8ce88c6876705241ce826b034a25b404880990126256413e89b30082276c1d380bb0972048c74a83dd1cd909f613581490b3a15744cf426b8292270c13e81a502920ecc476826b0342256209ac13500e109ae0d2814912da24541d988ed1b4609ac3ed81270fe20d821d9c149138609f40a48095012e245428489591c6608ec4664383847622da1acd2e1053a0c5c1c683d102dd0c8649e8da311f10c060fb817285db396c47841f9847622fa0d2c1a50ace07e40d290af0d4a44ec4cf859d13660cbc96d42cf853a46620fcc1f911990a666cb8bdf0f8107e647681a50862272c04b883b122906960d281f901f609f62cd89b284d74b946d141f981f608a40fc89cb122a024c04b89591b461f7c3e18d9711da086e02d807083f3007c48a88ed119a0254049809704760cac49b957d1c6625620e3c62f2909069607d89c2825701c410d81a505520d9c1358119285a071c09584350b3604345cf412b86ce50b4154812b1762166c5cf85171e461b9c43088390c0217a463381f884d701c42b181a5285a086c0d380c719ba2dea10dc26b0436002480b82a900e2071c08c90db10be41a443387470b36241c63385cb10b62e6a135c071034a52e4085421b80e2086c80b802d11f6166c0858b7084371afc371886b0ff2219c3a3901727da069a0dcc4c7099e02dc02b41a58bfe069415481ad8dbe01220d2c6e700e200246c48675034a219c3a385ff0d1e13f42af800e834b50b40d341958bfe01220bfc3bf0781027e04f80a101aa035c9a5405b873a016c0bf80bb038105fe0bf805b0d7a14dc2ae855f01763ceca24405b8ac215740ca8131013a04dc11686bb073a1bf40d6856300a652b407b85150e62016c165867117ae3cbc179853100161b64850821a80b70654098809d026e08b414d805a832b05fc35d89bf0802145479180bb003e0e748c68e2c82ff15840a3c55d037203de1ce855d0ac61a2c0bf80f701763e5a07bc0f7073a158c2ae868b220a1aec029814705da1b5428a8137026206b41db89b905362f5a07bc39d0ac6157434591050d76014c0a382ed0daa14546f780f702620edc4dc87fe81ef158c2ae86d518fa03dca28825b0c7a0694391417f8d761b5428a8e2d003e3c8c90f41478d160a742ae86d50abe145435d80b31efe42847e191c3127504be8c582ce811700d4484829880a700a435883110626014c02dc0570ce2027c01a844324e1015e050838280a7015c02d805900a615742af84cd099e12cc82240578a2a107c01483130622))))) (q (q (q (ReplayFast.packedGroup 6 0x12408a813c82d30a347e0412f821a0444030836f008a2c9458d812f167a299c75a8b3f0d824e947dd886110ce21ac86e87b10ff23c1c1f4823703963d34247832305160b640b0803b01de0ed488b807a825f04440a4819480c30524022806100923c1c11b812f168230b48a687cd0f860742097c23702d22c348a687d110d62c6c09786e282d308dc09ec1d7090a00aa030c1491906003c5928c451826018411b81d7025f1f9c1a04061808a0524641800f060e25d40198c7300c2320407489d7180a0e7c1d9406180021b042cf8fbb1d5223ac1d283a30cf201847734111821a01140a4810d159e044208ac2371e0d0446086811116822b4c65f883b051a1e9c3d69499022a55642d4411590760a344e98c2d060e407caa680c482230444608942a82232b4459e823b180a3d3433a8d8917d501160a48b7f02222e7408a86e70b922dc409781f5008a031a097c86b0ff20fa45b84115822200b43938b9d06821b8c5b886d5183d04465ce856500e21aec8588aed02562b3c5cc410d821a0444663410d973e045408692751685045608a8c85025e1214371886121ba15c464f8323025215f4526412f822a321465d859f0abe327a086c10d003e3302086c421021a3d3464f805317e1045656a8149198e0454660954f173d045608a8ad50292331c373886121ba2e7c811813c822b0524663812f022a4252097cad50292331c37388670f6208dc09793a3149904be0a48cc70dce218486e8b9f046e45346178115198a2fc408c8c5f15aa052466386e710ce1ec4143825d17e2218486e914d185e0c3c3608ea2822b2fc430d8ad50292331c373886121ba04bc5cf801f1686046408a412f98be2e7c56a8149198e1b9c43587f910ce1ec443090dd07d20f940e5812f047604f600f8b42825f0a1c8a6821f05b20ed42098272822b49b461741118ac2159c7cd8c9e821b04346638b9f2a9e2b52086cb9f021a149c0b5410d8a4e321421b810d04922d0c2cf95271975043635b8717185e01c439593c4820b3ffc1558fb681ff0e041be8db481b304bc87d40c197de2b4c7998b40814f13a40ff4099877a1c8403a80f8812b1b1c6fa409199ae0104665402987321cbc1088028810f021c52a806f146e2b3c0484087812a29640378a37018e026416b8307010e5534062901f05a1021e0638a1f010e280c05380c51e6627ba053c0871406026416b806f146e025452c872911561a0406c86d30e3a0e7c053894b09e221a2053c0c7041a1924168408786d201bc51b809514b21ca4455808701b21b4ca60820e810f01bc51b809514b2287c45580c502d208041068687010d026604a8a5900de28dc39485ff018e22ac1de8119143e0c1404b884b284221140624097877a0e6c39482a1053a36641b980af071a079c34340958dfe02460378a371156024435d876f14a2166c52580938972157c086819d0a2e04f42218f55149e379c366823102a102460378a37073622ac52380710b3a1cbc52590812186505c25c92db0e6e16ac0a890f5065e085c072408785a20da407f9347045e09fa037c06f1496021c2ce8a46810f01bc525859b0aba2942037c0870a2e4b6c03785bd14b1021e037826b14b101be0378213282e01bc284821280df27bc1d380c7060e275c17e8a028053551c05d94d480030004430827c8003021c00081a500de08dc0488093012a2d2c86d830f0052269204ac06f046e021c04980c107c602cc22e40938fb6030404a8093012e0bb447a4097812600043ed81a51b46419c48e409380de08dc048808700021f6c0d290db0126368c4ad80f71285024e029890280df00040d2806f0126021c86e81a5012e026405388f1044250ac49940a78002419c0d2409992063d7c4934097810e000486e81a51696436c37190631235024e04385270122025c049859d0a4e021c86e8111055e2d2c7af892a80df01bc37140938122024c2938087012f007c1bb40938b3a000404981a4812316740438001034a0fbc0488093a1b626da048c527010e02cc1f78110810f1efc0498097010e02441c188e103f2240a048c0010fb61efc0d292ff11a6368c9d288d70dc6231c36185f51fa22352043c2b1000243740d2808711a501be3ed90dd012a025c34c8379063a23d2000c00100b60a62000c0010f7e024c04b82b280031f6c3df8093012e368c000806f0562235a037c00105321f6c048823700de00cc0e2406f8532000404887db1b4601ba048c7db1b46069429390dd06460c74093869b0d320edc83d81c480df090c45940338bde4bca000c3c105320004019845104a500ce14c90dd000208dc1918127078214e428d86af0efe1aec06083e301220e5c9e28253021e017c63a8b11234e00cc73f405f8d7601542ec858f020a177c2518f3a8067006c1cb80c107c6069436f80911622469c38783cb020e1cc2017d22f027a461200dc4b300de19aa000c29901821aec1f18001003a006c2298397278a06e409b80b70b1e017c2ef81851f8d000604890dd05320f7435d8001006600c428c84b70bf6110c219854703010006048829907821efc41c8093012e0c7c34d802f054a029c1638c75086a0264000831b0c0a0f4204cc091005e0a9463a809501320fcc2618eb106363d82053c091005e0a9424b402f860a1a6c04880a7082e105471d8115045a00d4979802f0469) (q (ReplayFast.packedGroup 6 0xa639790831ada35041ad802884c7157463c421182322f6413183bd192e0e7c4c38211165607b422d80c5059e17d487842118aba31e408c8bd904220e6c5c3826b01d1098e2b4826284d70cac051859d037e067c6414263852604641b441fda94203a20b7c39f0285029e2f786df212a197c053413d862a32d204ec0b7032e066c0cf809d072e01742ec8df3099a45b44a3868705460f3c58a86b10695022e04e819b045a0e5c35c861705ee11141f3404f872e005436f82a9288e0a740f0811321820b349a1865906ca574c77f8e651a2e4004749800d05a608749148e23009e0bdc0454113872e026c05780b506b2066c0cb816e81f30c741818638819b01c407c8015019a1c9c84183d716761b7c08986572ba5044e3939083002a0f5c59d86df0afa0dac6d94111817601b207cc0cd073a03e49a7936c81f32d2c1ea804102220f4a066c041002a1b5406680f9090a1b8c0fe8113027a098c1b38b3c84c7005402084850dc61c9ca168c1f18b5044e3938041022507f63938041183e2f1209ec041027a005424286e310d61fe40fe8b0d0d262c6a0fec86121ba01043938c1f1dd903e62ce80cd22aa1c9c00a91e901f21b8a09ec6b902790336066817587aa564c1e980cf0b6a1c9cac98f9502e9044e60f8b7081f31b5460f8012819b00540d640cb860a05aa01fc1051d05009e1298112802b009c01f839b0dbe1ca437e8911002a005c1b4820d1099026638f84f90e39009e10d803f0736032c36f8729125a08440fe80270132364c2db894d01f214ec2084099807e24b40fe85d50dbe009c06587290422026405d93b2804f08444968729019a03841e3802722c212ac13586a104c507f636f803f04e607f48d642738e520f1c8d0802683fb1ca4108839b04e624b448f8d930b6e1c6438980e5075e02c40fe403f8736032c39486d70fa60f0c9ae8d8904fa24b4108862b285e0f54139894d007d09f63458070807f0e6c8d0803f117a02c48ba82e684f71224120427385ca4452135c94d05ea16e44ae40cb8b7a1ca406542558bde38bc122c237039d090617d81a6835706ac5aa423584f6043a10fc7a705d5004e03c8013003e3142009cb6f00263c7c62a4079848208d46288b1900f2314c1108aab05f208fc5b7825306521e9c7db86550f5a0d7c10f8c42848308d46288b1918aa50b45b74235963201e462985ed00263154373886110ce1efc3a38aab0d2219d45b78e5f1f8101e611a867718ae19d403c42358026315436080131d523152117c397234d08860098c55178608842078b6e84432dbc58c801318aa2f0c36186e310c24374763421fa74628d2053c15d230901ce36f8073014d00060948000842f454c2fa90651c820af4979420f848a269a0fcc23703221f0442981ce82d330140c886750f8205a20f3d2f300e1074603891ad0cea497c1cf81d106fe31520e8cb9300e256b45f29155018a3ccc5654001800248420e2c001223d06a6000953e82ef0004578413f80021dc208fc0011069030e000912a814f046417c80a70ca64032053c30f1ef63de43f5811f02320c3c7bd8f79014e3c5c0f3855105f2401c704847d112d029e08f811905f20c3c7bd8f790c22154409f847a80e71b6c08c830f2afe18d4317866105f2029c08f80c30cc218bc0538119004219840398f1708aa18a482a957f04ee25ba061d3630185029e18780a71ef101ce33081a902320be403981190c6a401c12e866103a20e7c0bb81c516f20f9499c87f308fa1ebc1444177873e18bc31a9007023217b4467817708fa11e4704900516660f1425041d18cc20c3c36d83531aa617b4a46407385f2012418781d100e5029e764854f20ad01ce5908a6d061e1b6c17c80490d720d441cf83e50fe61ebc0fc82370c220a2c0398559014e11ea0fcc2f9009229b49f58f1703cf0c3c87284a083a323bc80685ed0db61ae413b863501860c9c22a833081874ab4061824b08f5071617c81c5047609dc31a8fb72a1e030c23d41c580920be40e2861b0cbe40320e2c6b9061e03142f68f7b061e523208fc11f03532e1c59586db023207b417c823b1f6e36743288c49035219d40e2828d2049071611d82ad20ba1f041cf87af1b1a0974a4c41a986fe403c1cf82ef1b19047e08c830f0352062c7bc81c50352062c08c81ed1b3a0be408f8b2d1896301411d8fb703221f9c30887c110a6401415a869509b205e208fc11921b62184433886b0f7e1ec43fc811f073e0f941ed8b170cea05a60b49024823f17b435c830f0db6363408f825d0c5e0a1ca4c823711ba0c9c22a8b10838b0e5cad38b8916da2ba486d86bf10d641243fc867507d20f9481281d703e20e7c152823720de232a0d4c6df023206520d2cae9163e42ec58441859ba23d6c23d416d99de0d0a097d55b018904568d08ddc817b09249be8f5e808b011400f810d008a003c2b280bc8223033c0688912818306a400740bd81ee01c2037d00b15a5018605e87d906c101160868045029204440308115190604bc0378f750ca640940629347018205b418783cd243101be5a08c5d0cea01bc15f90dd24c23d7c8848bee82d70954156406f8cea05ac65c8eb9246601c42bc806e82d7199c6e5413d872e47aa097c149009104560868111025e01140308149022a03a411d8c0503223d3433a87c117a20ab41468240822b) (ReplayFast.packedGroup 6 0x11946b28d13100e054c3ae94731b92576a023c6b70d72012415486a300862644238856d06da57746b48d67058a12746b240438d6e1ae402482a9005219846b68d7f1a0233d41b68eb302b2446c75040198d721aec00c86a30d4201d432740078d721adc32c80471ada100c69683f11ae2072c35b8051018a1a8c37b80ab05520bcc04c80e113a2422c79a8d83268e001c0b78d4f1a023504033804301d619e416e80a88133011c02880ab05e635b420183f102ae1a8c35086a70df61bdc4a680991e6a40549de8007276102ae35c86b71505011e0ab86a10dee1adc7fd91932ba635b4192836d02b2053c68d8047061a34b40e4814521521d5405582e500ea1e148ed80f919ea340423b8e4681570c9435086f71b061c7438d8a2d067622b42e28d4f1afe039c16d84d902ed011e35b86b92ba6464c02880470d461a84353951704ea4b0c8bd94bc811f339c0af8d2080a3014435d80cd0dce21ac3fc88670e8e21843ed86a3296e3cd404780071a0205a42e493471a9e1a4434a84d9031602ac0768af3150208fc0d240ed8d7603340288bb1011e05a46b686a3296e3cd49a382b7053a2da48b98b7700120d6c5408565138e446a055c0ed09b20b6c3d380ab0ebe1d6c3b2913d102e208c33f85010d7e380c12193d483174d1c6a7828d0d7603346588b91202e2cd415d82b7053a34046a08c2301da086412192b5244e550c87c41698d7601c2047c0510d76033435c86a30d4a023c664859b149e32f2047c0510d721aec0668cd50d7e32a45d4856914a6097c2ce8c39282e32f2028c0510d461aec06694b71e6a023c3338d83268e353c30e8d7b12aa123435d80cd0cce360c30e8d7b05b61ae40b4818b02f106960b78d408317099c33b86b915c105e633b8bfe82d335fc23b8325000e3404076816f1a8205a424a8cf482df1ae481c416984320a149349276811f1b0435190610cd5014635186bb019a52dc0b48d831f4e1a344cd84f709e613441308d7b1afa10746d48d7b1afe4b8c72584772b1235dc028808e82d33a5c35186c10d760334a5b8f35107205a415d88eb28ce13ec21a84ce82d320e435d80cd0d7219dc08d898282af1a8c05240f99afe33d407c802881f71adc35c82530d760da46738d35001a255c08e8069050a00245638e1d14fd03e6ac4920108fe35da074c297296e0b2a05ac0bb096a10fc26640af86120baa030c12700c100a600780fb0ace003a011c0af016a2e3418783cb25c243c40cd822c80233d341538e04801f00a4008800f0316008c074807111fe2e240d3859b02162dfa011c0290022008c37388670e8e062c00780f902e207b4330954f1712220c5c286db0bea055c34886750c8d055e857913b0d4a46443a640f98052004400780f902ae2e245b6887b16c5055e014801101d2062a07cc0110052008c2ae830f0dce21ac3fc818b01f2004c5be942d22fa2c8a07cc30f0dce21ac3fc818b0b3a505c3a68c45285a45f459240e9aa9e03a2008c02900221b9c433874710c21efc07c82450bde4bcc3a69019289903e60f6802d847605a2008c029002217bcac986b901f200b411b92f320664154591892507fd00b601480f90bde00440168157165a1afc0f686e710d61fe443090dd063a06941818119162e123c1f2825d02dd055e01486e710c2437406688c925e503e6008802d005217bc70986e710c24374ac986b9073a366c0ab8237049a03e20abc5ef1c26564c0d5402d805200442f7959315d2511c70981fd171200b45b6839902f2366c0ab81ab864e415416f41579b3617bc70995930d720934102863908e606ac25b8156835711cc40985f70cea51f41a34179802200a42f78e132b26425432f824d0762184a016c3e300521b9c43587f910020f92008c5ef005200b40d586c302f2076c0088029005a06ac2e480cd0d861b8c75488eb10d613643fc83e907ca509c1d481b482f300a4008802d02f206ae2ff81ab04231574066402d802200a401687e717a507f607b80cc805b00a400883e303da419c430886710d643743a387f907d207f481186950ba200b20fec011005205e6833886b0ff2509c34983e507c617bc0bc92f3046e3d34574944716c505e601480cd0cb6511c596401181d200a42ff81fd20ce05e40088b6d081e2c5a008c85f20d221843ed80290bde564c00a82111e9a381411b81271e2e4bcc00f8b231c3a00441cd82090386167405884c3164a43dc2dd421195d22e24a238b63214e0b520fec1ab002a2f020bcc5ef04d2419c33a8861204a4b7c3df90dd051a408c156823725e612e43a6402980522e1a060c397038606f4051819b05620ad414682372a92232a014c0c1183200a40bc81a102f2320c2ce805b18f105e60bc8029008d05e60608c1902f200a481e8731282e00a40608c1902f240f43988c830b3a098a0bcc397001e390410840c183fa325c007801f045603040f6821702f108ae0fe8c97001e0774060c07118f2167406041fd805231241d382fd03fa2caa060c041190500a60608c190052084664582290c4103060f68b87005205e406080291916261c2cd80710126320a0bccc8b130e2cac93687cd0b3601c43e18c830a2e3f040ce846b1e460a34713829480532e1c2e48211183210c4007818b0456325c0f686612016090c8a687cd0f861d1c0148b2b0d220ad434a867b02f1))) (q (ReplayFast.packedGroup 6 0x4345ce8c2d00fe32fc0428b41216231740308237015e2b4a030c0610f9d021603f8cbf00f632e40868b9d00ea087c3458c5c80ff01ec65c8c2d00ea2e7402289b508a2364430b8237217e1ea48a6407b8aba01d6003810d00fe01c4393908316822e7464e8c2d008a01ec65f8acf18ba01d40ba8bee80ff043403ec06b0e4e01c203dc437164d01d61d0953d20220f941468cbf0fea2024812406b800e4f12034c5ff0359019eaa982c680cb00440664063a9f22c32028c071008f001c857404384860c2201ecaed02562e6201dd5931b3617bc28a8557137900de1e6830f2212409c77b809d23090066664812b168d001e01b80070032060c07e804323da12bc25284ce803300dc0038189000e1bec35d8018806f561400384a91ad9001e0318047000e1ae435b80510c3600f40338ce51aa2350cac387a1221e1d3c01b847700c900de00386b90d7649dc03e807f1a6600dc01d81591a2e04e46824067807a018c03380070df61ae49c98252807b00f48c38047044a38ac94d403d800e357c0038d3300c6350c10c8ce5007a011cac38d5d0d6e019c028861b0d72198423b92770e9e443c13795790c5a18dc6ac4067800e339469982851a85018e00386b90d6e018c32c8d5e80c7186c02380070df6357c6ae8ce50c6a18bc0788d591ac211f4033807519fa018c16495231aa601ac19f8d551a220b740ea81c510ea01a46ab4063800e011c30d8ce51abe18d46ac862f1ac2357403a8cfd00ce34cc81086b90d461adc35d8957019a046c6a980631aae130c335406380c603c400386b706e24a5c893815906d20cec19f867d1aaa34440ea80c280eb001c6af8d5d08fa00a4051849d099d019e00386b90d6e019c8ea834f04a6355c01b8cfd05520d72034c4c31ab5019e02e91d480cb19846af4051800e56046af4047800e357c2518043aafe001c6af4019a3da26b2003c043000e186c35c86a10d4e1adc35d8047064a0144032814f02a600641a8840300ce01d42a485450cc211dc24e84a300f603bc0348271007a35246a68d471a9618dc27092970ffa058467d93191a0501ee0318d1f1a4e348c6958d291a4a0b640ec84e101e2118c407813e80d301d435c8043008e1a9c02886a100320d4435b86a3000e01942a48ecb0cc2128c24e847705ca151403380630806053c30d86fb0d7601a48ad94d480d334c469f8d3b1a6e34e469e84e105b201a4231407580a21a8403280070d4601d2033c0510d42019400386a300ce01d62a4864a80cf010c02386a700a21a8400c8351080601940a780070c361ae435b85490a8a063c6798ce319c233b467484e100ce0b643308477094611946788069901e06a200cc04700ca053c0288043000e1a8c35083f10032339c2a4818f0c9500660328051000e1a8c35085490c96010c1fb8047077e01940aa8051000e15242a2806900324bea034c04307e201942a28d6b0a92359c1fb8d2101de001c30d8477093a128c6b28d690b9e0212032c051008e010c00386a10d4e0d541f8956080a3011c02183e3000e186c35380510c5e18d4032815900d202a40c78dc100ea0fc403d808f1a4e34bc6878d2305ba0754abf8477093a128c6928d2901e20712047c1590d6e1aec077815f1a32347468a84e305ba072c061811f224e1e5423281fb08ee47ba03dc159000e063c30d86b90d6e337c6708cf719da33a40e482dd0cc211dc24e84a319d633c407981c480eb023c689406980a21ae435b8661008e0d24021833f000e014431a8d670c5e35bc6b1832507c6186c23b95f710161fa46eb85451ad501960288007008e09dc170825d0d721adc032814f02aa054c06381b10156090c03488a508c21982032c00700a218d43178047064a010c30d86b90d4e1adc0548065013201d466f8cf719da072403d40758d721adc254866080cb014412e86b90d6e01d403280ab810e06c48bc86e680eb1a9c0218047015201d404c40a988060fdc97a4099800e014431a862f008e0c94021861b0d721adc6908d271a5e343c1f88d2303aa01ee330847707f901d600380510c6a18bc02186b90d6e03bc03a8d131a3234741f884e31a2a072c16e866108ee1d9a03ac0ef007a014402383250d721adc0e4814521521d54766807a80a3011c12e832500860f8c35b8d6d07e2100c1ad833f1ae234b468d81cb00a2021c0d881450dce1dec43387990f6207ac14440518df61bdc0af815b19ea482409d40478086001c35c86a30d6e244402391a1236601446de960905ca5572028c051008e1ae412991b300861adc2b4856d206a00a43308d6d2b12350420185411bee1222028c6b9008e094c8d991a100861adc1b48d3500d201d407d8ce705c224c402881031a4101d600386a30df636f475d84a91321014637d86f702c2057c1b191f91a25011e35c86b7008e19846b683690d7615a4038404794d21adca258d6c8087011c0288ffb0df63bfc8c986a30d7652dc7c1960923b616240388565008501468c986b706ca1ae435d82531a6a255c49c811d019a50cc08d83ab1ac5011e35086a70d6e011c17182e12979011e8b38325000e1ae435b804924ca0bfc8ed87850552039c0238051005255fc6968d7f2b1235b4320836d06760cfc6c181591ae2346c26c82dd02ed014630d86b70d7611dc238856d06da5754aee8d211ad2359c26a82c50e7a) (q (ReplayFast.packedGroup 6 0x4bcc00f859d015e022c5ab8afd00e210c4110830b1515022e06080990bde4bcc055802d0b3a02bc42f906910c21f6c86e80710d7e17bc81992f3064e10c41108edd075636e433a92c10b42409496f81f1051a12fc26185e72a86531437c8127037e432c0458b64818302642f792f3015600b42ce80af10d61fe443087bf003e564c0668b39172a2f9c70286c300e2049c21882210d263eec1f48c27073e07c406040af819a436c8a186e2815702642f792f3019a22840a884b9003e08a463d82310a3a001ca268625149d02a60eb8a5c813b1afc3618bcc81330d9c00c4085800e3f0c9014051800e1b5428a9391049e3d14484851e8033014400c81ac80a3016c00c80cd00a2004c6368099177a21cc1ed85a101090266114807a810b19d42ce8e35005901460d680cd00a22ef43a2809880a3033404c886b00a22f845cb8cac80a3068403d40198032013e00383208033157400480851fe20024042802d002a026443080190b361f6c66681931392438200cc009009e0144042802d013a049c00a809910c243742cd89bb199a07cc3bf83dd08a63d141178019073e3aba04ece0500123fc204cd0db2bd502162ae801526d6024a032c59b0059014602380650ac6014203dc59d0059019636f805b0b05013e0148045203a069a022c0070edd010e0b1834c807b008c289402d829200b2019ce5300e100b601e8043005a01140198a8d155a1b0c53d8be900ca0432019c043008a00b401e8033178a419c43090dd007a2dc4811801f163500ce0218045005a013c08680cd006608dc03d86c31e9a075c00f8aec80f7010c0668033046e2d640c887c110a6073c00f8afe809f010c022802d21b62184433886b0f7e1d1c3fc9173009e2ee4a238aff039e08ec5ac404f97da010a022c043005a0d9c016803d00922fac021906710d61fe401e8c5b008a1a4c615404597d600f462d8043009e2e5c086402d807a00b402280430dce21ac3fc886121ba01ec62d8b9907ca0e7c5c68c2b229a08dc030407b803e00b602186e710d61fe443387b110c2437401e80492b2617bc0168b1b07d20f941cf807b046e3c1c19388a120663e3482a8e870db608bc74694bc80f707c45338aed2b260c74191914d05160c0c0b08b0d13fa0e5c1c482a5026605ec12888ca805b010c373886b0ff200f4016806387ca0e7c031402d807a01240218b71005a2ab2031c0490bde564c37388670e8e21843df81cf0d22095411b8675064e40cc7c69055204a3a1c36d822f1b5e52f2022c03d0bfe01240228237007a198a022c5ff00861b9c433874710c220e401e80490d2a182427d8435289100f60218045002a043401e806314ce405c53d4063808601140b88a9f00861b9c43087db002a043453d807b03be3b0201ec07f000e010c02285ff002a04340b8876f0256018c01e407f800e42bc10d4045808a01fc218802a80ff001c03f8045086217bcac9801f0086021404c8b0d02322bfc7a68237114240cc7c690551e7e24244248f68813301142188043002a043486d886110ce01c43df8747048a00ca042c0290132010a03fc0450862007c021807f010a00a404cd01d035d02160218015021a011400f807f21b6219c3a388610f7e3c1c11b81cf15d901fe02284310086005408690bb046e00cc038407b808600540868a7b21762a7a022c045185601ec08c8beb167a2b440218015021a1afc371886121ba408c5cc407b808a30ac08c8beb1732010c00a810d0d7e1b8c43090dd1eae451a022cb9915a2010c00a810d008a2cf411d90ba808b010c00a810d017e010e0218cbf008a26d42f7807b1c5e3ad42258ad3046e0314026806f0cee1a44428885321ba1ebc14385a9011e30b48a68b9c80f7010c65f85ef008a1bfc4da807f0c2e006c11b807b185a01ac0428c5d0e62041c0478bef1f562e72047c397061e0f2c1c48ef70546065c072408580f630b41cb8043197e00a400f8b4120b2046465c8bef173a13f456987ab204501ee0218cbf00fe17bc30b8237005201ec1cd9059197213f45ce87ab229901ee0218cbf0bde01fc30b823700f6011203fc007008632fc00f8b41008a114403f8c2d00e21dbc5ce926100f701ec5ce407f808632fc228806b136a111422a822f073e01140218cbf003e2d04a6380710e5e31741bf905d051a01d2037c5031b55010e021806e80f7532462e406f90a201bc6cf8851008a01ec5a0828d173a20ec569406f886a01fc616806f173901fe42880450dfe26d41cb808500fe028c05b80bb09862d040478f7f0ce2242437481f6811f10d41469357173901fe042809900d60e5c02286ff136a132c04e939700fe0a8c0728197011e3ea204ec4b700d6011437f89b5013a0a9403d409d872e027439890731ce2431a04ec397218a08340cd93c10385026621a804509f612fc347885d0cea4a640624085808a367c5a0807f054a1a4433a86770a5603140018d8f0109023e1cb82011db102164da84cf21c600141e5839f12462fbc62e9011173901fe022807b8d2201d633a8677025d0116086804500f601ac3938cb909fa01d4428869480eb01d45a0801f197e010e5ce804315a501d6022810d00f601ac3938cb909fa1ca462e8075173a26d403f8cbf08a2364485f93392392185c428839f03e208dc3df90dd1b2a030203fc89d0d2901ee003807b1972) (ReplayFast.packedGroup 6 0x46c43e86ab01cf04341b640078db6564c2fa88a124aa05741d88e8704ee001a06ec62f04ee25aa01dc077007601c206dd0ef20a900ee127803a80ef036c017807100ee036e2f68e2f1942088c4d040a98abe00ba045c7db21ba055a03dc02b003101e6373886b0ff221843ed90dd001231b45d683e502ae0e7c3798c3c80e7014c0244067819a1b7c2af95b1021e0a7c774865f21de14542ab80fc80c703345a5802e800300040328063000217242844063800217240388067001201cc57080151562018c55186df08360122039c00900ce2314000859b021600b2033c0010b9201c403186df0abe11440878f991fe5018e00086df00c6019c00f855f08a2043c0178f170cbe1b6c2cd8f1b0059019e0048a7e80c70ae400040378b4200463db802c8003004400486df000229fc01b8ab100921b9c43587f910c21f6c86e800902ae460c5514037808a00da000c0370862007c0004043872e18fc9054001806e159400880370422000436f804300c601cc2b4836c80c70c3c36d85ed04220084a35813b0446001a021c0370422000401086df0cbe3e340088037072e08442f7830f027608940a08f6c80031b9c43587f92172010c0fc86e7008621ac3fc88670e8e218486e8063156a2344553869507d21a441f291512036019c26c80f3039600047184063806e1afc0318a9900ce01e412f856913c5018e00886e710d61fe436f806280871b9c43587f914c229bc8b98a5e806f0044373886121ba002436f81a715ae230c021807b006e064c120823700ce01c201bc03723ad01ee004801f15ad010e0048ad70022069c373886121ba04642f78193229a08dc0f340118012010c00a801100f62b5c547819315ba0eb427f87dd10f2550c06d8e428023010c00486df002202a400c808b14fd02a61c99058802300240d3801115ad01ee00486df00f610c400c808b952215c42be8ac71c3a0b4203dc009086229fa021c043003e0372008ca8f002201c2021c0dd008629d4543807b1de6022a03dcef31e0d010e06e804300f62a3a021c0dd00f6039c0668a970d7e220c54980431342022c11b80a881cf15c4017407b8bde1b0c0738a5b03b601ec53c40e7802203345f6807b1599037600486df15ae2a440248009156203e43938bed15c101ee06e807a8123039c094400981220d9c3738861025608dc32687c9024e10d40888009072a0a747e4889a822317fc004809102561b9c43082370f9210d405c8d170c9a049c1ce8110817304749cc80b904ad04ae09586630011057e26591b5098d04ae004804706f60d9a05acd09016a0a6c0ce8034823b0a6c2b9409181221b9c4308839001217fc1ce80bb0cc608dc36786090bd210d407494491136499402c918c81231b9c433874710c220e40048015008e02ec048811d036e4e647e68bb0823b01940d340918012011c0d380650012011c00a809f021601c2034c39b0155002637388611072024430484350c0617a44338747001200b4a268dcd217900262ff806900120464373886121ba166c022827a812317fc0348009002a0244373885f20d2219c3a3886121ba3e3c441811914d604746d7955b1c4e19d4016859b0d1e513c13d84fb0b42364a08ec09100d200547c7888314d617d42ff86e710ce1d1c36f83910d21024e2c9802c812301a4022812a80df0e5cad3830f020e023c282806f0966047203fcbfb18d22e5c66a4041808200b47fc859d02c5010603f8c6b0b0a024c37f8041012201c42b1808702be48ca049cbab00fe31ac66b81711876303417e809282e3505c0b84093969a01fc6358bab074e0c1c4eb8ade80ff0114665807f0126158c9ec409399964f644e681731102024a0b9cccb27b20da42af8661004d05c61148ff882df066c14e830102e619bc04685f52a2d05a60cf829d0342471c35e86731245058e2ae8caa82bf332c01687f50e8e057c2e8869482bf1fdc4198ccb00e2145c2af80292b1a3daa0adc17d273d05661ce94d482af078c8a64153808200b2003c0071ced05460038180828b001c17b413f800e07fa09dc0071d8504be00382c08253001c8b5411f800e099208ec0070d3d046e003948c822f001c7a3410d800e0faa081c00707d90406003824a81fb001c4bc40fb800e47aa07cc007210503c6003947e81df001c9d040ed800e045a075c0070bbd039e00392bc818f001c20040c3800e4282060c0070bb502be00385e48157001c37e409d800e1ad203bc56900ee00bc19c809880ef00bc066808b046e026404e86e700ee217c435826d20d21fe40558a71150a29d476e86930cea40bc53940ab8dce218405581291ede3ce2055cf4d151501de01480990116027436f82370dce218443390dd0f6202ac03b80c7229a511c10940ab846e0a2a04ec02f019a026404582370156004c04e80af03a61b9a057c47515cd02ae01780cd0dce219c3a3886121ba1efc04582370132073c0558b39140a2bdc7778b06815700bc37388610f7e219c3a3808b046e02640e7886b0ff2509c57e8ae51cfa04a44fa405f800e4d8c128865f044e262a017c09908a2022c36f81dd02021ccc04c808b0aba1144ad88d910036043c00f8029255a068c01790ef015e37448528ea7098202ac02f8333276102ae1cd80aa815f001cad890ad0a2a0732055c0291ba214340678184811702ac01680990bde)))) (q (q (ReplayFast.packedGroup 6 0x741c280f902de05d404683c9004643048b381c31be608b479a86db012214cc0378057020203ca046c021286646bc04640b58436157480a821b015e0c3c0958047016a21e41b986750b3a01b40098edd019d02d686480b506063d440bac0bb0a2502be10d855d0436011c0108397017608e405781c104163bf426789c112124b82046c08d114d053e095814e81a3038406880d7134505ce06d80bf047600ba0b8c0550cea19dc0628169828a4a620b1c145029d00a6241802882bb11fc014415789fa00a20aac5850b8d00b62ca802c829f165c016414b8b3200b20a2c4b90059050625d802c827f0664016413b897a00b2097c5af005904ae0cf802c8253148c01641238a4a00b208ec51d0059026e1c983448047026c011400f88da003a08dc5192199045e2fd8334814b029458840f1ab3a46f205ac065240e00b4032839501f601da032c06501e205a406f81170cea015400f8001017612e49cc947b086a13ec276885d018a389c05a868f10a2213c41c87db20d21824300823703d238b407380472069045e1ce806501e2048a032c065034e1574016859d01b5009614686708013037c0d380f100e2166c345802d00aa0024148802482230cf404c410b860e0c140314041821602fa000c001008101d60008074804f0004013410b80020742043c001010d031600080c4820f00044ab40258002009207fc001294903c6000891681d3000460740e780022de206fc00116d503760008b5e81b700045c940d980022f2a067c00117c903360008ada817f000459b40b980022d2205bc001164102a60008b52814f0004477409980022fda040c00118e101fe0008c4080f70004668406d800232ca033c0011625018e0008bbe80bb0004612405580022eca026c0011609010e0008aa4807b000457a403b80022aca019c001152900be0008aca805711140a5401d870e3c5200cd4570059005628b802c8013145c633819d1e46183414a40018012007c0004009802a00ac00080190012002e1ce80bb0cc6002c68b825700ba016405c806c80130064373885f20d22184000802b0012011c00e8033017e30e401781928067006400481a7175200be33b8e112a8a00da00ec7db21ba000400a802b001230f40ab8bac801717f4868829b01d2002a000c6df003a000402480a9009d000600e80a906721b7c00e80190dce219c3a3886121ba1efc84a82371ee600ac0008365001a073c01d8af304ce2b9200ec01d005e1b7c0278048803b00bc00a802b0032564c2f7909504ea417c63385bf09664ab400e839b00d200cc987806d016e02c48c3891902fe3cd406f906b0e060d5a019c39b0afe081c072817f296e542a00ec019212a4ab400a802b0b7e17bc36f8033003a057402e805900aa381c7c4865f009a01b406f850720d606ec2b6941a806700ac00c9095002a319c2f782752b261b7c48c9185204a3cd41788142805f006436f82350dbe012400a86e710c243740158033013e0114085806504f500560fe80150dbe012401781fd00cd00be05480cc805700bc015855f019900be01580cd002a006436f8063005e012405391088057026401e8f070056511c02184310bde564c1cb844b0036041c2838337011e381c8c38144805700ac04c403d8132006436f803d00fe196406c807b05f24d248d9908b04a60e5c000884900d6157c295840507f2102400293ff045e04cc4d6407b803200f406c86df0cb201fc04c8001019e094c035809f201a38541b483f5080e02040bd822f00f641c45888fa11f4d0366a91827f05025522067c6df009201fe14e801900021b7c32c86e710ce1ec403f9147272a08dc14e82a905e60b0c143828b07720fc43b1900080ff1b7c00c80090dce21ac32c803d072e05b4000836500fe27140bc90472a2e403201ec01901b20e5cad3830f02320a7401e802325c23f24860819b01b902661cb8019019e026408c95a701b60a7401e80231f92345c86080dd9e6a49942ec81f681b7033c04c80d9823206b2067c39700321b7c2f7944701b6029c32f8f6d204a057417889528097012c84980d880ef166c0d3403b9ebe453457c40338032000400486df0abe00bc32f8119021e03745d683071879006601d8009006600642b2807680f7170c3c9822e80f317d405280cf01be0a8c4ce40778076002403d803381ce455407380330d6600ec2fa8077008e03c48c8807881e300cc0738077008e0c3c18986b30db600ec05d839d0cc604bc0364077807601dc073c03306220c3c373886121ba00ec2fa837b04f631ec25c806481bb00245a7904b175900ce06e80ef01ce17d401940ef8bea029406780df052e2672073c0dd0bea1b6c04e8e5301de00ec0048047073a000c2fa80a501e21b9c43587f910c2437405d8663040608e40e18159046e37cc0938633029e0c8c3558b75230652aa06ec5f51ca601c401d80778dbe0114024403b8bea00ec22a903300aa133c27d8896800f001c00186db2b2617d404e80770ad204fc06e80ff038e21f4073956081ff03acac9902501fe14a206ec5f50d0a09e476540778a161b6c2fa81550aa2247c4ce8dfd054614a201dc6df00ee00ec0039593041e366c2fa80dd02220c9c82a8e87025203cc01a4111800e366cac985f50c220444188891900ae3a7a088d593000e366c06e86db0bea027408b80f38ad2) (q (ReplayFast.packedGroup 6 0x19d414689b080371fc43f787db20d20dd472a818d0b42058a00cc0e701b603742ce807102a601540b886c729d5005e1218042802305140b180570182057a003c5ef028a00449178c7b081a08c4003400f80e21c9c07c80150081001e08e8120800b016c00d82530ac2006c000855f000a006427d801d000e157407b8563004624a40108435002e133c05680f500a2003a003c05b0ac615842af8019000a006c013802b0052000428a8021086a14e40938fcb0bd6001c062402b82ae02e2003c6d900361584043855f0032001400e80270052000428a87a71f9638043c188770bd205740b28e53000e0e6c0f885d127ae01a418c8099032601ec9a083ad0d2d00a60ab81a6804f15d43308026803b15840a385610036007400c80010abe00142ae802182ae008200ec0190ac2006c000855f000a14542ae8f2300b6007401485eb00a20312014c1570172069c05e8098803b00642af815d0ac2006c00380050ac60dac07f83d92056385c0c79002803300742b0801b0abe145402d8563000e00a400c8045098a12fc0158ea70bba038c2768093046637e406384070b3600fc05c402b8736096200cc01b0ac2158c043805b0a2a3c8c2af80050aba07cc1f090a523f200648b681b31e7500a62b0801b00b6012200ec5630ac200141b4801c80471ca41c980aa803b00748214021834e044405c401d8ac23af400dd2fd0ac2006c02c855f0a2a016c098805f021d006e29b8326800b006c00286dd00a6145488180c304a1006e002851508ae4b4a002c56100e6157c00281310ac6021c09b86dd00a6145400d95b3003a056c00c8167023d00762af86dd00a6145400e401b8abe145402986dd0036007604281070cc23f1200dc40700d1006608382530cc237b2002c5610aba014c00086dd0a2a157c2b18539010e10d400d803d014e02e40ab800500ce0074408882f00523c8c3bf8919013a17a4300883f0b361f4400c9150803b20e4a3380c50efe183200dc0530036001c000800901bd006e28a8539086a00042ae82490f4e380438b8811105e001c0c9859b0002157c28a8539086a1c5c2ae8563010e064c0ab80290033058401b85d2801306541b78045001100562ce8152801b0034010859d00310036003801d002a027c1cb800d0bde114411a92f3003643bc03c806f0b1e3b52006c125002a426a003c023000e07bc00e8119001a1964013c369004d0036003801d02320034a56819700d61ca404f8087000a01e400181e500de02c4129810706d200ac73a8103070e0412015c40b2c12094c0838038800f01140114005803a00c4024801d072e00bc0758e0725aa178c720803105f2029c01e802d005624240028003000e3de4047906f0162438c0e1828f0211001e00e8031016e0e5c1cf83e50fe2437402680072196049c12d400780f20f7a002c01d072e00bc01880491c8202a417c80b7000a01341b283ab2005001600e802f00620124015802d014e050c13b8047000a001c267402ba1de00aa016c01d072e00bc01880491c8202a405b80c5281612641cf802d009900c6022802f803200740254021802a01b41cb8021018a1b1433b8071008a004c8268499073e033c016c30f07124d1c0a14021803a02fc00a806d005e01c40228013013e0e5c06d804902e63eac19685ed019e1a5434886db09f619d470380a500f2000c0cd80ed1d3500660958018801b00547ac8077072e04f404f8021096600b40df81bd0c86000c141807d0716043409a808723f60034354801b0a6e160c24e849f1e85003604391fb0c66000c06280e1006a027401881310bde25f4041800d20f2129c24f80f4810711bc3754035845a00d408f8427003501f60018015013e1acc35686b11212034400d840d022e111422186270e0100b61cb80ab096603847ac83fb04120e2c8d286b30d5a1ac406891bf0cd5008600a8077072e027c03781bf00421304058802c801b264c00680890c3a4fbc79e402d872e04f4261809b062e06e2010c397003a005404f807700de190c0de8019004205541dd921b20e208bc18b8865023604e40c381148043005403b8397013e01bc0de8643037e02c400a809f00ee039404d89230d620c5c48488650236053409c4019802a006405080c901a6035406b8021029e01144b94019872e02ac00c807d027a015c01686b302460e2c1c7803505d23c2a016c5d7005901f6097816280330e5c055801500ee00640a0814f029613e48284077872e0a8c1c7838d0d62563a00cc057072e04f403b81bd0c86242401a838f0032048c0a586690a8603b203bc73100df080411e4057825204ec0a54047888a115449f4015802a01f2011c01d00910056011839701f61a2c02395590da621a434080152aaa10aca678214802b005403b8001051a005402b82490b36032c04c4057803a012c00a4047872e03ec00e868b002a011c025c59b0171011e1cb80fb0d16011c011804b0b360052025c0c501323ccc0664015872e536c0958015029604f46f7813b1275011e345839701f6069c0738563010e07d42af81572391008e1cb91092b4e01f4152902903361b5c18794cf02a1007600e944705520e5c0f080b316960a74089816d0cb24d54860809723260d9400690011d260b4c10e92291c46012c3c290b501060f3c078401da88e0e5c10d8047004202bc0cb819b016a) (ReplayFast.packedGroup 4 0x1f1c06291330bea000c077820304720564099818d256a0a347bf8671272a03f48c9861e802302ec00f839d00c23ff4009859d028a51ec8208507027e0042005c00d00ba003c005800d00ce037c03f80170146006406286771b7600042f78fd910a216743df8145004a0ac200cc0170146003403380df008608ec15a87c510b2006a00bc00d01d2019c06f801700860cb400d401780fe031433b8dbb000217bc09688650b3a0512005c00d001e007c005801f0002003406f805d002e0064428801b8d2216740104019907243742964017803e0004006801701bd00560068023002a00640368013019e54f424c903b051a45dc06240198032042c011801501fe009c014801b009a275c019401b821603fc014801b015254f4808859d051a00040a2922e80371b1c2ce801b294600ac00e80c480571674780867710ee21e404a90dd0faa432c8c792e68053036404080b70d8e167400e8145018a19dc9908095000206342f7840d02c5009e00a80ff00460064085802701b20204363808b10ee3c04062859d0039009e00a80ff00460bf400c40158046006400a8013019e0e843cb80bf2a7a40441468001204a19d41bf402380ba008c00ac01500e1008e074806300fe167424c903b018a008633a81688033006400680de803b05142fa92990ce2))) (q (ReplayFast.packedGroup 2 0xec1d3917306fe1fc403a87db2999005603885c90026002c1838003001e020403680a90b3a051491792df051a19d475c816b07d20f941238691039621443df95110a6a0ac2009c00300910046005800f00da45cc0094003801e027c005800d002a01941ce801f017603e418380010e62004411b914d2842) (q (ReplayFast.packedGroup 1 0xc00880db0012001c00040118006003c00680130022001c05f40118026000c005800f001a00548a690dd0fe20044003c59d000d005600a800b0476) (ReplayFast.packedGroup 0 0x149000a013c006800f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38188 : (runProg 6 (evenMask 217) (s38188,get4 s38188 0) p38188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h52 h56 h64 h78 h84 h90 h102 h107 h108 h117 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38188 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R (R Z7650 u28 28) u52 52),(R u1 Z4 1)⟩,⟨(R u78 Z787 78),Z4778,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1646,Z5501,Z1646,Z1646⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6821,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z182,Z3927,Z182,Z182⟩,⟨(R Z968 u84 84),(R (R Z5083 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5682,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u117 Z2862 117),(R Z6972 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4274 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5215,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2052 u38 38),(R Z6094 u52 52),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3231,Z7151,Z3231,Z3231⟩⟩,⟨⟨(R u108 Z588 108),Z4494,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1481,(R Z5356 u90 90),Z1481,Z1481⟩,⟨(R u108 Z2288 108),(R Z6702 u52 52),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3430,(R Z7437 u24 24),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3691,(R Z7717 u24 24),(R u65 Z24 65)⟩,⟨(R u1 Z827 1),Z4813,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1675 1),Z5545,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2634 u52 52),(R Z6845 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4022,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1062 117),(R Z5108 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1860,Z5768,Z1860,Z1860⟩,⟨(R u121 Z2949 121),(R Z7042 u24 24),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4319,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5245,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6310 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3261 u125 125),(R Z7205 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z641,Z4584,Z641,Z641⟩,⟨Z1554,(R Z5397 u90 90),Z1554,Z1554⟩,⟨Z2401,Z6734,Z2401,Z2401⟩,⟨Z3498,Z7467,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3784,(R Z7760 u28 28),(R u1 Z40 1)⟩,⟨Z878,Z4844,Z878,Z878⟩,⟨Z1741,Z5586,Z1741,Z1741⟩,⟨Z2658,(R Z6881 u52 52),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z306 7),(R Z4162 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1113,(R Z5137 u84 84),Z1113,Z1113⟩,⟨(R u102 Z1954 102),Z5827,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z3020 57),Z7079,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z515 u43 43),Z4382,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1376,Z5290,Z1376,Z1376⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6394 u52 52),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3327,(R Z7254 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4666,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1585,Z5431,Z1585,Z1585⟩,⟨Z2441,Z6757,Z2441,Z2441⟩,⟨Z3530,(R Z7524 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨Z919,(R Z5060 u84 84),Z919,Z919⟩,⟨Z1788,Z5632,Z1788,Z1788⟩,⟨(R (R Z2718 u84 84) u120 120),Z6900,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4215,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R Z5182 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),Z5970,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7119 u24 24),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z557,Z4439,Z557,Z557⟩,⟨Z1439,(R Z5326 u90 90),Z1439,Z1439⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6530 u24 24),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3376,Z7314,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z740 71),(R Z4754 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1605,Z5467,Z1605,Z1605⟩,⟨(R u108 Z2498 108),Z6787,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3596,(R Z7588 u28 28),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R (R Z7692 u24 24) u28 28),(R u1 Z12 1)⟩,⟨(R u78 Z796 78),(R Z4785 u90 90),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1652,Z5511,Z1652,Z1652⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6829 u24 24) u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z190 u84 84),(R Z3980 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R Z5090 u84 84),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨Z1847,Z5688,Z1847,Z1847⟩,⟨(R u117 Z2866 117),(R Z6985 u24 24),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z386,(R Z4286 u90 90),Z386,Z386⟩,⟨(R u57 Z1244 57),Z5223,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u102 Z2069 102),Z6138,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7156 u52 52),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z592 108),Z4509,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R Z1495 u125 125),(R Z5362 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2306,Z6716,Z2306,Z2306⟩,⟨Z3441,(R Z7445 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3754,(R Z7736 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),Z4819,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),Z5559,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2643,Z6851,Z2643,Z2643⟩⟩,⟨⟨(R Z270 u38 38),Z4042,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1076,(R Z5115 u84 84),Z1076,Z1076⟩,⟨(R u108 Z1864 108),Z5774,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u121 Z2955 121),Z7048,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z456,Z4332,Z456,Z456⟩,⟨Z1355,Z5252,Z1355,Z1355⟩,⟨(R u46 Z2141 46),Z6330,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 Z3294 126),Z7218,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u78 Z680 78),Z4627,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1558,(R Z5403 u90 90),Z1558,Z1558⟩,⟨(R Z2426 u43 43),Z6739,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3505,(R Z7477 u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,Z7769,(R u1 Z44 1)⟩,⟨Z882,Z4878,Z882,Z882⟩,⟨(R u102 Z1749 102),Z5596,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2662,Z6887,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z318 71),(R Z4172 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1124 u118 118),(R Z5152 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5838,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z3033 57),Z7088,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z522,Z4391,Z522,Z522⟩,⟨Z1384,Z5296,Z1384,Z1384⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6422,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3337,Z7264,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z710 7),Z4675,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1590,Z5437,Z1590,Z1590⟩,⟨Z2454,(R Z6769 u28 28),Z2454,Z2454⟩,⟨Z3564,Z7541,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,(R Z5066 u84 84),Z928,Z928⟩,⟨Z1792,Z5638,Z1792,Z1792⟩,⟨(R u117 Z2764 117),(R Z6915 u52 52),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z335 7),Z4231,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R Z5196 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2010 71),Z5994,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u108 Z3105 108),(R Z7123 u24 24),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z575,Z4451,Z575,Z575⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5335 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6550 u28 28),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3384,(R Z7359 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z748 71),(R Z4760 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5481,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z6796 u28 28),Z2507,Z2507⟩,⟨Z3610,(R Z7592 u28 28),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3653,(R Z7698 u24 24),(R u1 Z16 1)⟩,⟨(R u78 Z800 78),(R Z4791 u90 90),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1656,Z5522,Z1656,Z1656⟩,⟨Z2602,(R Z6833 u24 24),Z2602,Z2602⟩⟩,⟨⟨Z194,Z3993,Z194,Z194⟩,⟨(R Z1046 u53 53),(R Z5096 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1851,Z5696,Z1851,Z1851⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R Z6998 u28 28),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4295 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z5230,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2089 57),(R Z6190 u24 24),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3247,(R Z7165 u52 52),Z3247,Z3247⟩⟩,⟨⟨(R Z621 u14 14),Z4560,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1499 u125 125),(R Z5377 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2339,Z6723,Z2339,Z2339⟩,⟨Z3447,(R (R Z7451 u28 28) u52 52),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R Z7745 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),Z4825,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),Z5566,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,Z6864,Z2647,Z2647⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R Z4130 u84 84),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5121 u84 84),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u102 Z1899 102),Z5782,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2962 121),Z7062,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4344,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1363 u28 28),Z5270,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2164 108),Z6350,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3315 u120 120),(R Z7239 u24 24),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u78 Z686 78),Z4642,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1575,(R Z5411 u90 90),Z1575,Z1575⟩,⟨Z2430,Z6743,Z2430,Z2430⟩,⟨Z3512,(R Z7491 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,Z7798,(R u65 Z65 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4887,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1755 102),Z5611,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2694,(R Z6891 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z322 71),(R Z4185 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R Z5166 u84 84),Z1129,Z1129⟩,⟨Z1977,Z5852,Z1977,Z1977⟩,⟨(R u121 Z3048 121),(R Z7096 u24 24),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z531,Z4399,Z531,Z531⟩,⟨Z1389,Z5305,Z1389,Z1389⟩,⟨(R u107 Z2230 107),(R Z6450 u24 24),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3352,(R Z7270 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),Z4702,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1595,Z5446,Z1595,Z1595⟩,⟨(R u46 Z2469 46),Z6774,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3570,(R Z7559 u52 52),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z941,(R (R Z5073 u84 84) u90 90),Z941,Z941⟩,⟨(R u107 Z1799 107),Z5652,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6936 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4255 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R Z5202 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2018 71),Z6010,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u108 Z3116 108),(R Z7131 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z579 108),Z4467,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1461,(R Z5344 u90 90),Z1461,Z1461⟩,⟨(R u108 Z2279 108),(R Z6594 u52 52),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3390,(R Z7401 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z758,(R Z4767 u84 84),Z758,Z758⟩,⟨Z1637,Z5487,Z1637,Z1637⟩,⟨(R u121 Z2541 121),(R Z6808 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,Z7605,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,(R Z7709 u24 24),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R Z4797 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5530,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2612 u118 118),(R Z6840 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3999,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,(R Z5102 u84 84),Z1054,Z1054⟩,⟨(R u108 Z1855 108),Z5762,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z2941 57),Z7015,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4310 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u90 90),Z5237,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2117 121),Z6206,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3257,(R Z7191 u24 24),Z3257,Z3257⟩⟩,⟨⟨(R u78 Z629 78),Z4570,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u126 Z1541 126),(R Z5391 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6729 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3471,Z7461,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R (R Z7752 u28 28) u52 52),(R u1 Z36 1)⟩,⟨Z873,Z4839,Z873,Z873⟩,⟨(R Z1734 u38 38),Z5572,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2652,Z6869,Z2652,Z2652⟩⟩,⟨⟨(R u102 Z292 102),(R Z4142 u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1104,(R Z5130 u84 84),Z1104,Z1104⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5821,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7072 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z490 u90 90),Z4364,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1370,Z5276,Z1370,Z1370⟩,⟨(R Z2187 u110 110),Z6370,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3321,(R Z7245 u24 24),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z695 78),Z4650,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1581,Z5423,Z1581,Z1581⟩,⟨Z2437,Z6749,Z2437,Z2437⟩,⟨Z3522,(R Z7515 u24 24),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3832,(R Z7810 u52 52),(R u65 Z69 65)⟩,⟨(R Z915 u90 90),Z4903,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1762,Z5625,Z1762,Z1762⟩,⟨(R (R Z2714 u84 84) u120 120),Z6895,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4203,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R Z5173 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),Z5868,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7102,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z546,Z4415,Z546,Z546⟩,⟨Z1393,(R Z5319 u90 90),Z1393,Z1393⟩,⟨(R u107 Z2235 107),(R Z6506 u24 24),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3359,Z7278,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z725 7),Z4730,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1601,Z5452,Z1601,Z1601⟩,⟨(R u108 Z2487 108),(R Z6782 u24 24),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3589,(R Z7582 u24 24),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z162,Z3883,Z162,Z162⟩,⟨Z961,(R (R Z5078 u84 84) u90 90),Z961,Z961⟩,⟨Z1819,Z5670,Z1819,Z1819⟩,⟨(R u56 Z2831 56),Z6954,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4263 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5208,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2023 71),Z6030,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3203 126),(R Z7143 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z583,Z4484,Z583,Z583⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5350 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2283 108),Z6634,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3424,(R Z7421 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R Z780 u14 14),Z4772,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1641,Z5493,Z1641,Z1641⟩,⟨(R u121 Z2548 121),Z6813,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3619,(R Z7616 u52 52),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R (R Z7688 u24 24) u28 28),(R u1 Z5 1)⟩,⟨(R u78 Z788 78),Z4782,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1649,Z5502,Z1649,Z1649⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6822,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z185,Z3947,Z185,Z185⟩,⟨Z969,(R (R Z5086 u84 84) u90 90),Z969,Z969⟩,⟨(R (R Z1844 u44 44) u52 52),Z5685,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u117 Z2863 117),(R (R Z6982 u24 24) u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4275 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,Z5216,Z1235,Z1235⟩,⟨(R u102 Z2057 102),Z6118,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7152,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z589,Z4495,Z589,Z589⟩,⟨Z1484,(R Z5357 u90 90),Z1484,Z1484⟩,⟨(R u108 Z2294 108),(R Z6710 u52 52),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3433,(R Z7439 u24 24),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3696,(R (R Z7725 u24 24) u52 52),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z4814,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z5546,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2635 u52 52),(R (R Z6846 u28 28) u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z247,Z4026,Z247,Z247⟩,⟨(R u117 Z1064 117),(R Z5109 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u108 Z1861 108),Z5769,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u121 Z2951 121),(R Z7043 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4322,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5248,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z6314,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3263 u125 125),Z7210,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z644,Z4586,Z644,Z644⟩,⟨Z1555,(R Z5398 u90 90),Z1555,Z1555⟩,⟨Z2404,Z6735,Z2404,Z2404⟩,⟨Z3500,Z7469,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3787,(R (R Z7761 u28 28) u52 52),(R u1 Z41 1)⟩,⟨Z879,Z4847,Z879,Z879⟩,⟨(R u102 Z1743 102),Z5588,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2659,Z6884,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z314 7),(R Z4164 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,(R Z5149 u84 84),Z1114,Z1114⟩,⟨(R u102 Z1957 102),Z5830,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3022 57),(R Z7080 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z517 u43 43),Z4383,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1378,Z5291,Z1378,Z1378⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6406 u24 24),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3328,(R (R Z7255 u28 28) u52 52),Z3328,Z3328⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4667,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1586,Z5433,Z1586,Z1586⟩,⟨(R u107 Z2444 107),Z6759,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3531,(R Z7526 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z922,(R Z5061 u84 84),Z922,Z922⟩,⟨(R Z1789 u43 43),Z5633,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u117 Z2757 117),(R Z6906 u24 24),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4223,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R Z5185 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),Z5978,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7120 u24 24),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4442,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5328 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6534 u28 28),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3378,(R Z7322 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z742 71),(R Z4755 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,Z5468,Z1606,Z1606⟩,⟨(R u108 Z2499 108),Z6788,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3606,(R Z7589 u28 28),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3647,(R (R Z7694 u24 24) u28 28),(R u1 Z13 1)⟩,⟨(R u78 Z797 78),(R Z4786 u90 90),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1653,Z5514,Z1653,Z1653⟩,⟨Z2589,(R Z6830 u24 24),Z2589,Z2589⟩⟩,⟨⟨(R Z191 u84 84),(R Z3986 u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R Z5092 u84 84),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨Z1848,Z5691,Z1848,Z1848⟩,⟨Z2868,(R (R Z6990 u24 24) u52 52),Z2868,Z2868⟩⟩,⟨⟨Z387,(R Z4288 u90 90),Z387,Z387⟩,⟨(R u57 Z1245 57),Z5225,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u102 Z2071 102),Z6142,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3244,Z7157,Z3244,Z3244⟩⟩,⟨⟨Z593,Z4510,Z593,Z593⟩,⟨(R Z1496 u125 125),(R Z5374 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2310,Z6719,Z2310,Z2310⟩,⟨Z3443,(R Z7446 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R (R Z7739 u28 28) u52 52),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z4820,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z5560,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2644,Z6860,Z2644,Z2644⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4044,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1082,(R Z5117 u84 84),Z1082,Z1082⟩,⟨Z1867,Z5777,Z1867,Z1867⟩,⟨(R u121 Z2956 121),Z7050,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4339,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1358,Z5256,Z1358,Z1358⟩,⟨Z2145,Z6338,Z2145,Z2145⟩,⟨(R u126 Z3302 126),Z7222,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z681 78),Z4630,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1560,(R Z5406 u90 90),Z1560,Z1560⟩,⟨(R Z2427 u43 43),Z6740,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3506,(R Z7481 u52 52),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,Z7773,(R u65 Z62 65)⟩,⟨Z887,Z4881,Z887,Z887⟩,⟨(R u102 Z1750 102),Z5597,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2663,Z6888,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z319 71),(R Z4182 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1126 u118 118),(R Z5155 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z5841,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u121 Z3045 121),Z7090,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u107 Z523 107),Z4392,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1385,Z5297,Z1385,Z1385⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6430,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3339,Z7265,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z713 7),Z4687,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1591,Z5441,Z1591,Z1591⟩,⟨(R u46 Z2456 46),Z6771,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3566,Z7547,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3864,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,(R Z5068 u84 84),Z935,Z935⟩,⟨(R u107 Z1793 107),Z5641,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6920,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4235,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R Z5198 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2012 71),Z5998,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u108 Z3107 108),(R (R Z7126 u24 24) u52 52),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 Z576 108),Z4462,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1445 u84 84),(R Z5338 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6558 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3385,Z7370,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z749 71),(R Z4761 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1633,Z5482,Z1633,Z1633⟩,⟨(R u57 Z2509 57),Z6801,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,(R Z7594 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3656,(R (R Z7703 u24 24) u52 52),(R u1 Z17 1)⟩,⟨Z804,(R Z4792 u90 90),Z804,Z804⟩,⟨Z1657,Z5524,Z1657,Z1657⟩,⟨(R Z2607 u118 118),(R Z6834 u24 24),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3994,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1049 u53 53),(R Z5097 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u108 Z1852 108),Z5697,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R Z6999 u28 28) u52 52),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4306 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),Z5233,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2093 57),(R Z6194 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3254,Z7166,Z3254,Z3254⟩⟩,⟨⟨Z625,Z4562,Z625,Z625⟩,⟨(R u126 Z1530 126),(R Z5380 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6724,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3449,(R Z7452 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R (R Z7746 u28 28) u52 52),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),Z4826,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1706,Z5567,Z1706,Z1706⟩,⟨Z2648,Z6866,Z2648,Z2648⟩⟩,⟨⟨(R u102 Z289 102),(R Z4135 u84 84),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5125 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5788,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u121 Z2963 121),Z7063,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z477 78),Z4347,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1364 u28 28),Z5271,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2166 108),(R Z6358 u24 24),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3317,(R Z7240 u24 24),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z689 78),Z4643,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1578,(R Z5417 u90 90),Z1578,Z1578⟩,⟨Z2431,Z6745,Z2431,Z2431⟩,⟨Z3515,(R Z7499 u52 52),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,Z7800,(R u65 Z66 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4889,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1756 102),Z5612,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2695,Z6892,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z324 71),(R Z4191 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R Z5170 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),Z5855,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3055 121),(R Z7097 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4402,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1390,Z5312,Z1390,Z1390⟩,⟨(R u107 Z2232 107),(R (R Z6494 u24 24) u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3353,Z7273,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),Z4703,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1597,Z5447,Z1597,Z1597⟩,⟨(R (R Z2479 u44 44) u64 64),Z6776,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3572,(R Z7568 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨Z943,(R (R Z5074 u84 84) u90 90),Z943,Z943⟩,⟨(R u107 Z1805 107),Z5664,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6947,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4258 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1210,(R Z5203 u90 90),Z1210,Z1210⟩,⟨(R u71 Z2019 71),Z6018,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u108 Z3117 108),(R Z7132 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z580,Z4474,Z580,Z580⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5345 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2280 108),Z6602,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3413,(R Z7409 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z776,(R Z4768 u90 90),Z776,Z776⟩,⟨Z1638,Z5488,Z1638,Z1638⟩,⟨(R u121 Z2542 121),Z6809,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3616,Z7607,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R Z7713 u24 24),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R Z4798 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),Z5531,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R Z6841 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4002,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1056 117),(R Z5103 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1857,Z5763,Z1857,Z1857⟩,⟨(R u57 Z2946 57),Z7017,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4311 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1296,Z5239,Z1296,Z1296⟩,⟨(R u121 Z2119 121),(R Z6226 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3258 u125 125),(R Z7192 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u78 Z631 78),Z4571,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5392 u90 90),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6731,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3472,Z7463,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,(R Z7754 u28 28),(R u1 Z37 1)⟩,⟨Z875,Z4841,Z875,Z875⟩,⟨(R Z1735 u38 38),Z5575,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2655,Z6875,Z2655,Z2655⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z4144 u84 84),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1105,(R Z5131 u84 84),Z1105,Z1105⟩,⟨(R u117 Z1911 117),Z5822,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7074,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z493,Z4370,Z493,Z493⟩,⟨Z1372,Z5285,Z1372,Z1372⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6374,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3322,(R Z7249 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4652,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1582,Z5424,Z1582,Z1582⟩,⟨(R u107 Z2438 107),(R Z6753 u24 24),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3524,(R Z7516 u24 24),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,(R Z7825 u52 52),(R u65 Z70 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5057 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1768,Z5626,Z1768,Z1768⟩,⟨(R (R Z2715 u84 84) u120 120),Z6896,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4206,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R Z5176 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),Z5954,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),Z7104,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z547,Z4419,Z547,Z547⟩,⟨Z1426,(R Z5320 u90 90),Z1426,Z1426⟩,⟨(R u107 Z2241 107),(R Z6510 u24 24),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3372,Z7284,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z733 71),Z4731,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1602,Z5453,Z1602,Z1602⟩,⟨Z2488,(R Z6783 u28 28),Z2488,Z2488⟩,⟨Z3591,(R Z7583 u24 24),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z163,Z3886,Z163,Z163⟩,⟨(R Z964 u84 84),(R (R Z5080 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1822,Z5671,Z1822,Z1822⟩,⟨(R u56 Z2833 56),(R Z6961 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4264 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5210,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2030,Z6050,Z2030,Z2030⟩,⟨(R u126 Z3206 126),Z7145,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u108 Z585 108),Z4486,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1473 u61 61),(R Z5351 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u108 Z2285 108),(R Z6646 u52 52),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3425,(R (R Z7434 u24 24) u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z782 u14 14),Z4774,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1642,Z5494,Z1642,Z1642⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6816 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3620,Z7624,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R (R Z7689 u24 24) u28 28),(R u1 Z6 1)⟩,⟨Z790,Z4783,Z790,Z790⟩,⟨Z1650,Z5508,Z1650,Z1650⟩,⟨(R (R Z2584 u52 52) u58 58),Z6824,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R Z188 u84 84),Z3955,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z973,(R (R Z5087 u84 84) u90 90),Z973,Z973⟩,⟨Z1845,Z5686,Z1845,Z1845⟩,⟨(R u117 Z2864 117),(R Z6983 u24 24),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4283 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),Z5220,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u102 Z2058 102),(R Z6126 u24 24),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7153,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z590 108),Z4506,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1485,(R Z5358 u90 90),Z1485,Z1485⟩,⟨Z2295,Z6713,Z2295,Z2295⟩,⟨Z3434,(R (R Z7442 u24 24) u52 52),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3708,(R (R Z7732 u24 24) u52 52),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z4816,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z5549,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2640,(R Z6847 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R Z268 u14 14),Z4028,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u117 Z1067 117),(R Z5113 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u108 Z1862 108),Z5772,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2952 121),Z7045,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z436,Z4330,Z436,Z436⟩,⟨Z1341,Z5250,Z1341,Z1341⟩,⟨(R u121 Z2128 121),Z6318,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3291 126),(R Z7213 u52 52),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z651,Z4587,Z651,Z651⟩,⟨Z1556,(R Z5401 u90 90),Z1556,Z1556⟩,⟨Z2411,(R Z6737 u24 24),Z2411,Z2411⟩,⟨Z3501,(R Z7472 u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,(R (R Z7766 u28 28) u52 52),(R u1 Z42 1)⟩,⟨Z880,Z4848,Z880,Z880⟩,⟨(R u102 Z1744 102),Z5590,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2660,Z6885,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z316 7),(R Z4168 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1116,(R Z5150 u84 84),Z1116,Z1116⟩,⟨(R u102 Z1963 102),Z5831,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z3029 57),Z7081,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z518 u43 43),Z4384,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1379,Z5292,Z1379,Z1379⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6410 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3333,(R Z7256 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z705,Z4668,Z705,Z705⟩,⟨Z1588,Z5435,Z1588,Z1588⟩,⟨(R u107 Z2446 107),(R Z6762 u52 52),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3534,(R (R Z7529 u28 28) u52 52),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z924,(R Z5063 u84 84),Z924,Z924⟩,⟨(R Z1790 u43 43),Z5636,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u117 Z2758 117),Z6910,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z333 71),Z4226,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),(R Z5193 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),(R Z5986 u24 24),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7121 u24 24),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4447,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5330 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6538 u28 28),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3380,Z7337,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z745 71),(R Z4756 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5471,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2500,(R Z6791 u52 52),Z2500,Z2500⟩,⟨Z3608,(R Z7590 u28 28),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,(R (R (R Z7695 u24 24) u28 28) u52 52),(R u1 Z14 1)⟩,⟨(R u78 Z798 78),(R Z4787 u90 90),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1654,Z5515,Z1654,Z1654⟩,⟨Z2590,(R Z6831 u24 24),Z2590,Z2590⟩⟩,⟨⟨(R Z192 u84 84),(R Z3988 u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1023,(R Z5094 u84 84),Z1023,Z1023⟩,⟨(R u108 Z1849 108),Z5692,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2876 u120 120),(R Z6994 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4291 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z5227,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2081 u120 120),(R Z6162 u52 52),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3245,Z7160,Z3245,Z3245⟩⟩,⟨⟨Z599,Z4511,Z599,Z599⟩,⟨(R Z1497 u125 125),(R Z5375 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2334,(R Z6720 u24 24),Z2334,Z2334⟩,⟨Z3445,(R Z7448 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3757,(R Z7741 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),Z4821,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),Z5564,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,(R Z6861 u52 52),Z2645,Z2645⟩⟩,⟨⟨(R u102 Z286 102),Z4046,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5119 u84 84),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R (R Z1894 u38 38) u53 53),Z5778,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2957 121),(R Z7051 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4340,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1359,Z5257,Z1359,Z1359⟩,⟨(R u46 Z2154 46),(R Z6342 u52 52),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3303 126),Z7231,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z683 78),Z4631,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1566,(R Z5407 u90 90),Z1566,Z1566⟩,⟨(R u107 Z2428 107),Z6741,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3509,Z7482,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,Z7777,(R u65 Z63 65)⟩,⟨Z897,Z4882,Z897,Z897⟩,⟨(R u102 Z1751 102),Z5609,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2664,Z6889,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z320 71),(R Z4183 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1127 u118 118),(R Z5156 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5842,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u121 Z3046 121),Z7092,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u107 Z526 107),Z4394,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1386,Z5301,Z1386,Z1386⟩,⟨(R u107 Z2226 107),Z6438,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3341,Z7267,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),Z4688,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1592,Z5442,Z1592,Z1592⟩,⟨(R u46 Z2458 46),Z6772,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3568,(R Z7550 u52 52),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z938,(R Z5071 u84 84),Z938,Z938⟩,⟨Z1794,Z5642,Z1794,Z1794⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6926,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4247,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z5200 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2013 71),Z6002,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u108 Z3114 108),(R Z7128 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z577,Z4463,Z577,Z577⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5340 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R (R Z6562 u28 28) u52 52),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3386,Z7378,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z751 71),(R Z4762 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1634,Z5483,Z1634,Z1634⟩,⟨(R u121 Z2535 121),(R Z6804 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,(R (R Z7595 u28 28) u52 52),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3658,(R Z7705 u24 24),(R u1 Z18 1)⟩,⟨Z809,(R Z4793 u90 90),Z809,Z809⟩,⟨Z1658,Z5525,Z1658,Z1658⟩,⟨(R Z2608 u118 118),(R (R Z6837 u24 24) u52 52),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3995,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,(R Z5100 u84 84),Z1051,Z1051⟩,⟨(R u108 Z1853 108),Z5700,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),Z7003,(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4307 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),Z5234,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6198,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3255,(R Z7170 u52 52),Z3255,Z3255⟩⟩,⟨⟨(R u78 Z626 78),Z4564,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u126 Z1535 126),(R Z5381 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6726,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3469,Z7454,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R Z7749 u28 28),(R u65 Z34 65)⟩,⟨Z859,Z4828,Z859,Z859⟩,⟨Z1712,Z5570,Z1712,Z1712⟩,⟨Z2649,(R Z6867 u52 52),Z2649,Z2649⟩⟩,⟨⟨(R u78 Z290 78),(R Z4138 u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5126 u84 84),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u102 Z1902 102),Z5817,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7065,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u78 Z479 78),Z4362,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1368,Z5272,Z1368,Z1368⟩,⟨Z2171,(R Z6362 u28 28),Z2171,Z2171⟩,⟨Z3318,(R Z7241 u24 24),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z690 78),Z4644,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1579,Z5419,Z1579,Z1579⟩,⟨(R u107 Z2433 107),(R Z6746 u52 52),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3517,Z7506,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R Z7801 u52 52),(R u65 Z67 65)⟩,⟨(R Z913 u84 84),Z4892,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1757 102),Z5615,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2700,Z6893,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z325 71),Z4195,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R Z5171 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1984 7),Z5856,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7098,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4403,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1391,(R Z5315 u90 90),Z1391,Z1391⟩,⟨(R u107 Z2233 107),(R Z6498 u24 24),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3355,Z7275,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z722 7),Z4704,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1598,Z5448,Z1598,Z1598⟩,⟨(R u108 Z2485 108),Z6779,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3575,(R (R Z7578 u24 24) u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z158,Z3881,Z158,Z158⟩,⟨Z954,(R (R Z5075 u84 84) u90 90),Z954,Z954⟩,⟨Z1814,Z5665,Z1814,Z1814⟩,⟨Z2825,(R Z6949 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),(R Z4259 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1222,(R Z5206 u90 90),Z1222,Z1222⟩,⟨(R u71 Z2021 71),(R Z6022 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3119,(R (R Z7135 u28 28) u52 52),Z3119,Z3119⟩⟩,⟨⟨(R u108 Z581 108),Z4481,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5346 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2281 108),Z6610,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3415,(R Z7412 u24 24),Z3415,Z3415⟩⟩,⟨⟨Z777,Z4769,Z777,Z777⟩,⟨Z1639,Z5489,Z1639,Z1639⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6810,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3617,Z7609,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R Z7715 u24 24),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z4801,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),Z5543,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R Z6842 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4010,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1058 117),(R Z5105 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u108 Z1858 108),Z5766,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u57 Z2947 57),(R Z7029 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4315,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5240,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6230,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3259 u125 125),Z7197,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u78 Z632 78),Z4582,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5395 u90 90),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6732,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3475,Z7465,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R Z7756 u28 28),(R u1 Z38 1)⟩,⟨Z876,Z4842,Z876,Z876⟩,⟨(R Z1738 u38 38),Z5576,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2656,(R Z6876 u52 52),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z304 7),(R Z4150 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1107,(R Z5132 u84 84),Z1107,Z1107⟩,⟨(R u117 Z1914 117),Z5823,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3018,Z7075,Z3018,Z3018⟩⟩,⟨⟨Z499,Z4371,Z499,Z499⟩,⟨Z1373,Z5286,Z1373,Z1373⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6382,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3323,(R Z7250 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4654,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1583,Z5425,Z1583,Z1583⟩,⟨(R u107 Z2439 107),(R Z6754 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3527,(R Z7517 u24 24),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,Z7834,(R u65 Z71 65)⟩,⟨Z917,(R Z5058 u84 84),Z917,Z917⟩,⟨Z1771,Z5630,Z1771,Z1771⟩,⟨(R Z2716 u84 84),Z6898,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z329 71),Z4208,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R Z5177 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),Z5958,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7105 u52 52),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z548,Z4422,Z548,Z548⟩,⟨Z1427,(R Z5321 u90 90),Z1427,Z1427⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6514 u24 24),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3373,(R Z7285 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z736 71),(R Z4751 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1603,Z5465,Z1603,Z1603⟩,⟨Z2489,Z6785,Z2489,Z2489⟩,⟨Z3593,(R (R Z7586 u24 24) u52 52),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z164,Z3895,Z164,Z164⟩,⟨(R Z966 u84 84),(R (R Z5081 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1825,Z5680,Z1825,Z1825⟩,⟨(R u56 Z2834 56),Z6964,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4266 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1232 u120 120),Z5212,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u56 Z2047 56),(R Z6058 u24 24),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),Z7147,(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨Z586,Z4490,Z586,Z586⟩,⟨Z1475,(R Z5353 u90 90),Z1475,Z1475⟩,⟨(R u108 Z2286 108),(R Z6666 u52 52),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3427,(R Z7435 u24 24),Z3427,Z3427⟩⟩,⟨⟨Z783,Z4776,Z783,Z783⟩,⟨Z1643,Z5497,Z1643,Z1643⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6818 u24 24),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3632,(R Z7625 u52 52),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R (R Z7690 u24 24) u28 28),(R u1 Z7 1)⟩,⟨(R u78 Z795 78),(R Z4784 u90 90),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1651,Z5509,Z1651,Z1651⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6827 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z189,(R Z3978 u84 84),Z189,Z189⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R Z5089 u84 84),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨(R u108 Z1846 108),Z5687,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u117 Z2865 117),(R Z6984 u24 24),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4284 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),Z5221,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u102 Z2067 102),(R Z6130 u28 28),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7155,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z591 108),Z4508,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1487,(R Z5361 u90 90),Z1487,Z1487⟩,⟨(R u46 Z2299 46),Z6715,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3437,(R Z7444 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3752,(R Z7734 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),Z4818,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z5550,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2642,Z6849,Z2642,Z2642⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4030,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1070,(R Z5114 u84 84),Z1070,Z1070⟩,⟨Z1863,Z5773,Z1863,Z1863⟩,⟨(R u121 Z2953 121),Z7046,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z440,Z4331,Z440,Z440⟩,⟨Z1352,Z5251,Z1352,Z1352⟩,⟨Z2136,Z6322,Z2136,Z2136⟩,⟨(R u126 Z3293 126),(R Z7217 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u78 Z679 78),Z4624,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1557,(R Z5402 u90 90),Z1557,Z1557⟩,⟨(R Z2423 u43 43),(R Z6738 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3503,Z7473,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3818,(R (R Z7768 u28 28) u52 52),(R u1 Z43 1)⟩,⟨Z881,Z4866,Z881,Z881⟩,⟨Z1746,Z5592,Z1746,Z1746⟩,⟨Z2661,Z6886,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z317 7),(R Z4171 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1119,(R Z5151 u84 84),Z1119,Z1119⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z5837,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u57 Z3031 57),(R Z7084 u24 24),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4390,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1381,Z5293,Z1381,Z1381⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6418,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3335,Z7258,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z707 7),Z4670,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1589,Z5436,Z1589,Z1589⟩,⟨Z2451,Z6764,Z2451,Z2451⟩,⟨Z3563,Z7532,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,(R Z5065 u84 84),Z926,Z926⟩,⟨(R Z1791 u43 43),Z5637,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u117 Z2761 117),Z6912,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z334,Z4230,Z334,Z334⟩,⟨(R u71 Z1167 71),(R Z5195 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2007 71),(R Z5990 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7122 u24 24),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z574,Z4450,Z574,Z574⟩,⟨(R Z1443 u90 90),(R Z5333 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6542 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3382,(R Z7357 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z746 71),(R Z4758 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5472,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u110 110),(R Z6795 u24 24),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3609,(R Z7591 u28 28),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R (R Z7696 u24 24) u28 28),(R u1 Z15 1)⟩,⟨(R u78 Z799 78),(R Z4789 u90 90),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1655,Z5519,Z1655,Z1655⟩,⟨Z2596,(R Z6832 u24 24),Z2596,Z2596⟩⟩,⟨⟨(R Z193 u84 84),Z3990,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1044,(R Z5095 u84 84),Z1044,Z1044⟩,⟨Z1850,Z5693,Z1850,Z1850⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z6996 u28 28),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4294 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),Z5228,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,Z6174,Z2083,Z2083⟩,⟨Z3246,Z7164,Z3246,Z3246⟩⟩,⟨⟨(R Z620 u14 14),Z4558,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1498 u125 125),(R Z5376 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2336,(R Z6721 u28 28),Z2336,Z2336⟩,⟨Z3446,(R Z7450 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R Z7743 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),Z4824,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),Z5565,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2646,Z6862,Z2646,Z2646⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4126 u84 84) u90 90),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1099 u24 24) u54 54),(R Z5120 u84 84),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨(R Z1897 u53 53),Z5781,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2961 121),(R Z7058 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z470,Z4342,Z470,Z470⟩,⟨Z1361,Z5269,Z1361,Z1361⟩,⟨(R (R Z2160 u44 44) u58 58),Z6346,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3306 126),(R (R Z7238 u24 24) u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z684 78),Z4632,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1574,(R Z5410 u90 90),Z1574,Z1574⟩,⟨Z2429,Z6742,Z2429,Z2429⟩,⟨Z3510,(R Z7486 u52 52),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R Z7780 u52 52),(R u65 Z64 65)⟩,⟨Z909,Z4884,Z909,Z909⟩,⟨Z1754,Z5610,Z1754,Z1754⟩,⟨Z2665,(R Z6890 u24 24),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),(R Z4184 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1128 u118 118),(R Z5165 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z5845,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7093 u52 52),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u107 Z529 107),Z4396,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1388,Z5302,Z1388,Z1388⟩,⟨(R u107 Z2228 107),(R Z6442 u52 52),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3351,Z7269,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),Z4691,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1594,Z5444,Z1594,Z1594⟩,⟨Z2463,Z6773,Z2463,Z2463⟩,⟨Z3569,Z7558,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z940,(R Z5072 u84 84),Z940,Z940⟩,⟨(R u107 Z1796 107),Z5645,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6935 u24 24),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4248,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R Z5201 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),Z6006,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3115,(R Z7130 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z578,Z4466,Z578,Z578⟩,⟨Z1447,(R Z5342 u90 90),Z1447,Z1447⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6566 u28 28),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3388,(R Z7400 u24 24),Z3388,Z3388⟩⟩,⟨⟨Z754,(R Z4766 u84 84),Z754,Z754⟩,⟨Z1635,Z5486,Z1635,Z1635⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6807 u24 24),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3614,(R Z7596 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R Z7707 u24 24),(R u65 Z19 65)⟩,⟨Z811,(R Z4794 u90 90),Z811,Z811⟩,⟨Z1659,Z5526,Z1659,Z1659⟩,⟨(R Z2611 u118 118),(R Z6839 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3998,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1053 117),(R Z5101 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1854,Z5707,Z1854,Z1854⟩,⟨(R u57 Z2939 57),Z7011,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4308 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),Z5235,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),Z6202,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3256,Z7181,Z3256,Z3256⟩⟩,⟨⟨(R u78 Z628 78),Z4567,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5390 u90 90),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6728,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3470,Z7456,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z35,Z3775,(R Z7751 u28 28),Z35⟩,⟨Z864,Z4836,Z864,Z864⟩,⟨Z1726,Z5571,Z1726,Z1726⟩,⟨Z2651,Z6868,Z2651,Z2651⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4139 u84 84),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1103,(R Z5128 u84 84),Z1103,Z1103⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5818,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7071 u24 24),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z484 78),Z4363,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1369,Z5275,Z1369,Z1369⟩,⟨(R u108 Z2177 108),Z6366,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3319,(R Z7243 u24 24),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z692 78),Z4647,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1580,Z5421,Z1580,Z1580⟩,⟨Z2435,Z6747,Z2435,Z2435⟩,⟨Z3519,(R (R Z7512 u24 24) u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,Z7809,(R u65 Z68 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4896,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1758,Z5616,Z1758,Z1758⟩,⟨(R Z2713 u120 120),Z6894,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4199,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R Z5172 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1986 7),Z5862,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3057 121),Z7100,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z540,Z4414,Z540,Z540⟩,⟨Z1392,(R Z5317 u90 90),Z1392,Z1392⟩,⟨(R u107 Z2234 107),(R Z6502 u24 24),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3357,(R Z7276 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),Z4707,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1600,Z5449,Z1600,Z1600⟩,⟨(R u108 Z2486 108),Z6780,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3579,(R Z7581 u24 24),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z161,Z3882,Z161,Z161⟩,⟨Z958,(R (R Z5076 u84 84) u90 90),Z958,Z958⟩,⟨Z1818,Z5666,Z1818,Z1818⟩,⟨(R u56 Z2830 56),Z6952,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4262 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1229 u84 84),(R Z5207 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2022 71),Z6026,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3200 126),Z7138,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u108 Z582 108),Z4482,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5347 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2282 108),(R Z6622 u52 52),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3422,(R Z7413 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z779 u14 14),Z4771,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1640,Z5492,Z1640,Z1640⟩,⟨(R u121 Z2547 121),Z6811,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3618,Z7613,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R (R Z7716 u24 24) u52 52),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),Z4811,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1674 1),Z5544,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2633,(R Z6843 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4018,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1060,(R Z5107 u84 84),Z1060,Z1060⟩,⟨(R u108 Z1859 108),Z5767,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7030,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4318,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5241,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6298,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3260 u125 125),(R Z7200 u52 52),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u78 Z635 78),Z4583,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1553,(R Z5396 u90 90),Z1553,Z1553⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6733,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3495,(R Z7466 u52 52),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,(R (R Z7757 u28 28) u52 52),(R u1 Z39 1)⟩,⟨Z877,Z4843,Z877,Z877⟩,⟨(R u102 Z1739 102),Z5579,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2657,Z6877,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z305 7),(R Z4151 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1108,(R Z5136 u84 84),Z1108,Z1108⟩,⟨(R u102 Z1951 102),Z5826,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z3019 57),Z7077,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z514,Z4374,Z514,Z514⟩,⟨Z1375,Z5287,Z1375,Z1375⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6390,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3326,(R Z7252 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4655,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1584,Z5429,Z1584,Z1584⟩,⟨(R u107 Z2440 107),Z6756,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3528,(R (R Z7520 u24 24) u52 52),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z87,Z3858,(R Z7846 u52 52),Z87⟩,⟨Z918,(R Z5059 u84 84),Z918,Z918⟩,⟨(R Z1787 u43 43),Z5631,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6899 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4214,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R Z5181 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),Z5962,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,Z7112,Z3071,Z3071⟩⟩,⟨⟨Z551,Z4431,Z551,Z551⟩,⟨Z1430,(R Z5325 u90 90),Z1430,Z1430⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R Z6526 u24 24) u52 52),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3375,(R Z7290 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4752 u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1604,Z5466,Z1604,Z1604⟩,⟨(R u108 Z2497 108),Z6786,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3594,(R Z7587 u24 24),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z166,Z3915,Z166,Z166⟩,⟨(R Z967 u84 84),(R (R Z5082 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1831,Z5681,Z1831,Z1831⟩,⟨(R Z2851 u53 53),Z6966,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4268 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5214,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u56 Z2049 56),(R Z6062 u28 28),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3211,Z7149,Z3211,Z3211⟩⟩,⟨⟨(R u108 Z587 108),Z4492,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1476,(R Z5355 u90 90),Z1476,Z1476⟩,⟨(R u108 Z2287 108),(R Z6682 u52 52),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3428,(R Z7436 u24 24),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z785 78),Z4777,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1644,Z5498,Z1644,Z1644⟩,⟨Z2560,(R Z6819 u28 28),Z2560,Z2560⟩,⟨Z3633,(R (R Z7633 u24 24) u28 28),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38188 ok38188)
