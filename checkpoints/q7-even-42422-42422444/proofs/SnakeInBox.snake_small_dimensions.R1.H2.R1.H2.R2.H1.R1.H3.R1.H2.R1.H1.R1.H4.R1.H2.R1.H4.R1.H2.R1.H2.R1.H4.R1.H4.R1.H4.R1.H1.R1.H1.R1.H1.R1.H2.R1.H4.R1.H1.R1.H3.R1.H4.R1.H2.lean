import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s34180 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342681) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 139646432870424) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175256455500754599946) (lf 8265123239698251857992) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1108016365720617126) (lf 8191246162823429537812) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 352267) (lf 105562176487448) (lf 352267) (lf 352267)) (node (lf 12953460911) (lf 1144014369366392884) (lf 12953460911) (lf 12953460911)) (node (lf 14698586323) (lf 9371981940512506298464) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 101166210678822) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 1116992771199516683) (lf 12013723795) (lf 12013723795)) (node (lf 104466155454634) (lf 8265006136212335362102) (lf 104466155454634) (lf 104466155454634)) (node (lf 123709622493385) (lf 134702925938750) (lf 123709622493385) (lf 123709622493385)) (lf 140204310388959)) (node (node (lf 120956615032972) (lf 1144026463994478603) (lf 120956615032972) (lf 120956615032972)) (node (lf 55531042054213) (lf 8265123232001670463546) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600517664) (lf 882780300735184904) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3244321))) (node (node (node (lf 1597575) (lf 3391845) (lf 1597575) (lf 1597575)) (node (lf 1333122666856742920) (lf 954868679756480536) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 100344827939107644646129676) (lf 8265096220299510841420) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15973761226) (lf 882806692101259286) (lf 15973761226) (lf 15973761226))) (node (node (lf 253969) (lf 126450682494987) (lf 253969) (lf 253969)) (node (lf 12550824083) (lf 918844280247222324) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726246480931749908) (lf 134702523547656) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800679) (lf 882802290967740464) (lf 8523800679) (lf 8523800679))) (node (node (lf 30238650343447) (lf 1144016568994218042) (lf 30238650343447) (lf 30238650343447)) (node (lf 140200686117039) (lf 8486421108292781178934) (lf 140200686117039) (lf 140200686117039)) (node (lf 122610245001371) (lf 7453151213295266594824) (lf 122610245001371) (lf 122610245001371)) (lf 17248821441)) (node (node (lf 14966595743) (lf 1144030862645379156) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 7822320312737077985344) (lf 125907840311429) (lf 125907840311429)) (node (lf 17248821409) (lf 7231817308207136849932) (lf 17248821409) (lf 17248821409)) (lf 3424565))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (node (lf 11879620749) (lf 1008918473160097816) (lf 11879620749) (lf 11879620749)) (node (lf 7449731143) (lf 9371972922318135263308) (lf 7449731143) (lf 7449731143)) (node (lf 17114718439) (lf 828753601639006240) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302663) (lf 112155286732811) (lf 1302663) (lf 1302663)) (node (lf 105015777091751) (lf 1008922871206674484) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577716441) (lf 1103489670912180246) (lf 16577716441) (lf 16577716441)) (node (lf 1693419988264583256) (lf 1071975470918910040) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 18143619751945) (lf 1144019867529101376) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356162593) (lf 8486529194683838267446) (lf 35738356162593) (lf 35738356162593)) (node (lf 1810651) (lf 828750301493461000) (lf 1810651) (lf 1810651)) (lf 3260681)) (node (node (lf 123708011454623) (lf 1035951068658057312) (lf 123708011454623) (lf 123708011454623)) (node (lf 15503794375) (lf 8412670166292385923136) (lf 15503794375) (lf 15503794375)) (node (lf 59930430971973) (lf 909804097522712588) (lf 59930430971973) (lf 59930430971973)) (lf 3408193))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 11879702699) (lf 1035951066443415576) (lf 11879702699) (lf 11879702699)) (node (lf 1843407) (lf 9371981933915436531796) (lf 1843407) (lf 1843407)) (node (lf 974931) (lf 6494001601647080685604) (lf 974931) (lf 974931))) (node (node (lf 1187981) (lf 139646432870411) (lf 1187981) (lf 1187981)) (node (lf 12886417590) (lf 1144039658134208564) (lf 12886417590) (lf 12886417590)) (node (lf 53332287332377) (lf 1103486373450989606) (lf 53332287332377) (lf 53332287332377)) (node (lf 1711434936395595868) (lf 999917871512141912) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 120409073901723) (lf 1117002666804314123) (lf 120409073901723) (lf 120409073901723)) (node (lf 1597507) (lf 8043681238323460374586) (lf 1597507) (lf 1597507)) (node (lf 17114603743) (lf 747672311913824264) (lf 17114603743) (lf 17114603743)) (lf 3326229)) (node (node (lf 12013854883) (lf 1117019160754192486) (lf 12013854883) (lf 12013854883)) (node (lf 99135754527523827993837576) (lf 9150620994035402981440) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 61029942616103) (lf 8191075026037589147668) (lf 61029942616103) (lf 61029942616103)) (lf 3162443)))) (node (node (node (node (lf 286731) (lf 3473755) (lf 286731) (lf 286731)) (node (lf 1035927981531652230) (lf 1116992771199516696) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698520779) (lf 9371927884122838220872) (lf 14698520779) (lf 14698520779)) (node (lf 7047274597) (lf 999880488116797460) (lf 7047274597) (lf 7047274597))) (node (node (lf 1400971) (lf 112159246352408) (lf 1400971) (lf 1400971)) (node (lf 12953460881) (lf 981886979388424244) (lf 12953460881) (lf 12953460881)) (node (lf 1728707) (lf 9372063007504822370404) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 7305793449980110340134) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 900822189384204346) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 7527172402059630149686) (lf 1564735) (lf 1564735)) (node (lf 1117015867454554312) (lf 134703328591940) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 1153061708850118846)) (node (node (lf 2214846487) (lf 1008922871206674439) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853827) (lf 9371927876426256826426) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101321437) (lf 891787499989942280) (lf 15101321437) (lf 15101321437)) (lf 3260711))) (node (node (node (lf 1335443) (lf 3539301) (lf 1335443) (lf 1335443)) (node (lf 1342104577880973322) (lf 1035933474257109016) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 13758980237) (lf 9371900864724097204300) (lf 13758980237) (lf 13758980237)) (node (lf 130857051963562) (lf 855766399552307222) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 385035) (lf 136348770959384) (lf 385035) (lf 385035)) (node (lf 1387172460461703188) (lf 1026930672914726964) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 121510599237829) (lf 1103500665089097736) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130791) (lf 891817192172601406) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256632915856673923078) (lf 918839886428602432) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 140200551866551) (lf 8412670160794827784246) (lf 140200551866551) (lf 140200551866551)) (node (lf 999920078253801626) (lf 5903633718300100444168) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227907)) (node (node (lf 12819095703) (lf 1026940570868416602) (lf 12819095703) (lf 12819095703)) (node (lf 8412634141899923931268) (lf 8486403099391829803072) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913024035) (lf 8781343810401557757964) (lf 6913024035) (lf 6913024035)) (lf 3359031))) (node (node (node (lf 10000375941) (lf 3473785) (lf 10000375941) (lf 10000375941)) (node (lf 11409850508) (lf 1144026463994478616) (lf 11409850508) (lf 11409850508)) (node (lf 1827023) (lf 8265123246295321624660) (lf 1827023) (lf 1827023)) (node (lf 17114718439) (lf 792721502327144480) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695903) (lf 119852807651339) (lf 1695903) (lf 1695903)) (node (lf 135802102669479) (lf 1144030862041055284) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577667223) (lf 1103500666297057306) (lf 16577667223) (lf 16577667223)) (node (lf 1153058410315284696) (lf 7969885260326791331908) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10330573011789929414664) (lf 954873077803057159) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926222913568) (lf 9371981917422762115126) (lf 175926222913568) (lf 175926222913568)) (node (lf 14832804045) (lf 720650714149552136) (lf 14832804045) (lf 14832804045)) (lf 3244301)) (node (node (lf 1008911880453079184) (lf 1117015860944044043) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8486430125394151096454) (lf 8265123235300205346880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280644) (lf 6124994653782087483412) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3547567))) (node (node (node (lf 1677795333) (lf 3506559) (lf 1677795333) (lf 1677795333)) (node (lf 11745452199) (lf 1117018059967332376) (lf 11745452199) (lf 11745452199)) (node (lf 1843405) (lf 9150593986731289870426) (lf 1843405) (lf 1843405)) (node (lf 1007667) (lf 792723701350400036) (lf 1007667) (lf 1007667))) (node (node (lf 11879587985) (lf 864791193073483830) (lf 11879587985) (lf 11879587985)) (node (lf 136352328261814) (lf 7379535399074901999670) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769417) (lf 134702523875376) (lf 66526963769417) (lf 66526963769417)) (lf 17181868252)) (node (node (lf 10805797005) (lf 1144024265844047944) (lf 10805797005) (lf 10805797005)) (node (lf 13356277955) (lf 9371846811632964010042) (lf 13356277955) (lf 13356277955)) (node (lf 17114587355) (lf 792708308187611144) (lf 17114587355) (lf 17114587355)) (lf 3277079)) (node (node (lf 1351717) (lf 1144050653250650123) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 8043699260418551283784) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798886) (lf 7010510426915794632724) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046750245) (lf 981886979388424216) (lf 7046750245) (lf 7046750245)) (node (lf 8043708269824413548682) (lf 9371954905720602493000) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500738633) (lf 7969714098252183502870) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9887797105876965343236) (lf 116557561364504) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3557187619) (lf 900825483422728244) (lf 3557187619) (lf 3557187619)) (node (lf 1744981) (lf 1103463281693196296) (lf 1744981) (lf 1744981)) (node (lf 958517) (lf 891803992664358950) (lf 958517) (lf 958517))) (node (node (lf 10182836929063844724740) (lf 981886979388424203) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 69823216705591) (lf 8412616117599299239990) (lf 69823216705591) (lf 69823216705591)) (node (lf 104576584825608357357961290) (lf 134705073422430) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2105599)) (node (node (lf 4228112411) (lf 1026937269984591883) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 9371954898024021098554) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321377) (lf 8781623031379431981064) (lf 15101321377) (lf 15101321377)) (lf 3195179))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 12550758563) (lf 981894675969933336) (lf 12550758563) (lf 12550758563)) (node (lf 14832738501) (lf 9150566957436944203852) (lf 14832738501) (lf 14832738501)) (node (lf 69826438291503) (lf 972859989864153110) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1187979) (lf 100059182432267) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 954875276826345524) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406084) (lf 1103475376589717516) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089207) (lf 972885284000301124) (lf 2089207) (lf 2089207))) (node (node (lf 12282224791) (lf 981890281211904064) (lf 12282224791) (lf 12282224791)) (node (lf 140200551833759) (lf 8412697182392592056374) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241869909) (lf 7231799291609604079624) (lf 6241869909) (lf 6241869909)) (lf 3350935)) (node (node (lf 1318945) (lf 1117012563415990362) (lf 1318945) (lf 1318945)) (node (lf 56630151028807) (lf 8043699256020504772672) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789603) (lf 7453250294686092181516) (lf 15369789603) (lf 15369789603)) (lf 3359035))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 1035944469373550616) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 8412724220483030745172) (lf 16040714443) (lf 16040714443)) (node (lf 17114718383) (lf 999900283084193824) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214731789) (lf 125351036878859) (lf 2214731789) (lf 2214731789)) (node (lf 105015642742935) (lf 1117012562409111604) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917878626533526) (lf 1103478676735262756) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1153058410180837560) (lf 972885278631592004) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10404368998033136959498) (lf 981894675969933323) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 141300197744801) (lf 7822284280641524072506) (lf 141300197744801) (lf 141300197744801)) (node (lf 69825498701915) (lf 7969732104954111623176) (lf 69825498701915) (lf 69825498701915)) (lf 3211535)) (node (node (lf 3422871587) (lf 1035953265466703883) (lf 3422871587) (lf 3422871587)) (node (lf 40136939708425) (lf 9371927879724791709760) (lf 40136939708425) (lf 40136939708425)) (node (lf 107598678076773038304034852) (lf 7969669061156398088212) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3342661))) (node (node (node (lf 79174032212100) (lf 3489857543) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452263) (lf 1144050653250650136) (lf 16040452263) (lf 16040452263)) (node (lf 1646737) (lf 9371972930014716657754) (lf 1646737) (lf 1646737)) (node (lf 111830139851395718072385586) (lf 828759099599880230) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1543675923) (lf 954863182198259723) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 8264979114614571089974) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691792317210304249880) (lf 1103500667773452336) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 14093884496544902529086)) (node (node (lf 14832328845) (lf 981896874993221643) (lf 14832328845) (lf 14832328845)) (node (lf 13624729795) (lf 8412634134196832010298) (lf 13624729795) (lf 13624729795)) (node (lf 17114587295) (lf 972878683709308936) (lf 17114587295) (lf 17114587295)) (lf 3424537)) (node (node (lf 125355399856260) (lf 109955995041816) (lf 125355399856260) (lf 125355399856260)) (node (lf 119310502109321) (lf 9150503904843137646664) (lf 119310502109321) (lf 119310502109321)) (node (lf 127008828350631) (lf 747678908983590932) (lf 127008828350631) (lf 127008828350631)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 3288637449) (lf 1116994970222805016) (lf 3288637449) (lf 3288637449)) (node (lf 59928551661581) (lf 9150620998433449492552) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040878283) (lf 7305658333195195957270) (lf 16040878283) (lf 16040878283))) (node (node (lf 1155205) (lf 123151744958475) (lf 1155205) (lf 1155205)) (node (lf 12550856883) (lf 1008911876090232884) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 1103472077786349576) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 101166479114282) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 1035930175722176523) (lf 14295408773) (lf 14295408773)) (node (lf 140200686117051) (lf 7822338321638029361206) (lf 140200686117051) (lf 140200686117051)) (node (lf 122610379350219) (lf 6493920521460625080328) (lf 122610379350219) (lf 122610379350219)) (lf 17249018081)) (node (node (lf 6375858207) (lf 1035944471856726100) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853765) (lf 9150620990736868098106) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101304993) (lf 6125012663782550487052) (lf 15101304993) (lf 15101304993)) (lf 3326251))) (node (node (node (lf 1409392645) (lf 3359091) (lf 1409392645) (lf 1409392645)) (node (lf 12550758563) (lf 1117002666804314136) (lf 12550758563) (lf 12550758563)) (node (lf 5302214727) (lf 9150593979034708475980) (lf 5302214727) (lf 5302214727)) (node (lf 1958119) (lf 6125057710773940551712) (lf 1958119) (lf 1958119))) (node (node (lf 1695889) (lf 105557411659787) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503480342) (lf 1035940071326974004) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9003002018649834291348) (lf 1103478675661520916) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023607) (lf 1071965575314260038) (lf 2023607) (lf 2023607))) (node (node (lf 48929945346069) (lf 1035933476472012864) (lf 48929945346069) (lf 48929945346069)) (node (lf 9371810785588751483038) (lf 8412724203990356328502) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6241820749) (lf 675614717875765256) (lf 6241820749) (lf 6241820749)) (lf 3383707)) (node (node (lf 10625612834976808763408) (lf 1144034161448697946) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12027736546106405347334) (lf 9150503900445091135552) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1859779) (lf 7453340366678639755276) (lf 1859779) (lf 1859779)) (lf 3506491))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 1026940568519524376) (lf 7449468971) (lf 7449468971)) (node (lf 13893214409) (lf 8486529211176512684116) (lf 13893214409) (lf 13893214409)) (node (lf 2105521) (lf 882793494874718240) (lf 2105521) (lf 2105521))) (node (node (lf 3288604689) (lf 136348502523956) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 1117015860944044084) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568218308758) (lf 1103478676869480486) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1007725) (lf 972886378143219782) (lf 1007725) (lf 1007725))) (node (node (lf 14698143899) (lf 1026930675532202056) (lf 14698143899) (lf 14698143899)) (node (lf 1153027620231119024) (lf 8486367067296275890234) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123710025195727) (lf 7231871349203642138632) (lf 123710025195727) (lf 123710025195727)) (lf 3326223)) (node (node (lf 11476967587) (lf 1117018061242564708) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745221) (lf 9371954901322555981888) (lf 57730333745221) (lf 57730333745221)) (node (lf 1099004218327990436) (lf 6493974571253223391252) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3260743))) (node (node (node (lf 109960827576454) (lf 100064618266648) (lf 109960827576454) (lf 109960827576454)) (node (lf 4362477585) (lf 1008906378532012084) (lf 4362477585) (lf 4362477585)) (node (lf 6107603027) (lf 8486529217773582450784) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 891813892429758502) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 1026920777309929483) (lf 10403094675) (lf 10403094675)) (node (lf 11585104749883086422042) (lf 7379562420672666271798) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16711885013) (lf 134703329247300) (lf 16711885013) (lf 16711885013)) (lf 141304358953183)) (node (node (lf 14832279693) (lf 1026932871938015243) (lf 14832279693) (lf 14832279693)) (node (lf 8338874188302428700867) (lf 8265096210403906191418) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690051105) (lf 8191210127429340741640) (lf 53332690051105) (lf 53332690051105)) (lf 3244315)) (node (node (lf 6912663591) (lf 123151745187864) (lf 6912663591) (lf 6912663591)) (node (lf 50033081294923) (lf 8412670170690432434248) (lf 50033081294923) (lf 50033081294923)) (node (lf 135805189808295) (lf 7305766418486741418004) (lf 135805189808295) (lf 135805189808295)) (lf 3539285))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 548869) (lf 548869)) (node (lf 819750800901554310) (lf 837769590141796376) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893214411) (lf 8412697192288196706376) (lf 13893214411) (lf 13893214411)) (node (lf 9076870067985174806694) (lf 891794097059708948) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 614411) (lf 109960223064088) (lf 614411) (lf 614411)) (node (lf 12953460881) (lf 900822184887795764) (lf 12953460881) (lf 12953460881)) (node (lf 14295916739) (lf 9372063005305799114848) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 1071957877524906022) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 1144014369970962486) (lf 14161207443) (lf 14161207443)) (node (lf 104466155454618) (lf 8412580088802280210486) (lf 104466155454618) (lf 104466155454618)) (node (lf 136904298930389) (lf 1103490773510832196) (lf 136904298930389) (lf 136904298930389)) (lf 140204310388927)) (node (node (lf 120957017686156) (lf 1144026464867303500) (lf 120957017686156) (lf 120957017686156)) (node (lf 55531042086981) (lf 8412697184591615311930) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457348640) (lf 8781532959386884407304) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3277089))) (node (node (node (lf 1204363) (lf 3424613) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 981890277923356696) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601103884) (lf 8412670172889455689804) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15973761194) (lf 891813891356016662) (lf 15973761194) (lf 15973761194))) (node (node (lf 385041) (lf 136347495104519) (lf 385041) (lf 385041)) (node (lf 837769598262853778) (lf 954873077803057204) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762974726248130400518164) (lf 1103486371437723656) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523800631) (lf 7969885249331675054128) (lf 8523800631) (lf 8523800631))) (node (node (lf 84022336846697872777953286) (lf 1144016568389681163) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200686117023) (lf 9150503894947532996662) (lf 140200686117023) (lf 140200686117023)) (node (lf 120410684874907) (lf 7969660047360073564168) (lf 120410684874907) (lf 120410684874907)) (lf 3162371)) (node (node (lf 10671579287) (lf 1144030862041055243) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 8043681241621995257920) (lf 125908377182341) (lf 125908377182341)) (node (lf 9445746397716005191840) (lf 7305604284502109274124) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3473717))) (node (node (node (lf 10000343173) (lf 3408249) (lf 10000343173) (lf 10000343173)) (node (lf 11812552868) (lf 1026932871938015256) (lf 11812552868) (lf 11812552868)) (node (lf 7449862223) (lf 9150621000632472748108) (lf 7449862223) (lf 7449862223)) (node (lf 16040911023) (lf 7305658338692754096160) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433735) (lf 116557292929076) (lf 1433735) (lf 1433735)) (node (lf 105015777091735) (lf 1026937269984591924) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967054487) (lf 1103500666028621846) (lf 14967054487) (lf 14967054487)) (node (lf 1693419988130267224) (lf 130854232637544) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 48930482233365) (lf 1144019866924613643) (lf 48930482233365) (lf 48930482233365)) (node (lf 175926223028272) (lf 9150611981338590085174) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305045) (lf 7231844327605877866504) (lf 15101305045) (lf 15101305045)) (lf 3326217)) (node (node (lf 12953329809) (lf 1035951066443415563) (lf 12953329809) (lf 12953329809)) (node (lf 13893165251) (lf 8486457142587358347328) (lf 13893165251) (lf 13893165251)) (node (lf 59930430971941) (lf 8781559983183671934988) (lf 59930430971941) (lf 59930430971941)) (lf 3440961))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 1117015860944044056) (lf 11879702695) (lf 11879702695)) (node (lf 15101173961) (lf 9372062998708729348180) (lf 15101173961) (lf 15101173961)) (node (lf 974899) (lf 828753601907441700) (lf 974899) (lf 974899))) (node (node (lf 10805715081) (lf 139647305891892) (lf 10805715081) (lf 10805715081)) (node (lf 136352328261814) (lf 1117019159478976564) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426865737) (lf 134701315325990) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105589) (lf 1071975465952804952) (lf 2105589) (lf 2105589))) (node (node (lf 120409073868947) (lf 1117002668079775816) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 8265042167208377647162) (lf 4765294659) (lf 4765294659)) (node (lf 15101321375) (lf 8781397851398063046664) (lf 15101321375) (lf 15101321375)) (lf 3162391)) (node (node (lf 15235080355) (lf 1144040758250029158) (lf 15235080355) (lf 15235080355)) (node (lf 12101532535098123517960) (lf 9371981922920320254016) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 57731273252903) (lf 720657311219318804) (lf 57731273252903) (lf 57731273252903)) (lf 3195211)))) (node (node (node (node (lf 548875) (lf 3490139) (lf 548875) (lf 548875)) (node (lf 8486322024707295297670) (lf 900822184887795736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198019) (lf 8412724213885960978504) (lf 13893198019) (lf 13893198019)) (node (lf 66527500755017) (lf 1071938082557460500) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1663115) (lf 112155286503435) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 1008908577555300404) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 9372063008604333998182) (lf 1728659) (lf 1728659)) (node (lf 991349) (lf 882796793409601574) (lf 991349) (lf 991349))) (node (node (lf 1220629) (lf 918836583665713163) (lf 1220629) (lf 1220629)) (node (lf 35738356244535) (lf 7822320307239519846454) (lf 35738356244535) (lf 35738356244535)) (node (lf 1794139) (lf 1103500669249847366) (lf 1794139) (lf 1794139)) (lf 1153061708849987774)) (node (node (lf 4228128799) (lf 1008922873824018516) (lf 4228128799) (lf 4228128799)) (node (lf 125907571876035) (lf 8412724206189379584058) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101321433) (lf 8781541966586139164680) (lf 15101321433) (lf 15101321433)) (lf 3408169))) (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (node (lf 10994520702000933650442) (lf 1116998268757737496) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793849541) (lf 8265123241897275113548) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315693645) (lf 7305793441184017317910) (lf 7315693645) (lf 7315693645))) (node (node (lf 647179) (lf 139647037456408) (lf 647179) (lf 647179)) (node (lf 11363716796102272647188) (lf 1035937872303685684) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 121510599237781) (lf 1103503963624030216) (lf 121510599237781) (lf 121510599237781)) (node (lf 2040055) (lf 972881985465417790) (lf 2040055) (lf 2040055))) (node (node (lf 10256632915856606773254) (lf 954868679756480523) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140200551866543) (lf 8486457137089800208438) (lf 140200551866543) (lf 140200551866543)) (node (lf 990912328639266970) (lf 6124994647185017716744) (lf 990912328639266970) (lf 990912328639266970)) (lf 3252619)) (node (node (lf 14966579351) (lf 1026940568519524363) (lf 14966579351) (lf 14966579351)) (node (lf 8412670170696942895236) (lf 9150485886046581620800) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504023779) (lf 828753600296828940) (lf 15504023779) (lf 15504023779)) (lf 3408183))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (node (lf 11812503692) (lf 981901273039798296) (lf 11812503692) (lf 11812503692)) (node (lf 1958095) (lf 8412697198885266473044) (lf 1958095) (lf 1958095)) (node (lf 16040911055) (lf 882806692772347936) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695919) (lf 123151745187847) (lf 1695919) (lf 1695919)) (node (lf 105015642841255) (lf 1008926169741606964) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967005383) (lf 1103478676466827296) (lf 14967005383) (lf 14967005383)) (node (lf 1153058410315284664) (lf 8191246189211708604484) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10330573015638421438472) (lf 954873081225707592) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115691389105) (lf 9372062982216054931510) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810645) (lf 6125057697579801018376) (lf 1810645) (lf 1810645)) (lf 3260685)) (node (node (lf 1335331) (lf 1144037459715145824) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 8412697187890150195264) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280612) (lf 6493929535256949604372) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178821))) (node (node (node (lf 1677860873) (lf 3539327) (lf 1677860873) (lf 1677860873)) (node (lf 12819226795) (lf 1144039658134208536) (lf 12819226795) (lf 12819226795)) (node (lf 1679505) (lf 9371954915616207143002) (lf 1679505) (lf 1679505)) (node (lf 811091) (lf 101166076461092) (lf 811091) (lf 811091))) (node (node (lf 1319057) (lf 900819990092513334) (lf 1319057) (lf 1319057)) (node (lf 16644571321) (lf 7527109351664846848054) (lf 16644571321) (lf 16644571321)) (node (lf 53332287234073) (lf 1103486374122078256) (lf 53332287234073) (lf 53332287234073)) (lf 2089087)) (node (node (lf 14832378011) (lf 954875276826345483) (lf 14832378011) (lf 14832378011)) (node (lf 13624713411) (lf 7822338323837052616762) (lf 13624713411) (lf 13624713411)) (node (lf 14967070879) (lf 855785093397463048) (lf 14967070879) (lf 14967070879)) (lf 3293463)) (node (node (lf 6778429477) (lf 100059182432280) (lf 6778429477) (lf 6778429477)) (node (lf 13490512009) (lf 8265060189303468556360) (lf 13490512009) (lf 13490512009)) (node (lf 108203214755541699262988326) (lf 7305658332095684329492) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457357)))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 1106053) (lf 1106053)) (node (lf 3288653833) (lf 1008908577555300376) (lf 3288653833) (lf 3288653833)) (node (lf 1679437) (lf 8486529204579442917448) (lf 1679437) (lf 1679437)) (node (lf 8121032805) (lf 8191075027137100775446) (lf 8121032805) (lf 8121032805))) (node (node (lf 1207006482449645572) (lf 119855827861528) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 3959873587) (lf 918839882200645684) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369429) (lf 1103464381204840456) (lf 48933972369429) (lf 48933972369429)) (node (lf 2040053) (lf 972868785957175334) (lf 2040053) (lf 2040053))) (node (node (lf 10182981044251920580612) (lf 1008908580172857402) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115691405495) (lf 8486403093894271664182) (lf 106115691405495) (lf 106115691405495)) (node (lf 104576584825608357357961242) (lf 7969624018563054534664) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249067233)) (node (node (lf 6375596059) (lf 1026937272601968724) (lf 6375596059) (lf 6375596059)) (node (lf 117111747322053) (lf 8486529196882861523002) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345490593) (lf 999873891047030792) (lf 141302345490593) (lf 141302345490593)) (lf 3244331))) (node (node (node (lf 872488965) (lf 3309935) (lf 872488965) (lf 872488965)) (node (lf 1400995) (lf 1008916274136809496) (lf 1400995) (lf 1400995)) (node (lf 13758931085) (lf 9371927886321861476428) (lf 13758931085) (lf 13758931085)) (node (lf 1648378493358686254) (lf 999881587628425238) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1187975) (lf 102263641554996) (lf 1187975) (lf 1187975)) (node (lf 11437260579116744491030) (lf 981896874993221684) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002018649834406036) (lf 1103478675124649996) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783927) (lf 107764488405060) (lf 17114783927) (lf 17114783927))) (node (node (lf 819742003734659206) (lf 1008911878707740736) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7084410014100092207262) (lf 8486484158687564480566) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6241869901) (lf 7305586267904576503816) (lf 6241869901) (lf 6241869901)) (lf 3449251)) (node (node (lf 53328528744465) (lf 1117012562409111563) (lf 53328528744465) (lf 53328528744465)) (node (lf 12027628456416746422278) (lf 8265060184905422045248) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1892579) (lf 8191120057635816423436) (lf 1892579) (lf 1892579)) (lf 3391803))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 1117009263874179096) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 8486511196778003169364) (lf 14966972615) (lf 14966972615)) (node (lf 2105583) (lf 101165808025632) (lf 2105583) (lf 2105583))) (node (node (lf 3288473613) (lf 125353654517812) (lf 3288473613) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 1144034160575987764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568621060246) (lf 134702523777060) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1040507) (lf 999906876395864132) (lf 1040507) (lf 1040507))) (node (node (lf 10404369013426299748362) (lf 981894679258415176) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 106115288670369) (lf 8043645209526441345082) (lf 106115288670369) (lf 106115288670369)) (node (lf 69825498701855) (lf 738665112659066888) (lf 69825498701855) (lf 69825498701855)) (lf 3244303)) (node (node (lf 6644097059) (lf 1035953267949748324) (lf 6644097059) (lf 6644097059)) (node (lf 57730333745223) (lf 8412724209487914467392) (lf 57730333745223) (lf 57730333745223)) (node (lf 125909316706469) (lf 8191029990041315360788) (lf 125909316706469) (lf 125909316706469)) (lf 3162439))) (node (node (node (lf 900799099506311300) (lf 9060122648) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040583343) (lf 900819985864507444) (lf 16040583343) (lf 16040583343)) (node (lf 1843345) (lf 9150621008329054142554) (lf 1843345) (lf 1843345)) (node (lf 2023669) (lf 792724800862027814) (lf 2023669) (lf 2023669))) (node (node (lf 1812111379) (lf 981884783385329718) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957909034) (lf 8412553067204515938358) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12691900403601361141784) (lf 1103503966308384816) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 14093884496544902398014)) (node (node (lf 10805747853) (lf 1008918473160097799) (lf 10805747853) (lf 10805747853)) (node (lf 15235342531) (lf 9150503897146556252218) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918371161129118) (lf 101164197412872) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3490073)) (node (node (lf 3691307043) (lf 112155286732824) (lf 3691307043) (lf 3691307043)) (node (lf 14564270217) (lf 9371864833728054919240) (lf 14564270217) (lf 14564270217)) (node (lf 135805726941383) (lf 792714905257377812) (lf 135805726941383) (lf 135805726941383)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 7046832165) (lf 1144016568389681176) (lf 7046832165) (lf 7046832165)) (node (lf 12249124504285601153092) (lf 9371981927318366765128) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040878251) (lf 8191102048734865047574) (lf 16040878251) (lf 16040878251))) (node (node (lf 13758472325) (lf 125353386082328) (lf 13758472325) (lf 13758472325)) (node (lf 12282388643) (lf 1026926274868150324) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400632900) (lf 1103473177297993736) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523817079) (lf 855785096081817648) (lf 8523817079) (lf 8523817079))) (node (node (lf 116558232961156) (lf 1116994971229945914) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691372719) (lf 8043699250522946633782) (lf 106115691372719) (lf 106115691372719)) (node (lf 121510733373595) (lf 828743704423596040) (lf 121510733373595) (lf 121510733373595)) (lf 17249018049)) (node (node (lf 10805829787) (lf 1117009264881107028) (lf 10805829787) (lf 10805829787)) (node (lf 125907571875973) (lf 9371981919621785370682) (lf 125907571875973) (lf 125907571875973)) (node (lf 17248821465) (lf 6272586616372495335436) (lf 17248821465) (lf 17248821465)) (lf 3309873))) (node (node (node (lf 4630618117) (lf 3391859) (lf 4630618117) (lf 4630618117)) (node (lf 11879669925) (lf 1144024264971190296) (lf 11879669925) (lf 11879669925)) (node (lf 6375989323) (lf 9371954907919625748556) (lf 6375989323) (lf 6375989323)) (node (lf 2089199) (lf 6493992592248802672672) (lf 2089199) (lf 2089199))) (node (node (lf 1302667) (lf 109960223064116) (lf 1302667) (lf 1302667)) (node (lf 105015777091763) (lf 1117004865827602484) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564352199) (lf 134702523645972) (lf 14564352199) (lf 14564352199)) (node (lf 2039929) (lf 111063023288394) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768329) (lf 1035933474257109003) (lf 18143619768329) (lf 18143619768329)) (node (lf 9371810785588483047582) (lf 8486511180285328752694) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101305051) (lf 6051252706886319079432) (lf 15101305051) (lf 15101305051)) (lf 3178761)) (node (node (lf 10625756950164884619280) (lf 1026943867054456839) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027736546106338197510) (lf 9371864829330008408128) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1859747) (lf 882782499758440460) (lf 1859747) (lf 1859747)) (lf 3522875))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 1117012562409111576) (lf 4228243495) (lf 4228243495)) (node (lf 1695949) (lf 9150611997831264501844) (lf 1695949) (lf 1695949)) (node (lf 17181819056) (lf 7969885240535582031904) (lf 17181819056) (lf 17181819056))) (node (node (lf 9731940489) (lf 136347495333899) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 1144037459110920244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 101166210785318) (lf 1777753) (lf 1777753)) (node (lf 1007709) (lf 999907975907491910) (lf 1007709) (lf 1007709))) (node (node (lf 12550627475) (lf 1035937874518523976) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231119008) (lf 9150449853951027707962) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 140202833862875) (lf 7305658325498614562824) (lf 140202833862875) (lf 140202833862875)) (lf 3178773)) (node (node (lf 12013838499) (lf 1144039658134208523) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 8486529200181396406336) (lf 48933166948361) (lf 48933166948361)) (node (lf 134155788124324) (lf 828750302298767380) (lf 134155788124324) (lf 134155788124324)) (lf 3293511))) (node (node (node (lf 1138699) (lf 102263641554968) (lf 1138699) (lf 1138699)) (node (lf 1369129474381430800) (lf 1026920777309929524) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 6107586627) (lf 9150612004428334268512) (lf 6107586627) (lf 6107586627)) (node (lf 2023651) (lf 909828290939273254) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 1035927978913873974) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276715) (lf 7527136373262611120182) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272265) (lf 134704671424600) (lf 15101272265) (lf 15101272265)) (lf 141304358887647)) (node (node (lf 87971266199692) (lf 1035940071326973963) (lf 87971266199692) (lf 87971266199692)) (node (lf 1613893) (lf 8412670162993851039802) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 855758702970912776) (lf 53332690018337) (lf 53332690018337)) (lf 3277083)) (node (node (lf 30239724199971) (lf 125351036878872) (lf 30239724199971) (lf 30239724199971)) (node (lf 50032947060803) (lf 8486457146985404858440) (lf 50032947060803) (lf 50032947060803)) (node (lf 1108016365720846534) (lf 8191210134026410508308) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3178841))))) (node (node (node (node (node (lf 155655) (lf 3391835) (lf 155655) (lf 155655)) (node (lf 1035923583015338118) (lf 900819985864507416) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410282221763) (lf 8486484168583169130568) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500755045) (lf 909808495569223700) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155211) (lf 109955994812427) (lf 1155211) (lf 1155211)) (node (lf 1581233) (lf 918836583665713204) (lf 1581233) (lf 1581233)) (node (lf 14295916691) (lf 9150621013826612281444) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 7305766428382346068006) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 864793387331960843) (lf 12013756563) (lf 12013756563)) (node (lf 104466155389082) (lf 8486367065097252634678) (lf 104466155389082) (lf 104466155389082)) (node (lf 136903762026697) (lf 1103500669115629636) (lf 136903762026697) (lf 136903762026697)) (lf 140203773386943)) (node (node (lf 1302559) (lf 981901276059746388) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 8486484160886587736122) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457315872) (lf 7969885227341442498568) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359011))) (node (node (node (lf 1335435) (lf 3457381) (lf 1335435) (lf 1335435)) (node (lf 10994520702000933650442) (lf 1008911876090232856) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13758980293) (lf 8486457149184428113996) (lf 13758980293) (lf 13758980293)) (node (lf 15973564586) (lf 972878684648833046) (lf 15973564586) (lf 15973564586))) (node (node (lf 647185) (lf 136348502523928) (lf 647185) (lf 647185)) (node (lf 29140480991253) (lf 981894675969933364) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530437) (lf 1103489669972656136) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798647) (lf 891809490222497840) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256524826167014998022) (lf 900825487650652224) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911309487) (lf 9371864823832450269238) (lf 105015911309487) (lf 105015911309487)) (node (lf 999920078253867210) (lf 8191020976244990836744) (lf 999920078253867210) (lf 999920078253867210)) (lf 3187075)) (node (node (lf 12819095707) (lf 1008926172358901850) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167502018) (lf 8265042170506912530496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1859683) (lf 7453178237092054122508) (lf 1859683) (lf 1859683)) (lf 3506485))) (node (node (node (lf 11074084997) (lf 3424633) (lf 11074084997) (lf 11074084997)) (node (lf 96768433094796) (lf 1035940071326973976) (lf 96768433094796) (lf 96768433094796)) (node (lf 1695947) (lf 9371981929517390020684) (lf 1695947) (lf 1695947)) (node (lf 17114718415) (lf 7969741125347505913888) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695879) (lf 116553870114827) (lf 1695879) (lf 1695879)) (node (lf 135802505339063) (lf 1035944469373550644) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577667271) (lf 1103478676064174106) (lf 16577667271) (lf 16577667271)) (node (lf 136905775325369) (lf 882809987549134910) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48929945329673) (lf 918844280247222279) (lf 48929945329673) (lf 48929945329673)) (node (lf 175926223028256) (lf 9371972910223507357750) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101305037) (lf 7969714090555602108424) (lf 15101305037) (lf 15101305037)) (lf 3178765)) (node (node (lf 15101075617) (lf 1035951068926492768) (lf 15101075617) (lf 15101075617)) (node (lf 15503777987) (lf 9150539929242110165056) (lf 15503777987) (lf 15503777987)) (node (lf 57731139018789) (lf 972854492306014220) (lf 57731139018789) (lf 57731139018789)) (lf 3506497))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (node (lf 12819243183) (lf 1144037459110920216) (lf 12819243183) (lf 12819243183)) (node (lf 1679561) (lf 8412724223781565628506) (lf 1679561) (lf 1679561)) (node (lf 1007715) (lf 747687705076613156) (lf 1007715) (lf 1007715))) (node (node (lf 11879456905) (lf 837769595309211702) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261814) (lf 1144040757645852724) (lf 136352328261814) (lf 136352328261814)) (node (lf 48933972287513) (lf 1103478677137915946) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105565) (lf 1071978764487688286) (lf 2105565) (lf 2105565))) (node (node (lf 8043618172539877081226) (lf 1144024265575612488) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033730115) (lf 8412616119798322495546) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862815) (lf 828759097586614280) (lf 140202833862815) (lf 140202833862815)) (lf 3211543)) (node (node (lf 12013887651) (lf 1144040757645852683) (lf 12013887651) (lf 12013887651)) (node (lf 13490512069) (lf 9372062987713613070400) (lf 13490512069) (lf 13490512069)) (node (lf 56631493189671) (lf 6494001592850987663380) (lf 56631493189671) (lf 56631493189671)) (lf 3244363)))) (node (node (node (node (lf 286739) (lf 3539291) (lf 286739) (lf 286739)) (node (lf 3288653861) (lf 918836583665713176) (lf 3288653861) (lf 3288653861)) (node (lf 14698537163) (lf 8486511190180933402696) (lf 14698537163) (lf 14698537163)) (node (lf 8121032807) (lf 6493974572352735019030) (lf 8121032807) (lf 8121032807))) (node (node (lf 1155085) (lf 112159514787864) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 1026922976333217844) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 134703328747588) (lf 14698569923) (lf 14698569923)) (node (lf 958565) (lf 7969885243834116915238) (lf 958565) (lf 958565))) (node (node (lf 29138736029701) (lf 954865384644313146) (lf 29138736029701) (lf 29138736029701)) (node (lf 69823350956091) (lf 8043681236124437119030) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909905947) (lf 134703462809670) (lf 52232909905947) (lf 52232909905947)) (lf 1153061708313116862)) (node (node (lf 6375612447) (lf 1008922874092453972) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289283) (lf 8486511182484352008250) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179297) (lf 7969903241739952013320) (lf 123710025179297) (lf 123710025179297)) (lf 3457321))) (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (node (lf 12550791339) (lf 918844280247222296) (lf 12550791339) (lf 12550791339)) (node (lf 112713566560397) (lf 8412697194487219961932) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 882787997316579350) (lf 1957999) (lf 1957999))) (node (node (lf 647199) (lf 139646432641035) (lf 647199) (lf 647199)) (node (lf 1387172460461588500) (lf 1117002666804314164) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 119311307415701) (lf 134699302060040) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130743) (lf 104465953521726) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671546515) (lf 954868683447631936) (lf 10671546515) (lf 10671546515)) (node (lf 140200551866527) (lf 9150539923744552026166) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810525) (lf 6493929528659879837704) (lf 1810525) (lf 1810525)) (lf 3260675)) (node (node (lf 14966841503) (lf 1026940571136852058) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172895966150788) (lf 9371846814931498893376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876195) (lf 7305658327697637818380) (lf 1876195) (lf 1876195)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 1008922871206674456) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 9150566961834990714964) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 891813892027105312) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842271574581133446) (lf 123154362794036) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642841239) (lf 1026940568519524404) (lf 105015642841239) (lf 105015642841239)) (node (lf 14966907031) (lf 134702523744288) (lf 14966907031) (lf 14966907031)) (node (lf 9445854497302812229816) (lf 891820485338775620) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1269787) (lf 954873077803057163) (lf 1269787) (lf 1269787)) (node (lf 106115691389089) (lf 7379562422871689527354) (lf 106115691389089) (lf 106115691389089)) (node (lf 1810637) (lf 6493992579054663139336) (lf 1810637) (lf 1810637)) (lf 3293453)) (node (node (lf 2885984291) (lf 1144037459110920203) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964805) (lf 8486484164185122619456) (lf 48933166964805) (lf 48933166964805)) (node (lf 107598678058756990325784612) (lf 828744804740546580) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3195205))) (node (node (node (lf 4899151881) (lf 9059893259) (lf 4899151881) (lf 4899151881)) (node (lf 16040452267) (lf 1117019159478976536) (lf 16040452267) (lf 16040452267)) (node (lf 1843401) (lf 8486529214475047567450) (lf 1843401) (lf 1843401)) (node (lf 811059) (lf 882795693897973796) (lf 811059) (lf 811059))) (node (node (lf 1450129) (lf 918834384642424843) (lf 1450129) (lf 1450129)) (node (lf 1531963) (lf 7822257256844736544822) (lf 1531963) (lf 1531963)) (node (lf 66526963769369) (lf 1103489672657010736) (lf 66526963769369) (lf 66526963769369)) (lf 69826438225983)) (node (node (lf 10403094669) (lf 954875280517398604) (lf 10403094669) (lf 10403094669)) (node (lf 14161584323) (lf 8043699252721969889338) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612367) (lf 882806691161735176) (lf 140202699612367) (lf 140202699612367)) (lf 3326231)) (node (node (lf 15369281699) (lf 102258474123288) (lf 15369281699) (lf 15369281699)) (node (lf 14564270277) (lf 8412634141893413404744) (lf 14564270277) (lf 14564270277)) (node (lf 131407143526599) (lf 7969741118750436147220) (lf 131407143526599) (lf 131407143526599)) (lf 3490125)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 7046832167) (lf 1026922976333217816) (lf 7046832167) (lf 7046832167)) (node (lf 59928551710789) (lf 9150611991234194735176) (lf 59928551710789) (lf 59928551710789)) (node (lf 7047258185) (lf 720658410730946582) (lf 7047258185) (lf 7047258185))) (node (node (lf 1187981) (lf 119852807421963) (lf 1187981) (lf 1187981)) (node (lf 3959840803) (lf 954868679756480564) (lf 3959840803) (lf 3959840803)) (node (lf 46734814781461) (lf 1103466580228128776) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007269) (lf 999890383721447462) (lf 2007269) (lf 2007269))) (node (node (lf 83418980840614172431630340) (lf 1008908580441292858) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115691405487) (lf 9150485880549023481910) (lf 106115691405487) (lf 106115691405487)) (node (lf 104576584825608357357895706) (lf 5903624711100845686792) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17249067201)) (node (node (lf 4228112407) (lf 1035944471588290644) (lf 4228112407) (lf 4228112407)) (node (lf 125907840344261) (lf 9150611983537613340730) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305049) (lf 1071931485487693832) (lf 15101305049) (lf 15101305049)) (lf 3260715))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (node (lf 1532075) (lf 1026930672914726936) (lf 1532075) (lf 1532075)) (node (lf 14832738445) (lf 8412724216084984234060) (lf 14832738445) (lf 14832738445)) (node (lf 1648386740299874350) (lf 828753601236353050) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1302673) (lf 102258474123275) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 1008918473160097844) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9002984002601856041108) (lf 1103492968776024076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023655) (lf 972886383511928902) (lf 2023655) (lf 2023655))) (node (node (lf 18143619768341) (lf 1008911876090232843) (lf 18143619768341) (lf 18143619768341)) (node (lf 9371810785588751548590) (lf 9150566945342316298294) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 6510321749) (lf 7969669054559328321544) (lf 6510321749) (lf 6510321749)) (lf 3514795)) (node (node (lf 53330676293657) (lf 1144034161180262490) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217785703672605851654) (lf 8412634137495366893632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007363) (lf 765688909446594572) (lf 15504007363) (lf 15504007363)) (lf 3440955))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 1144030862041055256) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 9150593983432754987092) (lf 16040714439) (lf 16040714439)) (node (lf 17248936113) (lf 855771897110446112) (lf 17248936113) (lf 17248936113))) (node (node (lf 2214731785) (lf 126452897726516) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925158) (lf 1026943867054456884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004269683425430) (lf 1103490771363348516) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1007707) (lf 1071964470836527172) (lf 1007707) (lf 1007707))) (node (node (lf 10671579283) (lf 1008916276754251848) (lf 10671579283) (lf 10671579283)) (node (lf 141300197695649) (lf 8265006138411358617658) (lf 141300197695649) (lf 141300197695649)) (node (lf 12913153249393756454942) (lf 6494001586253917896712) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260687)) (node (node (lf 87650737709102135901454371) (lf 1117018060974129252) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 48933166964745) (lf 8486511185782886891584) (lf 48933166964745) (lf 48933166964745)) (node (lf 134155788370116) (lf 675621314945531924) (lf 134155788370116) (lf 134155788370116)) (lf 3211591))) (node (node (node (lf 900799099506311300) (lf 3489857547) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450033) (lf 954863182198259764) (lf 1450033) (lf 1450033)) (node (lf 1008919579920498832) (lf 9371981937213971415130) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2007267) (lf 855785095410728998) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 981884780365135883) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957909018) (lf 8486340043499488362550) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101272277) (lf 134701986414640) (lf 15101272277) (lf 15101272277)) (lf 14093884496544365527102)) (node (node (lf 14832378005) (lf 1008918475777507404) (lf 14832378005) (lf 14832378005)) (node (lf 14161633475) (lf 9371864826031473524794) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 1071957875511640072) (lf 1843297) (lf 1843297)) (lf 3162395)) (node (node (lf 6912532515) (lf 116553870114840) (lf 6912532515) (lf 6912532515)) (node (lf 972888033719779464) (lf 8043735289215570313288) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 135805726941351) (lf 909828289731313684) (lf 135805726941351) (lf 135805726941351)) (lf 3473749)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 7046733833) (lf 900825483422728216) (lf 7046733833) (lf 7046733833)) (node (lf 12249052438445024641036) (lf 9372062992111659581512) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040681643) (lf 747680008495218710) (lf 16040681643) (lf 16040681643))) (node (node (lf 1679501) (lf 125351036649483) (lf 1679501) (lf 1679501)) (node (lf 12282388627) (lf 1035933474257109044) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 1103475376321282056) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147495) (lf 972878686393663536) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 1116994970222805003) (lf 1237015) (lf 1237015)) (node (lf 106115691372703) (lf 8265060179407863906358) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245066955) (lf 7231790284410349322248) (lf 122610245066955) (lf 122610245066955)) (lf 2105569)) (node (node (lf 10805829783) (lf 1117009263874179083) (lf 10805829783) (lf 10805829783)) (node (lf 125908377247941) (lf 9372062984415078187066) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101272225) (lf 828747003226963980) (lf 15101272225) (lf 15101272225)) (lf 3375413))) (node (node (node (lf 2483200005) (lf 3424627) (lf 2483200005) (lf 2483200005)) (node (lf 11879669901) (lf 954875276826345496) (lf 11879669901) (lf 11879669901)) (node (lf 7449731147) (lf 8486529206778466173004) (lf 7449731147) (lf 7449731147)) (node (lf 1958095) (lf 738678306798600224) (lf 1958095) (lf 1958095))) (node (node (lf 1433739) (lf 109955995041803) (lf 1433739) (lf 1433739)) (node (lf 101717107957927) (lf 1144026463994478644) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564352151) (lf 134700107366420) (lf 14564352151) (lf 14564352151)) (node (lf 13872496543863466164312) (lf 999917876880851032) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 48930482233367) (lf 1116998269764829248) (lf 48930482233367) (lf 48930482233367)) (node (lf 9371806279240076607646) (lf 9150593966940080570422) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832853205) (lf 6125039683181291503624) (lf 14832853205) (lf 14832853205)) (lf 3211529)) (node (node (lf 12953329823) (lf 1026943869403299936) (lf 12953329823) (lf 12953329823)) (node (lf 13490512067) (lf 8043735284817523802176) (lf 13490512067) (lf 13490512067)) (node (lf 1876069) (lf 7453376395475658784780) (lf 1876069) (lf 1876069)) (lf 3350935))) (node (node (node (lf 581639) (lf 3506557) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 1144034160575987736) (lf 7449468967) (lf 7449468967)) (node (lf 15101190345) (lf 9371972926716181774420) (lf 15101190345) (lf 15101190345)) (node (lf 1007735) (lf 891800694129475616) (lf 1007735) (lf 1007735))) (node (node (lf 10805715085) (lf 136348770959412) (lf 10805715085) (lf 10805715085)) (node (lf 9076653868811560468630) (lf 1035953265466703924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 134702523793446) (lf 53332287332425) (lf 53332287332425)) (node (lf 958573) (lf 8781650087062056714310) (lf 958573) (lf 958573))) (node (node (lf 14698111123) (lf 1035937872303685643) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231053472) (lf 7527172404258653405242) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123710025195679) (lf 7969741112153366380552) (lf 123710025195679) (lf 123710025195679)) (lf 3195157)) (node (node (lf 15235063971) (lf 1117019160485757030) (lf 15235063971) (lf 15235063971)) (node (lf 57729259970569) (lf 9150611986836148224064) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 7231844334202947633172) (lf 1892455) (lf 1892455)) (lf 3342663))) (node (node (node (lf 106507) (lf 102258473893899) (lf 106507) (lf 106507)) (node (lf 12953460911) (lf 1035927976698888244) (lf 12953460911) (lf 12953460911)) (node (lf 6107586579) (lf 9371972933313251541088) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 972878685722574886) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 1035927976698888203) (lf 14161191059) (lf 14161191059)) (node (lf 105015911276699) (lf 7822284278442500816950) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711950553) (lf 16443179112) (lf 16711950553) (lf 16711950553)) (lf 141304358887615)) (node (node (lf 120957017735316) (lf 1117004866834595916) (lf 120957017735316) (lf 120957017735316)) (node (lf 46734412161093) (lf 9150539925943575281722) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332555800609) (lf 7305793433487435923464) (lf 53332555800609) (lf 53332555800609)) (lf 3178785)) (node (node (lf 88859811120685952352403462) (lf 126450682724376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 9150539933640156676168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108016365720846502) (lf 882786897804951572) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3227993))))) (node (node (node (node (node (lf 155659) (lf 3440987) (lf 155659) (lf 155659)) (node (lf 1035927981061849222) (lf 1026920777309929496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980291) (lf 9150566955237920948296) (lf 13758980291) (lf 13758980291)) (node (lf 57731273498697) (lf 972858890352525332) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1269899) (lf 109960491499544) (lf 1269899) (lf 1269899)) (node (lf 1450129) (lf 954865381221548084) (lf 1450129) (lf 1450129)) (node (lf 1794259) (lf 9371981942711529554020) (lf 1794259) (lf 1794259)) (node (lf 1108019663920054450) (lf 855775195645329446) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161240211) (lf 900822189115768890) (lf 14161240211) (lf 14161240211)) (node (lf 102816283967642) (lf 9150449851752004452406) (lf 102816283967642) (lf 102816283967642)) (node (lf 136904298930377) (lf 107759992111172) (lf 136904298930377) (lf 136904298930377)) (lf 1153061708850118878)) (node (node (lf 2214846491) (lf 981901273039798283) (lf 2214846491) (lf 2214846491)) (node (lf 97926681115941660810297348) (lf 9150566947541339553850) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401323098144) (lf 8191246156226359771144) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3227943))) (node (node (node (lf 1597579) (lf 3506533) (lf 1597579) (lf 1597579)) (node (lf 1342097980609806346) (lf 1026926274868150296) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14832738507) (lf 9150539935839179931724) (lf 14832738507) (lf 14832738507)) (node (lf 15168258218) (lf 101165136936982) (lf 15168258218) (lf 15168258218))) (node (node (lf 253963) (lf 136347495104523) (lf 253963) (lf 253963)) (node (lf 1387172460461703204) (lf 1008916274136809524) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 119311307530389) (lf 1103490769484300296) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114800375) (lf 882809992917844030) (lf 17114800375) (lf 17114800375))) (node (node (lf 10256632912558071889926) (lf 918839882200645643) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015911309471) (lf 8265096208204882935862) (lf 105015911309471) (lf 105015911309471)) (node (lf 999920078253867162) (lf 666607518621007880) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195139)) (node (node (lf 14966579355) (lf 1008926169741606923) (lf 14966579355) (lf 14966579355)) (node (lf 7822338331541218279556) (lf 8412616123096857378880) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913040483) (lf 8191048000041778364428) (lf 6913040483) (lf 6913040483)) (lf 3522869))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 11812552844) (lf 1117004865827602456) (lf 11812552844) (lf 11812552844)) (node (lf 1695943) (lf 9372062994310682837068) (lf 1695943) (lf 1695943)) (node (lf 17114718383) (lf 747685506053357600) (lf 17114718383) (lf 17114718383))) (node (node (lf 1433759) (lf 119855827861556) (lf 1433759) (lf 1433759)) (node (lf 101717107859607) (lf 1117009263874179124) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564253847) (lf 1103492969715548186) (lf 14564253847) (lf 14564253847)) (node (lf 141303956054201) (lf 891817186803892286) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 48930482233353) (lf 918844284475113544) (lf 48930482233353) (lf 48930482233353)) (node (lf 1441187619047604256) (lf 9150620988537844842550) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843421) (lf 8191075019440519381000) (lf 1843421) (lf 1843421)) (lf 3195149)) (node (node (lf 123708011454609) (lf 1117015861950873696) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503843527) (lf 9371900858127027437632) (lf 15503843527) (lf 15503843527)) (node (lf 59930162274341) (lf 5903633724897170210836) (lf 59930162274341) (lf 59930162274341)) (lf 3522881))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 16040468655) (lf 1035953265466703896) (lf 16040468655) (lf 16040468655)) (node (lf 13758963857) (lf 8486511200076538052698) (lf 13758963857) (lf 13758963857)) (node (lf 1007699) (lf 828759099465662500) (lf 1007699) (lf 1007699))) (node (node (lf 1187977) (lf 837769590141796363) (lf 1187977) (lf 1187977)) (node (lf 16644513974) (lf 1144050653250650164) (lf 16644513974) (lf 16644513974)) (node (lf 66526426865689) (lf 1103500667370799146) (lf 66526426865689) (lf 66526426865689)) (lf 2007261)) (node (node (lf 10805797013) (lf 1144024264971190283) (lf 10805797013) (lf 10805797013)) (node (lf 5033746499) (lf 9150485882748046737466) (lf 5033746499) (lf 5033746499)) (node (lf 14967070927) (lf 7231916385199915925512) (lf 14967070927) (lf 14967070927)) (lf 3227927)) (node (node (lf 15235113123) (lf 1144050653854679160) (lf 15235113123) (lf 15235113123)) (node (lf 110514274869385) (lf 7822338331533634011208) (lf 110514274869385) (lf 110514274869385)) (node (lf 61029808136231) (lf 828753600833699860) (lf 61029808136231) (lf 61029808136231)) (lf 3293515)))) (node (node (node (node (lf 548883) (lf 3211615) (lf 548883) (lf 548883)) (node (lf 2617548809) (lf 954865381221548056) (lf 2617548809) (lf 2617548809)) (node (lf 14698504387) (lf 9150593976835685220424) (lf 14698504387) (lf 14698504387)) (node (lf 7047274569) (lf 828750302432985110) (lf 7047274569) (lf 7047274569))) (node (node (lf 1206973497100812292) (lf 116557292929048) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3959857203) (lf 1116994970222805044) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 1103458883646619656) (lf 14698569875) (lf 14698569875)) (node (lf 958549) (lf 8191246172719034187814) (lf 958549) (lf 958549))) (node (node (lf 46732801155093) (lf 954865381221548043) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823350956087) (lf 8265042165009354391606) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232909840411) (lf 134704670769240) (lf 52232909840411) (lf 52232909840411)) (lf 17249067257)) (node (node (lf 2080595991) (lf 1026937272333533268) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 9150593969139103825978) (lf 125907840311491) (lf 125907840311491)) (node (lf 17248821471) (lf 972852293282758664) (lf 17248821471) (lf 17248821471)) (lf 3162411))) (node (node (node (lf 7158066364012550996100) (lf 3162479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433771) (lf 954873077803057176) (lf 1433771) (lf 1433771)) (node (lf 121509793849485) (lf 8486484170782192386124) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438291535) (lf 891795196571336726) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 81605370723245044590002182) (lf 100064618266676) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 1144024264971190324) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 1103466580496564236) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783975) (lf 891820490707484740) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282159251) (lf 981890277923356683) (lf 12282159251) (lf 12282159251)) (node (lf 140200551833775) (lf 9371900852629469298742) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510321755) (lf 828744803935240200) (lf 6510321755) (lf 6510321755)) (lf 3318163)) (node (node (lf 8191210140627843104918) (lf 1035947767908483083) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172896167501956) (lf 7822338327135587500096) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369789635) (lf 7453232280287582666764) (lf 15369789635) (lf 15369789635)) (lf 3522871))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 1026937269984591896) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 9371927890719907987540) (lf 14966972619) (lf 14966972619)) (node (lf 17114718415) (lf 972878685319921696) (lf 17114718415) (lf 17114718415))) (node (node (lf 1140957193) (lf 123154631229492) (lf 1140957193) (lf 1140957193)) (node (lf 100617327796375) (lf 1035947767908483124) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568621060294) (lf 134700912672800) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1121531563521802424) (lf 8191327254005001420868) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10404224882845061103626) (lf 981894678989979720) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691323553) (lf 7527136375461634375738) (lf 106115691323553) (lf 106115691323553)) (node (lf 1826911) (lf 828752500516749320) (lf 1826911) (lf 1826911)) (lf 3162383)) (node (node (lf 2886000675) (lf 1035953267681312868) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 9150566950839874437184) (lf 57729259987013) (lf 57729259987013)) (node (lf 107598678076771388835266596) (lf 7231799298206673846292) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227973))) (node (node (node (lf 79791760533807327459983364) (lf 126452897726475) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819226791) (lf 1144040757645852696) (lf 12819226791) (lf 12819226791)) (node (lf 15101141137) (lf 9150612001129799385178) (lf 15101141137) (lf 15101141137)) (node (lf 679987) (lf 828755801064947750) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 954863185621057590) (lf 1204243) (lf 1204243)) (node (lf 34638576115739) (lf 8043618185729653817398) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426767385) (lf 1103490772168654896) (lf 66526426767385) (lf 66526426767385)) (lf 14093884496544902529118)) (node (node (lf 14832328853) (lf 981896878013235276) (lf 14832328853) (lf 14832328853)) (node (lf 15235326147) (lf 8265060181606887161914) (lf 15235326147) (lf 15235326147)) (node (lf 17114587343) (lf 891813890416492552) (lf 17114587343) (lf 17114587343)) (lf 3408153)) (node (node (lf 15369281669) (lf 105557411659800) (lf 15369281669) (lf 15369281669)) (node (lf 13490495625) (lf 8486421118188385828936) (lf 13490495625) (lf 13490495625)) (node (lf 131407143526567) (lf 8191102047635353419796) (lf 131407143526567) (lf 131407143526567)) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 7046750217) (lf 1035930175722176536) (lf 7046750217) (lf 7046750217)) (node (lf 42336231399437) (lf 9371972920119112007752) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121032777) (lf 828753600967917590) (lf 8121032777) (lf 8121032777))) (node (node (lf 13758505101) (lf 123154362794008) (lf 13758505101) (lf 13758505101)) (node (lf 3959840787) (lf 981890277923356724) (lf 3959840787) (lf 3959840787)) (node (lf 51133264076821) (lf 1103469878763061256) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007253) (lf 8781650069469870669862) (lf 2007253) (lf 2007253))) (node (node (lf 14295408787) (lf 1026922976333217803) (lf 14295408787) (lf 14295408787)) (node (lf 106115691405471) (lf 9371846809433940754486) (lf 106115691405471) (lf 106115691405471)) (node (lf 104576584816600607743361050) (lf 6124985639985762959368) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2105593)) (node (node (lf 6375596055) (lf 1035944469373550603) (lf 6375596055) (lf 6375596055)) (node (lf 125908377215173) (lf 9371972912422530613306) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709890961569) (lf 7453160222693544607756) (lf 123709890961569) (lf 123709890961569)) (lf 3309867))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 12550791339) (lf 1035937872303685656) (lf 12550791339) (lf 12550791339)) (node (lf 990904631520952460) (lf 8486511192379956658252) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503584176538181550126) (lf 101165405372442) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433745) (lf 105562176487476) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578646) (lf 1026932871938015284) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002017000365523092) (lf 1103472078591655956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 108864000032838) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 1026926274868150283) (lf 13745439023113) (lf 13745439023113)) (node (lf 9371810785588751548574) (lf 9371927874227233570870) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6510321741) (lf 8191029983444245594120) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 53330676293649) (lf 1144034160575987723) (lf 53330676293649) (lf 53330676293649)) (node (lf 12027736542807803314182) (lf 8486421113790339317824) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15504007331) (lf 101164465848332) (lf 15504007331) (lf 15504007331)) (lf 3473723))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 1008926169741606936) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 9371954912317672259668) (lf 16040845519) (lf 16040845519)) (node (lf 1958065) (lf 7305793446681575456800) (lf 1958065) (lf 1958065))) (node (node (lf 3288473609) (lf 126450682724363) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925142) (lf 1035951066443415604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568620961942) (lf 134701181108260) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1007675) (lf 8191327255104513048646) (lf 1007675) (lf 1007675))) (node (node (lf 12550660251) (lf 1026930675263766600) (lf 12550660251) (lf 12550660251)) (node (lf 141300197630113) (lf 8412580091001303466042) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101321435) (lf 828753600028393480) (lf 15101321435) (lf 15101321435)) (lf 3293455)) (node (node (lf 11208532131) (lf 1117018059967332363) (lf 11208532131) (lf 11208532131)) (node (lf 57729259986953) (lf 9150593972437638709312) (lf 57729259986953) (lf 57729259986953)) (node (lf 134155788370084) (lf 828747003763834900) (lf 134155788370084) (lf 134155788370084)) (lf 3227975))) (node (node (node (lf 109960357789828) (lf 9328558104) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362477615) (lf 981884780365135924) (lf 4362477615) (lf 4362477615)) (node (lf 1728595) (lf 9372063002007264231514) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 882806693175001126) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 1008906381149601846) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957843482) (lf 9150422830154240180278) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14564368585) (lf 134702926594110) (lf 14564368585) (lf 14564368585)) (lf 141304358953199)) (node (node (lf 14832377997) (lf 1008918473160097803) (lf 14832377997) (lf 14832377997)) (node (lf 15235375299) (lf 8043735281518988918842) (lf 15235375299) (lf 15235375299)) (node (lf 53332690051161) (lf 7969849198544423469064) (lf 53332690051161) (lf 53332690051161)) (lf 3195163)) (node (node (lf 3691372583) (lf 119852807651352) (lf 3691372583) (lf 3691372583)) (node (lf 1663051) (lf 8265096218100487585864) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 972878684514615316) (lf 131407143297191) (lf 131407143297191)) (lf 3490133)))) (node (node (node (node (lf 1335431) (lf 3375461) (lf 1335431) (lf 1335431)) (node (lf 7046832137) (lf 918839882200645656) (lf 7046832137) (lf 7046832137)) (node (lf 12249124504285601153036) (lf 8043735291414593568844) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15235375275) (lf 855785094336987158) (lf 15235375275) (lf 15235375275))) (node (node (lf 139275) (lf 126452897726488) (lf 139275) (lf 139275)) (node (lf 12550824099) (lf 1116998268757737524) (lf 12550824099) (lf 12550824099)) (node (lf 102762974708232082422267924) (lf 1103478674856214536) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147447) (lf 101166881767472) (lf 8121147447) (lf 8121147447))) (node (node (lf 30238247673875) (lf 1116994971498381370) (lf 30238247673875) (lf 30238247673875)) (node (lf 140200686117047) (lf 8412634131997808754742) (lf 140200686117047) (lf 140200686117047)) (node (lf 122610245066907) (lf 7305577260705321746440) (lf 122610245066907) (lf 122610245066907)) (lf 2105537)) (node (node (lf 12819112095) (lf 1117009265149542484) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289221) (lf 7527172407557188288576) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345441441) (lf 7010456379322219577356) (lf 141302345441441) (lf 141302345441441)) (lf 3391797))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 11476967565) (lf 981896874993221656) (lf 11476967565) (lf 11476967565)) (node (lf 6375989319) (lf 9150611993433217990732) (lf 6375989319) (lf 6375989319)) (node (lf 1958063) (lf 6494001599448057430048) (lf 1958063) (lf 1958063))) (node (node (lf 1695883) (lf 112159246352436) (lf 1695883) (lf 1695883)) (node (lf 101717107957911) (lf 981901273039798324) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967054535) (lf 134702523662358) (lf 14967054535) (lf 14967054535)) (node (lf 1693419988264583272) (lf 118759604682840) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 48929945346057) (lf 1116998268757737483) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581121) (lf 9371954895824997842998) (lf 1581121) (lf 1581121)) (node (lf 14832853197) (lf 6493974564656153624584) (lf 14832853197) (lf 14832853197)) (lf 3227913)) (node (node (lf 15100813471) (lf 1026943867054456843) (lf 15100813471) (lf 15100813471)) (node (lf 13893181639) (lf 8265096213702441074752) (lf 13893181639) (lf 13893181639)) (node (lf 59930162520133) (lf 8191264172823892541452) (lf 59930162520133) (lf 59930162520133)) (lf 3375425))) (node (node (node (lf 1122439) (lf 3539325) (lf 1122439) (lf 1122439)) (node (lf 7449600047) (lf 1026943867054456856) (lf 7449600047) (lf 7449600047)) (node (lf 1695945) (lf 9150621005030519259220) (lf 1695945) (lf 1695945)) (node (lf 974947) (lf 972865487422292000) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 139647037456436) (lf 11879456909) (lf 11879456909)) (node (lf 136902151184567) (lf 1117018059967332404) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769429) (lf 101166210834470) (lf 66526963769429) (lf 66526963769429)) (node (lf 893021) (lf 972888577166475338) (lf 893021) (lf 893021))) (node (node (lf 14698373275) (lf 1117002667811340360) (lf 14698373275) (lf 14698373275)) (node (lf 1153027619828400288) (lf 7822320309438543102010) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101321423) (lf 8191102041038283653128) (lf 15101321423) (lf 15101321423)) (lf 3227925)) (node (node (lf 11476983971) (lf 1117019159478976523) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745161) (lf 9371972915721065496640) (lf 57730333745161) (lf 57730333745161)) (node (lf 61029942616135) (lf 7969714097152671875092) (lf 61029942616135) (lf 61029942616135)) (lf 3457353))) (node (node (node (lf 221195) (lf 102263909990424) (lf 221195) (lf 221195)) (node (lf 1450159) (lf 1116992771199516724) (lf 1450159) (lf 1450159)) (node (lf 1745107) (lf 9150621011627589025888) (lf 1745107) (lf 1745107)) (node (lf 2023603) (lf 999900283486847014) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 1116992772206690358) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 8043645207327418089526) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885001) (lf 1103500668712976446) (lf 16711885001) (lf 16711885001)) (lf 141304358756543)) (node (node (lf 120957017735308) (lf 1117004865827602443) (lf 120957017735308) (lf 120957017735308)) (node (lf 55530505183301) (lf 9371900854828492554298) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457348696) (lf 7969876220142187741192) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211553)) (node (node (lf 127005875298467) (lf 136347495333912) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175202411205714526218) (lf 9371900862525073948744) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1108012517094375590) (lf 7969885233938512265236) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3277145))))))
set_option maxRecDepth 524288 in
private def p34180 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c7a046d18d261b42208c08b0821175e34a85d68407018c101420780c6081a102c06304090826031820889671a5c25943c980ca0f22099c061026501e602f80788bb71a542ed45d98d2a176225cc697097112d634b84b489631a5c25844b78d2e12da03ac05f00e91b2e34986ca8d9f1a4c36746cd8d261b32815c6a90d913c5e0228f169e37011c78d420b80c6082a814c7130dd1409e1398fc4a04b06747ccc0611f31403e03f900ea04716e4017502180c20674099501f89fe3ca21a0c0d90681407602080db1e39406e2b99019890e14aa3cac63b0e221c323bdc7950ef53ce60228f388eeb213c3ba501781e204d40915015810e069c805501383d63bea808c19d01991d5602f804500e902be3aa80ae9e3f011478f500f81e6053a806c0ed088e0332805c0ed201311240664341868206e2803c58d09a91f8e3e9873a8faf051c0dd47638faa1d5e42887e28ea7022413080cc8e9f0a1c06647258e4a1d8a001c0af0e9e1d4c427883f0e761f5c0378003076518de0578757102220cc31b5005812a092a801c46b01991d663ac80aea00312b4284412580ae04ec0924fff8e9e02ba41dc857107619c27fec057006e0f740374ffb813a09227fcc7670ef13e8600880af1f421c9a3cbc8110f2d1f3e41f87ce9fef07c47fac1d9048d1f763de87dc8ea31d440574fa385e202bc7d1814e9fe70a141234ff180ae033c047806f1fdf1cfc3a4422585e208927eec68b1fb93fb618683428f67215c3d94feb8ece1e023cac8310f293fa642287c29fcf012c0c04fe584c6080a7f1c6bf1fc31b84421885710a91e3641b878c8d831a2c23c84e70a621b0239ac7350fed3f7e7a185809fbb1a6c35f4fdb90ca201642b88049fb31a7c35f82b5042a0d0a7ebc2751ee318b432d47b19ee21ec2422c84710893f563ab80ae9fa713e417547f190ae1fc27e8c691051e0aa27e7c3431eef3ddc3d84fcd851e0a9a7e5c1a506793f263028efa9f8f0a4c18882f490c3218c4308f7e8ebb1d74428873c9f8b112c0664fc388ae15ca7ddc6911f753f0603081a9058604ca7ddc28f1f751e4611380af1f421e423c7c84f0f1d1e1e41f87869f7f1e0439fc83f0e7d3ef602c81248e5701643954fbb854e3d8417a4fb990c61ec27c4c0eb0b3a07227bec691054e3df435f4073808601ca3a3c8510e8d1bce7c486f29f6f1a2c7c48f7e8e731ce44308f649f6b21443c84fb3838a0d7a398c7dd015e1cc43ac4fb18ea602ba7d7c83f0fad01c602180709f5b022c7d5c44501991e6e3cd80ae8e5f1cbc0574767907e1d9a3cdc767107e1d4a397c7550ed2048a395c0af0ea61cac3b3812a84f709ec397879a9f53213c3b14f9d80b23e727c9c0af1f261cea7d3c3e507513e9613782d88eef21443bb47d3909e1f4a7d1c7771f4321443a847258e4a3e7e3be81ba9f3b03d47cdc0af0ea61cac3b381249f3303dc0994f978efe3e56428875c82cb021c07f81649f27213c3a7407780be01da7c8c4ad02353e3e031826f03ae08127c6cef30d793c260238f089f171bc47c4c8610e72214e42986e09deb021c0b243378d363bd219ac337018e0cd27c3c7110c821c223d7c6970726152425847378e6e1eba7b0cf610f613e1634b84f90d9907860f081e30d0d1b0624e87f70d821cd639a884a9f071a5c3744f818d3a182c35e4f7f8d363d927a6cf4d0f613df6421879f90ae1e7a399c8450e661f0c1a14f6784ea0d0a2c1c6e10b063d9c42a4f7b8d5a1a4c38d82df0d991b2634987170d913de6795802e9eef1ce43df4f758d461bca7b9c1b506893dc639c87bf06893dbe1a282b71edb1efc3d4c8630f513dae2bf8f698fe23d9e42b88169ecb1b4c37947a18f420d1439987c29ec721847b0c8630f393d7e2a586e89ebb0aa4796c6e11e5a1e827adc68b0d813d6629f86e89eaf1c6c7a54f55851a07e415a483d907a19c23f9c8470fe53d4e35387088ee71cd43b94f51901620743dc4f4f8fde200e43188029e9b218c4204f4b8d261b227a4c7330f5a0ada7a3c8470f410a26144828101991c8e33a8efe88fb11e423e838500221f2c42787229e8b15fc7a1c845108e20622eac6950ba93d0638786ca9e7f1a8c18782b49e7b005c01583a69e77076c0ec83069e73017c07280708b430dc42d04f378d561b3a79ac7150dd13cce03286b5079101ce02f80e300e53cc63ec876990621da2797c6e110463cb642388589e57076c0ee868689a31ad42688065089a0f22794c6ab0d913c9e02f80eb07e601ca792c45701993c8e33d868109a51b4638d86d09e4315442c14f1f81c63c7602f80709e37038c02f83f100e53c6634986d09e2f017c07280748b43022c226841089af135c33e84d08b3316842cc86e89e2b163c2c486e89e27134c26886b51e213c1e045836b1e0d3c46223806507ca0da41e44f0f83421644786c4490ae53c2e02f844707d60f22784c05f01ce0fbc0394f07884a11142084f058dc20d0c42a88570f813c0e34f84ed0d813c0633b8eff8a9a1ba277ec5110dc2200c43188529df71a2c35f85cb1df3210c410c85710413bde2a286e888df14bc289445d88ba11bc0664ef58d7e1bc4779c8411de3218c4304eef8d16185c27486c29ddb1a2c34f86c09dd7120c242802e9dd31a2c3608663054d3b9e36b829306160bca105c1df04d2082a35ec68b0d79) (ReplayFast.packedGroup 6 0x15444d7910582be149a881c3970ba944062d8802ea1ff152c25850fd935e43ee2a88514a1f301fc04184770902145c4d750f78fee212c7ad50f580fe020c8568479100e1fcc24e50f38cde0be286dc54105f2436c29350f1883e2794877c69b1eb543b61358338a1d7210c7ad50e98e3e1ba2873c81710321fc4422849d0cc23d6a872c1b50b0d107e388841ea1c70aa446b50e1823212da86fc5b10b5e00ba86ec4df093a042c0c181b10b0d436e0af8918a1b3057c86bc4870a4d107e20f89c30ac2435a3a7c27f0e9d435e31d9032a15b14c485650b18c8e191485850d58c8e0332869cfe90689433e27a85a2a18b136c7ad50bf80fe020c296853b0a86434a20fc41f0dbe431485f87b9101601fc041854b0a82434a85fd0cf13a21ac403f80810b5a18ec3848623061208d485f50d3935e42b44cb50d186120d12867d0c5083e18ac2a6897aa18b431448c86e90cea18ec866c2350c45431620f86df0d6201fc041807d0102430c4e8862b12f618ec04e87070e121ba465a854f0612102417b89af0f72202c28a50c38d2a1ba220fc41f0a5a14d47c1441f883e430c4d790c512321ba433b815f0ad2149a865c5ad0bad431686286d700fe020446b90c990a60a3c7dc82f8a18f3f8435e50c58d22235a861c6d5083e01fc04190c3215a3e0e7c18996a187200c42986890dd1430611a8300a17f0bdc48c441f80fe020c03e854b0a8215344cb89af12f642b440487eb083d42f631d8708a177235c85cc28f05f142de28286c8a16b3f847ad50b3889242c623980cca15f1c8437450ad88f2145a7e5c26b05fe3f2a855c083087a2072854c53f0a55429e02781f0a14b1d1c3ea5009834203ac80450a380720164068808f107e3ea43a250a18d2a07c284fc5b30c4142762a38182a13700dc1e883b521331f8c0374dbd9b86179c6de50978ace121c2925095832a0ac40915093890e14ec2ab8524a1230fcc03c50238b76408a2f9c5ed0be61a1a847c0850301423638c86e89f47020412b8fa2a1173eec1d3508982ee4172843c4470791421623f84b0a1071b2417550818b22072283fc6b10e261584385507d80de3fbe7f78090a0f7046c2a5817ea0f306ac09950778caa1ba283ac64f0e0d41ce2d685d4a0e318ec312501180c24042837c747011d41b612c8fb0a0d7032c23a506981d2166423a50678e2a1c22832c1ad066508ae2a486e8829f0bc412b87750f1e053c006822a829f0bc40c8814ea0c70ce419d906185320c1a82fc3170199417632c86e8a0b709940d6900aa0b306b479250578b66189a82ac4f70f5f11fc3d7505386c60eca813c1a900c2409a828c1bb01221d1c3bf4f2584e63c92827c5ad0c4d41363af8748a0970a3c17950499f9a3d84179504787e201da822c73b20873ea48175041805a07c281fc2a70f3e1f041a140119f7a1da4008503d888e11d281dc369074d40e601683a8822320e408850378af606ec7f5cfeb1f7940d624c81129f3f20747cf4ff99f7a3fe40a84635902218d216dc793031e03d416d50338d621c1a818c1a91f3140be0c780f51f79407e01c808ea02f0e542ea500d8e0a09cc19d4fff9e5e173a092c76702493fc61b483aa9f8f1d9c7de4fbb86de0db434346fd84e61bf419d4fb78e261ac42b087069f3b1ea43ce4f7581c63cde0218f1c9e53206c2bf486381d611d242fc41b0fda21523c4c7890ed204aa42ec6b905b9216e35c82d485b71d9c09542d385a619fc16d485981ea04aa379c1931f3911f636986f288f711ec23e44d189a2134a112c0810449215e3698fb690a301f47f843378da60cda427c6931e51211e3498f36907f062480b483d80ca4032092c189024920e636b8fba906f1b5c7e348358da63dd2037c05700dd145636a85148a231b5428845cd8d1a17322e7c68d0b9d053e03f814e812701f404942278102089a0a8c07f02a10ede02e83b6876b01741da408f80fa023a1ffc08307fd0ece02e83b2877701741dd43b980ba0ee20fec05b03f904ae02c812a824f0164093412980b204a2091c05902450ff604183fc812301f404842ab8d220aaa154c69105510ab634882ac893f1a3c24f44a38d1e128a250c68f09411276347849c854f1a44153422b810208aa200c08308011afe34586be8ddf1b4c37742f38dae0bca28bc6d50a2d144e36a851288df1b5423742f98dae0be217bc6d705ed0bd636b82f48d871a2c361449b8d1e126a378c6d30de11bd636986f484530204114415380fe054a2e8c68d0ba1172634685c88b971a342e548338d26407a038c06100e120c6423883c9057211c41547ad908e1eb23b8c8470ee1208e4238822905f215c41c47e990ae1fa2394c83f0e511ff641f87fc8ebf20fc3af481d909e3ffa3f0c84f105d1f2642787e08f8f1f243e347bb8f921eea3d3c7c90f4d206e40e881a9017207440547f7903a1fda3f6c81d0fd920b641b882c8fd720dc3f547df906e1f7a412c837104919c6431867083ab218c0ea47bd8f7a20d2409c7bd102520063de88008fa31ef43e84811902220ca3ffc8310ffd1e0e41887828e4f214439347cd90a21f32370c85f0dc1215642e86e090732154370478590b61b82396c8590dc119c641c867083ab1e140ea40118e5a0042394c72900211c9e3938010a05b061c8074fe580c63f927e6c6911f993e163558f849e83)) (q (ReplayFast.packedGroup 6 0x460e04280150112009479a90a1049146063c288250b9145fe00a802503e145f615b917ba2e61afa7f9c08501123fca8bcc08b011241c28bac69f22e93d267a48866a2ef45cc15b51678f4e459a8bac2b71eb645ce39b884ca2e315842d1516f8aa2144a7cec69f05260aa47ce82b69edf1a7c149830b1edd45b601180bb026520c64188866a2d70a141af51699276126a8b3c84d0d7d459613481df0409458e131916183ae08128afc083087620728aec21f1d01456e12d81991f61456635086f0a2af067c066515581d2454e0d080cc9dd30d143e087c30f3e2114774486190c2210215cc061057145468a580cd010e0c1a366c2e90d56067c3665099a1320eca366c1c909fa1c6417086cc8573019426b42b38566198c15c514f8a1e0ff28a6c04f023540d601f9034a297022413580cca29309bc1015147893213c23aec3db093201bc3ae8112a28b041477a4f9b80b23e6a8a1c053005d45061418097048d44fe12781cd044d436e22085df07691e6e22690da825306243cd8128a27b069417f826b066544ee27a84fb074d44e67a387c2a26f05dc374513586260a64180513386223bb47798f64a263153404e8182a25f099419e512da0b60d7a895cef10ddd448e0fc8e74a1fb169c2e549df903621a24e1c71b0dd126be2a186e892f7150c25848a18e2e1b2a20fc8a1083e277c38b897a932f18ac89148d789621a042ea48a1a1fa26bc20f89df132e270c89584db0a5e43d446b88a0932f107c4ef90fd135e136c28188a1132e14c487a88d7821e235a895c4f9132d4486135833aa223120425850fd8a82107c4ef8cb58d2632d286dc371079142fe04e824a9f070aac33685ce875f1a443c243a5874a006c1d74cb58e2e1ba24f2c04d085a27461b583a692f7107c42789de92bb0a343d382a692771fdc42a49198fd610823d7c5510a5e1602231c53d090212ca20fc4631086107c4f28fdd0f5e184c4e84463900a1ebc4e8841f13ca01fc04189190dbe18ac4bd8463217e14fc87e89c288c724643d789d10c5625ec36f880508c6020c03e895d135e444449d86e9013a32d249dc7b3083e279403f80810e3e24ec887912092bb107c4f2807f010642b487d8997223a270a48cc41f13ca1a2c369882f1232270c38e8805217e25744d785311f05257648c89c30e3a201485f86e90cee1a5c86d89970a7225ea48cc7b310421ebc4e8846300fe0204895912d0a5e14dc29a89af12f6265c204847f215212dc0af837b072624644ae82f90c2219b42e4512d883e279434586d3105d44ae20f89e50d161b4c296882ea2531fc441085c9224f19ac24d51258a72448e1c18420a1f311fc27a84b28f5f43e44e1871d0f5e210c40290f9138642fc86151219232446618682f6a1f343e41bd9072a21f14fc04e815f030143e623187af10861fa440290f9132e14d426f87f1093619bc3cf85ad0bae07a415388d6a1f3107c4f2807f010601f488790f921f626bc29e84b706f60e7420e897aa21f14b42978537135e25ec24090c5873a12da3d7d0c512ba107c4f2869b0f5e270c2748f5aa2131ae426c50f18d720b5a862c41f13ca1a6c86287af1386118c20f89e50d363d6c26f8997072e42ee23f84b48f5f118c3d785472176443c4cb910921e1443e1cb84b8a177107c4f2869b218923f6146830f056d1ebe20f89e50d3625743d78f5a86db1a042eb85d500a60db41d347af88c6136c27189970a86170e23f84b288c723f44d787af132e446488784770d02123c246846313a2170c42190f08b87042c437807b0f661fc485d849f12320dec0af85d9009e3cec0174463a21e11dc88c85c30f5e265c29c897b0a6a270c085912110861fc424f838108c6257286dc7b32176436a887c5c30f5e265c29a89c311fa26bc296841f13ca448442188410f663bc485d891902be443c293854f1efd448687891198f5e265c884c4e71141438e20490928f5f23f44d784810b8614b408588d70f5e25ec29b89c3224224640af85570a4d1ebe46b88a111fa26bc24085c30a5a042c3d788430f3e3f4486dc91902be102429548fd8b8614b4085886f00f614bc2998531138625ec4cb8697022e046445088d70f5e210c3cf910905520a3447e84f508fe1ae425886871f7616ec01747af883e279434d8f5b09b613bc3d7895c8b87042c86d89c3223226bc87185c311ad448685d87b58f6a3d1c7e845c38a8e170c4cb911d8d2e44522e1c41f13ca1a6c03f8083215a11e44038f47108a1fcc15686bf094207a42e1837b0bb62742871d119135e042c20f89e50d161b4c03f808310a61cb44018f470a2e19bc8715119890e446486d911d1385447e11a8306a23b14ec20f89e50d161b4c4298fb921762464887815f10ae446e2a78526a233121c86d89c30a76155c292911113a2445e34a91158e3a1ba2888c62b2221444e2d68620a22310244bd510f861214ec20f89e502be0c0c33c82990dd223f4390830f127542ee03f80812175442e0e2835aa2130a2c871510786120c0a86dd107132e137c08590e70216441c4cb84df221243d44d7857f0a9e442c42187b30fe2127433790daa21b14fc2048524a1b701fc04090daa20b1504882510b883e2794883899709be43ba884d0f5090e26ba883c47f0216107c4f2869b0a96235c45084ed1eb6210c425879f10363f442bf89190a9e) (q (ReplayFast.packedGroup 6 0x184444d4eb3818202cc0e44e4b9d660f7c1ea8eb69c43388409d8e4a9d673ad41eb8ebe9d5f3abc1ee83d11d6d3abe75783d71d6549d603e803301221d243a28767103a07dc09150c588fe152486252738d6a4862938c69b0ddd49be35a85b30c0549b6204862082530ac412d8128a4d713a427588a4a4d31cc41dd52358d5e48d21fec76307f9499e1868f7ea4cb0d9c1fe52638d623b92930c84324bf1e7c153525d83d63f328d3d1a70d85496e06080b3039235e2826c091209a044a726cf411c99496629a8580a4af1c5c8db4d7980c2017c6bc52558a5e11f2929c73b0fa60eca928d0a50121493e35682df2379493608784a29eaf1aac7ab503f851a40fa921d02b12b548ae91582b8a1370d8c84d524180ca018426a5239a32e0a9a915c6ab1c361c3c7a54edda4563b9476e522b912e220c77284dd111d386e06280c100ca018470d85728c031804912c6ab0d9146e63558ee49b93018c030805f237234ac0a28dc8a373018c02f813f0272345a772c06500c211fc26a4edd9dba139427089549dbb262c275894a9d2f1c6c4194e9591ee07e44e04e33a47221e270dc48709a937ee6b8813d1a5d35e66a38d791a36018402f8ddb826a34ba6bcc0611a8e017c6a04d479a8e04ec0a08dcc9a8f376c09b8e0e8c0348ac27f8d470c011e263c481fc9abf0074009811a9a8f0314060857309821a4c45086c7018a02cc7ac84748c0313e435588a10c021aac032806109b21a0403185ff1af2357c00e8013023634dc71981370276378269bc06100be34dc70d8d469af3357c06080b300ca017c00e801303920d3416f811b1bf6361c6c98d791d2937ee0328e33026e37ec7048e0105623a562f188fa9c67018410b8e329c3704d46924d7980c2017c69b82b11af1357e031806100be00740098d5f1c3604dc08d8dee9d1f3b7474a8e8f0bbe3a5a76ecee51db6178476e4ee58bc6179c772512ba2562052300d22b0c0239348dc8879112e48ac45584db11020c3c41a886909f2206c912888e9c9b030c060806300c20b4c35682d9237a0a6419c4601912e48ac45584db0d26004c00f86c70d8a1804726887905be22040f892432432227c3508f6510d2206c2bf852d0dd139364558e4d0d461a4c374852d0afe20547788f710ddd39361578e4c8c0348ac45586c50d8e136c9208601050a2202300c2751156019403186570c02227c350924b10f2490c9248f64a487018c0309242a4970c3c41a92498686491e3e3886aa4831a4c439924111020b7c43c828d0d46017c923883510ca219c3cf87ad054e0ad410782111ad308346b4524786120d74922c6e902ee092a920c89700c6018419f82e12482490e184830d05ba0a6443d52418cb6092c316809d0dea222491fc8691e5314dc794523d8a82057c0be523b92aa220c0da8924a46b019403186410c0148ae9159234a47307e444f523788621ba291ac70f0d2648c2919d219113548c606280b3245f3bfc23a4d4d842a3532916c63b0cb548ae3878832a45334f410a8d3ea44f085c10f8e3ea44b14d42bf52238a821ba2910cdf31a32085c6f2521fa3123f4290ec29905b9393614282e09c470194030805f1c4635bc09d8e4c9e831a9c7a04e678426083c733521b91d607e44ad521980ca018c90bc5ab0bfd48560318061063e0b4a909c51b0821484630e861f0bf5483e14c8302a41b15040c1520b86c60f341d95209a1fe046a3dec0410f79411e0239046a40f11541e44e499c92084c72350758e2241d2902c0c901720722901c64b240316cc2fd51ff885a47f61b58410a3f703cc0a851f98d661c2228fc51f1de947de0f082028fcf0ffc31988110fcd21660c78858a3eb0d34180437789120ddc34351f38a4216827fcc18f01ea04d47fc47bd81b601d23ccc2270f321ef431951f18746013c2ec51b38ac23edc83f871309ea0fec8b891b3204a0b3423f8697099e12c478885ed0d0d47be0a682f4a3db210c41085c8a3d719043578706a3d31a7435e51e788fe479635c8686a3bf18ac8ef51e3808601da7c1c3811f06127c335866f0b9e465c1544f838fea1fe441287a71f054636330866323194616359831f2309478624385250f3613628efc37f0c2217228eec19f2295476e34d86bca3b319ac24a85cea3af102421b51d58b5617523f6c6070b4e18ac2e4841b0fda209a4e8c5d70baa014c4e851d38b5a08bc31151d18f0a1fac21151cf8d72133a8e6c52f0aa214428e5c09d048d47261c5839b005d471e1878344a0af022c04490569e5b1a4479651c59aae39dc1e88e78a38707e474051c18b5646fe1e085fea37b1c6c3654f478e5a3d1c1534f878d5e3e1a8ddc71f0cb546e638d91b78d561b2a8dac4fd1e3146ce23f85610d62134a8d8c7f7093546be0428023002a021c08d8180a35b152c8d151ab8c5a1bc28d4c6390cb5466629d9198a34f210c3cf8fd0a34b0c2483f51a38d2e43a28d0c2a9233f1e9c4268f5aa33b021400a8089004a07c41245197904a1e8a87cc28d05513e860428087232d0fee2a190f887f30fe41fd8fa093a7183430989d29e5b3cb47e6519b90861e7c7e651998116021c2ad8528a32f151c0e2817ea32b02140448246a32713848c8c4790939463e3498f5ea31b12748c5c2a923131e9c3fc507b810a008c00a808720f605ea8c3c085011209228c2c7150e15) (ReplayFast.packedGroup 6 0x37f4944813b1c594a267058e59250f05d493e52699f220f441eb806500c63a2c1098ea10cae49bc9348ed4a4d7142425384ab09b243a435c82e49f233b247c883cb0042004c06280b3227744ec23a4f919d9200740098f9124d5127e3f8849ea4d711a41e5926aa50b1f543abc75707fd49ae8628431086649f40c147358e6a1b0a8cfc06500c21a0433d84d89daf166c3744ed1842a3592767c6850cfe1362764c1291c0f153c15c4d919b223b241ef8ecc9b230f6c70341d387a20f5c1ea8ed08253074c0948d91233e3b5c1e583d107aa3b3c76c91149d9f49ac2c48ecea507465c2e84ed9a18a341276bcd91233e01940318ed71d1a085c76c4ed7a33e0f7c0948d911dae162438e928180ca34343744edb84463b9a76bc0651dae0f7c76d527f994e1ba293bc8611fb949ae0108013095e15162a283a6a4d3179c44f519f8252364415c83cb0b1e1624919919f0dd148ce86286e8a43b019402f8d89079a36028cfc06500be32a465383cd194925ee23f897aa3231a9c7a550c58042004c34b86950755382e00e80130d2e046a704c15f241d37ae29891909b23074c69281289aa3467c7e84d2589ea357a094c1291a4a04a46f58e09138218044e3860b1aa2074c1e5806300be35842f385091b223652704cd5103a618041e5806500c649bc2848d91895636426f9cd73079e35b26a8cdf3025218044e38e5f1382182c6a84e059afe0f3c6c74df39abe074a6f5c1290c02271c032805f1bd637cc4c584e31c0a36147648e0787ba3b62702c601079614226f9cdf3025234926ffc30d11ee244c35c921c9be7074c6f984ab0d2e1804032805f1cae35ba6f9cdeb0796031405984750a9242126f5c1290c02271c1e58df31316138c2848601138e019476c8deb0c1627026f9c12903a618044e387e7095a0e744de86111aa304a430089c724c63b9446689cb0d723f7447b88430f3e43e23f3c3cb07fb0314059847483a7074c094805f00ca347c7008e0307be37fc2c58601138e182c3f341d382520f2c06280b300c6074c1e883d707aa381c6fe8df11c12162c23a8413084a38141fe89c10bce37cc7054d2580da225a0e9c1d30c02348635584fd0e323d2a0e9c05f03a634923f3c611138249cc4de41d380be074c1e98d2683a7017c691858b00be34820e8c1d303a219c2094c05f0aea04a43008d510fce3494690cd211a453b163ec8faf0ed23ec40038fbc9a430f2c06280b308ea104c02f85090a92431423f84b7084a348402f80631a2e019468f8d2707fa178c4e789dc8fcf35442ba860102520f2c032805f0fce329c6b78d850a1212ac72bd0e905d535462ba860102520314060806500c6018402f84db09d21374762899b13ba135c9318ee50ae61ae423188ff0fce07e46ad47e7825218043f38d5109b613a41e984dd1d8a266c4ee8ee511b21ae447f82ad03f21e8c3c682209aa31f9c09486011aa248dc91985e71cad48de316806500c6177c937861713b935461e5860100be35448008509095636446c1cd95079e360a6c8c69724f535461e580c50166017c00e8ca91aa2364423a914d0ca608aa919c06300be358272bc25d088218b430081291cae0f2c032806300c2017c02a8d391b1e49bc0c49001113e21bc6c081b306c649a27c0c8a51eb63e043618699113e18449194e578b0a2064422877102963bbc45247e782521804031805f0fce195c6b483cb07a60f3c1088e569d9716ac2eb4e5780c6017c6ae90011ab11f9e1e580c5016611d43f386590796180472b85090d2e396e25586e8939f182c30889ce9caf017c2a686e9195a0f4c6544d078d0219ec26a47e78cb61f9c38f8d069ad335a46b04d078c020baa3f3c06300be355c1068d6482531f9c30081291a0e395c72d8deb1d8b13a426e899b1cbf1ad47724e5b8796031405983d107aa3b447708475082610941fe8ede9caf341c031806524de0f2c30090011cae0f44745865704263a8272bc06300ca49bc74886571c57084c7524d0780c6019493783cb0c0201841ef83dd07ae341c6f590011d9638ac260813b243249da6f5c0651dae48d435a8e1a9a0f031405980651cae342c76484750ca648da094c7e70796031406080b300ca341c09483df07ba37ac72b8d0b1d92396c23a81c9086243a272bc60100ca40046818e570a1212ac93e4deb87ba0f2c300806500c2397c8008e2b027637aa72fc3df00ca018c10b8e8c9bd72294305889e82530f2c300926b00ca34340308e2f00c63a4476d860100aa3b6428484ab24fa397406a813b113e229443691e90d3a21044258ef1103615fc29788930ad222ac7bf86ef0c5e04a2683c7e70796180406280b300c6018402a83d107ae0f546f58e5f1da234247458d071da611d4284854924fa396406a813b113e229443685e7076204a476a8ec5066e1c14455527da1d23aca72fc3d507ae1f9c1e58601018a030405990011a1e11d4218927d1cbe43a40e4527d87aa18041e587e720020f5c06280b308ea10c468780631d2601841e88deb0276227c2f38ee324f7194c3744deb9c62400471647e78796031405980631bd60f441eb8df11bfa11d421284131c0a10e41b3927b1c1609742f387e6a4f7018c6f88df38cae084c6f952798f3e0ab21fec3670872031406085dd246a15cc28583fd077537ae03280631bd6085c7015277914a)))) (q (q (ReplayFast.packedGroup 6 0x3ef43b688131a8615147ad843f0aaa210c29884790245350e34c869d2432227a2a2c3cb012604a409a88a51a3a223c010801307561514436818906f6136c078812500ca018c7ad8843109221043f887df1de2350c4558f650dde18b4220825f24de3e6c44f80d50bbe0f8a6a1c06500c21ac42b0921909b2478423b88930a62126a68ecd1d025134963778ef31eb5347608583fa907f1ccc36147278c7249ba392c6770ce613622d4c189107d163e2a68436877706ec0c480f11fd50ec62f38d60852b017c9348d4283a7062407887250b263b4a0e8d0c51a49048e3f8849a8127048c0948093026e04941e8803507aa03c4085806300aa0ec44368e0703a60fec2b08557111e22ac449868f08f21b4c298849b0fde200c288851308720d9c0c78fbd0eca1db43bb87270fba0eec35085a903a219c4722829520590ec66c3812283a704941eb83d51dc1048e7038123012604a409b86011149048e0918129012604dc44b41238796031405984750826049404983d507a23b64094813707ae03c4085806300aa1b0c425881b03a63a4c70c8d251dbe371421c8367019e048c2c2819724e90d56030806509ae0314060846324c615ca049c1290126049409c810b0796019403084d70a9e0ec42c783fb06aa008400990c51a273bfc1d343b1912e180427488a486ab0f4c90e4093825203c4092810b0796017c1aa80931a8a06246bb83b10872227c7de8d8d1cbe1d9470c888f0e8e35fc1be803f111234742148d129aef0d5402f81290216024c6a28ca900c6357409283cb018a02cc02a8d8f079e35fc70c8d251b1a344c1b381230826427423a483f81b23e6a049c05f19520f2c6c380930e3e48c2049c3cb018a02cc094812506aa361c23a841300be03c42a6883f1a2600e46bb87650e8e024a6bbc05f1952018c6ae80c3018242540938d77055e0cec6b3c7110dd120fe02f8ca907963494702435580be32a40fd81290796030405981351a8a0d546c381c886ab0d540e2923088631a1416e41fb824a017c0fd883f1be507ee02f883f00c6355c6508d67086241747688d72824700e403e80f10312347406887490e8a1d9c394881d03f6048a6b3c12902160f2c06280b30042004c6c84d25818a02cc21984750e3a1514374483f824a0f2c06280b300ca0f5c41f80cf01aa3abc7258db71ca610cc2ce8474907f019475783cb218a04941eb80c50166019401080131c9620fc75d8425227520fe09283d70252018c74082131d3e083c73580611c4e03c40328e4b006a0f2c02a808308720d9c69287651ace394c41f81891b0a07dc7d84d67818a02cc2ce8d6708e934960318e8100aa349411d8e989afb0624681c0f11f79165e0c681ba8b27065c7de4125824a164c0328d7d1a06165c75183df1d49165e681859300ca018c71583df0b2d38ae032806304263a3270cc0210026382e2128f071b9f118c1d34d9188ea0fec1d34d038796340c8628d830249340e092859300ca0f2c6818d831b2136b62a5926a9b0f164415c4d83818a02cc2ce84750a9a49f26becd03079603148348d678a9a4172681c3cb00ca43146b34cd587ba340a092c593024a01940318e43042e39722cbc2131d21049609281890b26018403280631c32085c71741258b2604a41e580c50166165c23a81251afa360c2a68cd49b0b1d9c078883f03e61ca26c1c10b0dce060a6bec0c501660f2c23a8065086610d466a8d679a060f746864cd5a0ba085c0328e2a824b031405983cb08ea164c032812900c604946d684331d120f74748412580c201940318e1901e203140598475082600d468e81250e91165e2c981290b2e1e040a0806500c6018466a8e1901e23f1a66ac20f19aa35662a3911499ab0194009801f214233522cbc5750b2604a40a080d50375164e032805f0252329c2c98d850b2e34ce2ca8ed68b2f017c03281291ade165c1e580c5016611d408591309a4b02040e787269a3f00e468ec0d10121165e032805f194e0f2c06280b30b2e3acc1aa922e8b2f019402f85930b2e36122c9c3cb1a3a1244010801300ca017c24c8d7d074e138c26e854d1a3e164c08581828b27136c02f8065194e1ba4703806500be361c2c9922b138d347e1e58021002610cc1d34d1d80be01940308d330272136c085888f10df152c2e1459f8072044a2cdc1130ebe1de22a2c0210026150c2a2459780be01942cf859724fd12ae20b8090836700e4068904c8253019402f81291d923e442cd8dcf1c1634940d98d1f1abe12ac8748fd28367018c02f81b31a3a35646c082151ace195c6af8d8309f248da0d9c43f1a4a018c030805f06c60f3c6938d39250e065c6a48d610366194c72d8d5e83670194031805f24de360c02a825d0bce270444f886f07763ebc0d98fb0a5031524935c47f096d382e2cd8f9100ca017c7055269879e3522705cdf31add373e2a38dce9c07019403186b50bfd373e2cd8ec91dae349602f801d00261a5c08d8c908b37373c1ee8d251d92380c2cd85952501380e1e58dcf07ba34947c88ec90252019475780651c06153c70584f91abd382e705806500c249aa766c6b11155373e0328f911a4a018c74482171b9d37763058611113e475444d4dcf9f2234940328ecc9a4b4a2493483d11f223b24030859d1a4a373c09d8ddc9a4b3b246929289a4d20f5c1e88f9100c2) (ReplayFast.packedGroup 6 0x22c77584b109660dac08b802e93bf277c2bf52b7a56e302c2778a5ea56f13a42768a34a56b032419d52b38cc23d927a1c5811e861af2958c6b10d0d4abe2a4839f21c14ab6345868d15bd4aae0b385a2a5530c2c8ad50698e1e41a2953c09312c9257e049895e924b024c49252a5861e456a951c68b0d222362950c1a5067142e60a690b8a1bb137c86e86c285570a34155446788ce033294fc10f05514236349908ca53b06c40bf529b821e1b0294cc2eb19a54a5e351830f0de14a560859293829a060286ec54d1086212c3f8881b21b94a46075817ea51f202c43486eea51b1c5438346038d6a180a7b0cf6120954a2e1868fdd1e9a412a7a8cf5121594a261b585d483cf079c0ec85d6a27744ec43352879ec61bc21cac39523a949fe7ad904d90861e7c3f8904ca4fb498436150f58da643d293ac8430d7d49a642186c2a46f16ac917523392761282918c6ab09fe133a917c6a90bf548ae09984d8a44f49e4421521d88f2473290cc48b0d0d47ae35390749e9f11e47a790aca3cf03fc26b4f4f9e9e126a8ebd1291085470e340812f021146e62a89276a36b184493b50138c26404a8d9c01b03e1468e33986e89b0f0f046c3519389be128a8c8c2830495270e34989c2a2e342e47b08fcc90c321847ad516b861a2e528add0d31dd944ee4228fdca2671a2c3478ac6a1f7066c06650f5905e210c7ee4cc18bc6330286cc30d107122ee04988baa193137426f8c14a18b1aac343509990861af284ac4a323120ab24a5c093129542161f4926ea0d31a9c385506783b207c2826c49d206f19bc154500d8dae43227f5c6d30d3642d27e9cfe10d853e8e26e84df15593e4626f84e113fd3e3635191329f03063481b4f5383223e8a12ec60504b939269138e489e4b18348e147ed86fe1fb202dc05b22b51f5e06a87d69a8702146a1459f81e6167a76ec4db1db93c8629891929e0714fc8eb4ee18d2e479a76fc71322e110f629790fa844b095c1124401887a1002428c03310a10cde34583369db314bc7904e8b8a823a2a718c53d1c61273e0d389ce86ab0fec1aa4ed78e3e45aa76ac6b123653b4e18788349da306b48064ec98a824362759c53121e93abe3458f029c0f1c54703451f834e147a752c4f923713a8e38791909d431c648da4e918e2247aa746c70f1ea53a2e0af85289d13057c72ec5270d0a0c1a72dc4f72109394e03f80812171392e22b826d0199391636987849c871b4c36a89b69c63057c68e4e2f83ae080a715c29905a938668e790249c0f0c7c8fc4e0584c60822001c029002e07c2000c0030002002c84c4df38d62419a6eec1d7040d371634185fe9b231a1416c46cd869a1b321dbc363076d363622b81ad0e0a15ca6c3c6b1090e15a42674d858ad2435a6c1c6b9099a0b626bbcc5f0706310a28fc1070a3d350e02f80db1e4934ce1f987bc9a3b12042934d138b6e00ba660c69b1f1a1bba649c1070a463bd24e7c44f0a4215ca43dc5b9080e1882436c0e91ab20722409c01b06d648223f3c0f7057e04ca362c6b50bf5161611a8242852b18ac2e4425d8d3a169c8f686be83a314dc20e41298c563bea092c5a70c0a1afc421882110761b642e44123912e019403084df114a135c2a78600812701840928093024604a41ea83d71c6104a6030805f1a6a0f4c69c412380c2017c04981250796048c0948c931b0634a2094c3cb07a209741eb80611b063852091c12301260494094810b03620a543f384a507960f441eb806103a238b214ac12307960314059847502520a540d8810b094b15340c142958126049402f80610796074469883cf1a71048e04981250796048c1e88d3304bb01848628cc08247018402f8093192634ca049c0930796048c6c181d38b3a1a5c3498508824704a414a813710da04941eb83d10246024c078810b07960314059806303a611d494085090c0239647458197087e03541098f9b1d42097432b8ed483a704a414a8137024a0f5c1e88123012615d42c58e5901aa074a14ac123012604a409284a5026a16142ce82948b0b042c1e585851b5a14222c2c3cb0d2613e4300854f233e380c2c244a58246024c09483cb094a204c28486010d8a153c8cf4813821636b2363c54b096d1b1602f84f91c06223c44f85d511360e043038d80894b024c25284fd1149129604984db0246377436188490fbe04a408583fb111e0f8c1c0889b0d2a34ca0fdc53108f2126a091c3cb218a024c092812902160314059806300be048c0fd8137094a1b1427c86c7102634f42f189dd139e0e741fd8474902712a41e590c507f649f2363c06500c649bc329813707961b1425492328d8b43140108013075649cc2c2c06300be12942c285e31b0634f22c2c995021e2352252c05f1b0635220fdc093094a13e40fd8093094a1b14091837b09b60194030888f09fa225c30085350a9e136423b849b0fe2205c2c344a58796129404990c51a661422252c1230126136c09480f100ca018425484a51a3a225c7c0884310961ecc40d85850b0e153c0cb85930a5e13643b288930d721ac43bb90d910f222ac0a88545906e21ea091c09303f60f2c09185750a8a142425491a305d515161e590c5012607ec01080130d8e13e46894123825204d4049889709fa04a409a8897079606241bd809309b603c409280210026229468e83ab111e)) (q (ReplayFast.packedGroup 6 0xb4a99ec09502fd4a26247852695cb1afc7ee8ae4a07f0c2c81f5063842a087c6ab45e58bca19c272ec5ad046a188ca10928902be150472e830504e61c140d69062a5134cf42d682350c46189c22892890821509e18793eaa67b16b411a8623267a19548e5513ba27649c2a12c78f0ef9508e04a8246a8431a549f99371046a16b4313862308a20a0c04584110042417c18281570c7e033282fc31520bd507e0ab8304a83b151c8574283812a0a0c123541b94ba1394604541993ea13bc55153a788f214c49d354178d6a17f2a0ad283054d504e0af852aa823296c2998a46a81f4d8435e540d84ca0ceaa05c30f06854ffe1c193fea7eb042c9fa540985c21b2aa03c10f1f054e9e9d38852a80b491c3785403a80614c42998c26a807313429c8c30a8030cb40ab8302a7ff0e045f853fd8656191c38453fb8e2642c4383534f86564d3c18053f98a9612ca9fbc71f06b94fd60468182a7e7150487453f18aa24c9a91cd2390b95344e2da8d12a7df11e4883c8431082201477891070a254c9e38f884110963bc440d8f7f0b020c240d8932690c31a6c43053ed82be3b242b59120a7d714d42a8916f1fb620d29f4c55114b54f9e38886411d22416c32d53e58f921d129f1c7110e114f862b78706a7bf1c448fc50eb8d3e43aa9eec4df09c228228c4d18909414f6e9a180cca7b30e0c1c08beaa7af1c5c8c753d5878249ba9e9c10b0a964f3294fc28d253d4f460a6817ca79f208c40c53cd89f2170a9e5c66108dd1b3e27f86cea25744ac2c053c99da64f1e7b192dea78b14d42978c4aa78714d42978abea78344e415453bf83f217a2233c0190052046a22cc45908cd4d760af935ca77b038c03c4919923220229ddc04902354ee61468f20a76f043c97b53b59eb63bcc37853b389d62ff29d8c0c908e94ebe2728aa6a563122495843bd89120ef41bc4feb8d163faa9d6c71710654eae2448686a7533e543ea53a79006144a9d2c37d09ba4e8e7b581faa31701340c04f21821e462c79053a18a8232d29cfd1c90ba94486183912106054e762a68cb4a73714dc29a8ab0a73320bc43286eea72f20bc43286f4a72b153c2bf538d8b564e329c9c10f1e4146fe35a91bea72309c4101538f89ce4bea9c6c3c10d894e062a7870a985730ac9c0538b89ba0df424d841b27131fac3fa50f78d3e43dc0fd538786fa07ea7a2cf451eb54e160878a38a70711e42374e2b862638aa9c0d3810a6e14bc60f5381984214cc624516f88f245ba9bfc5691d914df62a69346a6f34de49b3537b89be138c2738a32a6f313842728c0ea6ef315c2748bfea6eb315c2768a54a6e70a3434f82b4a6e315349b7c69521d13c4e8128f12a6db14d42988c68a6d74dac5df4ae58d3a2b927d1cfa3155a2b6426e8ac69f474db47d184e915454db655384e315814dae2748ba0a6d314d42988bc8a6cf298c51c84dd14a5220e04988829e9f14c47a75365a6a60c029b1c52f18994d8634d869f0d3a2d229afc44f08a24b8a9aec0dd06064d6e0cf817c9fa71a2c7e9535986060c140449352a6af021c0448304a6ab02c405d81c920f54d4e14f82a1005d423e043908e9ebb1a447ae53518a6e14bc51f40dd82fa060406e81c8a69f09b4384534d86f200ba9a5c61b0d0d3e5e0898f9703754d2638a83190e154d1e34a8d66a68b1a6c8d049df93be1bba9a1c1c306b938ae35c8e2aa6834924378532b8a9611fc995533f84e217fa99ec6951dfd4cee0a68516a6071b5498152e38e1e4b8a99ccefb108619b492f52398cc648e299bc62b10a94cd691386c2a66721347765331a32e43f2997c5370a5e30b2996c4f920554cae27c84b0a653098c32d532785ce0d6a2dbc6b70b6e1a1a992c06d029542d634590b4a64730d42998c64a6431c4477f50c78d16431a98fc68306014c767ef8f5aa6370a64770457d80a20ea22bcc299064a0c022bbc30f0af215f42bb8345248e20d22bcc30f1dda4a9442085791de220d298ccc7d0a6e310298bc53d09024c56029804f096d441e7bf814d220d2576348895ca6271a4441747338e661afa988c30f207d4ba613a92e8a36346c4413530f8a6214e461648118a6214e455947db90221f6a24ec10f09394c3608792baa61718ac1c19168a61313741c0849aa60f014c1d553058a9a43a2981c47922d143ae146883b21d54c061c19128a5ff198c15352fd8a6214d45654c2b8a6214e429a8c2aa5f7043c93f52f98cfe1a0c2fd4f478d223d1a97bd18b09454bd60d890d09f93169c34e8fc8a5e70a343528670a203176c2eb83a122014bc61848f66a5831b4c34d92c0a5df16940f485d6a5db3d9c32d51698d1e45a26d1cda31dd94b760af92dca5d709d478252e983620d22973c4e31dd94b9624384cea5c71a9c38345078a0e1b22964c69d25914b8626f92c0a5bf0a341534e898a823a2296ec52725b719dc374495d92ba1b8296cc29906260c0a96bc27504854b5626f927ea5a718148f4527fa31a49fa968c48722114b3e1848342a59b123c0b18526a59707ac87e52c98c0a1afa963c7a50f4e1fdc370866709414b16315825ca5870ca4359870aa06f40dc25052c18d2242d249dc93b09454afe14c83270601498679785ca9b470a349304d9980fa01fc6d48da3246e01fc03e841f22ca179c6cc52bd8d6a1a1a70cce1909ad4aee9138f5aa573) (q (ReplayFast.packedGroup 6 0x43560758fc4a1a7434c35f46458c8a43528aac26722a9538e191832101994f069e094869bef37dc6b881371c4953862a88834a32302548c854df808e01daa6ec085011610daa6dc087011614aaa6cc12f05b14866a34921891f7021c04280b1017623eaa6bc68521e153462d783910ba9376e6ed8bb10a722ef2244c54109114c0e29893029a5b050409a8d2ca9271a0c33d82d6a90b1ddc39e45f58bea1a1aa30c1c5213950ce0d68338891312242959097034e0332a18c44508e94a9e35b85fe916f50cc45b8e9f873a41ca45bc6951ab222dc76581ed286647541d183910b56152c162949326aa3a7c2568e0309653a7ea688182916f1a546ac8e5d1d3e176c0f482c528624a9c2d68223116d50c674f85db03da0b14a19935503de152c77584b7022e52140174e9f8d2a356472e82c528623a7c17594209d3f0b14a1993552926152c1c894d50746397401781170302057407f82eb28c2032c2088e9ea8c34a8410282d2a8630b14a19935529aa39741718335040e535c4af809328c250c2a6bd4930a960e44a6a83a3058a00bc08b818102ba3c1c74f54d58b6207b42eb5433a866534e2a686950dd216b42ea8653084a444aa19d493058a50cc865869528aa3564a68d20510c553160cd8ef4a8ab060c0bf80f9229950ce16294931cba15042a39433298a3a7c205802b28a950ce2ed8f3d289a50cc8fe8e9ea86703249029432a99f08547565489a9122f92a66c19f02f5532e2d689d0a99300bc0ad9358a98f4ec42b954c58a82377c74f53ab8d724eaaa61cac103f62b2a74fce9f222553060f790caa50f0c349438fcca97f13b461054bd8c7e188aa5dc55721ad20464088abf0a662ac26edc5310a662eba6a3cd471a82376c68d4fd79fae0d0aa5cc28f295552de1c88483096d52d631c8622a967021c0448306a96352c462a8537184d52c629a85391871516ea2d8c570a7230eaa3bc08b28ed52be2b989cf295b06b418154ab861a0bd2a54c5350b0d529e29a8537175d5296a3491e4a513057494451e5890e4792a51d01b0a51098613082670c4552862d68ecb0c72527e11d8622a9231ae4a1a53b1816a4ec2162c6951ab21c7c34a8f5f0e3e1a5437482c50386153438f9490858b153438f8695050a3b5c1ae85ad05ce0b1415d836d0d0d52760d180ff0265526e0d28ef4a9331a6c87788411de23dc4378549780a61752a3bc36b005d377e22284109ba337445b184e316f1374626f94769a4734d46ef8d2302763742a4ac1f918a53846142824a9a8b137c5074d359a8a34d40a08e109a8b04d409b8d44a9271a546ac8ec10e3e4dbc2a6809529230a14a35548f86ea1042a46c5ad116d1e863d082a68a1b1ecc41d850d05e944ce3489132a917386c15c415584de0812084c15502fa067408448fd8d4623f2a44cb9d06162d2aa43c30d068951b67b18fcc9d8316b4a3685d49d7b3af43768ec0a90b16bc2ea548382b2149aa40c15f1dc24482a3fcb0b161e137c58a547d8a12473aa35d46b0cb545de34d917721dd512635b94690d0d2c1ea248b06a8f70c345744e67806a01ba6b2cd651a9e399c731547989021222a3bc4e916bd51d65e2830d16f9040e16c81030d0d51ce0d684d6a8e302dc05a8338a4331ae490c545785c6418e8319456a8d30a6ca34542180c6030ca10546f899212f4343527b890e12226b2d27b1ac951b6865823f0ba622de45b8622a8d7112c23a5469853a00baa33c44908e951961388204a8c7518c51784ed17ed518e27384df14654ed634d93b49a4b1a6c6925441836a14dc2c353b3a8820372583cb5b06222c1a9bcd37926ce4ecc62a54618c1a256aa2fc15d0a55517613581a90671516e29a8537185150fe347943ea4f708641068d569d3f18e445b8233045e16b493d85d704764eb474f85d5040a0bac78490629d3f08142ea82eb1d023a7c1f782131ae5516635c848b053a1a1aa2bcd731d3e084c740527b8d2a515c2a5927a8967152c775802f022e12caa2bc6951ab218f445b8e5d0b5a17542eb823f1e7a515623a80b501d63bd48a6817aa8a7153c89d5377a8aa514c9bb485d9b1a15cc0d5885ca01b1a44806536ba6d62eac5e284dd17ad4dae9b584e309be2e92a2acc1d18c61374641545389c6137c6085451861a0bca6b2ce711cce3592a27c2a31f75000602e8000a89b014408d544b96a20c4457e5449861e0c3457b544782624422a22cbcf0aa22f5a07ec7ad10cd03ee07d80fd0d0d510e0cf8338a0c7418c73882171ac951060d0817ca87f14e480652a791764a9c04989251ec2241aa1ac2eb05a950ce77a817a89131504292437989120de27b0cfcd061a3d8247dc1c902f522de3168e5d0b5a1a54313808b08a250a42ea85d706d6014c0f481ed0c7218fc1029433286a10442a086e90caa091c45b8095005e03340ae848f0ad6149a45bc0c1067222dc47d82eb284150f630689c0a87724f4a1bc60d1271278e8cd8fdc91f70b8ca1889e3286e23ec9e3d3c7252d23ee47d860d11fd50e64e388f71e4a2702a1bc93d11d23c9449c54358a9a41dc8e549e393ce240c79289e2a8674e7465a8541082150c60308ead1d02389c15888e511d20c3448148b7919a22cc46f88b711aa0c348ac886b0f8e0d140da8872a85f07e479f542d826206baa15c28f09be49f2a14c6951ab1508603080c10672) (ReplayFast.packedGroup 6 0x3740ce817c8087010c08d52a398f2316426f8c848fb71f6c3195281888615fa93ac409215148e61388208a3df149c295844f06d6417c9ac5193a326197c91c5193a6721afa875c69121d51b3e35586ce8bff16d41e285fe906320c47b2513b889e1042407c6850cfe134a2aac55502a21ddc40751238b6617f283eceeb09613f7e222863d0c413eae20785249ec717dc1fa4f5d850a4fda7a4c05328ed3b362f385e11d6d3abe3518f4910693a568048447099d39460cd808701d63eaa711c03501e603540a8948500dd38760cb8d029c2710fc90541158eca3e5408a4de988720d9c1d94de187b6105c83e47d78af606343eb475d806a1d726e9c3510dd1372e0a0813b1b9534de2d686229397272c3e04d1d8c76188a4f3c53d1a39277673e82b11d55275618493808bb3176444d49b58b664332440c0611a6e22046f0813b1ba5220609b81411c251a660af86850605151629a92d48983275416e43558d5617a4260854509da0d5444086b10bd213042a284ed09b61ae415c854f115621e4439830f24964f2410d92768a8b0d542f487950a8a06d445245e59ec63f422a2c3550f2a19fc06280c10d62279c2f2854f0ae61ae49f688ff12363b4c923948689830d542a287950d32180406180c10bca130435c86b111fe279c19d830f05c63aaa34cc5450a9e1aac2f2c6990d721ad435882b912be277427b85e48f2b1aac49e454586aa007400986bb136a153c2a28881124a1ae415c84f705ca046c92d4545936a17a42a287951126154476647958d721a642f48f5b109a1f1c35d8355018202cc031805f036a07241a482e51a82084c72045458a821a642f48f5b10861ecc4da854f0cfa149c0a68795036a37a433e86b1220a15144554795936a1a647ad884d0f8e0d14184854f0f2a19f42a791050d323d6c42687c7068a3874952830b1241387633e854f220a1ae4481830d11c9380614991ee9bff14dc41749b58d7217a44da83551bfe024c05980c103921aec031801d00260b947118d7902361ad470081b5247624e427b88b3916639f2700ce510982393a6ffc9b506aa2204430830f1bd31ae443c49b58d760d5435c82e5136a496c76649b58d62004c00e811b02161a642f483551eb6210c3cf867b0cfe030446f89b5290237a26fcc54126b937be0af8302936b250445589b51eb606d42978fde9bd33f444904cc187ee18824eac30910c1272e3d989c0938f4b1444d49c1851e0bd245fc293056922ce2f38cc087fb053441b43558d5622cc1fe88d90d561ae447f828d0bd21ac44f386d3018a03044af84f720aa0ae41aa897d0ae6042c29b9111072e27543158f5c87fb19f435c86b10d5622cc45f80930d322704475828d138e0ff49408549021612c426d91a087fb22cc4e083fc938f1ac44e086ab0ce6271c0108013116e0ea24e3c54921d1270635880c5018213dc15c85730a7a19cc87449bd9e5e0a5245fc5e911be22bc43984ed1d5e22ec27b9055057222fc2a78537264d26a60d8896f8a6a137c98e48b3818a1ac406088b3057226f42b948b38d621ad435c86ab0d32130445989dd0bcb236447f828d0bd2279c4cd92a300ca018c00e8013114a046c087896f0bca3b244d845e5821e1b4c2a8939308f237bc70085e50fdd25be47f89e701860304032806312360cf47e883110f3a37a46fc8ef10bce4562459c4c109b61ac435a86b90d561a6433f85e901860304031896f115e230c46f88d51eb626a419e88b306220b9c89149a98a6a3b24463855127dd25be34c84db0bd23d6c35586b10d7226f44b788430fe226a44d09393115526a629793f092df1a6426d8f5b10861fc433d8673130a14d4449810f23260dec2ea930513520e0c4b749bd8ce64fca4c5c6b100ca0184243898a934b13dc772498b8ad213624bac137026a35224aac06300c21a0c33d82d89267355c2f38d6e922713fc15c45e98bd2271c04993ad12a91e36149830b05691c9e0f48223048517a639389c10d3a50f493a85e90f1a23de31d8896919b18ec889478d8bd218ec393943d13821a7435d86bf109a1f1c499871100c6196c13a878d05c650e23c6d2cf23f117a639389c10d3a50f4031806113961afc4208ef10f1a26f42f4854f227649dc3168309112e24cc7698dfe912f1c7c142865a8bd31c9c4e085a7287a1a7435f8849105a1aec03188971d2a50e417485e90e3e0a147b848978126255415c84f71316018403288972212121c4d2929b11991e36393943d13821a7435f88490f1a1fc43cf809312aa0194031806108ca25d42d685d50bae0dec1cb81e9131614e447b82b929da136c70e849b1d2a11dc88448f78d2a272c06280c10a9e15cc89d92770c5a444c28c94ef11ee479446682991f9a244aa77c695061e43a449954ed8e4e50f403280610572225c26d849b094611dc09b91091d2a0882393c06500c61c9aa75c06500c6018435b92a70d060b72a74d0cd046a4c7aa73c39723a9195632a824aa97717dca324d7d826a35f29fec71127f9163e04e858ea8271504a094d43835a350a80fc0d1203d4ab629d94baa513150494451118a7a4442409c69125590dd61ba881287f3020c1fc4fc782723f1a7ecc68b1fb1049634681248e5f016439746f380fe1bca762c0591d890f4e01e83d306c6171424c838692771a3c49d54e58a661cb276ac5431da9))))) (q (q (q (ReplayFast.packedGroup 6 0x3336044808b209d32fe2b49032993b0c34a029486992b0c344e59486991f1a744fe474d8e9a2b1a4c9c4030c41263e22a90108c17182c56e489b83ae52ea3a6c38315751a26410925f0cda1732289c62b2325049e0788126892f1a7c8b392de8927014c82083aa877f19d444d43538b9a0a9633682a6824b4ce4037410d8fa61fea069c98f024a050c6678125131e034c27384ed028a050c085810d0a260efc13dc6950d2e31440f58ac0821b136c092898f01a6139c27784ed028a050c951810b0d2a19cc34986970cee328417582e7054a070c5fb8c5115820434267951f04f6191c703427b98ae3c3ca868b79037f057c96c410d8d2e2b0434a8c5103d60f0462984650d3a169c0948c2081a705140a1813902161a4c34b84932a322b1c086849701a61b9c0df818281a70cfc34b8693158e1a5462d81eb0a26328464c834d06a6328c0698169047e3254a1c8c9c81a7327c1288c8f01a6023c13d874c8a273c7c66b44978d260bac65f8ccd01c63282249c10b077f1a4ca1e82a5838a51840dfd01d192d04964c781250d26042c26d92a30d2e294c24c8493092e27fc0df8a6326ce1a5453481eb114a19cc33b899314da169c2e6881f10521e9c7e68a190d12545c1df84cf0a260bac15245138cea144c44dc44f08ae1882289c1c30cf20a94066823723e90efe33c8693077e33f417591f5038608dc06641bf8d2627fc34a8a6903d6229437386e30a2606fca9145138dce1b8c3498461054a42341738289038a168c1ae831b21650a9634a869719f2334c02981f1005a0eb423283aa824b4a8c4c784db0d2a19e43498697054a27d47c8887313f627e424c8493092e138ca9889f114024f7434d854f0aae27dc4c989fd1fba49dc0928843220e20144f682ef0a250a964c784db11364b0c92082a494a30a249ed42a589b61a5c0f586e7054a0deca5a8a51132628bc274837f225211a451e54b58cea19e434b869d25923df4420828f1de2283c86682350c5a18ec1808a5506124562152c69703d652d4528869d054a19bc7be54b589b64a8c34b8675132628bc2748a4d2a622954a8694b5141d4b0e27184930932226c951898f0cea54cc96182a52a1a28dc50594b5846a52d2a99c89b131e11b4249849909b60a944c99384a87b0bac67e47db8fb60ee244dd2a3131e136c08586e70d2a19e434b889b149e1264249849709c6137c51a8a5f2a6229ac7ee8843100a4f742a7855724ee29648838513142a0534186817d038a289a9eec6730cee54ac26752c389b6490434b94632a6228ea344c8030d261a5453485a70dc61a24a1e923d029a296c36a846f22de4bcc2a78a7125864f723f1c7e31bd13f867f092c8aa631b9c83f8fb71dbe09cca8b90d4aa5f07142d15135846a44d2152c5a70d3a1afc0928843054a20842e6552d8e8e347aa95c3e51a1154a60ca8d02aa4f169c8c0552581d2092aa91c5630b4552f633a94bca1a71a7c86955218ade41d2a8fd517248219cc33b8e950199547660590c917f1546e044808b0c4d546634984e1021e2b62a8bc6730cee06840ce84d2aa2b314c2768a50a70b137c2738a60a547042c373908ea48319cc33b9240931f136c4c792a30c12184c30a93852a26264e3398675078217ec33b84cf08ae13540d5864308e2264aa89c6932a2329b40878ae2a70b1a4c99fd38515594a8e26d898f0d2a1a4c95184e509c629a2951c4db131e1a5434992a315be043c53452a389b6263c34a860d09ce4a8c51a84db131e139c30686950782299a951c695146a19dc33984db099e13540d5867508e211244c9933f0d2a1a4c34b846d2545264e030810b0dce423c066498f8d2a19d433986930d2e19dca8a899318b6263c306861718b22fe4a889512aa2b19d433986930d2e19dc30486130c2a317c4cd899f17fa0f04a89c4d50bf6133c0d584570c8611c406655118d2a1a5c5fc83c118b1543e2d98622aa1b07ac4f153bf8d4a4efaa85c63b2a131c3ca79865aaa0f48e4702865aaa0b3a0471382b11d59540e1858ee706864b5e11192d6a9f70c2ca7cc6d71e093d7e34b8f5ea0930a3c8245129a9f2138ca7d5099a2524262118c231060d4cfe99f85faa073006481c54efa9de170aa80c1eb232553fe3248e06a9fb15241ce84b0a9f712c45265219a43200ba8aac45722a953e6271847f14993a2e2048e8aa9ef1ac42b8870aa95b0c4434f860d117e45cc7ee4e73834e52b2734c487291d22fe0fc88be9ad339a46b48d529cd339cc109820f1cd139ce73282191ce5423684682eaa9eb1a5c29e86e8a9e74b8c82d8e8ca4e315449384f9781e206247cb507d8a9641f287bc4df21ed53c61fd854309ea53be02884b0a9db0c4414982f2a90b16cca5a54818c72427aa27c08904da4352a1ec6e702f92d6675485e31ce92c165f18b5906222c12a1cc223029a0bc41828b7ca7e31a940fc878c9f9f3b9c1858fcea7971544778880327961bba923c5490971471e1bf82948e33491c8e345038e32140c7a54dfb9bf6051c09d8e248593082410282c903c14fb607a8150a703113c8fe535d86de0ea299cc7410ffe13c21dac36708720ed26e5c03300dd34b600b933885eb0a4c17a4d199b9634b468c5359810201fc6cd533980560ea2993c02d0056513a848c0e72121038e071819d03914c760d58f0c8407077c1348202a59f) (ReplayFast.packedGroup 6 0x15a4ab2c487221920ae41593be90af1a44369882f10ae4b043e0857b0689558e34887850dc220943d382a50b9555864198a0aaabf169432f91ab0c455576a91868124e9556e27690ee9ff33abc432886b0f3e1ecc3e38fd1290e3fe4a555559a33643ba970c53525c11cc602e8730aaaf54642fe53f785124fdaaaad0230c4d554e1c19414aaa314dc2bf534d823212b49a6554f831206eaaa6c1432069388e0a08e22aa971a0c14e829b273d50561479414aa93538c71086449efb181434e8f7caa8f1c541ad835922aa1c22aa2caa91c0f2a841c18aa28ffb18ec70347fb89e21fec3fe87d30f020ecc05680a50375043621f857b07660434278554396c606d45a6554186160c445d64fbf87b61f5c7df87888ebb03cc3ae514f8876453a7f3c04f1fcd172639686650b914f8e3098c16a32f18ec895c6b127c538fe2a8912a9c77189c124845123fd38e62ae94829a7b07ac8cb82ac9a7734ec69e8d3f041e38fa69ec219041a34f269dce3b1a76084c71c4731aa3e1104398553f808a01daa9ec23504913bde38e8ef6935f1c744d7553b8d223c12a9cd481290a168490855378c7226d27e2c63f1f8954561c182949df7199477d5197a32e17322dac5b5078a17ea9c2d3852a29454e045844f22a537de0d38ef49a5f37dca9b8dcd028a34baa9bc13f0272346aa9aca3d1482137c5235533a8ca188a885c72122154d7614283589bf7444c9ae862099cf37ec67354fd88fe53f2923c393248d440e33d9102a23720dc188814d22362182a98c2350c4d548e2048626a6db00bc775838d0d8d4d8e9b6936318a94e9e36a868f274d5466341867b05a9522e1aa948aa2af09cc8ab546381b2518aa66c1a5299952ee0269476a913100c84f547389fe0baa0f0c1e10409518e1298fb0a6f7039c03c53798dca060a1b9c79b210e0dcc310515f831a457a4c7c0ed131d4d2e21386e88bf317c42fc86868beb17bc2fa516b8e064d2a762c7070cf618824c7c2671f891e2606a814700dd1e1e12c82268e573b141d9400984b600220fec1a928e50656138898e8013065402c82b100123ec43958787001a07f2004c00700121e228a1c5f10d0d401e04082571f613c767dd91429c9f067c436479984b21e62707c5b3282d371e3da89c09a83401c26c4cbb812a060a22ad37928c64dec27784e914990b6e16d85f708aa1e6c1e483730c4d0b6e16d8681090e189c23285a085b70b6c65d81ad07d2545a67fc4e709da31425cdd16b17b92d265e0830d16f52c165828b9b06162d22661cb4517be0c2c5cb4b0399862c0c1888b5699870c3c1868af295eb2c14187830d15e9131626284bb0d0d32ee2fb923885b732ec66182da99cf393c6a0813f1c1d2c1e583948896ab3bb45a24b0196020c445aa4cc9827e05140a38dc6998717dc3cd827120aa13dc23f85a10ad6545c1044cb78ad6520a16dccb700c602ec65d83710bee09c410481312976006487882af03963c740d384bf09960b246738cff1992330c16d82249e3b018c05d8cbb06e217dc1388209026252ec00c90f10f364eb4a8c8f1d035d54660cd8063017632ec1b885f704e2082409894bb003243c43cd93ad1eba0baa65bccbb0bee09c410484550f36136c65b951708ca39a278ec1bd05d532de03180bb19760dc42fb8271041204c4a5d801921e2075c26582c901a600a400c80b51e3a046c65b8c90a1e351a4878551782621ae426954838a82520a710c71129ed35b67108d6c997752ec0f18626994300b40f185d70759010e142951919421a4c14282eb0086424467d40439976545c34b8042aa3f0d8c86d5519aa32547c11d86750cae188aa8fc28525331a4c94c4de1806e3782a8bd517050a1a4c17586950006334ca8cc2850d260bac10e8cfc9977034c65d5517850a0a1c00b8f1d194132de65e821d196d542e17590f099431a4c1758ca0aa031a4c1718cfca96b1aa4891c639224548a67cd8ec51cd7003c1d94d4f842239ac740820f1ae5084691482170422353a914ce63043a355a910c307034a0c026f2cea31bc9392672492291a9139868488d4a886b038421a94669be337c471c82171a7537c610e82111a7937963498f1508924e849ce94c69ad30c341878af09aab15cc96180cc9a2f488468b8d27042637c268bcde5042a345a6a5cd691aaa39846a554a389320f34517547b8b8a2fe2a30c30f28f550f65978b7f06162f1a6aacd69043608741088d5484c3098431f865aa8731b4c36b8b68a80b2a9c7e88b62a7bb03949edc04700e94f064e883a4a6cf3a8c1aa86010a9e17a40328061012625942a884d9090e253a751cea322f218eca8592e30a9e162c30049d3999a274a95ec47f25794ce61f285d4a5d70c2497549d3811252144e94f4d9dda3d3477350298a8e40a2830c69b1f15274e4e990608e331c6476952d9872e396a961c0bf0176022c04394a29bcb085c10f8de4a4bf0a3c9e05061817641843498ff324be4652730c217043e087473050618112333483089d8a5473ebc6f44d8b8bc6362a92fc86d20f5371633f8dc4a0c31824a4289e09a9b022404390609a9735346a5520188fe13d426a48a18d522282357c6af0c824802913c61303d6489c7ee51f5805a00ac1515129847a099418381a50199423636f90418c26540267cc5ad005608d415090cd209e0c1c22881630821)) (q (ReplayFast.packedGroup 6 0x16344a0894b03f6253c4c58ec912ca521c4834941927a030405984f5039124f6474895f012623ac34f84db1eb6210c3cf8939021643e445d493980c2017c6a3888291d33934474492580c6017c6b248e98d9e030c0608f4106761e547a0806500c6024c4758965061e1c5c49e86cb0d522d644ad47958f2a24e44748013003e49cc0f848e9924a018c02f8d4e8f2b17743ca86bb2876249447489409d9b137c23685e8928301940318ecc91d30184492806312820c2416988e91e4a1e524a0c62d124a01940318061210623a41698d91286e2504382910892831e5419b8940a86f1774a1b8794a1071e5449280631e4924f603180612a091e5649e8717124a1e543654925924a51cc1aa9082924b11b449255f38a9e244aaf8d26d0d024432a39d47312494cf60e1933ca31701448c555ef846a447c18286790d060a640d686e90dfa4332af6d4e30fcd4b1e9638c850c2a3062963c60f0c123052919c45b08d6355246bd2c7055219a433792328a0b0e5c2828f4b0dca235aaa4d50703f235829e3c62d278d4bbe36f90948b6316c40eb85d69c430cc471051738d624ff4388912b0cb61c1c196900aa1f75524a71912a917f0c2c45f91732b71428e147879f1f9a4bbc41d4e59810e43ea6fec7210b4536ee6dd8dfc9c5b31bc2a88c7a9b7736ec72c90a31c5948a62268e688e570ccc946833c801748a4005872a9b4b01f40418da4abd71474227948eabd31ae426a8d070d0a4862af3c5430971579677584b6a4334eac90c4387893200fc1c355e38d0e1236247848d005d3b7e3898edeabc354c422890ccabbf012c0f855dd8da61b5c5ce55db8c564032aecc1cf04aa089aaebc5bb0466188aaeac235048d392e0448e4aab8f169c0f595c6a72b4e54886519ba3361af2115c69704553bce7768ef3252d2576369895caba7121c26955d18da63cba766cec31d9a3a02906cc6309c2320a314c0bf081a14a429590590d0218a28aac70922aa1c2a0bdd20d02f549960bd81830a82526a906d20d02c91d8e93287631bd148b6388922cab47568ca6a91c8ab9f08d469b45fd8cfe1a0c2fe533183d649743049330ab9b07a47e655cb88a247f2303c6070b4e471aae4c409213d571e30485cc939705344e553a58aa24e92ae1c6a10aa23d927b6cf6d06894ebeae395c3275e2b02ae3c9f113f213744fa55c584460bdaae1c4eb09c22a8aa7ec4f929f957061fb94808f630c2c3d88e14a64b13ac99255bf821e487aad0d5a1108556f6a308b68ab77137c6f550c78c2218ac86355b98d3a183435f55b7861a3fa24eac8170f8206d44ea8f728e6b184439a9308ab6b154466149d593aa16024e5c9cb068956ce7d48d7cab63114420855af86160a4c154879d0f4e1e7c3d4884d0f823f62ad6c27306713fa61a28fe91fb9568ead185d4ab57088ca8755a98c5655a2ad3c22f0c49470e34191c2ab4b184c30b8ba6ab47437c0f785daa73f53549cf50f18b42523c26a4fa5817a51a435c8fa521e13b7e38591571dbd56863f88deaa43f487c6f552ab89ea4aac1fd559f86120b5a70ac30b05e9378e6f189751c2952fe27394beab3b45946a5559bab362fac2708a2cab3713742728a40ab0356048774ff986160a4c7fc8ed297272e4c8eb8bda84b7187c343425784b6095c7374ee586aa3b922f2c5e524cd56660f490d899870c344304b039606330a955d2ad0aae4aaa65fc63b197d56461888834a60318ac980515781d6455a8ebc1b523ad388e0c38e229f7f00dc7df53098a6a4c2295ec69725795436309950ca103068484053e7a7ce3e1a8aec21322b9499621c9264aa5f0fa4ac854f58e4254ba85ec71f29e916d638890bc8b131ad42da44358b1210d26e5c0cf1b95565e14282428bff1ad42ff559582723872ac9c3f323c554863589520a6b301f49ac54f188fe53c20b2c1a302c9143636b850c9f8f03c47e354af889e52ba244c4870911040e14e810290bb115c42e52c78d1e4b1a9f3d23527cd4e9629a93a4a71714d49c552b98a964ae2091c4db024545be298916e8b6f0a6c2db52dd8a824b72ac8c4472ae5563e1f2903c89771e6c25d85f9282d3de60278f78ab1b06948a54f81827a3e02a8fc3cf2a3d364633e8d908c6f06643768636ab17046408b8d12a3bf09bc1044fa786d23e9a84cc5370706137c84c50c78d161cb486388230cbe477a8ebd4871fd2556a7c2d1d70d850dbe27c836f1f0956263d682b4a0eb070c1af47e78e2a1f9a2b6c56d20e9561e1428ff71c2156162a58e5aa46f1aa491b92171d9649661388e2ea3db431c35e866523d944b60da84e124b1442e390912d22154f4608593d0a60314e498050f58d1643d2a97c5472a5d4e1e2719386ab07169c9df51578896455a797c68d0c0e169c3158f2f238d26be34b89aeab033fa4a43439d873a4752abfc55b25c54d7638f935caafb1ad426a557b8912103465b80ccaaf3192484f42a38d1a1a3c5fc410182020a8aabbc5ad202e22daabac54909611e460408790aae716744314f139e26168a074c0e9039155c6296872c83c30b5c16c826f03c155be7208e170276355aab6ce6f05e239d2aa3c5a72a291f9eaa3870a86df11fc2e184b100a20ea4015836f06d2133c26a81ab02661f9c7704f6d9eda0ad2ab5c69f1fc71a2c7f1478b8d4a0ad2110c78b044155a60f59562aacf) (q (ReplayFast.packedGroup 6 0x3962009c0c1003e13f40498013248602cc74b801e8027004c00f80c11d4217749d680c48027048400980b3003e0074752811b018213f4030805f0f2a37240e28d348243007c9d68882818b024c059801f05be486a060c01f0c02153c4899367003d01a6315860280cb07a4aac40638e3e08aa02ac7211f65007e00f895f00ca17a400f806300aa02cc00e801305ce046c0e2893880cb01a400f806300aa018402f801d002615d428482e7023634ba031d1ad016501560348093003e1ae402a890700c602cc45d80650e2a3d7a032c093003e2594a8688b712ad018e049894b09ce1ae402a890700c6019483f896511761a6c035c10f1aa10196273809301660c2418f89650d3621842a7886d129e4a6c45d40638d7202cc032806300c2142415c84d51c361a141074069803e220a010c54f29e9007e035802108da0d5400f852d0bd20b9c45289a500d2223c4498123018222ac2a8869b1e8903063fe80b280d700842368355003e17a4059801d00260b9c4d2811b00d201ac46c88c301820c7c8c2854f018a06c44b7869d0bb1031637280b3050a0d72060c8c70bd20314060831311bd01ae236835500420b9c0348055002600744d2811b003e14b42f480c5018201ac486899b130a13b409081f713420c4e2b98551086222020fbc0b3230a153c18f84ed29d62654306869d11d63d0a090c28f016635449a2869d1342265418f94ea80d7138408792d51236487c4d840698a82007a02ac0b300c6018414c831305b900862368355003e14b42f480c500c6018402f805500420074009835b134a046c6bc816b0a9a150420888e90b0223fc46c899b12fa26c40878d1b1bce37346fa806b00d207dc0f9811f02420fe22c0c013003a269408d8d7903621604461889f115d160606280210822018402f8013003a269408d8d2f09b635e40d8888900c2017c69784db1af206c447788f3021e439c6fa8dd70a1e16021adc46d06aa007c29686e50bd202cc4d28873111e229426f854111261b5423c88b306b60c2447488791dda43ac42085a50f524dcc7018e3291d302cc06280c1242a15cc49048b38bd202cc06280c10362227c43c8431242a15ca44fc4df11133bb4425881b0b0d10c6059806500c6018449086b922120d34218486d80ca0184968401f816611b400f92411e6a522a00fc0b30026018c00f871f21861ba40f880431cc11e560318dc91bd9083e18f82dc818714ec88a40b391d202cc060804310da1e541078925116618042a780c304824de47af913100c2222402f889f1a460194009801f05c207c427f836d22112496061801d229a3a94175420f80c6017c6f88e3d1a92083c72347958f2a22240da88e90bd1240e0218d588167018c02f8013003e352c05990a11ab123ae030805f026a050469c40b391121e5406080b300c6017c2f481c9036a3922444c8e90186220c44482ea91d3348445948e5829a385246ac50b02a122ce17580c2913f018402f8cc91a5204e468a4889abe6180241dc1e92195180e36a94e48bb348d446a45bf814201ba2c6c62b2131158631585a71379030e2c688e901861584452888f0b7e150c280905512f6397c96c888906f6271c44f45bf81861584447858d09ee3b922b0c561018621ca2b0c0c30b1a23a42b083550bd201940318061114a048c2df854f0bb21a6c34f869d115621e444f82d312aa1c1430145d98a6a3d122dfc5350d1e0194030892109b2467c43c8477090e1a7c1468da31dda224c0f488430daa43dc417883b06f616fc2ec456189f6019403088a50572341c2b0854f1156380c44f8ecd00ca018c4598eb481871634030805f003a004c061849111c9030e2c6806100be007400980c311cb046c69784fb24b5030e061858d09ee498a061c58d11d20304059806100be030c4cd84f719ce34bc0e481752239030e2c6879500c2017c49280c309ee339a061c58d01860304059806300c2072428088e5055e0cec47589dd1c4923ae06180c111ca0abc19d80b300c2017c2c681c90a0234bc0b381b10f2a019403192010cfe4484475813f1ad60ac46ab48e5818202cc030805f0b1a07242808d2f02ce042c0d8879500ca24f4457890324be239489086850cfe350249ec95526365082492c06300c2017c00e8013023626846978d470d36136c0d88f5b254a213447787c721a20b4a490c06500c601846c8910891d701847b78e1f061e24822c6c58d12720074009811b0f2a22ec2c688e912be024c49e835524763b744ad892511d524f6441806100be13d4673458d8b1a0dec474895f01261e5406080b30362220c0e48941127a23ac45d892509b625ea4a0c1b10126252c273895b128223aa4adc06300c20b4c4aa83090126019403183450f8621149538f5b0d3a256a4a0c8bb124b3bb442687c71b460d240f48275124924f6030806516b1163649e894100c203040598065039216345acc6b924011636060893d128202cc0e4888300c2018c6c8806500be357c697858d2211250649c806100be00744418ce71282262e256944c9283018402f8d6c927b018402f893d1282339c4414941812623ac3ca80c10166018402f81b111060724697810b128222ec87c879f0f820d1476a830f12c92506030805f1106357c697493d927a06c4474895f012623ac34f879509b63d6c42687c710861fc406080b30392) (ReplayFast.packedGroup 6 0x220a326c64b0c9a033272cce5915f23964aa08b4c9cbf192c901844d213d3966ade830b28c22c5a728c68d2301393e13581229c9b0a347be48c78d62231a725c60d1825231e38888c69c8f1c447af41f78e223d7c0fb4e3d82ae0a22719c56f0199355638a834f1aa9024e04981809c4b0dec85d4e1f8216386e89892e9217d380e0d484d89beb06949ad4df186324d5c38a9343191b54846464ded8c564102009c0132bc9375e0098e4a9b9b004c72c4dc9802657a26c8c013246535e600995e2891b004c2464d6d802648626afc0131ef1355600991549aa3004cad14629802618a26a4c0131f49351e009939e9a83004cac54d35802655ea697c01322ad34a6009958c9a47004c88547e780261f9a68dc0132aa93456009934c9a27004caa54d078026454a673c0131a25332600993f6997f004c7e24c8d802643ea5d0c0131f592d6600994ba94a3004c78e49dd80263d224c7c013131d271e009936c937b004c89449b1802629424d4c0132891269600990de9343004c6aa499b802653ca4cac0132a112616009907c92fb004ca27496580264d924afc01329c5256e00990d492af004c8f74955802639424a7c0131d29191600986448913004c244494b802651da4a3c01329492506009905e8967004c259493d802651a222cc01308b124e60099352924b004c880492180264ae248dc0132391244e00991dc8ea7004c3a9490d8026452a484c01322a11d3e009874e920f004c85848ff80264022479c01320b123be009905a91d7004c80a48e98026402a144c0130511033600980cc88bb004c22e402f802600ba46fc0131dd507de0fb88df00261ac49fe95210e223bfc33c94b32802400a46fc1f711b31ac4388937f118f18ec11a81230e0d230e2dc92b091770e0c51648b386aa43322b6c0130a821c4431d91790dd219cc33a856d0b6a4a3431094e30a424cf22adc0132332156c24386b11c724fea0fbc58103ed22be2a089c29157004c04e91310b1e39440c048a58686088c13a91ca8b1b0fdc84945698ad2461214ac5390706163432f866123620a5234cc4e70d31227e34993209127169c979879d24b922266e88b6690db004c7f9863b11123cd4235845b084e538c4368620911f432460545c18b8e170493e41f790e607da444c01322f218ec38886730cea16d43838d1d1fbe06b41359002910702742c7818107ee4cea440c63b1f6d21ce3888eff008648b220ac54d13850a8e00990b283ef3a8c0fb4123a0e2048c68e41f7854610545f38be916ba08e40608bf117da11e45f781f71612251c38885d98c7621cc91641f78d3a169c14981f6882b23dc15180c1082a300c5fa8c070c5614e439688450c763edc60084df25a608e46024415882a18ac29985d9054603044408bfd0dc21eec4418bfb1d2252047c394850a9e0fdc184822300c219bc179488381823f82440c415070618ac29982a3018221e442fc3f710bd21e6009863b0e2248b48bc8ec50c42416c436c67b0b6910562ec82a317f22e9c60a863b10da105411c8c12882b14cc43c860d082921b6864886c882b18ec23c85330e2247a442187b30fe220140fd84150a22153c383867b0d66347476d8b1090f318ec4ac8711245a09d443994fb162121ce00986b323f2416c383486d9f6e302a2eccb6516ce2d7c1c1862b16c22d7c31d85d926051abe00987e7064657b414490748d334c0493445d99f6e374211cc6af0b4255e20fbc67110824b22060c6d30daa03040fb8c0902be004c36981f70182176436a8c0912d221b443c853d0b5a120434c852b081e4d4c18380130da61b540fb8c09018225a42ec886d10f214f4240852b081e16b434c823910e65322436c0130b5a1024313823910da12341d0907290f307dc36986d5181215040fb86d30daa302424386d303ee030436a8c0902be1b4c0fb85d90b5a1b5460489d10a55176636981f701821b54604815f0182176418282350181176636986d503ee30242ec853d13ce030434b90e910e6447c34182991da2188a439c9e7035a14f4240852b0d2e43a411b82fb0c3e479419d45d983ee1b4c36a8c09090e1b4c0fb86d5181217642049413018121b6009927502c24434204853f08d211ac9198fc5046e18923cac01324ea443420482ff0c4a11ac82c46db846a4c7ca9845d983ee1b4c36a8c09090e0e940fb86d317fe305c5f98383191a1b5460480c1274235648828c1d26ee30442a785d9155d1a661d191f1096d180634c94128bd3115c80d45d98da61b540fb8c09018219742ec810b135248f22ecc6db24fd16063888cbe88632ff49ff8c1487f3004c2468fab005d0d6e34383558026408a189c39f096107de0fb937f01810ae632489b4841f0e0c5d041f780261b5431d895322e60302091c5b92275030636b8a830dae03045b386d50dae2d842a094390e1e031634986e881831b5436b8b61287219a432e812316be120450580c116c613b48d08f5b0216210c36387e906f615a406241238dae1b6c090d38f1415031636a86d716c2120436d86d928f244341fb841b16b9030636b80c116ce1b545b0853b28721c4c36d8a0b271e4aac5af40c180261b5436b8b610a7650e42ad89090d4e55fc27e8ede81673f9c0278093a98a060a030c6d51df9017e1c69574803f0d3c727401d8026027485f827f050e1534898818108b6)))) (q (q (ReplayFast.packedGroup 6 0x17bcabe8131059e47947e143c793a6368c0d68d8d0672118c6a0931a83ff162423f89d305d617b40ff957d078e17c444985490a7a4f9ca6348938d2e53bc4d441ff83fe162423f89d3025e0b440178f8729de14f498e45eda4de17f46c143c585ea372423f869709b61adc35d89d32a2e134c26782eb025e0f1444983130bda26a42a594ee91271adc167914286270f1c23f89d3282e339c18980cd29de0a1c6084313816e224c60883132079372635d86170c2654726d1c6b705aa0b4c2668dc485eb368c10084db0d6e274c234847308c2033409882f52a71368e35b91229a47139c27189f099ef1a6c29785511e893046372865a974714e49c74b49969218445af4b4d9416184450a44c18a9e13342604b159abe12da541ca830c222a32587caaf0c222b82586cc7d0c223042585cbff0c22317257cca6b0c2228ea574ca5f00d62e2a4d8c1ad0199127e0878f5b2576468442185c50cde127a4b7d2f5247923962a58685127a0e6487048ab825e3722449c6b704ca099caab488f9f9a44e47f645598ab210342924889865238223d8c45713611ce629a92fa8027045c00946f38a6e14d461146c18da63e2a2f2c31d0199170e04c83a88b1b1534455455f826a3e5a172c7a926e50486172871f00422c545b38121181e3d7c5568bfd0a6a0a140fb8c1d0622157c8e590bf044607a4824455f982a03045f8862b03d63cb2090c2e505ce04822aac53108f246247e842e580420b9460781f7183a2eac5b38b15182a2ab42aa8bfd0abe301c76d81b51471157e2a881eb279115563468311018214d42aa862b17e2153404e855f180e1024a408c19112611dc444910c8abf4fac2a8814d253a1c622aac3110d46030476e885308fa301c7dc854f0a82239486b44d189ea25ea17ac5572ba504860e28ed6804304848d6802105ea15542688dd12a3a54347d144d180420bd42aa90ef10823bc426883110abe33dca70858d0a8243bc4208ef1062233dca70858d10861ecc243911a8b1b5434552455f9f1a153c18890ef10823bc442187b318165384601854121ae05344e08aa889a3048401082f50aaa43bc4208ef10d3e07dc5b28b5f16c613447ae830910c253842a78b610a82435c0ac8fcb225e184c14a91cb16b913465b18b5f21de212c40d81b112de1ebc2a784d116c115560fb8c1726ee2abc0f58da285eb008409081f7162e2ba417a83091eba06c4a3f90ef1096206c34d8b0f161625bc3d7854f161a13462a084b1a1ae121c268927a85eb07dc58b947f21de210c3d98b0f10c2153c2a88b0d0a82435c0a689c114e500862a3911d0041047e26d82e71a4500860908ff305ea12c401081c50e3e047c26d94f50abe158c2398cc9051223cc32d411f9d8a0c4414985750d163e3487793b522ee210c4228443032e11a43d9858d145e2f9c551811f0c56270430185548b1b43bc42187f10fd21ecc188858d2ab2412c0f482232b2d1636aa28aa103f618ac29c8aa50b1a106a211c6b52a7100860e281f716ca00841848f5c80432d7c21186130041108e0e2854721de210c3f487f108d22d7431583830a72108c9fa84a2896307dc5b48c1717fe184c2348aaf17e607ac315955285eb07dc58b8b111d2a2ba209ec40f0c4104860fb8e5909620484360888f0e7204f45d28a1d09da556c7c688410aa20bd45d1413d8de6136c2a585c3021604f451989f10bca15ec92f413da3ae2a9c7ce813d24bd1bce1498eed2b021bcc8ba8843026a475c3cf94048e7312c4447829303ee396409086c10a961a7c38e87b108fe0fec27a897b1522042c39c8f128f631c74149854b0f62136c23f83fb12f6042c789854f1d5e1c642f2813d13e11ec638e8f8d2b02153c3d8488f83ee396425881210d822d344478b631416550c276915a911f2d342a5869f0e3a223c26d847f07f625ec541810b1e260a3439cc2a90a9e1ce43ce488f8e3a152c430854f254a1ec60d890ce8d8307dc5b48bad0d8230443d884ed14751ec695481b514751b065b483fb155e042cad7412189621a7c0fb8e5915f20484172888f0d824dac5d28f8d1eb6153c2a8884317461ecc2a08e0121ad1b063608bf723ae1bcc3d8861324ed1ec62a7857b0aa21ec45fa814d0a82435a360c6c109be33dea868aa68d830a4c34f8eed1f1a3bccac091750de6210c221818d026a475c08f87b30d821554a55488f97f22e9c605888f23ae1bca172c1f7066a396417246f385263bb47c68ef32b0245d4421884d08861ecc3e394ed29563fb412786f285cb151c1728cf722293b1634f8bf9155201ac51a48898a9e3fe2090c4b115f22d945af8b4d024222245b1853515064a949608545036218ac0858ec489a31424a4e84d709a20f143cd412195063b5436f81209dab3b542738a0a9dab1a7c06090b50a7211a45ae4af983ee2da457c8bfe9cc302742a6817e95f31a7c5578a3b00d7139c03544b183ee2c5c5748af909622c3c8eb8a0489632c5c5748e610a962be438e8a7308fe0fec27a810b09623c4c2a785e49cc31a6c5398b0b1cc201ac50242f586223bc47dc88350a9e3b5417a4edd8aa2495276dc7190f62153c76ac14d13cd3b36ad5904a8de703643794ec5a2622d7275ac203282d3a9639081c506b93a56a868a729cc32c2c2738a049a4707147d08d2329e9008626d8dd116d2008493b48838a9a) (ReplayFast.packedGroup 6 0x50c26c5c5e11b153d160aa82d89e8715048614f2d93e614cc4fb4f1d97660e0c5df4a21944213b42738bbe9e2718ac87a4efd8e3a168a2e4c6bf1086211441085c89df719ac25048839bd607ec08588829dd71ef46ab4ee58a9a119461e420f86fe083a76fd1870e9e4014066432d865a4f142988c649db714dc5b54d15950e14d45454a25813a3452510ca2109be289276ac9f509be27e2762c22329d938fe0f592de9c67046408b89a484df082491c826f2255004e2a58c3d1bf235441cb94d503de004a585cb0b15b515c62b88e329c7707dc5ff40bf819602fa6f0c0cf1bc10b5e35a82d680431aec010429589be0a52260c4c1258d22fe34e88be8db3197436c401983ae006260bc0eb21011c4e0fb8c168acb1c4c2b248938b5e224a6d2c07f1b49345629a90dc894f129c68a4d359c76188a2e4c68d0b91255ea6d895690631b4c418437580560dd21b7c6ab06dd26f62978e3e929f02144de40bf817e253a650c4871a691b6636c8efa8ebb05143ae40198032328275ec6d71e5936666cc935892cb4d5c4b24eafa65e4c8a74ec38106fe28f274ac30f1d59295627184ef14a937ce62e853518f92426594853516710cb69e28c5086570cb41958908924b274c1cb854b29a22494009802e8adf37cc2b7895e91070dec4414e4b996e4e449c64e01957214e45624149823a0522395c44908961caa6ffca6b140e0c3c5134df9872e176a37ec1a50df937262b890329b8b1f1ca814b0595aa137c561416182c22c1429486851ce52c160b0852a95eb2bd45824da38e2253dc322912a98474c3c611853318952d365a68b288de72f4c29a8bc08bdf1bcc2f78c349b2331742738a6a99ff31842738a6e8bf3184c2fc45f199fe17c26c1d39b158214e455a4d719ae22c7429c8b269ae314dc29a8b189a8313d424392892455349605b80b50172070c19e8cc88c6f110c31b4ce789be3faa65bc6b5238130f69a388b697db4f9c45b4bdb8d3e0a3408784e7234123f687c88fd026a4a925c9c4ef09c6293a5a6c5311661098e8b282628c8f012c02781828bb3152c96c4391923647520ffc5d903fd0cbe197864727bd0c961c883249693123429245fd8bfa30dc29c8c52962b043c27392ba8747174c6b64263840a098c12143258b560e8c1924b0f961a3542492c01707462494a68869513a61754340867b16292c3634a85ad28b12c2e545830d153117fe8b2953283ff07fc2ff869513a62be62d694591a8d2ba6102946526512a0e102946523a525ee0d295ac92df1c7c184834b293124964e985db0bae0e8c4d248dfaa7e537c2ed4893871e1752407c5db071e249239cced713a61b1644b8d2f26b9190e35d88b68593098c164445b88d6116c06645ff8d7622dc0ff45658d660cc42b2870a8bfb14d429b8c248bb31c444e985d88bf725bc70445f194be137c5274389871212ca1a3c62b1bfd07fe0ff84c108da0d1a2c3c23506120c0229ec53b0dd10d1e2c385f503fe17f42f88587053217b430985fb0a7a17e4aad81b5109621343b9881b0f8e1ebc3068c6d1c1237e4184810b068e087c0a545f58652162635985b48b0f07fc2fa85870be207fc2c4863b0bd9161e0ff84c108da161a2c4c6130bf614f43068b928b0f17c40ff84c113a611942c483c70b0d16260ff84c108ca17c49ef85878bda17f430985fb0a7a1624aad85371096206c2c381b50bf117f630985fb09da14f22fcc60d17b517c62f881ff0beb11b426045ed8c2617b22f8c5f503fe0c7c18488970c5a17e426286130be117e60ff88970c2617b42fd853d09da17e22fdc60d14cd17e60ff84c108e213dc23f862d13a634942a79517197d17d60ff84c1112e195c238871f13a60d740de8cbe8be34ed42f645ef8a7231422f6c60d190d16263068c3c8a7b183463c44f5890e32da262c60d2709130630986171c9507fe0ff849f8c72225a230c6b72a710f1e198832f06250f1634b84810d0d0c9e3098c70864b1a5c46f89a88627117c23880cc85eb0c9419380cc83ff07fc16ac63907820f12169c62b17150b3e12195df048d080623080cc83ff080423f869705ea1adc0ff862d0c82190c692854f05a617dc26c82cf0be90b4e10081ff0c5a0bd432086430d760bac9da830908fe1adc4e985ff05aa0b4ca8c8dc5098e152c44941ff93a62be41008589093e1aec4e982eb06260f1c97c893d059e130425f81fe898311fc407854b255e046425b804d2a5e060a1e3c6bb05d608042c4849f05ea1adc1e3854f03fe2184261959e878f08042c4849f062611fc34b86b7078e0f1434b85f109890f1e2fc84ce862711fc35b926f0bfa17b41e382d92a2e04bc189449fa9e213d44bd8469075108062f7854f05ea080431686411a4a190a1e2c5b30d890b5e34084cb0bf5080626082010bde153c29e82f52b4a1adc35d89d305d60f149f386430d362184661830916160b5c14c8b4915062d3439c849f15d12c2e098854d1b2113062f782f50d6e274c93785fd09822be69f386438c2e4f8a2f7c6390a7a1aec2848e910a7a0bd4ad286bb05d60f142f790ef1d7a21343e392ed0cb211ac74e8079043e35c22f7cb0d161e2be439c8b0a8a7b11a41e243c78d6e49bc2fe84c705b10f163098617146a2fb45fc8ba315510bd626d86bb05ea37241e281ff0c82190c34b847f0a7a0bac1e3453d8bee)) (q (ReplayFast.packedGroup 6 0x3d624b7c37b0b99259676385e71d0d078e103916503c50cae11a953d0136025c4b7808512722594910832b0c8a100c31240df846a1614a9e896f010a026c49c89650bc2037a80cc4090a7e4b0c2439019221a069c32995a708b538a694b8e291da5446e11a833aa217153caf850a988ca07da7acc53f08123d6433b86750a4a42a493681a70c7e116a881d271198247323cac4092a621b6c3408794a20308d486095e12282250287dc48121ef49b488690eb8c5a514a873cc81052a318231ac3810c69071e0e081c69e9b3d34a424fd79082213477887c71fae1bc2870c1f915b9437614c90dc8acb56848ed44a187061282151c71d0d66159431d91790545437e0fb8bf2a1bb43049788584a1ab0c24863c2750e6526a62d989a885470cbc1518706a013088ca284fab861253a268cc5811a311976111928a8b931a2c2e4865f0cba4602712c4e91c493a76063826b2045389631590c706fe402270ccadb15920a5455e4d239a4650626ecca43149e0df451a48bb9d3a22ea693c6092b052c162dc8dd892df16e47d5405f8906017a282d1030a09253e29893ee894f045c253463784be18da398c3cf0e610fe629483f88e6b137c39a4629817218a206fc0df129d0b7623f8e1885930b2416e47398d624a320f9c8f703e51c860f5849683e7432c0f98d270e4207fc35d87390e3e0a1444b8f5f219e18e4262896e8d7b136c71241f3960a07cc35e8d27216246b46c8d45b1b2237b45ba8fa183d63af26c8c62b18762dd461481eb2855349e35d941d0cea071414295971eba01547ef822f063a3b7a35ecb0503e6432c69393190e3e3d7c35e4d27960a432c62081f3135e36422accfa10a8e15646934d3b8a7234ea858c2850b0938f6a9895e1082134ee31593128e43127c2f641f383e6432c5708abd0c261c8456d8295235a2b22390c72103e6432c5708abd0c56184c7af8ac9070614e450084e71f0907ce0f98613160934c611a86db060a53a42288e3c80ab0b9c02a4b058e3e0a148c88ff3160a196c65f81bd063a0d72582c71f0d76433c1848f71066d234e31694e883e7432c0f9860d112e18e456e41f383e646b48658d3115aa2c1467b8acd11a642c2698cfdd10861fc40e290cb156e2b0c29c82851c2211b47ae8ed7203a0e945548d2305860b044fd837d00da34ec69884a29ac71a5c6b141f3a19629ec86581f3050a16145464d9198ba14e435ecc5d14d6364435e4eb58b663ad2868c3830ba1433e173835883c7078c3114e4d8bde42346c14de383d6393261acde3186914a6043808b0a512d264a58b4883c304bc0f050c9861209d441f4cc18c5a3302719c6811c661b1a830c54b002e046404946bd821e1af23f3c68b20c10c7e18f86b30fcd42d62a0936ea1672ddc0878a10a16313d48c885411f3a3284144822f048541365608ab5154e0df4a6146bda31a413435e40e581ca092a84cc63b1a6d071e0e38cbea12f0c248254a65834e033252ac4df14c91dae52a8bff09ce28ea31ac4e303f50a4e31a876a83e70c447ee88410f52210c3d9833724ee110c34d94ad052653b415a81f30f31424e04a92909a6b08cc69a4f39a03a3ce412350838f36481c31242b1856235ea727c6fb027935162768d449a3318ec38886b1232e34647278706a103139c509507d9872309c2708a46a0eb1a7c149917c970b07e45c24f4d84463d32838c4090a7e49d429486810df649b22b0c3830ac141968cb832106460c4a82fc5b1040d350662a8383187112c635a85411a820f042584571819a15c4198942ca0b74a84a21817ea02b09cc80d4c3f8cf619f480a901a886330fc2184fff8d1a3ffa5cdcb9b19113466388863b1a3216d282cc6d50dae2d4a819c6810b720ea425b4e0d8c4618942dc84109bb3102c69fc64f0c4134668328706826f34646ec8d3f026e3832698c1351a611c06380913b0c41408e65f8622a0374a84a198526827b3dbc0448355027a00ba80ac27304d6188a16cd45d05b11dee70a90151dcd03d60c380f502a21decaec4d698a722de259fc62b0dc12c0659f8d6916014056111814d2ab9402e36986d518ed38e634695269c53153c31695f09bab14e49854d279c72033219dc30124420cea09dc13b1c5125d66ea89751a4d22ee51788bb1469402632e91eca00b2c0c1c08fe09d0b3a14188830f169d3a16575830d15f5178606592b48bbf17842ef8e8492771e1449d9169104a476259fcb9117b20c2c59f50038d461bc4ac488669fd71b4c9cc4fc58da61b546274c3f9f8a30fc62d4fe1a87a512c186830f15d930fe1be8381187d3f161bf8381184d3ede34692609f671ac432793e09c0719fc34281ad1c053eb6a8d8d6c9f57101c3134a6589ce29927d2ca6d18be138463f4fa3a41a29c27cec40d212d0d5e372835702fd3e5e9b086be986b31441be8c349bc70dfc1c08c208ec7105c3b14a31946228ec2a88a329bab378c0a0813b1ba9045607881151a053e362d992bc9f1700ac1d54eb9a6f249941ae4d398a9615341d24d2f8e3e30441af8d2f06b125d64ba8d389d6b18e475a9484856334e41588d608d8b1b1476b4d8b9f1e458c1ac4d638a8642ba09fce7d027e385a2f1cd630bc2178c75c4d639cf2177c7414d5b9b16356c2ef8d629ef3109c3104f6f8c46189404583549e933f948a4835c8d8b3fcc3624427884e) (q (ReplayFast.packedGroup 6 0x15408f8c7f29c221943d9880529da487411183f7209d047e5368149023e56fa02acae300aa31fc2ab8c730e3e3d7c62f8479050a32140a48b4713c2433c71f83090f3a1e9477887f729c24c24645906518310156142814900a9155e2ab90bd18bd155e5718c8513c23a1c621862b0a723e82250c7f71df5127629c87a30f4a20943fb85cf0cd61284069849a88bb154490e8cc11fd50526571871f23da44d45cc8fd10f4a206c3fb91ad18be29b40a48c7f1f4a14d49c9849d249a31cc23b92230d2a32149ca8d76829347b489a8b991fa21e943b9845d18e607142a391ed14da1ae42ab8dfd09b613ec60c91e100da052222ed1ed226a2e648d68c5f14da278490f84db09ca53d42b18c1908ba0c6c75251edaa2246b462f51e987f6317a752c2851d493e0e08792ef1f05479e5838d6716052d2e3528b4a85b7459416d4b4b8d422d2a80fc52122751d2e3a5901ea29f0d9420b914f27ca02428eec0c923b7356423a49b1889226c2836c08120d9476666481c3019920d69f48a7081fb1a8c15a80fd1069275629a810f09c227548e4c79f0fe247228e6c1e903e54726154866f0939265631d8994a20308d414295972baa0b3c0018d910096077414f8f3b1a3657848809212a383364471e50c78612431c1674fd38d1a1a445544fa3983a2eac1868b6687e30fc483148e59d0a2af235ec1ef03da00ba2dbc2e10d5a0baa164c67b0d060b24a4941db8f623e8a096d0730d7a0fb41f2844523fa16dc09692e48203076c080467d8476196a096c6bd08e216b483990cb088a47f42db808b0cfa04b40ec9483204504b61f2867d07da11148fe808b13ba479c29386e504c20c4c09684d68d7b41cc22286950b5a432c8fe93c1090216dc4f385c9232e1aac45b45c98d0e3cac08289dc8b6f465c2db8de5116d16de2db808b08e20c4c65f91d28b6f1114839856b23f904ce02e808308723ec203bc4ff00f201dc05a80170265101e2e486bd1fa50f161e285b326363ad21e2ceb50d6e52042de8407078a103ca9c43c5880e1adc2d9951b0b6e23941e284228b6f101c35b85b32a365204a42854b0d2e11fc2db868713520a7408c84b7122627741178f5f221a092c9bc9175081a0a1c6e644078b66546ca40840708fe1a5c95789a8a367377c43c47e78da61f9a8d8c3191a61468659685351679402633690092abd467e0af92230cf20c1a2f5c6090b4e17aa6fec5570a7637f28ccc5b3293d0cce05b80b50665440e4218841100a3bc4881506b85fa4512735cfa90fa610fc73585929f1708bc1244e058406352a122c2031c0a0912724c0171f1534ae1bb84109a2f02dc8354137826e25d468b8e49043e085409a8d2a9adf015c02e8d6e9337195c4cd5167a2ce0ab28c6c6e506bd352673c843f1cfd0e6e0ff833684ab0e6c1c58d491235073e0e782550f2138ce1cb85af9c6617520aad16502aa0c020f0c6950d0216bc0f0480fa9aa00bc0f7880e83c31ae449e81e1005d352609791091a9208127b5c5511ed637aa7b4c7af1ed237aa884c6b92211462e5fe853917e146262d6926ca303075c2ff517d953606d44fd4d6d8baa175c0298d6c87431c4c2a88c02871f0e3c1d0893ca2d301d46a743478d1a0d1a728c37b1e0507d68b4866b1ca107560fa81d48ccb1a341c08664a2130a74a6c413182620684a6b9108a2ef13dc1cc8388a2eb152c08c918b0d8d0e6608c83990d8d45ce641853518c5455e63f8537188545561c08ab0a2a7139492651518d1a14e42b044b38d660e7e1e385b480bf017c259839f023212e28a5cad90a6a2b1a8a4cbc50a6a2f5a49dd0191eb1199e14c90c08ccb24ec33286672362173a8a1cc470706318a8a0c40305e917a69b485e8a27318b484f512f8c9a188a895c23311d144a6359911d865e16d4198c33108b5443604c9060a1030e041bf8baea0e319e46ac4027802a009c1d594dca0731c4431d85b50e0e06b422d4fcb8a722efa4c2c6851ad90e261c489849acf15642a6809d1f965754021827f20ee359c88d868321993f2e2a685590d7616f4232846b00421844a80905d217e472c3aa820328ad3c0611791ca9c33056c1834a55880e00ba0b0ca5502c117a65de852f177d05862f4868102c129562a68a5525b617a252ac15f20e1264e97e93c3158123a62a0928907f11ec652a93748e17121c87b45598c26156435d8e190e2a1c8c2a6918301f206f40e18ed51326257a07cc54d23061c548d18f350cf21ec43918f01013a44c40bf80f911d21c2c1ae48e9a93649b4382910c8f631c5418c9401269e4d243d887088e17468c3858709034e099c4744e198ab2153470c903906a20d3c8e590bf1dfe3f2c0ec8fe7214140e635d8ed585ce4d72745cd911abd386670c85589a6334c4aea4e19813a15340bf82851eba3f2c8e545e98812504a273ced509ce13b456041618a9a10249368e8b02be05842f44d91805a46ca6a2c6bb297e54d2696cd4521022de25accfd127a22702489d0391a5a2d622acc8f7235a16f48ce82850e3e1aec0f990cf0612156488e946b122618b431e83371282364470c49138006467414295d708be07c416789410132013c4898eb8a23b3494873c23505051566001919d0a8e07146ac86470cee19d485095871fbe00b4aeb8233012a18fc68d855908213b1e8738c44932719144c94e878e3e) (ReplayFast.packedGroup 6 0x457473843339c82355cab781411f32379a196c5b127210b96199890c83b732f437440f585ca0d249b180f503b64dc441f832c869303d40ed852d06924b0c74345ef813a3c0c0ae840924da575c31286810d0619d433d822f24ea1dcc528824a869303e479a9183038606f433a864524d90b9607a852d1385076e07a852d196a52c417281ff0bfa210c3cf81db127a360c8e68fcc85cb14b42ac936f0bdd076e61581bf0ab239742f740f591ae0b940ed94b1185603d41a488891c12516c18492770a9e3b221a4c1db127a235c17281db0bfa0d2442145fd985652c435f8fdd0d861a74a2d85fd09b6361c22a45e98302088c85c43498f3e52c46c18fcd03d2432c72640f583b630ac28589e111ae52c4172852d1ae21a7c35f884310821ecc3d48149127a0c2c83a8ee71c2a1e3407a90d28293057c11a814883b7235c0ed85350bd24d8c8a48349165a452c5cc816116f90d2646b85e9229218041a445e983b6235c1a4809d05ca14b433f877b0bd120fe36f883e8bd31b7c8c985e9278519fe296867f0ef707a4379c903217d19fe36f919309cd17a63618ef90cfd076e46b834903b6359c8a491a117c205849b141db91ae076c9b185e92ace45ca2f4d36302c21dec8a4852d0ac6452a0edc8d70692027436f86f303b617a42048f0329020dec12e8bd48de70d2417286f2907f41044c946f3853208d436f8ffb060e07a40af91931325076e46b83490dbe076c8208d1483b7235c43981da8cff1b7c72885d083b70b942f881db12122b6a2f8cfdd2b6e0c34421884d03621ecc3e38e6115c60d0a1a4d4d305ca1bcc33f8349107e29b45c585f115a92b8e13a814d2b8a472a536d4d3065a057c4448e091cc237cc18481b11fd117c6a6985f112130a3c36191a724fa29b4426483f8692534c379832d121205845c58b9915a90d26a6986f3065a14d41a4890902c22dec5cc8ac2869314d4a69867f0de60cb41728349217e09d457186c3107e213418487c71c12386c5bd810b234e2b0a571c5f10cfd0d26a698535065a2b8c1a481dd03b2548a571d4d3065a14b47f3815f10e62b8a1a4d4d303e10b9617294b129a60d2433fcc5b0a6a31ea1a4c2e522920d24a5886018a5a452c300877b0ac621cc8b94601a9624d8c0af910f1c123984085830903620d143e084058f3e07ac156434985ca4d8ca58914913a6468460c815f221e398408581b1229643e43cf87c1068a0d2418482751bde180485f86850cf219fc15084051abd306617291a1296245245f0c77b22962e6618588a48ef72df429a8b8e8aef1234a2f802e85cb07fc17285e913c2534c0b086f30c22119409042e583fe0b9461594d31ace0cb2172c1ff0aee35c430985ef219639746c181e9127a4b7c81f830b0f3a0854172457783fe534c4398d6702c224246f985771c522e2c43287b30ef52d1e0ff927682bb0574247927495c7534c29686f31be62dec2b18ac293c3529c7e58bb2927b24f46b48b6e927b14d476d48eb8496090c04c912a91af14b465a4323864653da42dc93d10b51dce2a688eb0a4912760a6920e829357bc744405595c61dcc5cc88d71916052463f849d18e6154402a8be11cba32140f593c9168e278411a857918324afc1894c439b1a52bc312449d91ae1dcc5cc80550a82057caf7849c9833306462f854b0d2e235c45b8c8519161b4c0a4877317322b8c2608cc11886455cad44cc1846a41748e54c1991ae322c60c8d19116e32142608cc09a33052463f854d0a82310c9d28c7299831dcc5cc8235029231fc29a88d719161b4c57195690c56310c64ad1cb1207010c82e48d78e221dcc5cc88d71dfe488c46348d795c6052463f87111ebe317c02a8be10ce6235a17dc683232e0bec68e477380aa2f843b98c8b15c6240c5a3830b114a0bb468c4a6d83d21f1c70f49cb8dca0254a928cba93831a4436b89078dc21eec75e81e92a764b5c82548a5920e042c7e8879d0f3e3ee43e088a52095241e2a6809d226206040d889ca92071dcc64586b30ee6322c571805517c205243888e4718fe317c46bc9d514d91dce57187731f9a1e7c46b477380aa2f84186877320961ecc46bc7c111ae052463f477383d24b5c02a8be1061a0d0c3e3869100aa2f8418686eb0dae0d0c44787c103d21e7c3d98fd12096042c11189030dc23fec621862b0ee5240e11181e91ff6310c8ab853923d1235e02a8be1061a3dcc5364773a91a32122b1c30d013a158c3e0879f0f663f4494a89c08ac7521c7f681b104ea398485f814d2b311276571814918fe150402a8c8b17c2435c764814d173232540da8a6c829301545f08149061212742b18c8b061e199c5a34563a34a052224ec149061201545f08b99061a41fc64541498e3a158c24e89af0e3a27842a390711ab2430c0218c850ee6322c2368469029218ac6214773a802241a2e7c68f11ad12764d7871d1732151c6ac90c315c632140218c5f2a263f443ce8fb92096088c12191cb03d2310c6bb862b0939158e481865a8aaf088c0f48f6082931b4c62f8c1918860df429c868f23a20234aea405580aa2e640a489e10623225c225822da1ce25020a4c1491da9047e116824680ab2b8c02a869502922d1c08f8c8b0e2a391c8148f4318be31fc63993b914d9047e02a89e1023e004c62f411f80aa1a5408f93f318e5047e0a48b470622)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59c0ba81791eea38d41e5801f1aae0fd46e585a10e76435c2668fa9027d05e682e959320c5051e09c8dab03ca0f2c00f81471cfa564c4288d56828f00cc73b81e5017e11140738139028e36ac068803b003e136c1fa80711c2e39a426b84d50d62273c71a902f20de1d920a3cdab0796007c1f483eb0b4239f46ab850b1b963efc39d8e7f0eea47cc71a818727da278209cc0331cee079466e817902e605b472086e920ba38d40c38e810ca639c403f8e8301b2094c10f8731028d046e220920a817f00cc73b80e7017e01c46ab80371cf607941e5801f023636ac6e580cf082e3fba08dc0bf023639f473d81e507d239e421c8e8101ce01c46ab80331cee007c0b98e4101aa426c09c85e28237039c05f80710066136c0f283f5023636ac6ab8e7702e639047df84cd1cfd046e07380bf00e200cc6ab8e771cf6007c6f040bf9c2e39ec08d80bf1cf9046e0f283cb003e564c1f48d5703fa39e205fce171cf600cc73b81e50796007c05f83eb1cf237a43ea87d90e8e1da48178e3502ce05b47208dab0076034425540bf9c2e39ec6ab80331cee00dc0f283cb003e37846d5817302da390471a90450f1100ce0f283cb0066007c02883ed07de0f946ab8e790236385c05f8e7b03fb018c6f48dab0fb21da40b680e2817f355c73c8e7d017e3a041b58445075a04b40fe8140823700cc02880f70235003e3e98fa90766003c7de41e5a4ae0792140cffd1d0107960f280330a11079673e8033108e11520a2c77b00c502fe00f8433084a36ac05f8e7a827f40bc70b4033803e039c019813f1cee051473d836503ca40f423a94671cfe51e41409593238a548451842819cfe39e4248801f1cfa0f3408682dd1c8108966f48e7883cb04fc0a28e7b079639dc1b28491003e396c0bc8dab0076105c1c287cb0fa21f4c3a18de91b96051e73c83eb1aad051601980e7088a11d40a284f71cf905160198445027e136c8888411005a006c490414193a639e407380cd197e093474185e308821f6a09fc13f1d020fbc6ab84af19ba087c0a0413f8066039c02893b11a2e11d45d0844b1bf5038e8178e34817f0f54031c3670872494c6e54033a0aa15248f18cdd20ba418a00fc0e7006639040718d57003e39f409f8145033a379c81286b9028e07940e48f7b08aa11fc05f806310c507960198e4119ba16620a3ccdd01ce00cc72080e31aae007c09f819d1cfa05146f3846d039205d487441438cae39c200fc0331c82038c6ab8cdd0286007ca97854d22ba050682e8e70803f3a0c74089d3028236ac0718d57019e015c03e80331c8233742f19063003e39d431b8e7f182e0a0447f414381c6355c32b83488273195c83140e3a12200cc72080e30b2239fc73e8f091cee01241f58e811cf2384c3ea87cd1eea3c7c6f383d31cc5038e0198e4101c63dd46f340e39cfa3c2473b80331c82042c09c8e17033a038c85d81430dca15340a38e7b011611141448d2e828f39f40a08dab082e52fc78c907c82873c2408580331c8239f409c8e172176038c73b81411b56423c0c080ff293a0c7c7158f7b01261154285848707960fac8e78e79139e1d8c73d41418282050c1208d4e8287418c0a0c141006639040b481731bce05dc3de83f31cfa04e470b86c5259d05060198e4102e6379c2ce8e7d028a40746ab4135a2fe3a2a05dc4c71cf101e63b7814a8067039c0198d5700f2385c09a8f371bcd01e60198d57212200cc6ab80e71cfa050c0388de68093039c03c40338362019c0a3956f1cfa131c0f280670362051c73e86010282379cab784a7006606a405d8e7f031a03dc06a898b00ce471473b8d491cf203dc66e84bd099208946d5804906b500ce25380670362051c73e860103ca05046f3956f01ee039c66e83330d7212f4a3780331b56021402489a5277613dc7459168806738d46a48e791cfe063406a803301ee01fc02b80e713161e5c73b9053229e3ebc1668e7a894f019c0d881471cfa18046a48e7f031a05046f3956f01aa05b46d58e7901ee00cc2538e7b13161e5c73b8de9082e4942253c07d034603dc02b80e713161e5c73b90531f5e0b367d8824d1741079603381b1028e39f43008e7f031a05046f3956f01ee035402b80e703ca36ac03e867f059a0a644c58e770f2e131c73c8d4910b6129c71a816503462e8493d44a79cfe063406a84a690b709347d88faf20a5129e0a684a68f2f03dc4c58067098e471233fc1e51b56019c0d881471cfa180473f818d0282379cab780f701aa40c4a4e84c71cf2352433f84a79326089671a8e75006601f473f8057229e414c4848e7a83cb019c0d881471cfa180473f818d0282379cab780f701aa015c25381a9034638d42638d491cf201fc73a8049010a33740bc822503ca00bc1b0879707663ebc7d8825104be39c483b8e828f2f039c66e83cb238a10cc8ee422580fe39bc12b8f531faa00343cb8224894f012404286830c0255bc07b8333059a0a6c42d84c71cea05b408d83611cf2352471a84ad094e01fc8e283b312133ebc8038fb11cde097c4844a5199ba0bb41788e751ba640524f0c4cd1c2d264e4c58e76927b142c8fe49098c3a3a0a444c3dd1d0120fe6ab8e790ef70f5c740477387be3a0233fc98b23891806261956e8bfb12fc73f42ff85fe39ba2d8c18d031239fc2618e1681cf039c6ab80ed0693) (ReplayFast.packedGroup 6 0x2960198de71cfa00446d5844f23fe39dc24c803f05da023471a80f3003e093411b8e6f02261d6c3c78228811b02942918cdd01ce00446d5808d2906039c5d080a519ba039c0088dab011a39fc73e808b07ee05a49448e41031a02b408a8d5701aa000208ac24d008200bc11781cb2bae39bc1139425059902b62bd80331bce007c1b0836b06e239dc73c8499079a1fea052ccdd01ce00446d5808d1cfe10a42228e7d0066379c00f91ff0b4210440b48e771cf20d847208499079a0432046c429011614840d3901f005616e477a90cd1e2a19147e140119cfa00cc6f3801f01ce023401c80111c8203440dd8e7f088a029471a8521034e3c1c5d08e77093202b470b80f10abe06cc2ba8413139e1ac487840ad8a4212940b28237213a048c4e740a5802239040dd8e7f0066379c73e80f3030e05d40d580490ebe55340f28e770efe3c1c3bb88d480931e0408d40119cfa007c0088d57014a0fdc00882111cfe039c6ab8e7d009238d40d0808b0b22273c322856f182d012606780331bce1d7425383331ced0046008804787d60122008ce79002239f40198de7003e039c03a80471cee42eca5140119cf239f40198de7003e0f2c0fe8e771d0212640088e17015a39fc70987d50fb23e543ff859f09e638d40ff949c815b305c36890bb14a607fc2ac9073149d004673c83630066379c24c805d036200e403e801f01ce336c66f80f1077239fc0d0841924160edc05685e31a0604540088dd70eca1db41488e6f0f9a20040e683871efa13ca20cc49900721f543ec87cd0ffe0e1427885370832160a1dcd5951e62384a0ddc3f7042200cc6f380391cfa007c0738cdd01a206342bd90510376104c0fe87811cee3ebc7098e7907d60502108cd57019e00020a0c44d0b42030c23a4125824a39040738cdd02820fac7408d57030b035c738824104210506214844d08ea1c7489b412586e2113406a8d5707d63c2c7999122800339ec2a78e7d0066379c6ab8035003e039c22281250b2e11d41e5806f0e761d043e98fa90fc21ffcaca8e17098a563c73c8d491d0205041dc81850352178c0008e750c3a095a262c44501ce11d41e58e7d0066379c00f8e770932384c73c85a108c61314720857b14991316740808b003e039c808824d0c7e3a0c22186330bba131427945978066379c01a801f082610a42128dab1cee0f6c09f412588d2355c01981251e0e118c2cb41258aea39f40198de7006a007c73b83db093204922cbc46d27820e942e98d4e8b2b1f8c03744c986d6373c2d043f58e921d9c0a3c0331bce007c2638146875b1324019886f085a0dac02683ad07ea15042d843f580660fd4026842d06d60eb43678e7d011616542cb85990b63572c69b859d847e432a2ccd2890d7a26942eb459781ce10b4026836b075a022c019801f203e57ac9c08e3502fa36146508e5d045e474c7378a511a5a28622caccdd1ab1132621683ed13ca244c27c84a9187912ae1f680331bce007c2558333097e131c73f8e17032e340c3b487411b96411c6ab44ab888a109407195731c81129e00f885087eb21bc4f243d381ce4f6a199c33307960dac2268f330f3600cc0738cdd084a48a42d985c908ea3b2c1fd83a4869301f40198de7003e039c07881971f36340c12687651b9a1d1c68f8e4086670ccc1e584250f3616cc2d089e727810cce1e580e71e0e109429092ad28cd0c7e70b82dd8066379c6be87690e9505e66be8e1681c711140738cdd01c6355c1f991da81c705e473c80d505ba1cec3a087d30f06007c073831f1cee3a04a8f8e830cae16c41668e7117420d04071431f888a007c073836b07da407c23a8e7f0aea165a16ec0d50066379c01a8e79003e1dec0374179836200cc6f3801f1c6a03cc0c382dd1aae00d406a831f0f021dfc39f877700de05440bc91c4863f06c473c82dd1aae03540198de7006a38d40c38445003e039c0dd857508ea0f2c1f6806f1cee1cec39f87d31f52046c81790531c2e06ac6a442dd888a00cc07383f308ea16540be41e58066379c079801f1cfa079481a8d5703fa39da132c0331bce104c2148d1f1b55046e0738ba1088a00cc6f38779205a046c738875304ca55b208dc0331bce03cc0c3877902a2142c0738ba1059a3a0c00f80d9068206ec73a826b023639f416e8e7906e20fa431185b3210d0b760c3807f00ba1104a31411b9e0e39dc0198de701e6007c0ba90350af61d6c73f87d3099a046c73c42cd803e099c1398e71068239d20fec36b008e0fbc70541e58066379c0ba80d50fae1d7473f8e77099a3c1c73c850b07aa388a0bac1870066379c0798e1702ea355c06a8fc70eba1de473b815102f3142c78341758066385c6f380f3003e3c2473b903520861d6a0b3ce13275240d20a3ce1d1c2d04e628791fa806f00dc3c440e3834a39d2019ccdd1ab200ca05fcf091aad029673c83d510a101c62a383e51d4230f47d3403b9e1239da019c01f01ce33740f283cb006639dc05f8139082610a46d5803b027e355c1f580711d0239e470b8363014a02443a487451f5e1d9c73590db205e39fc7418e35139e1bec9a540a583ca007c1e58139082602fc2148dab006639dc01d813f1aae0fac73c95931cfa039c0388e17014a03449058e410fb2059c3b480e2827f372c0678fee827302fc09c8dab0066079466e81471c82)) (q (ReplayFast.packedGroup 6 0x3c400883cb000239ec21d818d0106007c7cd85a901aa39c49ee8d56807300447848d5700723a0201dc08701ce0934066844b1d06097c12c82ff1ce900e61ef83d7017639f2008c0111c6a021c01c81a3017e000473d80050066379c00f80e700ae00d406a806f0e761f4c8af824d019a111c11240398066379c00f8e171e12355c01a80d500de56cc39d4011800a000473d80331bce143c71180be800b000473d80331bce39fc0088e7d000a10e473c80390076355c01a87890e763ea42668178807739fc00880011cf6001421c8e7907d63c2473b84cd0066379c73e8499000239ec00f8e1701e21ef40508daa807339f43b98d571e1239dc006c3d91d0100160088e7d000a1dcc6ab803b002239f400287731aae39fc1e68e79012236ac266831e800b0014741808f1cea004473e80331bce00346ab80350f121d043c18038801b0014741808f1cea004473e8e7f000239ec0198de701ce01c4056800d04a2095c7388dd70476069c7318e3501e63c247408e770b8a0d94aa683870fa21d82056ce7f00ba39e402c89e080e303640a1400d800a3a0c0478e750316000473d8083103a1df400640398316003600f8341028500160478e750316004473e80011cf6020c0198de704be001473b800d1b5600e40688071017e015c05640718066379c0068dab01a2023c73a825f0316004473e8e7f000239ec04180711aae015c1ea8fb11cf23f1c4f04071879600141e98e76801b001473b80111cfa003403880911aad01c602680e707aa39e421980712b1d00360478e7504be062c0088e7d000239ec04180331bce00346ab8057006a0354056cf930f1100360028e771cfe039c66e844908660fbc78a8474800b023c73a825f0316004473e80011cf6020c0198de7003e0dec24c80371aae0034002805d1cf202846d5809121760fac4a440a1882e06ca006c0011cf6020c0088e7d011e39d40c5825f006e355c0198de7001a02446d580d1082e54b43a8400d800239ec04180111cfa023c73a818b04be00dc6ab80331bce12641bd8e7f001a034406c8dab1ce23a0405087cb0fa6547c73c83eb1e2e10d473185db097251ea050c0011cf60d940198de7070e17141208e62801b000473d80830316097c1b280331bce126401f801f1f621d44855875f0f9e3ed43be8385082e36ac1a090351ce2003411e87871cdd00de02b83db01aa3e4c01b408f802239f473f80011cf600cc6f380e7035a11244868e6f011e39dc01f849906ca02846ab805707b6035401b873b0e7a1cfc3e487cd070a105c6d5808511e63a0c8368401030e06242858e351c2e059407f82f520f102860198de7002239f40478e77093239fc0008e7b003e039c0508e831a8623cc6d58087082e06cc052c0f31c69028673f81ad01ce112448680010c5a1892047c0bf002239f43b980d50066379c01a8e7f002239f43c4873d0e8e02840478daa81431cf47ca873b0f1e1cfc06a80331bce00d402b81ad01ce11244868e6f0612007c04288f3136223bc741824d1ce21e1c8368229227e00340c3811081230f2c3de4011802239fc25f8e79012239dc1e78e80812339fc00884bf1cf2411c3bd8d568023004473f408d81a203547758daa802312fc73c80011cf600cc6f384c31bd2028470b40018002004405285fc802302446d5808d1c8200cc6f380111cee00fc000801f01c6104c8488d57238a04fa052c08d1c8206340488dab0066379c22280d10002007c07383e9098e051c70b876507761d1c2ba826508e90246214809081433cc46be4091811a390400080e719ba038c1f48140811b004473b8001003e33740468dab088a10a4a9795731cf20fcc02e8d571d02024412680ad1d0642142f1951f0882107c84d80a1014902b63299136814b355c7d781851f6102460008445011a36ac2149573079654bc73c80111cee022c0198de7003e039c6838955202239fc6a48e351c2e03cc024408d800242446ab80cf0022007c04691c510a102360198de7002239dc01f80012a5e12fc2098e7f07ea0242024c5930eda1f74829401180020eb42558daa800300cc0088dab0002010405280491cee10b41f384c8809302941b8844d011a38d40248e7f032600cc6f380f3002236ac73e801f206a1d6c3ba81510a1610a420840a5809239fc73e8e790066379c0468e3501e600446d5801f02ce0eb473b4001809239fc0088dab07ee33746ab800101ae035473890891c8101260088dab013a00cc6f380ad1cee00fc227808d1c6a03cc03f80111b5639f400f80e70092006c020804b0822355c731850b00ae0f6c7118e411a0e09341178e6f039a089c3c9873f0e5201bc1b181251cf101260568e77014a00cc6f3808d1c6a03cc0088dab1cfa007c81a875b009239040bb8114809300cc6f38e7d011a38d4079801f206a1d7c02481ab02e9045671a808b0066039c66e817d0dd2341c1178e6f029e39d447986ff06a2188c7b791c3066902b600883ad1b55029604680111b5639f40198de701ce029428e8519023602b424c8e77009a045208dc0a50a32147404680331bce039c018803f1cee04564ab95ee815b00cc6f3808d1c6a03cc00f859b014a142c17680331bce023471a80f302a50296176844f011a38d40088dab1cfa00cc6f3801f01ce47fc73b803f093202b472080a51a0d02b6079859b2059) (q (ReplayFast.packedGroup 6 0x534c01d860d18a652040969537093e0cd201dcc55219607a401e8b27092e2b0201cc03918a22b0401e8b2718aa263486581e9092e183401d40398072315401e8d670c56308201ccac1007e08d415c8c5300724264628403f98aa00f45938ac10d1603d45bc86d7007e2efcab5830b1d7a086ca7c403f96f22b0401e8c5501ea1564628883b1d7900f662a803d177e00fc5bc80410c5a011c31d8c56808f0c341cd404198aa00f45df803f16f2010462b8ac1008e3144359898d009218ac88e8c208093315401e8bbf007e2de40208c571582011c8208c50808f34dc11190cb03d23f343ce93df1f72425a020c03f16f207fc0208c511a6e1974560404183fe00fc5bc8fdd10861e7c92e8ac0807f07fc4c680f50bea08d43338c5706123f7487a839b109a18b43e395cf0c4a0d0c62882750c5657546108097228100f601e8c5503fe1ff462b8fdd10862b043cf871f1f9a07a413d8eff03e500f689a8b7880774f9c62940398c1200e436986d518ae1604624403981ea55a201bc541029100d61879340806743f441487a7054e19a4ab1401f803e33348848d50803f432c00283cb03ae007c2ee83c11c960abc6b78033010e0224042808b13a636dc6b98e991d763adc71b80cf076a10e43ec8faf0ed2216471382d11d5a064480340338d2a007c2d590cb03ae392ca2c8390803f432c6ee9161017a075c12a85d5219637748b080bd03ae3e3c8b1868329260784025804f018e02dca32846d0cb61c7c0aa81c902f5004634e8b4a801b008c01488aa800b0fbc8394001801e003400083e51ced000600783cb0022355c0028e41003e3374000873d1b9636ac8449062800300cc6f380371cfa126400f80111aae000473d8365001e00d41e580051c821f347ca8385082e36ac0b480a5206900de00783e90019003e0088d57006e39dc44480391cfe00cc6f380111aae00340028e41003e337401d81470ed21d047338dcb01ae003c6d5403b806e39dc0198de7003e39f485d8499145d00e601b8e770022355c00680331bce007c25f84cb1cfa12d424c83db145d00de0088d57001a001472080011cf600cc6f380e719ba3a042238f11006e385c01c8dab019e00ec1ef8e7d097e54bc73f84130876065c0a383490eca38d43bb8138807700cc6f380f11d02274c0088d570002007c0738dcb0e763ea47de9529032e39d473f88f3213d00e62198048806f00347888e8113a600440028e41033a383c4c790628023011c006c0051c82000473d80331bce007c73c8439001a00447848e77212239f485d849924161f5474088471f2a294c81a81ff01de4082008ce791aae1dec0198de7000239ec73c80051c82007c66e80631bd236ac3ee87431cce035c007d0891ce1003600680011cf639e41b38439001e1d5c3b2400f800239ec73c8e17001a00446f483cb06ce10e400780331bce03c402e80051c82020c00f80e719ba049c8179529055e38d473a87551cc600f41ff87e50e520734737913d069e0d449224011800239ec1b384392509003e70b8e79000239ec0198de7003e355c01a883f002237a2006c0331bce385c0008e7b1cf210e400f800d1cee105c6d5800f1aae471401f905300231f643ee87690e8616fc681400f8066379c07880011cf610e40028e41003e01040b48f271c6a39f40c783cd206a003c3ad400d882639e40028e4101ce00346d580111aae3c6c1f784d70b22519a008c0011cf6007c0a2400d9c2e104c0008e7b1cf210e40028e410066379c00f8cdd02d205dc71a818f211239c47848d57006a035c0068e7d07da55cc2258cb524de3a0461e84c0801b0f54037800f0e750016002818d000239ec0198de7003e004473b803f0072003401b83cb07e60fa46ab8e7901aa01bc39f8132806f00340088e77000a000473d80331bce00dc6d584171a3e1d243a387670076051c73c4037801a004401b8e7900e234cc8e24037801a00e40008e7b000a10ec0c68083098e051c70b876900b200dc0574071807200140c680011cf6023495181328093356481e403b8072000473d800508760634041805d011a1d4201bc0d51dd500360088e770066379c73e8499006e42ec00680051cfa15ec2a781b117ee151c77e4037800239ec04180111cee001421d818d007200dc6ab80331bce12641b2801f07960fac0868e788073028c0198de7002239dc01f80011cf6007c01c8e170076355c0248071098e39e48e2859480e3355c73b80050066379c00f8e7d0af612641ed8a332bce28ba024c0331bce004473b803f000239ec002843b003e0f2c037873b0e821f4c3ff90531cf20fa473e857b228d00ee01c8e17000a153c00080331bce01240798e35034600ec93d8164809300e470b80491ce201c473782590cae3a0a038c0391c2e0124738824d002239dc00280011cf600cc6f3801f0112195c741825f1cea06a441e8e7902ce39f46998dab082e3a0468f90a52a3d01260738251049e094c73a8e6f1d0602248134039802239dc0198de7000a35f401c8d5705ba36ac3de80331bce03c40008e7b0876007c1e583eb009239e201cc7690e82028c0088e77003e0a02008c005031a00cc6f3801f00220f2c01c8e1701e235f43b287671f2a1e0403880a31f02553c0dc8e7d0aea3c246ab8035022609dc2488e710a1219648db4071800a00e470b80331bce) (ReplayFast.packedGroup 6 0x7ac9418e3e82672dbc5458ded1715049e0938b8f0c1a2bc40fc85dd05c6125c00081eb20be2e2a093cb8f15e207e434f860d22f64dcc1848ed4824b03d401c81e9275a48945b184db14262a2c087909506fa534c5b741238f3e38fa080cd0d07a2342207fc2eb1e8903ae0f58a68812f025c07589fb014a3a8c4ff40eb812e038e38880ada19618ec0794097812e038ca6989fa812f03fc50089f3012e040407580ad13f9040638b8693219641cc4198de50d5616b4a6083a7278246dc8458369209e3b3c11a82bf0201025e5008097024503fe500812513e6025c07f4125824a53f407189fa824b21dc4ff8123014a0e4c2d789fa824727fc45b80a513f503fe20980ff13f250a438e854313f602941b789fe81ff104c4f88a0101fe27ec9eb88b681c715340528cb513fd025e9d689ff014a27eca1480970bb2139a04bd3ad13fe02944fd80970bb227d204bd3ad13fe02944fd942913f214d434a887721de210c42087f10f52038c4f780970b5a41cc05f89fd02260dec1c589f70936251c337942f13d5038e9d689ff014a27ec877942913f21a5443b85ad20e60b5405f8113071627f44fb894701c503fe4f985370b7a1b4c09c80eb93f602944ff80eb265a27d2075c9fb014a27fc81589f309fa27ec07f80eb13e103fe052812281d727e407593a513ed03ae05293a113fd02b64fd80a513fe4eb44f889f50a725742052c0ad014a160450040ad81d604cc4fb86d5014a280405689f31e5a18ac11c8c8f1fc5029635d80eb13de049c05289ed026649dc09289f70aa227e423480ff0c5627ca092c0eb0d76049c4f689ef014a1b4c43a8871024a3f7493b8fe90c5a210c426854f088606343e395f11fda27cc12980d9068e3e7a075c5590ffa2804075813f13ed03ae2ac811b0ffa28044f686d7027615640ff85bd0ffa28047ee884b1036210c3f8887701d60c2418e831b24ee0c4c2a889f113f218d46b189f481d7575c14288771eba06c40758ed9059e27e411781c1040104fe38f855903fe21dc85e8f5913ea27cc29c8f12827715640ff8fdd10823bc442188770c5a0cdc1848f5d038e27e41a3927113e63a1c4fb41399e5e27f2099c605012e27f2093c9ff13de029409389f32a6e27f430292c524ee0e0c2a789f51c623cb431589ff0c0a43d2093c8771ace1e541cd8b4713ee18b42a890cd13f219d477b412593fe27bc052833682474eb44ff411ba26a1562071c9eb0bba27fc2ac89fb21963774071411589020db2089d4970bad04467558ea907aa35aa086c6a1268103fe07f810d0e3a0c3435d82ed0cb611b413a83430f8621148778fdd03fe0484277861113f5043638e830d0d361aec176862d0c721f9c9da839b066e327429684db0362168c236854f024246d430540ff8e3a0c3486580f30c5a1f9c296911681e719f469b40f1a94246a2077c64d1369039e0db94a881c70b9c05d40d18b5a54c40f681ef19f2103c01740bf88f2440a057c48102ba43ec9578354815b02b405f80af13fd02fe7a0846b10ee323417040bb83f20002057cd6726fa27ea056c87722510296184830f061a27ac33389ec81430cbc19893de812f21dc31c9481290a4f9c04b81d901424754029894b2a6e474c11d8c11084a3c1c051c12d091e406a050d485012e08fc35d82eb10ee4f9c500863913de27ec8cc86132a6e08bc60889ed061a416c75640978d760bac43b93e714021a6ca4282230c7227bc43a8ecb13f6184c35f8ec31086210442687b31de21f1ca9b822f13da0c3488c92671fda521ca2882971dce3ab40c3844304f2094c19c872f0352389a047d0e302c1018e23c88828093153404e85e91ff500fe04c8246807724cc6ba4039958200fc01c8041009231448658ea3291a07a411d803a807f00fc5bc8041177e0124628898d1d9607a49f38c57111e09d4031403f846a00e438b804918a2430c01f82990d5a1a4c18385ad20e654c4af08fbb0a3610ac2084041808200fa024c049275a00e2024c1eb0b7a00e434980f517ee185438b808f18ae1b4cab1862b0091023e01f8bf7131a44a4a908e21074a30d43a780631cd9012677f8c20807f00e459380490e36023c6299495012e31443048ac103d60a1401f95071cc9025e593808f292a314c01c80490e3629344198bf70c1e01b4a6a820726f63582048d1d51d9648dc029903a811f00e4024808d8e360a148d440499d6a01246288b27011a1eac3cf8e3f158102365df8b271582314c9f88b79051a023ca17830918ae0bec8604049811a07a402480390e2e1aa4a04408f98a652543c5408d80721c5c5938ecb292a541c170800080e335ec09d8e5480c700ec01c8717235100ee01c87170076018c5268c5317ee54fc307806d1ac2075c5744063807e01245df8c5313122634560806318ae1a8402c8b790532196c225806fa182575407082f480c73a8c01c4059a50e0a3c7b090d9111e0c3431787a1030e09e40e74049977e314c01c8b270d4a5254560828d25be1e8c3ce882d0f524fc415a942f16f20c2462b8e8d0c5a349c72e8c50807f314c01c898d007e0d741af8ac106120b7c59386a5292a0a3415a87ab0f3e3f341888b78807f00fc020d24f007100fe6298b271bba52545268f1f00762fdc307806d1ac100ee41980398072314462a803d1ace30843159041158100e601c803d18aa)))) (q (q (ReplayFast.packedGroup 6 0x18ac29b9568841713ac2728038840f0c34452420183d23b7a00bc4e31f09003600b800c833f37741224131833e04c202fc54b00bd07f67f98e86817b02f474e41e5aa36408a0dbc0c9036d07862759440834b069483541cf8c9652220e5c6d7214507263468560838f16b481941c18cf61c020ddc7150d5d06e62948b48836f032c39540b1816234920d9c30d201106a67dc8144834720ec988419790763f320c5c1ff1fb905f60be8ba703162d944ac8191850a08d40c8829f059d064618890c0831f08d433c94bd223505f6554818b16ca05f45888713061e0a34a9b8c13285e1eb40c787c31ecd063e11a8585059e07a49e395d682fb063c0be8ba6831f062c89a8b6482fb063c0c58b65053230542c3817c831f06446098693031e062c5b28cb5053208d4860911f0612065c43587c7068609d40b895d4832f1c4c8ac95c30c5a300c28d86248323062ca9b8b64831f3564605418b9552062c38b828f2742300c6908f5f18162fe47908a3483171c4c60a82ed024207fc4f181e903162e9c14290bf03e5062e3898c150d360bb409081ff0d7e21343e389e303d24a2c96b8fec8313278c945873303d24b5a0c3c28d12ba06161068f3e82fb07fc3898337168e18b40be8c0b1ab219d4866417d8a9e3b241d0417b8f663b32079c0f3219505e659d8c81061e2f520bad4d3112e112c7f98d172762218c7ae863b06220cf20b7c00f011a052417386c482bb07e40b74149811a2b64007815d02ea052456a4175919e2c3c007808d13f22b640ff8aa709de01b438f88df1b1e3d7c284415d893e003a046c9f9011a4eb4007815d1ef605e49bd817482f33774105959682eb003c04693ad154e01b40ae8f7b15ae29e40fc871f1aba3d7c9d7416fa6ba477c000415da75a2a9c036909102b905ae76b935d0a9a374a0aed3ad154e003c0468ad70c1e1c7c927954914f10236046800e82ab0bd433340a18fe22014031400f801e2b5c467815502ba058456c80a103fe05aa050c639014105ae0078ad702aa05740b08ad92a6e006454c85f115b5058635b94810c7216cc34994b520561c5c91784650d960af425d415d801e3ad456b4155801e2b5c31c95d7119e05540ae8ad523aa0c9475a415d801e2b5c1e28155956a003c56b88cf01ea00e40518ad5070618ac347800f15ae54dc00c86d710be5202051d485045e18e4aeb94810b6654dc9f391d501e2274448d86e50146108a007c00f0c1a2b64307815c801f177454c88cb02aa2b6c350800f15b22b944218841109a1ecc77887a90f8e058453c92971da618b4317854f02d60064a438fed1dce1e340c680d9039d05ae11a95cf29d2433456a85e10d02359c8828e0c82c31774007815515b22b9442687c710861ecc56d8a9902c20e6c1a1862d04ea05ac11a801915b62a64111916528a20a2c17586b905b250d20b5d5d71a6e0b3a0b0c3090cce2c2a007c717231e05549d6800f0e2e1ab47a584db02c22c2c553809700da1a4c56d86a10da6177407a80390d1e4e8477f8ab5209a0df42b087f50fde2b543ef8ef129aa237c1f086f115060ec20b0c00f0e2e4eb434986e905321ab436582af0d26199c88f82c3231e2a9c77f8e5d02de05ac0b88c35074a36ea007d3ad0e2e177453c950703f20b84007415582aa233c4ca415595b21a7472380390d7e210c41087b302c22ad4aa38ad502aa1acc34a87110b5a18ec84c85f50b6a444c383822300320c24af582f302cf0a2c34341558bba09bc0aa416195b2233ca698ad52252359a0aed3ad154d055653c815385c602ea0a8c5d9116d05263fe86bb029207fc4678ae510861fc438f8e8704562b2c01c863508ca2a9a0a4cab50e3e127c56b814907063d7c01c414f81ea43d20a4cad903fe233c34e81490c561afc55a88430e3e3a1c3f8822b09ce530a0a4c25d15b1051e23f9176828b42641119097232d04ee05d8054823f09fc08f413399764cf4085814d1b8d049e8fa88c2824b224c4074019824a049c09d8b8f028a2e2c00c94e700710066093813b171e05145c591d50b5604941ca81330922392c00c91be828b04cc5788a8b0c261c8209dd3ad0249049e0998a8b024a2e349d681268267049409993ad171d04ce09982d5024904ce0998125122a12ca099c1ff171a1a7435f88430f3e2a2c5c8813b03d20a9c336828b02662e2c34a81ed03de050e2d68fac827704ec07a81ff21ea04942328b6f21960b4a09dca8b024a05045c78143028a2e2c09d81ff122a4b247ee8b8d27ce2e420a2c12502822e3c0ff8a8b29ce37e45c681e90d3a459a0a1c125122a050c7198b8a828704940a08b8f151642340928141171e07fc08584f7024a491c2318b6f170218ac36a840682831ab485b4133824a04a42328b6e824b04945c7814302662e3434e814500722a2c58a8a1282670504092c1430266051c5c681251d95051e5b1860f028a284c099814316c601b446f81251aa505160f490cb0265050e72393d7116e04ca0a0c133122a2fb209fc4db244904ce0998a12827710144214133826604ec4398b90827704cc5b18b8b151604ec5c784ef0c221b0c42187f1027e152441081eb244e49f4085866d0b9a0dec935413f807203d41c0915282774e74099c133171e2d8c5c58a8b16de18ac1bf861503d6174441487a7055a284c08793d7007104e61bf862b0c2a) (ReplayFast.packedGroup 6 0x3ab2039c07300ea036c0bf40e981d2045c08c80870a96042434b812f135e41dc1aa8f6f04661884043802f046a0c1c207816da7623bd2097c0e902da092c08c8117010e051c0178f5f0e2e04242a58c3d1b2103a68d6854b279a11fc3638e4702121a5c3748151033603a400d836b0ca637ea074c47f0d8e152c08483a901d204bc98a953c833711fc9fc913103363e22118cf2b0b7634d2012c015004907761b5953083770b9c0dd41479fea092a084d585072e467482a86970a96051c11995d70c7e00b483b9423194100b60168108804b009466680e4821316ec084413183e20774084c233038d03fe0178939046103a62e186c681cb07c48c3408b809a1a0c07480e505fe0a6c14e808b005e252c2ea8d9081d311fc17f804d053a0a6c072894b011600bc1b8932b1ebe152c0a3840f0212102c2688683063e1a5c07f86231cae03a4125809508e903a611e817f06ae04c407440ff8c3a41dc12140e5809a03fc34b80e5095e1ba434182cb8ca61882072c04d0d060a6c14e80ff05fe18843138089005e0ef47af837908fe482425f84c72656152c1e1822f0d721a5c0099077026a03920d7c62b138103960728edf0caa05b40b981af05960aec831431f860e189c044802f071a163a183c08b14a90bfe08c80ff809a0a6409780fe838f188cad88626825f00547af809920c24c5c4e58f8b194103fe1fd804d053a0a6c341847f0d2e03fc8c3802f1b5a252c1b48627045e152c7af89cb0912042487493b3288e0372084c29d053237dca238ef481cb1ef4072807481ff013414e829b0d0603fc23f854b0d8e06044a5823f0c4d03fe026829b053a021c017854b296e07c2026c54b009a0c1c27b82ff025e3b842dd847f096e014c0e3847f07f623ec89889c702123e22026c30709f20bfc7c686b908fe1a5c8c3804d01fe0d6a188d56720310136183812f1dc211fc36391870d2e12a402686e92a7a3e2c124861f139612248304307825e21ba17fcee1050a16b42dd82cf0c3646ea17dd355005d04be35c8ee1022e16b423f8697026a461c08c835a81ff04bc14e80290d7203fca8542dd8d2a0e3c1d142d985b241cca90858123fa233216ccccd22510b4e0de835c859b05dc8c642b59eae0b9a156c94106050a9675e80f2853f0df48a94297875601341254291812e07ac5214281841630342708bfa84f7092c0228ff684f3000c8a641118242479c08842779fa2006212fc28d27920c3c925820d01f9095e1c08f8284ab1e9c1524245821e173a0b0cfcd003103ce04b8255142a03cc13b801904be286c3698245015e084450681611d69095612a80f3815e03cc9ce8a0c81e7285c13c84db04ee00640578537050218b4148803b01e628543f6860707ee209c12b827a81e71c5c0794291a75a02ba140c2770032097c50d8a170d4209e426d82810a9e48fc377428184f202bc27c8277003213fc01d85370826285c13d83f70fda532c50a427b84f202bc27c8a0f04ee006412f8a1b09fe00ec9d2927b142109e691280ae84ef3484057425f9d4602ba12bc81b0a9e554212ac0af0e2e03c2122c0af048a285430a86090076285c354902b290a52041f49210848b02bc38b80f1142e183cab040af848a28640578a1504aa095c0ff825f0c72183450b425784ae02bc50a8245116d095e12b8849105a210c3f880af142a286412a8a0d0d2a091450d887f2852006429b85ad0bb20b548398113141e34b450b837b071602fc24d8a110cd6251c501825f0c5a4efa12fc0f322261c7c19a812c84af091450d8fdd143109560578a15143216b412a90170c2e00ea12ac0af142a16b412a8a0f048a286c50c8fdd04ae006405f870b1421095e0579429142909560578e9f142902be50c8257048a286c04b8fdd10861fc43cf882104aa097c36f80af141e09941c084650075099681b810b003a07a41a940af9432095c12a8245143621fc82a89af015e00ec00c8a1109d233da12fca192082025a12aca19012e37b450642459432025c1228a1503d6095412bc6050c22285c16a803a84ab144c4398a0c849f07fc35f4245a9a6091434a86b120e64c9c2c091b2848b0914508824d8d2a1c4491142458d6221fc1979039143207fc43f93e7142e1a7435f88430fe23884a90832f019a1c4450694291ebe283c696847103f60df401d42418aa2253a114c1eb055a34f425087a4807708a40be8241007609143728c3c80770904114817d049a176ca6f803a849b0904114817d2a7e00ee45b824d04820bac51c81ff143a08a40be88870c7642649f393df2226459451b83090f36000401d869d04261cca126c71f048a0904114817d0ffa22da122c24105ce281451c822902fa16b486582611d6a38bc7928a36848308a40be8175143a08a40be8ea31476432c0f487170482397450542298452287404b85bd03ee28ec1228a390236543450542458452287404b85bd110e270c2969101141607ac75e862b273a28b2114c237045228e438b86930b7a07dc51d80c10482282ca9b86e9146e14b42d3939d145a18ac3048fb68483025c186888f1f9a3d8413a879d04463bc4a428a371ee24562114c613045208de0f58096845316f40fb8a3b110e3f74421879f012e278c24b8513054e282c5028235145a0a2c910857908b5089e3488906844b14bc2a8939682eb50a492781748423)) (q (ReplayFast.packedGroup 6 0x26dc4d190ad101a1eec72988e0838b4e8472187171ebe03d404e81fd038a20541078971130e1a3c429862b1d8226aa107c07f010610f440687bb041e08b64828e531171083e03f8083087a20343dd855101024464487912d10f907f603f8083010224d44d3801900723d4488c41ad835a2682062c7170189071603f80811f72071449789b7223224420e2cfb9100601fc0418081087a145c8798922833705942d086930d563b3c26c8d2b0192324a0b8c07f11f22644a1389aa818b05c406240919c2a22c2020c041012204ce27e8f56817b578411640918082507433a88db01220c242a381c500f63f7c116891d011a04cc08580bd1bea033208ed42913ad0246752804183360104048811d114d074672988da823b01040cd80911366236c08e91ad1339047608784e11d650246107823103fa3d5c27f852f010601fc04885150a2e19bc330866b08ee10f42a786911eae1c6c34984f90d56268c9a48739230a41a448788f1061214343d582b7023a13647d98649024e0f22048cf570e361a4c041807d100e202441187eb0122107c74b84f9129a3bfc4b581d10c0e0dec839899081233d5c04884ff1eae13e44a640919eae1c6c349808300fa0f2c27c8eff12d607441bf924f01222642118c23104ba1054460425d9eae136c041807f1e9e0df427f88bc8463020c03f90ad100e1fcc7ab84db1e9e1c6c34993931dfe222c1be84ff1109083e7ab84db0e361a4c464889509f213fc07a898712a2043c1078eff12e1083e041807d041d02363da8e528083066c4e489a71eae136c27c808d008222640878eb2833722bc0cd420f86fa128c9c4841c83fb3d5c27c88c48337066c070c15f0a8201ec03f808300fa1c7c87492dd0cf2331c657844f01c20ab20cdd0b513ae236c041807d123a394c3db87eb03fa42f44bf899d01ea265a0c3c4f91ead053e0da87ae804301cc00540178d0212142408483005a38f4886802e801705e46b3855901ea061c005803927b2005c58e8beb25ce184427188431082213441087f10f521f1c097849b187619ac337940b030a173200bcd67001600e40bc93d901ea16f431592c50042184400b4021981a54dc010400b829e0acc0a7818701ea05e46b385bd033607dc86f80212a6e002a0cdc14f07021cd4335861109be1b0c42188210b9a07a40c3884d0f8e21043d487b308f219bc6b385590462540c10782770336097213bc18528150976622953716e908c658d812f04622c92107c7350c22137c361884310821ea423c8d670ab24fc4091818d950a00dc559414f82f2359c0a78be7163213a477688431632048c558414f829e18440c6414f830e05e42de81f70042053ca9b8bfa831b03d4712418781ea05e46b385590d764dac0c3818d175e2bf4315820f0d3e09747ad8bc310861fa4ae0841a831b359c2ac818d12522bec5cf869f0c221cd48408f5b0cd611e44218bb1033620843d9854109ea3e7401b8bbb0b9a1d3c5a781e91d8a090a0c6c5590b7a18ac107829504ba184401095371751061e0bc85590d764dac07a8d6717663c7401c8ba50c5618447c241798336063413b8073029e0b540bc414f8c56156434592c9258a3f24421884d108a0e0c0f487b30f8e053c597950316fe00dc3018c4e829f18140a7417980e609dc0c6819b1ace16f40bc85ed1d8d05e607a862b0ab20b2c59d817902de1b4c345953b0dc21cdc0c342cb85960acc59542cb8c560c3c42b8ac50567184c14a427780e606340cd855904ee2f645e382950c0a0b545f142778ab209dc34d818d0c560b545e185a70ab2404c54a427781ea063431585590706097467382d517a9063635d85590336359c0c68bbb17662bec0848baf09be43bc4208ef104a62d3c742959129c2153c5d884b1295a2eda129c0371762154405f8683129d0636039818d03360f2c6b380f505aa094c5928c452592210c3cf8e3f1579094e2ac8d670016309458c860525920c3c42192770f66153c2a88c1f0a8200dc86b83fd16d5002e6b3855909be002c5908605046233dc58d4231a1de21343e380371d0a2bac19b8861290e3fb4073c62d0a9e06c413a95d703b9002e9b084df1de618b4aeb90ef10823bc476985530a9e212c40d9281061e538442687c70f5221244168d6722b6039ca0581b1036a09d412981dd185e07e42f5800b056507762a088eb0c8e23a20c6c19b1ace30ec084803905aa359c58e830f12e625dc61b8605259249dc19b884d088618c43e383431fd203640c68f9f17b605ba0cdc5591ace04be388863b2a4216048cb8dc91c1a231c1724119a24e173208bcebd1432043c5be41118e3e0b4c8ec40ff8d2e142422a8cfa81d30c6c2f240dd83c24f3c30340db84ee05ba03ac02d03e101ce074854b00e6060404e810907f646b49d880dc80e711fc03a90ff0212152c074917500e6045c9eb8e4701161a5c61e91ad1ebe26bc174919d06aa036c19a80ff0afa0bec730811106224814799823081ff0dac16540db86aa077407f4075822e4f5c23f80e922ea152c084808b00ea30f48d6919d01fe16e4a988235223e57bc1b8830520623b3a03ace47011601d48d6833480eb46b425684db0212152c074847f22ea01cc08593d71c8e022c1748c3d024201d45838b0323ce0f143088af5281e169c4218821238e239474291a716e901d67538d6b07ba) (q (ReplayFast.packedGroup 6 0x1fa491186770cea05b40b88e53124643dc4854171800e238487b88c082db020c03e862b224904ae00381bf0ab10386070811c820f041c421412791f24b7c4684107900a041c8d680c4823b23447298916818b20143d9807f010602a408e8e530189047640287b3121e394c0544107800e046c38f807f010626ac8568f5f1321037606e91350e3e001c14286bb00f637c486788b7062a0c5c18940dd8d2a210c402807f01060374083871f285200643fe811d1245041e42180dd0d2a50a43fe88430f66394c0a4871f100a01fc04188e1087a488c46440dd81ba1a5440287b300fe020c08389230e3e50a400c811d887a488c48841079ca601fc458883711c1037638a88050f6601fc0418e471e8602a4729890f018b42b448840a980fe020c46290ad119101be054806f1102250a037c0070dd602a4a14893700de359c493862b11721c742a3807f01021ba47af818f125650fc482406f81521c742a3800700f603144a1818b10861ba43d990710cea010c1168fdf00dd031615180a9815220ec49b81eb117102a649a800700fe02040548937004222e48b88905053217d401b90c1128624bc1848551168d02ae32985ee815322e403f808122e2397448240a79eee3fb204fc5e11c1902363468b3e808308d488f90c10a360c248d586248013242c72e8978800f027c0208037000e02a44bf809f001201ec041807d1366023429988090fd6397411a802d13ae029c315809908420dfc1c18961133a14041c440a7801201f404080a68153027c004807d0102027411a80a79962356204fc0070012010449f807b010601f448e81d10f72202c04689b30ab627a4186809f12fe027420485ef1b7225ec6d2409f800e00240e88fb90dae01cc4ce868f0a72214c315811c811b001c03f8083215a01cc4ce4009800e272446d808d1366027c40687bb0012394c48e4009800e236c4e4808d136614bc36a8691013e202c42a8009120201f40408299014e27a42a88e5d046a199c4eb8c430c5636cc04e897e814f001c00485f51201027e03f8083215a10f44ce8e4713d102360208007011a00dc48e408d8082001c49f88db139201fc0408e53011a45c43d9810b03d21f0470d809f12fd002600388db000e272400380a7123a010449f8037136600244f48873118d029e0038041127e01fc0408b9922e225fc0f4809f8a6e403431590cb13ad001e0208d21000d0026187807f010610f47ed94e0800f1a4c041807d010203149d08171024e066c6d88da5000e41a4971949b034a041c8b5400781ba03140cd8da500fa020c0408db102e2001c6dc94711a51001e041819b00fa03140048dc3274205c46d281651b2e049c6df80070156029c05486ed1286248c1858293025500269ce80dd274205c4062819b1b4a0594093808300fa25ec6dc86ab0012135c26c84ff091605b2004c08300fa36940b28d9700124eb41e4802b02d9002604f80ab010601f42ee85f7001236ba06ed3a102e203140cd8da5024e01ec06580c91dea47ac06e94d308b2163c9eb8e4881bb01f404180811b62032c6d280c91dea041c8a28693254236e406e861b218903766d28165010601f46df8dc32226427c31086ed13b6107c79184ff139a250c4c0896701ba22b20cdc12702e24e840d080cb01924d7c22883390356100c0cd41a183420314093935902e24e849ce819a83431aac0938171274218749718693034243b40d591451926096a0d5c12725c605c49d080c500fe020c03e8da71b52367c37693d703f9068630e939d024e05c49d08693291e16848fe8d2b0336049c9718171018a01fc03e8d991b4201fc03e93d71c06511c9188d9f200a3962093d3a1018a1aac09380b50192069c0d081ab1b4a39840bf90f109fe109a093d3a10d5605c4062869300fe01f4040820f038e113c89d857300560ddc0938df71b36367430e82bb1d19071e35586931b4a3bd48a2851f00521a1c10285731c8e1c3c0e385ad137e24dc468899113aa2272102c07d0106032c22b84530b66081420f420f913e3c320b8d39d27420314349820f02e21a9c9af8d2b046a097417e935882e3083c0b893a1018a1a4c13b94cd046a4d640d284451a565754356940c84ef03149d0820f04bb54f472e94e90c324702107c0c500fa020c04082351b6108166de82051b5d05c69d080c52a7a00b472e90a6818b4e8410781710e1e02740628f5f038f03d403f80810462071c4b889112bb623220e3c07f01061b540e390ac846301fc040896b121e576c46241c78d1a202c0e393371181071e40687bb10161a3472993371215031610781710e1e01fc04180c5122e26ac4688e530f723d7c40590ad1321031610781710e1e031404a809d0d2644dc2ce85ad0d4e1a4c03d904f038e188c1bb935f0ca215c48fa420f82e2071604e88d882e3031404e807f01061c5c7af93a1038a083c72e817112ee249c4b8843d0aa2202c4348ed311da0a6488f4171846218ac4df8937223e0a640b84231846203d403f808300fa09744d38039215a0e0c48c425d8d1a020c03e825d130e0e0c21087eb1c89097603f808300fa10f42a8880910161fac4348421070624ac769911f053223c2118c07f137e26ac4c88551274d083e72180f500fe020c4db898113461a3c856880310a618ac72e89da838b4e8438b8f5f00fe020c0e281fd9246) (ReplayFast.packedGroup 6 0x29a4523805914b614ec04180550c561c7c04b81eb010220a43d38fcd015e44d48578a0905ce334c6c580ba810718ac04b948508da00ec0f5837f0c2a505411a80ae80b350a45348a470c56005c51580970a16016489a80f303d63f343d188250102118402a407f85ce078c05d40599412291ca148a69012e11b409c803a802f0164057953700b202bc03f8a4700aa005c3158e5d14d1005e02c80af002e01fc5238a5b012e1a443018823012e397453480818c124b2a02cc01700fe5044523809700b229a43158fa080b320ec040801700fe025c19f88a911463f343ce8fb9014600b40a2805515060bac53886a100b20002040c8a9002501fe03f887314e101fe03d80f3061a229404b407b846a01be2a68c94809b06a43ce4017802e29c4026824d14d1013600b8a710ab6298c04b804d148e14dc315807314a60e0c2e7803503d6045a026c0172ace29c2024c10b0091005e00b80af006b0cfc01b4017812e0c3400b88a5148d005e04b833f0dd6005c3158a690b5a175c2ab948c802f00d429c80170d2e294a01ac30d1382025a00bc5370186298a004c0a1102e15fa003c035000e00244218017049e1a7406e841e806b001c0048843002e07fc361818b0116268c26f84e3139a11b44b340178012210c0d540098012001c04081e9020e005c01a85f503160a6402689a2806b02040f480172a7a16140838009000e01bc19f807b006e02640628f5b09b6231c037833f006e00b413a8235013e18b4133833b0d0654c449088f1006a268a03dc06f067e0cac06f40178f6601bc03f8083002e024445a4017810602040f4810700121ecc3cf800700f6394c48788e71dda43e426d810b219604746b3801727f1020e04081e9020e00243d980070316020c72989231c8e243a041c08b11890206004800701021e7c04180a900e6231496f88f0818b001c34f807311e102a6004879f000e17d40c5824f25fe2382040c0810f661e7c037807f02e2385472988b08107041c095808301a2038431d9188810704ac041807f100a42b4248879f018a02a42fa92df11e90346095810701a21a542d681ef03da3d0c2a088e90df61be469b9113027a08fc29080fb03010346068812b0ab600243cf8007024e0206040824e81a304ac2ad81070f3e01ec2fa80d1024d04ae037833f02ce00dc08381a10fd21ecc095811d02da0692095c10703421244004800700de0cfc03d80a302550686070853f03371a5486191150621059e041807f100a42b424880090f3e001c05489b725be062c47a4107810601fc40290ad09220024037833f000e432c0b38107033603144db818b01bd059e041807f100a42b43f487b300de0cfc0b3816d037d066e86584910656041c0624171916a4b7c47340818f661e7c03f80810cc60be415388b4824f001c010812680fb056c1aa400b836244c2004c0730f6601ec005800912d6066c487879500fa534c4c8407d800e0024005896b1ace07fc42687c7130e2314402879f000e01fc041817103d20a9c8c9866f0dbe145a004c00b109a1f1c402800700fe020c03e8081215a00240d081c701c226ac06282351ace07fc04e8db481c307a403d879501c201ec3ca84090f661e7c4108007054e04746b3866d0b1e07fc4b741c7810601fc40290ad0f6601bc19f81be8343020c03f8805215a1ecc037833f034206fe4b88037034b242c72988c08343020c03f8805215a041c4d58171800e01bc06290dd1acd041e3d9800700f6020c03e84090f2a04746b3809d03fe3702070c7b300de01fc04088b52232385417b88e111620c242c440098f66534c2de88c11ca60022005c00b010601fc40280e1215a1ecc0b381e9020d059e037833f219605c2083c4130f661e7c083816725be394c47c8e5d11cd059e40287b300de01ec04088d1116202a477380d11169041e08388050f6601bc03d807f0102234405486950b5a07bc0f68e5d091a22d488c88e105f21acc0b34107800e0384041807f100a42b43d9806f067e394c5d1810702e326ac01b811c820f001c35d8e5d015d03863d98991118a394c72e890e8017104c4208ef1108a1fa43d9806f000e0204315816d01c2002c47881071dce4a5c375890f0c5a027e037833f046a53a401b809e81c31fa40b6862b0826211407089a3020e03d42fa823081c31fa40b687b300de0cfc03f80812232243c01b80070c56211434580e0820f001c34589a30ab60386301898681bb01ec9f3406f81c201bc06e800700fe02040b885590236062c3fe810682e303740038171034904aeadc841e81c30384037800703d204ac2ac81a113b621b40f941a18256001c06e8fdd1d6a183420f412b81ba01bc003818b02e207ac47094ff025505c600380dd031607fc070806f13b653fc0b840e18342038406e80072b72107c1ca84228343037400386bb00f656e45f6841e82e31afc34e841e82574b2420f40e181ba01bc003807f01020384095818b0342259c4708eef139a50a40b881eb22e2046c491412b80de1c7c7a1812a8357001c0d2d5b91d6a107a095c00700de156407080dd02fa23e434f8617025506862b4806e82e3001c06e818b00de15a44ed412b8d7e001a083c8e122e2248a070c00701ba56e416a841e81bb01bc42180dd020e42f43d980e1025605c4487819b9ca623120b8c0070ab21ecc3fe81ff0e3e))))) (q (q (q (ReplayFast.packedGroup 6 0x35520d4d307052d069638a9183234619144af87088123356c04841a18b5a4f5ca6985d50e2e031408994d50d2a20cc81d91b705c23eb46f282bf1d9d062e96681b883031c4432d870911de1c1a0bac15d1f2d05860b0816e818b05d49278ff3018a05d492782c482eb06040ba81810589061627484dd18990606362907307da0ad20b6c5ad19f208d48278d4713a104fe187828d0f8e1e9c39b8343030a4b7a094c5df12c901060948bc103160102094ca950302397409f40bb85c202ea020c16d1786182454a816d1786169c0c0804115fa00845e28ea325be1e8c3ce882d0f521a947aa93bf0612234c7f0404182da2f0c0948bc50c121c5c34985a7030200e454a81a1175e18ac2e5881f10523bc43d38fcd16a20a642fa86670dd22f1c18486a12b8601045de41a182524e745e2412982da2f0c2d3869d0c0a0574094884310822ebc3cf8ef103422d447e68a948343060401c816d178617d4333808f178e0c24ae18bbc830350a45e08181031707ac54a41819a422f140c08afd02ba210c4109429178205b45e186050b4e172c3158469175d06066908bc528522f040b68bc31bc62a520b6c92d27ce05c4a9b816c82e316cca4094850c721a4c81588a1296a48bc10182bd07d212ea0b6cb5129022f1c54a892d178a54345e091d5084a028a09fc16d178e05c45e287170d262d4407a818b178204fc0c0418b83d63af43158eff175d060601c93a1177a15445a8828f29a62ebc86581e9054e3ca43d2417196a22884a86955910762f020b6cb51125a3a8c5e28a2127ce2f0c34e860d233607a40f590cb1781059e06095708017057442181ff0d1620bc87a86d5001505760b3815d049e07fc3618fdd02da26bc34e8cfe82db059c0ae81ff0d86136c7ee846d2902415c3b5869708fe0feca7883751351059e440815d82ba022c0ff86c31fba1ec20aec1ff0d86136c127869d065e0b64710808b02ce00e427181f702ba271418941679c420b6419781ff0d86136c127869d1fba137c2748e3b02ba2664189415d8c823e1c74883c127aa0b5c168957c80b7256c44b4007800e016a0a5c0070eb105160038fb08287001c23d413981822d7469d8b5e825704ac0ff81eb01162a8c34c8469154104ae045812b0b7a07dc0ff8139155e2a8c6918699154205042b290e315490506085801c827304ac2a3871d03fe04e40c589e3108649e40878b5f0dd244d494c41398b7a07dc5ff876b021e4cd2095c12b03fe356402186752a7e460467a8ce3042632b2095c5bd290a52046c88469045e11cc6ef8ba10186157433b9482824f022c284412382de412400c41179c0e0dfc8aa40df8f7a09ea06ec6eb1d460382056c82501010136070804d015a07dc75188f722f24f9c8cb83c704de037a056c0ad08be037443c40df80aa0b8c05d8b34815b254c4ca8c06809b23dc06f8117015a2a940fb804d16c102b609180ad01c62b32056c1230e22049c0568b82824f048c093812b03d2432c11c8c6d0c1a31b434e863b135a1c4435f8843109a1ecc3e3950316620f1c8fc412b9f9a1e9c426879d1f72048c11c814518da1a74127812e824f2f2c026d0cb03d201347e6412388da00843599179073d045ea6990a881bf231c854937d118d03762d69073202e47f2005c0dd18ee002c60480df1d2e2f4206fc0dd18ee002c604811701be31c208bcad301ba31dc356800b1812141452e8507189e03d463580ef89c203ae0da80fb102e52a2070c0dd18ee002c9d68c0881bf037c0a08c4e81bb2b4c06e832729a618342118c7481bb037463890cb03de07b40f48695001630244dc8497166e344c0a140dd83d6037c24b8c4f01162cda005c0eb01ba31dc30b86c310861e7c0708c7101de2cdc56981eb24f23f340858b890236199c5e883090a263ba40058c3281df038463880dd18ee185c07586c301de210a070c0dd079622da06ec3cb024e045c569812301ba493c59b828d1eae47541bd84f909fa313c07a80e0824f228406e41179a42049c07a8c4f02460b841578116824f2f4406e812314ba01b435480eb073a140c6198c6b03c206d440c877127a6052a091cc7101ba037c9968c4e823b07e4307812303d6088206ecad3023a31c438b86930dd214b406e8f5f189d047652e806d18ea183c07583cb0e2e50a446f8d8f09f2313c07a8117055e552208bd42918d629740758b37249e2f445698107836a043c07d876f264903ee08791c881df048c56940eb94ba13bc2758c771a4231aa070ca5d28364eda06fcad303d6124406f80dd0dbe03d42368a5d2836501c60440df95a631dc846938f14b903769d68c0907021854114810f14b903460ce897c817b343c10f8cf08153077c31c9464813f1ad490b40919ac236242f38d9480ff11245324059846a16cc07780bd283d005e0548a47002e29a4315809100b2298c29b8097013e0a9200bc017145622a403f80c58e3e16b41428fdf04c20c4c36282e7063a044203fc01714561c7c03f80f100a901fe45b85dd002e28ac31d87fd00fe2822048c1e921960242054c097015203ac41d80a980b2298c00b8a2b0e3e025c45482851eb221b41158a5b106a294c04f80f31f9a1e744019383029a534c8e590bf0a9a3f9c833409f802e28aca9b913500aa2824173815c80b311a402c4091846e29a2041cfcd01e5016600b8a2b2852) (ReplayFast.packedGroup 6 0x33b46778ceb06c610fc0cc83b30faa3ebc3bb800701aa033c66580d102e605a46728cb9198a0bc480740078332015c0219007000e339416382028063015c06b8131087e087c6848d0120a6066412880308263087c68640bd8ce619dc26786730cee134c021805d017a04ae679821f1a210486161916d204d02f602e80bd00861b8c32d847100ba1b9c34b8121199e33d48d781950426338a090c05d00861b8c32d847113a6087c665819501fe336205ec3e5008602f4a95821f19d902f60218fbf017903de02e804319d2087c67e405d8ce619dc02e84d300ba1c941f480d380861b8c32d8639195a1a5434984c080bb32ac0218c9f0dc61a4c34b80d31952131c653805d087e03dc28483cb08e20fb432d8cad194a274c82990270fba328c12881990296036464b819d197d03de34a869708da11a401383a5017702ec65640d380861a5c0698c9101ee4eec8a6824a8203010c670821319d5001e0218199000e05141288cd881d7010c34a81d7059d014637386e3004e037c075805101a6076a067c04301ae033c65940ff8086085c10a8c9e81d71a5434b83e51fe1019e03380bb0201037e1ef83db1a11030668283dd1a1d02ee05d8cd5194d02ee1e783d7194900c63ee814a804f009c690803127ae009a018c0c1006100262a8800880fb0c342a88061044a00ee1fb9138806300ec07f81f70062306c05d8c0517f601f45558c0d004e0a040878f69036a493c5d440c182e2009a05dd3a1004d01f675a807c81731a3c2a8812a80fb01cc0188b1301fe05f40dd8c1b01ea01f455540ad827e1b8203ec031004e1a4c0f5895d0c561c5c77f8bee806302e406f8667061200c40dd80ad175a03fc0be868d12d201f401386930182018caea827501763c1206fc03103762abc5b480ff02fa009c3499331017718ac38b8eff17e502e60dd8031155e00c40dd8b170d4a02b45d680ff02fa38fc3d1879d105a1ea469393f11eaa18b47d58b68815b03fc0be8031037602e486f862b155e01f406080ad075d02e620a8026806301f401380c1034205f42d380b903d218247db8027017606840be87170d2618ac01880df1dfe2fa206fc8af004d00c62858027034205f431587170d2600c477f8aa08063009c0d0817d0c5602e405d8d911fe6270c880828503d2169c34686a1018204845ae8945005a04c41478fcd059e00c43d1879d0446209433895c703aa050a05dc027034205f405c80bb0e2e1a4c06f862b1dfe2e7a06fc0270e2e1a4c37481a102fa182405c81e90d1a43f441181668173009c38b86931dfe02e42ee80eb01be2a42075c027034205f430480b900fa177406080df2b522e7a06fc02703420a14acb80df2b3902e601387170d2602e409c80270e2e1a4c77f8027034205f403e80c10c1255a43158beb27ae2f9c01d959b01d504e601381a102fa1c5c060860902422a847af9151154504869ce80268177048419f82af0bba377405d4121804e06840be86090e2e01f40908027034236440f4817d0c12169c7e987170d4201f434980c11f6e18ac7af8eff1a424e845f38aa117d62fa409884790aa2012c09c8b5d0cce575418482752492570a09cc30d051e20c2095c479106104860138693018229ccab4862b1dfe2c2207fc1a1004d01f646b802680c7025404c866705320bd488f807d2bc100d6adb81b1035d009e0db817d03ee00d401385590242063c0d24027806a06dc0be81f7025604e42a6808b004e070407f807b038e018c05581d0838f07fc9b593770be23742031c0f5006a057442188050fe2018c0e38e3a83a303d40ae88430fe21e7c41081ff154a2fd4600854501f2125413241c781ea00d40ae8843100a1fc40318cf7007903fe2a686e905d603fa0e0c54d0e3e1c8c374809d037e0a147088fdf28aa03fc1a68110837f09fc7804139811600d40db812b02ba21047788845108605f434580c101ea1cb431590df17d62a840df81390236199ca9b803706122fbcae18be8837f00d4a868aa0825705f4095803a835f0c345ac4035835e50a40be8aad006a301c06089af17fa11e42988d5908d22fc4218862b1baa034c2e741af981e2ab40d780c12a6e08d472e84c100de05f41088bf0835f06fc0db8aad006a301c0be81af181e14bc0e381c117e1071e01a81f7183a06bc6078b67155a0a3c60389630a9a02742b18bab050a051c01d81271e42017c5fe41af83ee2d9c55681c717563e8c0d788a517e106be0fb8fa3175605f45b38aad006a301c29981ae838f2ab45b38035180e358c5fe933f0aaa11a421841bf824206de07188b6806b2ab40db8bf1006a150461e81bf02fa07063158fa116cd06fe5f8918b0a6e26bc6074035846a00d45d5871f233d06de0db81bb81c607da0dbc9630357438c49d41a582fa00866ac802083031ac431d9179030103e60ff8a2481cb376c82c882e8173151c374402584ea07a4475401b818a1c54191856d0e2a02e419080e50ce619ec3818eff0c4200946ef8ba1088a0a2400d80951fee4642072c0b906321ff40db80e50a9a03e40e181a481cb1ff405c8319036e15b435d802d01ca06ea05cc56d0e2a02e48ce835d01f20a243278b050e12070438640b98ffa1aec17381c30e2a0d6413e81ab03e6461c2a680cd01721ba432286730cea1c1c2278d3e8373000c0f940e5802a03920d5d17f0d62)) (q (ReplayFast.packedGroup 6 0x1cc02e804080a30074028801d008a01340138a23152e0104272805d80ce021a022c045003a01740038045003a1c5c06e80e10da605c456786090dd23bfc7af852d1566072455f407f846a0c0419d85e104e63832032c6d30d2202b2028c6ad0a050116032801d00fe01cc028804500724eb4013820b00cd0116039801d008a1b4c03293ad004e1854275806704224e7460f40bd80c654f203fcd210039019600e8065273a28fa032c073082600746908a5726a201145258051070607ac0464057861a089a028c01d1a42014402b806500e603d46258a5909ba041a032c07f0039015e0d0801c80a3015c00e404da75a007600e80458302038200ec007017a0134032801d1ab2011406780d117962cc46328b8300a254dc0fc8c6c81a30114032801d0dd6534c66681511cba16b4a4681e705c6028c57785ff170a0002067c045017a2b3472e8a88808b001c026801d1ab202f4067804501a22cc46328073117e312c63684df1e990346067804d00ca007437594d3199a05440518a77117e2b3a067c0bd009a019400e86eb12622f2c57f94d302a2028ca568bcc808b0c34026869b0312019400e86eb05da0cd402280cf0c1a0132067c007017a0134032801d18da2ccc6ac81a318ce0b8c02882151d290116186828f017a013400e9485044651447b087b303d21f048658fed1662083402240bd800e0134010801d80e6007202fc00708ca152c02f9115024d017e04e919d00be575c32b8146803b001c05e804d03fe0574032801d1ab2033c5e58b5300822f2403d829504a5033e003801d1ab202f406780d100f603d4026815d10861fc43cf882103fe1a6c3698a8900322ddc13292e109be03e433785c081a301ec5c140cf803a02f4026815d10861b4c06780d115122db469d8b7681a300b402681ff0d3608d48638666819f001c6ac804d03fe312c6328b83005a137c11a866721920b3a00ec0bd019e0bb4026815d10861ecc3cf81ff0dd601943458fcd1fa207a4085801d01a2002c072852d00690346032804d01a22f2c3158bb081a3057442187b30f3e07fc34d830d006a1b947eb40cf817a01340ae88411de2210c3d9882103fe01945668a97157e0c342f890092a2a2aca05ec0070dd622dc6668af8814b3f7442687c710823bc442187b329724a2cadb92671fda011c0c9825901b2110c3c84065800e1c7c0268065014a15640ae8843104207fc77f91ad017a2afcaa38ab2814b001c0529305017b0134032811b0ab2057442181ff0b7a006c07081f300ea07a4886927913c642ca052c007009a01942ac81ff159e0f1438f8abf014a1a6477f8ab280cb0314003941d00ca2e0c4d6819080cb2b346328007009a006c07090e9235a153462581f309be0192026cad1019e31bc0f580bd1862033c637804d06fe0344568808d01c2034c6348e4701a202f461880cf18de18ac62681850cc9023631586d31ffe0954046404d81a2013405e8c31019e31bc3158ad101aa257459a40d595a202f461880cf18de18ac068804d1d7a2e1c36980d1017a30c40678c6f0c561a3411a802d226a199c16792eb179d034e0038d5881a302f40399402819f39745688b87018a038c5e7948d2196155c07040c1800e4c1205ec0070a9a43a403d8b87017a2f3c18688a515a102f6003932101c102ee0038efe81530e04013408783422f2a03fd3ad004d019e0f5825680bb0684566405783423192028c28d061e1a7c7b680fd26e615ec39b9332808b4dcc80187ab0c5a05ea021c69b2682223c7e7924b088607343cc40318406543a003c0070062011485081d91e7100c6021824b203a001e0288031000e010c37386e30cb60efc236847100ad0146028805d0202328a028c031000e010c37386e30cee196c238805129b615ac65f4051808600c423686e30cb619e4028830300ba001c03f8f0f10ba0d74033407f8062010c238805d0d2a368c8bf8d4a80a3001c03f803100a211b44e74051800e01fc290867300a219dc05484d502ca069c043803127fa0c4a054c03109f601fc0038181139d01fe05480870062001c02186e30cb611c4136807e815319d431340678d2a1a4c58381791605017602186e30cb602a402180eb048501460288cad00ba03fc64d405d80a232b44e9803100861b8c32d83e900ba3d8c13882db062501761f2803080a3010c371865b00a233d410e821719a2226c66c405180861b8c028865a80af1c1413981ac80a3087c05e40318062015c069846900b900c6018802700a2034a02bc057006101461ef805080af1a5c3498454806300c465480c1004e02ec34a86970062124c0218c9f1932086c656403180861a5434b803100ce030467880571a09030625f800680cf009c1ee8007006212fc68740318062017601386950d2e0e940334031800e1a4c34b80311a16162c284403188d21a4c34b802707ae142468740078ce619dc01884cf00ba001c0138031019e037c06040cf819e001c02e86950d2e015e1b4930700ad033e0188007004e01740218cf107be33d2018c0070dce1a54349869703a600c41d2843308d240040c14057843e086466b4031800e0174018802707ba0f4402186e300ae196c68680bd84260864671889b19ad015e0218cf48063010c676821f1a11001e07b805d008602f409580430dc6196c1f683e908e20f2c39281210062) (q (ReplayFast.packedGroup 6 0x21343e3879f00be4e3c15392790cde042c2fd801d220e1544520403d8d7607fc0ae884300d207a436c805f007a0d1c0ae88430f3e07fc0c0896d156230a47e68b6b0cce0c248dc8105003901a60698068812b094c5a740698d76002c0c0805f230e0574425881b10861fc43cf88450d16025400e80a10daa01a40608d451bd603dc0878fcd017a02ba04ac5410d76002c17591871206092c1218095203a35941348ca08143060400e8fc5014103de55e8149012e053c54940c181ea210c3f888450d161cb403485c71a8a07ea050c6bb03020574425881b1086017c020803d068e30a451e8d45029d002e02f81f30e3e0574421879f00be16f40f480a1018218ac08380f70015041e0ae88430f3e07a40ff80a101821b6435d83470079030602f8ab102363f345b540a183d2017c0ff815d108602841c1811b00a214b40608181157a1c7c075804d003a05242738cf681830574421879f00be3f349c78a0c8143208434485cd0ba2169c315849f1571017e02f80a11ace07fc0ae884303d21a241bd9279021606fc2c640a18a9a1bca02fc0d30182359c0ae884303fe16f400781270dd6041c184919d0cce017c09580a103560072095c0410be22a1a02fc5bd0d76017a093c0c1001e359c0ae88430b7a1aec093801d014221cc02f8ac8824f21cc05d88e30155028629784df0141041e0ae88411de207fc1cd8f7f237218b408341258a4a0072091c4ed21c9048631590d0823b142c00f8f42801706040058c23211a204207fc68101fd041e885801c82030df40134059824607ac0b7402580b20094090405980b204745ca4059804a2f74028802517ba153402c4025804a041c0808b94820f04743758106823b005c56f828f024a007463d8f21023904960228bdd01d61c44012cc8901a6009202cc9d9226a2d0c8588105046a01d40168283013200fc7f280591a620d2c09d4121809a2f7208ec07318b5041e4408c88804b31ec08e80248207090c1178ede804b00945ca810318f6521c3e087c51036041c76c801c820f1ecc4ec854109ea3e743a78adf051e1e84393904a804b00940818c7b13b2041c053c299020a447c031801d029a57540908f66804b31ec5a18025172a041c08e8718804b040c63d8adf004a1544a7093c910ca21ac0f487b31b89009656f8103003a3fe42a084870a9e149c0a680a7004a20e2081c33f0dd6040c5cd41218f821efc4028ef1256611ba08ec1b514d104563488852820f15d42a78ec91c5904160af8541046a00dc18282830c522502081c309061e199c5a140a7814e52e2080c9d9057207142fa91b100aa067c0a98b4280933f347e881e90091001e003934a801b001c00640ff800e0b2207ec0071ad903e600381348187001c06140f7800e14f2075c00724450396003911481c3001c83b40df800e516206ec0072755036600391e481af001c4a340d5800e47da068c0071e55033e00386e8815b001c343409f95ce0a3c5ce408f800e1a044c240879602048a035c0210d7606da033c53f003900860038021003500c60038020803701cc0c0801b004e2e4c0338ae10036009c5c98067012e006c0138b9300ce29ec00d80271726019c54d80070036009c5c98067030200c442687c710823bc442187f128164a5c9528ed304ea18b40d881b50a9e575c0ee801d158614c40fd80a11ab230d2033c181006221043d488430f3e019c34d808700d62ca447e8040810f00c442687c710821ea4421879f140e37fc51392df26e60834a05406b830200c4421879f00d603ec94f8af30a722d340478b1e80cf06045a28a6b17b63172028c00721d1011600393f2806343bc5aa401b809a00c42ac804500ce009c00d8c7d1dde210c3f88050808b01342ac86bb00ce0b9c95b80730d76009c1d285091d62011461a4067800e1aec173816a80a3310498c802714d60a7c0398c5c809b001ca0e4031804e156400d8ae10c2e3f7442187f100610116003871f19ee488c00e4031800e1c7c8748f5f24461534561801d270e2ada014c617004d007e00e8031003e00a424380508053001c00f86b10dca16b40898ccd005235e40828d84803f01142d6801f0c4204b4666804d20e6432c2d6801f0c46076448d838b04d6017666685ad0226123437290730e3e406c0c58163127239cc5869120803f017402686e50b5a044c83990cb090e007c38f90150dfa3b4479d818a80bb41cc026838b008a1b942d6811321963334096904f03b215da026c045022a013402881a1116d014637285ad0226014472783f880a3001c86581e71e561bdc69b404d8e2216b4089804520e63cf4026802915061b940038e5d0b5a42f40968c3f02060cd2026c02b00521b946668576808b1b940cd4031800e1b942d68113199a007402694d5091a014444991892a4604944d48045006101462d6811329aa41cc02880731e7900c6018809e80a3252ca40404d803e00c465b4045800e18742f981050a5500c61968030803b00740d0805d008a2f2c022805d14460134013806d00a22bfc00e8a9705c204744508bcc80bb013402e801d01ba104c033871b00a20a1404380b128d5021e00e81a11fe60642033c1330039017602e8067082a0072033cc1f003a0684616804d15663d5c26d802700ce28fa02ec1870039014600e924f008a013454b8027003a288c0288bc909d6) (ReplayFast.packedGroup 6 0x41411a8037048609fc124918700f6011402580bd0132346c19d940d0b42380a01bc07b008a00dc027c329025d00de03d823501a60c2401b8ccd02d900de0228037290a0154000919d0b4e013c3158093011e016c05086a1020a007405c85510516029c03f4037806e02fa027d48500aa00042d381e901ea013c06c8ffe809f521402a800103d2013c2d380f5019a3ffa027d48500aa169c0f480f5008a04547ff8ef1018e570c01b801c809b3d1c005404b85423862022c04d0e3e46b402284550a124dec0678017004e031405d8d39018201b46bf404588e20114117807501923fcc142871f05a603a4028804b1c220b9c166404b808a08bc03a82850e3e08fc025804f299a0b4a03acff30625012e022823f018a561a022c0511fe60a1406282470486012c06e804500e90376025842f0006346a06dcf5d019e0b4c0bb897d048d01263cf87b30091011e0628046804b1a84ae181cb10c900060008024813f000404f40178002005a02ac00100a903660009142819b00043a640c780023502060c001086102fe000900a816f0004aee40b5800251d2059c001288902be00088dc815b00044cf40ab80022d6a052c00117ad02860008c2681370004591409580022aea049c0011771023e0008c38810f000454f406f80022a3a035c00114fd01a60008ac680bf000459e405d80022f9202dc001188d00fe0008b9c807b0004641402f8002318a016c00116e500a60008af6804300045be401b8002247a005c00115cd001e38f80cf1fe625041ae811102ee047a000c0210302002c0168001007a2b24017801a800300f40148181000e00040ba88430f3e002c86581e913c600b401092df005e2bb2000c00b03fe18340628000805300b400590cb03d2060401086bb007e3f343d3884d005a002c86581ed0302001c0ba95b900522494630403f82a22dfa016c00b005a432c0f685ad199a060435d88b71a2603f2016c00b018a01ac000860d0302001c00585ad2196460435d82e3291a08ec11181e90042034c2ea808709be0172000c00b0b5a001c86591810d760b8c0008181291a08ec010833515ea533c74d400b8042002c7f982850e3e02ec07581f3037200b403a82cf0132013c1178eb9037a016a005c0210016153404e919d001e240c1258ff7000602ca007c0ab0175002e06980070016003c00e803f00be154403481ff0c1a17e45a0825f15b901a6007801d007e034c02f800b1d5e00b40108181000e1aec0ba91b906122c0c0348b571536278c0f4826300e652440208683017d01a60c0800702ea212c40d8021001646e418681231429017e0108007001631e44dd801917a605bc30694ad2516278c59c81cd014900fe007801d001606040038c8715c21a740398c5d253629aa007c00b00420604003919d001e321c5cb8ae12b72210c3cf80431f99003e8ce80d30042002c34d800f151a0064039803f16f607a426f930d1429010e0f4803f8a8200fa007c541233a034c0058007001e2a6c2fc89e303d200fe7ce84f5006b1d3c081400f8a8200d400791d7012d00d6186828f006a1eac3e0884302ba3f6402f4035861a001c005879f0f663f3401a821b03fe18340218b408043060472e8021046a00fc13f8285050e0cec01b807b0d0654c40f285a102ae380c182403f846a46548e58585007e041403a402181a6057442188050042002c6a68299226a00dc11a8063223e00742bc92bf2baa05340ad874f0c7a578445986250d0211641cc83f71d5e42b428a8c5d0aa200e2010c0070d76190c01091350532353401b8235017a199c6c8908301a601bc6218e3d00e61a04a3e405f800e002cadc8b4080631544018402fa19641cca6a9429298233340ff86bb161a022c04782dd1aa2277481d947d21d637ea00dc00714ea2a1ca568ac4800f001c017800b05aa006a003c0d30b66546c9f3802f02ba210c3cf87b300be0a6403494850c72572400e809305162104778800b000e0a1411d814105522b8454d8a8d0aa2499a049c16f00920062003c06900be0a7414d9481060e026c31c95c905321a1435b802f000e1b9412580f9012501a603486b71cbe0b54431406980be0a6c01780690dca02b403486b7012a0282056c64703e1028631c805f053a0a6c1258099027a108a04ac6e5290a415c11e8e5f2a7205fc0ac874e80d3033c2a0842280bf017c0e785b32a36036400e92bd0302037c35b80ad08ee057442187f10f3e00bc0058069012a02d40aa854d013a024c08580db2b76440c62e409580be02540e785b32a36036406f80cd290a08d477a854d212502562d9951b016e031c117912e80d311a402fc5b301b203746ef948080bb0fc475f402f8b66044c66691d529020dac765948503b200bc071822f01e21094783805d0259011e9aa8012807b0424045806a8063559400e400b80e600c406981ff02ba210c410806903d2002c3cf818100be00f4090804717762a4c5d98fcd0129011e02f806903d207fc0ae8843104200f409081810f3e011c4c18abd1f9a0a9c5ba866300c6199c86a95d4808f002c034803d01ea07fc0ae8843104207a4090879f00be1aec050816109be011c9c78fcd015d011e0ae884d0f8e2a14ada8cc31fda011ca4380e7003902860ff815d10862084090805f05da0a64050814904820632050c29903fe057442188210242)))) (q (q (ReplayFast.packedGroup 6 0x2ac0c0805d0da6021c899800d01ea1b843d3801524ba000200ad133002200340c0805d0da603d437087a70156065c04340138026010400a801b0125004e0088013004201a400fc181005e0c3400689c101a603d2009c181002200ac0c08011001a034c07a80150026006e1bd838320e6000200ad4d308ca0322009c0b700b6015c016400f88d203d2006c00d0022003c009801f0059004e022800f001a0054009801f012500560448015004646547b7808501c1004e00780250036003c0068012803f021406780450c560004175801e802702140678045002618ac00085ad036e007c6a380df05c5004e03f81e9008a060402d809b0d7203440098f61111e088c13a948d059d009603f8025014e025401a4025810a049400e80b1015e00d200dc30b001a06040078013003600048ce862b00b6021403f8ff90a9e049400e80b1029a02bc41c874f03d2040a00dc2af001a011466680a320be054c02a400f808a00340c086df0022003c01680ab007e008400d862b0002004ca1485ad20e600641bd855104be00a45868d4701724e8a007c00d0302003c02d802f0c560004009907321960dec0f48005291a1554111823f02164a4c8b8400f801e003400880a1015a02d43158001002650a405190cb007201540f4946d2b85003e006800f030200943158001285201ea012c0d3011d003e009828f00c10036234800f0302119477280010dbe004c147800d005e4ddc054805f25ed00360078013051e11a41768ee500021b7c006802500aa5214a40822307ee02cc02c82f30aa21ee43dd880b10d64acc288400d801e1194022846905da3b9405a830d001a0292012c6a100260114234800f004a3d940248864804b081c03a400f88d206042328ee5002200fc0108019001b153401b80bb013a02cc48184370ca621ec0d4400b80e603d2002c1810016003c31580010b5a33342a680850dca06dc07885d70baa117c49e904f046608ec6a88ae9000a4ce41f6800d28ad003e2a6800b0126016c009800f00221534016830d010a152c05084790a8e023c36e86e5004a03c402a400b8a8e021436a852d0a9644cc42980110302026423c800b00ba021c05580a5051e3af4032867103d2031c3508080801702142a3852d0a9644cc01e818101324e9c008800b007600fc00c800f0b5a030a01dc6d5061a0bbc02681e92196031a005c52d0daa00ec01f8227001502662a59133007a00440428021008200bc186803a81033b2c02a403b8a5a11f404c86d50a5a214c778847d0cc200ea01ec547010a1b540c0803d0aa214b42a6808f0022006403d80a5061a089c0b7407b814a18ac00090cb291a155c0b7403d8a8e00f42a5802f010a002c008809f00c33c8400b403b8a5a018401d86f4801f151c2a68085002200040c0800f0c56004c047802d0126016c063925d1ec20c343ce82231de25214ae18054801f0044042852d030202dc000868d0f0a01ec41283f729020154040800e80f7151c0c08011016e0004346852d10a6200c2a580c500f601a4005921d02dd031601f8019243a008203dc52d1f420002032c6d510aa202c2d2865f08b9017e08780168023060406980d70022033201bc52f01720022008c14d00ca01ec02f808f0aa200dca9b86db29d2199c02a83f70c5a0044947843c80bf3974000862b00f60314022803700ca1b4ca748667006218b402f93cb0229019603280d78116033601b82350609019601e8e5d00021b54297823500f6016c3158037218253a4182828b0c7a18fc0ab82010099017e01e80a500ca017a064c0a90001010e0218dd8818f00040f5800e818b14bc299808e81871b4c429880308ba487435083f729020152013c3e3004d01b603680268183183c01340bf8c2a009a05ec4e5004d02e626e8026803b149c00e40b388120072058c40d003902be0ac801c814f159c00e40958ad60072045c15f003902162a0801c80ff121c00e407d818a0642031c08500c501be0c080b080d7060462e40538a623daa021c5bd117500c60c0800f801e18b4015803729d100ae007862d008a021c0158813001602bc03780d302de01ac00e80310a6e17bc04a4031801600ac4098045010e01bc069816f00d60074029830d00021b4c00980af105e214c23e88651f7200c40d98073019a010c7ff406b861a1b4c009852f1dba198403e400f801e011e069816e801f003c00e852f008a021c015881300161b4c009822510a60c24187830d279601ac24e806e801f02bc069816f008e003c04a40478a6e014c02280870056204c000800b0da6004c1a3804680a7002c00980af0cc21a8c350806b00aa0b54a4081ab0116009c1fb80c3012a01a49c5816e808f01fc360402b9cba011c28580af0a823d0c0228c3d219635442d6801f20e6014c01580d705c5011e0539429008d029ea698095003a14cc037800b0da6004c899806908f20114a14808702de0c3476e807d80fa026635080548027011405781810016004c000862b012a034c007816f003a026436f8f910011004e0c0800b010e02bc45b8013285255dc0b7948d1cba028c6a8822300de015418680a7003a0bac08e40a7ab8621943d994ed161a01aa018c54f00610266039806880ff2194184830d252e01bc333806a80eb153cab280b2809f4eb49bd404b86fe009a01bc073008a01ec0278037230e) (q (ReplayFast.packedGroup 5 0x196c026805722ca016407f8622809b0054026862d0bba0dcc024865b01da00740258e8f0dda04a402a80d3019e13643408f78802301cc00a80a90081000e001801080b30b1c00840578582004202ac2c30021014e041809680a30124014403d808202a4080803c800305c40004003800616da027c00322f901366f2800080971ab400040498e2e0002020c003008101160018a92807f000c5db403d80062ed201dc00317a500d60018a1e8063000c54e402f80062a6a016c003145100ae0018bde8053213c0004027a1c229ea00fc01f00010096000871703422ca431580bb1631008e26d80218d92000200fc0851969007600182e10021004e05e80a9004d004692b8000800f13f40004003800234840008415000e00040d086c500e6225c0278285003e09e4001802100220d347e081368023000414288970e36036a003c0010342001c03980f50022004c4488a4f03d618ac75e807d01e5004e00080071eae136c00e87a50fee0144042801303f5007600081a1233a0072010c0010d8a0b7c92c401f80020a14362804f05be3814acb401d80020a14362804f05be004438d8eb500fa541c07995cd1a95001e03980f5000e007c3d287f70039007e00081a1000e0044148888d1f9a0644079401d800206841488073147a290c3d188251d2e00047ab84db00e6010c05f8118800f00040d081811eae004426d889700a20a14225862d010a007c087921f003a07a40f59191000e2dc200fc00100e603d436282df1eae136c01c8b1918521a8c2a889de803b000436282df00223d5c26d810f1bd61fe43d382ab163a014c592401b8342000200bc0a90451004e74b8100802300040d08181012e3a5c03680131eae004426184bd09fa05bc039924f00ee52746c9801715862b842a8801d00ce0e9455b81011b01005e00081a1012e3a5c0368073082a0e9408b8d808027000474b924f017e03040d08eb515b9004600880130002493c4e981a1032201ba009c28500023a5c7ab84fd0e361054a3540118002025c74b86ab00da004c0e193bd249e46f400b86cd0196111c225801124de02441588a7c802700047ab8097003641ec74b806d09fa05bc35584db00e61c6c92791bd12ea042c00f8f490042352c1a580130cae01c41588d95150229d437680531b2602540538cc88043000403981a104f1007e0398466803700048488f56802f000474b8f5709fa10544314015a75a0002009c99b00010046000820901aa1a04917400d821e03ec03c40058c560012000c073000100160258e3880030114018800d0026001407a8001048a005a000c0110002007c0104005800a0392000c0d30022) (ReplayFast.packedGroup 4 0x604614862b0027034c03980f50065004602480ba800f012400280070302043c009801101762922008c00503d6182429c80108027012405d804d0d420014003810f03d6182400980f300a64a1c3d18035104a551a009c01d000a001c087860901a60a6402686d322a22904333911f0612015a008c62b0065001e00280150c12169c0548d3c800b001c002801b00022b72003c01102de001c00a80c1002205bc44085dd000a006c570804d0025004600d8010801f01340fc800e802300140c08ae10d420134008400f861e003a008c00503022b84008804f004326f400f4013802200140108ee3009648e40138e928023136c028400fa52e400c433866d105500160398181002a02fc0028ac90152003c04b80bd00221fd43ef8012802301cc0c080591591003e00a806d012d00160398015017e00040028011001e3802008c073012e2b1405480bd0da601240fa862b00a9001600a801d00221b4c05f8049005e00c4184830d000a199c05d8a8480630134008915910d61f1c04b8345036a011a017c0490a5a033a014c5512745004600d802f002201cc01780010062182402480410052016c3fa88252a8e02ec022405b80e6010426d805983f6007a02bc14d011645bc2a8880b10d21bd200bc0bf002d015605d8ab8809b007402485dd0c5a))) (q (ReplayFast.packedGroup 3 0x540698073001e010405480f5000201cc0208003000a00fc31582450059000e00380030036003e00a804900e601040c0801f005614c406980bb007600f405c8028800701cc0028007000600740c0801b001e034c07a801300d603bc63e401380e61a840268013007206d401180208027008c039804d01ea03ec40b886522b20c241868013029e007a009c6670031003e00d8181000e29ac069801500e6297c07a8a4f0172007c01b855100864e8a003c073000e0104013804d000a1a840f592870c12003c00880130c5600945b5866700c6575418482750219004e00281eb0c12004a013c011000a001c039860903d6) (q (ReplayFast.packedGroup 2 0x400180070302003c3698013000a07ac05f802f2ac618ac0088018800f06040028003000e02a40068a6f046e034c0058a61003e023405c80091489003600f8005021e001c2988016800f0014003800314ce01b405e801f0a6200340da80d318f100660398c24802701cc62c400f80e63182003c0490176) (ReplayFast.packedGroup 0 0x150036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34180 : (runProg 6 (evenMask 217) (s34180,get4 s34180 0) p34180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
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
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h76 h78 h84 h86 h90 h104 h107 h116 h117 h118 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u94 := (R u126 (R u86 (R u78 Z1546 78) 86) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34180 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3732,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,(R (R Z4798 u76 76) u90 90),Z961,Z961⟩,⟨(R Z1897 u53 53),Z5680,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2664 u116 116),Z7155,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3998 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1217 120),(R Z5326 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2115 121),Z5846,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4363,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5436,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2279,(R Z6594 u116 116),Z2279,Z2279⟩,Z3254⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4551,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1726,Z5559,Z1726,Z1726⟩,⟨(R Z2477 u64 64),(R Z6861 u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4828 u76 76),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1949,Z5710,Z1949,Z1949⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7249 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4031 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1280 121),(R Z5352 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2161,(R Z5990 u28 28),Z2161,Z2161⟩,⟨(R u57 Z3029 57),(R Z7710 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z499,Z4418,Z499,Z499⟩,⟨Z1588,Z5459,Z1588,Z1588⟩,⟨Z2336,Z6742,Z2336,Z2336⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z740 71),Z4586,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,Z5588,Z1757,Z1757⟩,⟨(R u104 Z2500 104),Z6924,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1114 86),(R Z4852 u76 76),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u7 Z1996 7),Z5742,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2856 120),(R Z7413 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4271 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1372,(R Z5375 u90 90),Z1372,Z1372⟩,⟨(R u107 Z2221 107),Z6202,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7765 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z557,Z4466,Z557,Z557⟩,⟨Z1614,Z5494,Z1614,Z1614⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6783 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3355⟩,⟨⟨Z794,Z4654,Z794,Z794⟩,⟨(R u107 Z1799 107),Z5611,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2572,(R Z7025 u116 116),Z2572,Z2572⟩,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),(R Z4884 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5782,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u57 Z2940 57),Z7490,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4311 u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5407 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2255,Z6414,Z2255,Z2255⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7849 u116 116),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z641,Z4507,Z641,Z641⟩,⟨Z1659,Z5524,Z1659,Z1659⟩,⟨(R u107 Z2433 107),(R Z6816 u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3420⟩,⟨⟨(R u65 Z851 65),Z4704,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1842,Z5645,Z1842,Z1842⟩,⟨Z2620,Z7079,Z2620,Z2620⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3738,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z968 u84 84),(R Z4811 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1905 117),Z5686,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u20 Z2670 20),(R Z7170 u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4006 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1228 120),(R Z5332 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5862,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2965,Z7605,Z2965,Z2965⟩⟩,⟨⟨Z436,Z4376,Z436,Z436⟩,⟨Z1553,Z5443,Z1553,Z1553⟩,⟨(R Z2294 u76 76),(R Z6622 u116 116),(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u7 Z710 7),Z4561,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1740,Z5565,Z1740,Z1740⟩,⟨(R u104 Z2482 104),(R Z6867 u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1047 u22 22) u53 53),(R Z4833 u76 76),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u104 Z1954 104),Z5716,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7263 u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4044 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5357 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2173,Z6014,Z2173,Z2173⟩,⟨(R u121 Z3046 121),(R Z7734 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4428,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1592,Z5467,Z1592,Z1592⟩,⟨(R Z2345 u125 125),Z6749,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3321⟩,⟨⟨(R u71 Z748 71),Z4626,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1761,Z5593,Z1761,Z1761⟩,⟨(R u57 Z2522 57),Z6931,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),(R Z4858 u76 76),(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5761,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u117 Z2862 117),(R Z7442 u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4283 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1376,(R Z5381 u90 90),Z1376,Z1376⟩,⟨(R u107 Z2225 107),Z6278,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R Z3118 u116 116),Z7799,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z570 u28 28),Z4473,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5502,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2391 126),(R Z6791 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3375⟩,⟨⟨(R Z809 u76 76),Z4667,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1814,Z5625,Z1814,Z1814⟩,⟨Z2581,Z7040,Z2581,Z2581⟩,Z3620⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3885,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u71 Z1167 71),(R Z4892 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5821,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u57 Z2944 57),(R Z7520 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4318,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5419,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2259,(R Z6494 u28 28),Z2259,Z2259⟩,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩,⟨⟨(R u78 Z680 78),Z4512,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1689 65),Z5531,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2439 107),(R Z6837 u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3427⟩,⟨⟨Z864,Z4731,Z864,Z864⟩,⟨(R u104 Z1849 104),Z5655,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2635,Z7098,Z2635,Z2635⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z974 20),(R Z4818 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1919,Z5692,Z1919,Z1919⟩,⟨Z2680,Z7198,Z2680,Z2680⟩⟩,⟨⟨(R Z269 u14 14),(R Z4012 u76 76),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u57 Z1244 57),(R Z5340 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2136,Z5958,Z2136,Z2136⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7616 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z461 u14 14),Z4391,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1566,Z5448,Z1566,Z1566⟩,⟨Z2316,(R Z6702 u116 116),Z2316,Z2316⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u7 Z719 7),Z4567,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,Z5571,Z1746,Z1746⟩,⟨(R u104 Z2489 104),Z6880,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3519⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨(R u86 Z1054 86),(R Z4841 u76 76),(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨(R u104 Z1961 104),Z5730,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2843,(R Z7288 u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z318 71),(R Z4255 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,(R Z5363 u90 90),Z1358,Z1358⟩,⟨Z2183,Z6054,Z2183,Z2183⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7744 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4440,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1598,Z5482,Z1598,Z1598⟩,⟨(R u62 Z2354 62),Z6756,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3328⟩,⟨⟨Z758,Z4642,Z758,Z758⟩,⟨Z1771,Z5600,Z1771,Z1771⟩,⟨(R u121 Z2542 121),Z6976,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R Z4863 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z5768,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2866 117),(R Z7450 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4291 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1384,(R Z5395 u90 90),Z1384,Z1384⟩,⟨(R u107 Z2237 107),Z6358,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3123 u116 116),(R Z7813 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R Z621 u14 14),Z4483,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1642,Z5511,Z1642,Z1642⟩,⟨Z2404,Z6802,Z2404,Z2404⟩,Z3384⟩,⟨⟨(R u1 Z825 1),Z4675,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1822,Z5631,Z1822,Z1822⟩,⟨Z2586,Z7049,Z2586,Z2586⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z3985 u76 76) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R Z4903 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5827,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u57 Z2948 57),(R Z7578 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4331,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,Z5424,Z1461,Z1461⟩,⟨(R Z2264 u43 43),Z6518,(R Z2264 u43 43),(R Z2264 u43 43)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z687 78),Z4523,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1698 65),Z5536,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2446 107),(R Z6844 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3434⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4787 u76 76) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1859,Z5661,Z1859,Z1859⟩,⟨Z2655,(R Z7105 u116 116),Z2655,Z2655⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z982 20),(R Z4824 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1943,Z5700,Z1943,Z1943⟩,⟨(R u117 Z2757 117),Z7220,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),(R Z4023 u76 76),(R u86 (R u78 Z290 78) 86),(R u86 (R u78 Z290 78) 86)⟩,⟨(R u121 Z1274 121),(R Z5345 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2151,Z5974,Z2151,Z2151⟩,⟨Z3018,(R (R Z7650 u28 28) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u78 Z484 78),Z4403,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1583,Z5454,Z1583,Z1583⟩,⟨Z2323,Z6737,Z2323,Z2323⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z725 7),Z4572,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1753,Z5579,Z1753,Z1753⟩,⟨(R u104 Z2495 104),Z6919,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1067 117),(R Z4847 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1990 7),Z5736,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7398,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4263 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1366 u28 28),(R Z5368 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2188,Z6126,Z2188,Z2188⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7753 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z550,Z4450,Z550,Z550⟩,⟨Z1603,Z5488,Z1603,Z1603⟩,⟨(R u62 Z2365 62),(R Z6762 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3341⟩,⟨⟨(R Z779 u14 14),Z4648,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1790 u43 43),Z5606,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7003,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R Z4877 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2057 104),Z5774,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z7466 u116 116),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4306 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1391,(R Z5401 u90 90),Z1391,Z1391⟩,⟨(R u107 Z2241 107),Z6406,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 Z3181 62),(R Z7828 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u78 Z629 78),Z4492,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1654 u94 94),Z5516,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2429,Z6810,Z2429,Z2429⟩,Z3390⟩,⟨⟨(R u65 Z843 65),Z4688,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1832,Z5637,Z1832,Z1832⟩,⟨(R Z2611 u118 118),Z7071,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z3990 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u20 Z1199 20),(R Z5320 u90 90),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u57 Z2089 57),Z5838,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2953 121),(R Z7590 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4347,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1472 u30 30),Z5431,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2271 107),(R Z6538 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3243⟩,⟨⟨(R u78 Z696 78),Z4531,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1706,Z5544,Z1706,Z1706⟩,⟨Z2458,Z6853,Z2458,Z2458⟩,Z3445⟩,⟨⟨(R u20 Z926 20),(R (R Z4792 u76 76) u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1873,Z5666,Z1873,Z1873⟩,⟨Z2659,Z7138,Z2659,Z2659⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),(R Z4799 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u117 Z1900 117),Z5681,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2665,(R Z7156 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4002 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u86 Z1222 86),(R Z5328 u90 90),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R u121 Z2117 121),Z5852,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),(R Z7596 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4366,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5437,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2280,Z6602,Z2280,Z2280⟩,Z3255⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4552,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1729,Z5560,Z1729,Z1729⟩,⟨(R (R Z2478 u40 40) u64 64),Z6862,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z4830 u76 76),Z1023,Z1023⟩,⟨(R Z1950 u40 40),Z5711,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7250 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4041 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1282 u90 90),(R Z5353 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2162,Z5994,Z2162,Z2162⟩,⟨(R u57 Z3031 57),Z7714,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z514,Z4419,Z514,Z514⟩,⟨Z1589,Z5462,Z1589,Z1589⟩,⟨Z2339,Z6744,Z2339,Z2339⟩,Z3317⟩,⟨⟨(R u71 Z742 71),Z4587,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,Z5590,Z1758,Z1758⟩,⟨Z2503,Z6925,Z2503,Z2503⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u86 Z1124 86) u94 94) u118 118),(R Z4853 u76 76),(R (R (R u86 Z1124 86) u94 94) u118 118),(R (R (R u86 Z1124 86) u94 94) u118 118)⟩,⟨(R u7 Z1997 7),Z5745,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2858 120),Z7416,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4274 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1373,(R Z5376 u90 90),Z1373,Z1373⟩,⟨(R u107 Z2222 107),Z6218,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z7768 u28 28) u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z559,Z4467,Z559,Z559⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5497,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2386 126),Z6785,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3359⟩,⟨⟨(R u78 Z798 78),Z4655,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u107 Z1802 107),Z5612,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2573,Z7026,Z2573,Z2573⟩,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),(R Z4887 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2067 104),Z5788,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z2941 57),(R Z7491 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4312 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5410 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2256,(R Z6442 u116 116),Z2256,Z2256⟩,⟨(R u126 Z3200 126),(R Z7851 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z644,Z4508,Z644,Z644⟩,⟨(R u1 Z1663 1),Z5525,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2434 107),Z6817,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3422⟩,⟨⟨(R u65 Z853 65),Z4706,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1844 u40 40),Z5646,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2623,(R Z7080 u116 116),Z2623,Z2623⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3739,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z969,(R Z4814 u76 76),Z969,Z969⟩,⟨(R u117 Z1909 117),Z5687,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2674,(R Z7172 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4007 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,(R Z5333 u90 90),Z1235,Z1235⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5868,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7610 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z440,Z4379,Z440,Z440⟩,⟨Z1554,Z5444,Z1554,Z1554⟩,⟨Z2295,Z6638,Z2295,Z2295⟩,(R Z3260 u125 125)⟩,⟨⟨(R u7 Z713 7),Z4562,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1741,Z5566,Z1741,Z1741⟩,⟨(R u104 Z2485 104),Z6868,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1049 u53 53),(R Z4836 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1955,Z5725,Z1955,Z1955⟩,⟨(R u62 Z2789 62),Z7265,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4046 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1312 u28 28),(R Z5358 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2175,Z6018,Z2175,Z2175⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7737 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4431,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1594,Z5468,Z1594,Z1594⟩,⟨(R Z2346 u125 125),Z6751,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3322⟩,⟨⟨(R u71 Z749 71),Z4627,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1762,Z5596,Z1762,Z1762⟩,⟨(R u121 Z2535 121),(R Z6961 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u86 Z1128 86) u94 94) u118 118),(R Z4860 u76 76),(R (R (R u86 Z1128 86) u94 94) u118 118),(R (R (R u86 Z1128 86) u94 94) u118 118)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5762,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u117 Z2863 117),(R Z7445 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4285 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1378,(R Z5390 u90 90),Z1378,Z1378⟩,⟨(R u107 Z2226 107),Z6306,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3119 u116 116),Z7800,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z572 u28 28),Z4474,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1637,Z5508,Z1637,Z1637⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6793,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3376⟩,⟨⟨Z811,Z4670,Z811,Z811⟩,⟨Z1818,Z5626,Z1818,Z1818⟩,⟨Z2582,Z7042,Z2582,Z2582⟩,Z3632⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3886,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u71 Z1169 71),(R Z4893 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5822,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u57 Z2945 57),(R (R Z7529 u28 28) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4322,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5420,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2260,Z6498,Z2260,Z2260⟩,Z3211⟩,⟨⟨(R u78 Z682 78),Z4515,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u65 Z1692 65),Z5532,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2440 107),(R Z6839 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3428⟩,⟨⟨(R u20 Z879 20),(R (R Z4784 u76 76) u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u104 Z1851 104),Z5656,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2637,Z7100,Z2637,Z2637⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z976 20),(R Z4819 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1924,Z5693,Z1924,Z1924⟩,⟨(R u20 Z2681 20),Z7199,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4018 u76 76),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u57 Z1248 57),(R Z5341 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2140,Z5962,Z2140,Z2140⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7628 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z462 u14 14),Z4394,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1580,Z5449,Z1580,Z1580⟩,⟨Z2318,Z6727,Z2318,Z2318⟩,(R u126 Z3293 126)⟩,⟨⟨(R u7 Z720 7),Z4568,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1749,Z5572,Z1749,Z1749⟩,⟨Z2490,(R Z6881 u116 116),Z2490,Z2490⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4842 u76 76),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u104 Z1963 104),Z5731,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7290 u116 116),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4258 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1362 u28 28),(R Z5365 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2185,Z6058,Z2185,Z2185⟩,⟨(R u121 Z3057 121),(R (R Z7746 u28 28) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4442,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1600,Z5483,Z1600,Z1600⟩,⟨(R u62 Z2356 62),Z6757,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3333⟩,⟨⟨Z776,Z4643,Z776,Z776⟩,⟨(R Z1787 u43 43),Z5601,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6979,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),(R Z4866 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),Z5769,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 (R u104 Z2912 104) 120),(R (R Z7451 u28 28) u116 116),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4292 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1388,(R Z5396 u90 90),Z1388,Z1388⟩,⟨(R u107 Z2238 107),(R Z6362 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7815 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z624 u14 14),Z4484,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1649,Z5513,Z1649,Z1649⟩,⟨Z2411,(R Z6804 u116 116),Z2411,Z2411⟩,Z3385⟩,⟨⟨(R u1 Z827 1),Z4676,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1826,Z5632,Z1826,Z1826⟩,⟨Z2596,Z7050,Z2596,Z2596⟩,Z3642⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z3986 u76 76) u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1175 71),(R Z5315 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5830,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z2949 121),(R Z7586 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4338,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1469 u30 30),Z5425,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2266 u43 43),Z6522,(R Z2266 u43 43),(R Z2266 u43 43)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z689 78),Z4525,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1701 65),Z5540,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2451,(R (R Z6846 u28 28) u116 116),Z2451,Z2451⟩,Z3437⟩,⟨⟨(R u20 Z919 20),(R (R Z4788 u76 76) u90 90),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u104 Z1862 104),Z5662,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2656,(R Z7126 u116 116),Z2656,Z2656⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z983 20),(R Z4825 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1945 u40 40),Z5701,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 Z2758 117),Z7224,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4026 u76 76),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u121 Z1276 121),(R Z5346 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2157,Z5978,Z2157,Z2157⟩,⟨(R u57 Z3019 57),(R Z7688 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4414,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1584,Z5456,Z1584,Z1584⟩,⟨Z2330,(R Z6738 u28 28),Z2330,Z2330⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z733 71),Z4582,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1754,Z5580,Z1754,Z1754⟩,⟨(R u104 Z2497 104),Z6920,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1103 86),(R Z4848 u76 76),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u7 Z1992 7),Z5737,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7400,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4266 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1368,(R Z5371 u90 90),Z1368,Z1368⟩,⟨(R u107 Z2217 107),(R Z6130 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3071,(R (R Z7757 u28 28) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z551,Z4451,Z551,Z551⟩,⟨Z1604,Z5489,Z1604,Z1604⟩,⟨(R u126 Z2377 126),Z6779,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3351⟩,⟨⟨(R Z780 u14 14),Z4649,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1791 u43 43),Z5607,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7014 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R Z4881 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5777,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z7470,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4307 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1392,(R Z5402 u90 90),Z1392,Z1392⟩,⟨Z2242,(R Z6409 u28 28),Z2242,Z2242⟩,⟨(R u62 Z3182 62),(R Z7830 u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u78 Z631 78),Z4494,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1655 u94 94),Z5519,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2430,Z6811,Z2430,Z2430⟩,Z3412⟩,⟨⟨(R u65 Z845 65),Z4691,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,Z5638,Z1833,Z1833⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7072 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3649⟩⟩,⟨⟨⟨Z194,(R Z3994 u76 76),Z194,Z194⟩,⟨(R (R Z1206 u22 22) u56 56),(R Z5321 u90 90),(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,⟨(R u57 Z2100 57),Z5841,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2955 121),(R Z7591 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4350,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1484,Z5432,Z1484,Z1484⟩,⟨(R u107 Z2273 107),(R Z6554 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3245⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4535,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1712,Z5545,Z1712,Z1712⟩,⟨Z2461,(R Z6854 u116 116),Z2461,Z2461⟩,Z3446⟩,⟨⟨Z928,(R (R Z4793 u76 76) u90 90),Z928,Z928⟩,⟨Z1876,Z5667,Z1876,Z1876⟩,⟨(R Z2660 u116 116),Z7142,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z966 u84 84),(R Z4801 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1902,Z5682,Z1902,Z1902⟩,⟨Z2668,(R Z7161 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4003 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 (R u86 Z1223 86) 120),(R Z5329 u90 90),(R u120 (R u86 Z1223 86) 120),(R u120 (R u86 Z1223 86) 120)⟩,⟨(R u121 Z2119 121),Z5855,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z7598,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4371,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5438,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2282,Z6614,Z2282,Z2282⟩,Z3257⟩,⟨⟨Z705,Z4558,Z705,Z705⟩,⟨Z1734,Z5561,Z1734,Z1734⟩,⟨(R (R Z2479 u40 40) u64 64),Z6865,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3477⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1044 u22 22),(R Z4831 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 Z1951 104),Z5712,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7253 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4042 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1296,(R Z5355 u90 90),Z1296,Z1296⟩,⟨Z2164,Z5998,Z2164,Z2164⟩,⟨(R u57 Z3033 57),(R Z7716 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z515 u43 43),Z4422,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1590,Z5463,Z1590,Z1590⟩,⟨(R Z2342 u125 125),Z6745,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3318⟩,⟨⟨(R u71 Z745 71),Z4622,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1759,Z5591,Z1759,Z1759⟩,⟨Z2507,Z6926,Z2507,Z2507⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u86 Z1125 86) u118 118),(R Z4854 u76 76),(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5746,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u120 Z2859 120),Z7419,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4275 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1374,(R Z5377 u90 90),Z1374,Z1374⟩,⟨(R u107 Z2223 107),Z6250,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3107,(R Z7774 u116 116),Z3107,Z3107⟩⟩,⟨⟨Z561,Z4469,Z561,Z561⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5498,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2388 126),Z6789,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3372⟩,⟨⟨(R u78 Z800 78),Z4656,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u107 Z1805 107),Z5615,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2576,(R Z7032 u116 116),Z2576,Z2576⟩,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1163 71),(R Z4888 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5817,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u57 Z2942 57),(R Z7499 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4314,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5411 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2257,Z6450,Z2257,Z2257⟩,⟨(R u126 Z3202 126),(R Z7852 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z651,Z4510,Z651,Z651⟩,⟨(R u1 Z1666 1),Z5526,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2437,(R Z6829 u28 28),Z2437,Z2437⟩,Z3424⟩,⟨⟨(R u65 Z854 65),Z4707,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1845 104),Z5652,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2629,Z7096,Z2629,Z2629⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z971 20),(R Z4815 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u117 Z1911 117),Z5688,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u20 Z2675 20),Z7191,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z247,(R Z4008 u76 76),Z247,Z247⟩,⟨(R u57 Z1239 57),(R Z5334 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z5923,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7614,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z454,Z4382,Z454,Z454⟩,⟨Z1557,Z5446,Z1557,Z1557⟩,⟨Z2308,(R Z6646 u116 116),Z2308,Z2308⟩,(R Z3261 u125 125)⟩,⟨⟨(R u7 Z714 7),Z4564,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1743,Z5567,Z1743,Z1743⟩,⟨Z2487,Z6870,Z2487,Z2487⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1051 86),(R Z4838 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1957,Z5726,Z1957,Z1957⟩,⟨Z2825,(R Z7270 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z315 7),(R Z4047 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5361 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2177,(R Z6022 u116 116),Z2177,Z2177⟩,⟨(R u121 Z3048 121),(R (R Z7739 u28 28) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u107 Z532 107),Z4432,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1595,Z5471,Z1595,Z1595⟩,⟨Z2348,Z6753,Z2348,Z2348⟩,Z3323⟩,⟨⟨(R u71 Z751 71),Z4628,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1763,Z5597,Z1763,Z1763⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6964,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R Z4861 u76 76),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z5766,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2864 117),(R Z7446 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4286 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1379,(R Z5391 u90 90),Z1379,Z1379⟩,⟨(R u107 Z2233 107),(R Z6310 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3120,(R Z7801 u116 116),Z3120,Z3120⟩⟩,⟨⟨Z599,Z4475,Z599,Z599⟩,⟨Z1638,Z5509,Z1638,Z1638⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6795,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3378⟩,⟨⟨(R u1 Z817 1),Z4671,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1820,Z5627,Z1820,Z1820⟩,⟨Z2584,(R Z7043 u28 28),Z2584,Z2584⟩,Z3633⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z3895 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u71 Z1171 71),(R Z4896 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5823,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z2946 57),(R Z7544 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4327,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1447,Z5421,Z1447,Z1447⟩,⟨Z2261,Z6502,Z2261,Z2261⟩,Z3231⟩,⟨⟨(R u78 Z683 78),Z4516,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1694 65),Z5534,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2441,(R Z6840 u28 28),Z2441,Z2441⟩,Z3430⟩,⟨⟨(R u86 Z897 86),(R (R Z4785 u76 76) u90 90),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u104 Z1855 104),Z5657,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2651,Z7103,Z2651,Z2651⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z977 20),(R Z4820 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1930,Z5696,Z1930,Z1930⟩,⟨(R u20 Z2682 20),(R Z7200 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),(R Z4019 u76 76),(R u86 (R u78 Z287 78) 86),(R u86 (R u78 Z287 78) 86)⟩,⟨(R u57 Z1253 57),(R Z5342 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2145,Z5966,Z2145,Z2145⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7630 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z464,Z4396,Z464,Z464⟩,⟨Z1581,Z5452,Z1581,Z1581⟩,⟨Z2319,Z6733,Z2319,Z2319⟩,(R u126 Z3294 126)⟩,⟨⟨(R u7 Z722 7),Z4570,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1750,Z5575,Z1750,Z1750⟩,⟨(R u104 Z2491 104),(R Z6883 u116 116),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4843 u76 76),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u104 Z1965 104),Z5732,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7322 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4259 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),(R Z5366 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2186,Z6078,Z2186,Z2186⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7750 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z547,Z4443,Z547,Z547⟩,⟨Z1601,Z5486,Z1601,Z1601⟩,⟨(R u62 Z2360 62),Z6760,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3337⟩,⟨⟨Z777,Z4646,Z777,Z777⟩,⟨Z1788,Z5602,Z1788,Z1788⟩,⟨(R u121 Z2547 121),(R Z6980 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3593⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨(R u7 Z1141 7),(R Z4867 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),Z5772,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 Z2913 120),(R Z7459 u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4294 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1389,(R Z5397 u90 90),Z1389,Z1389⟩,⟨(R u107 Z2239 107),Z6374,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7817 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u78 Z626 78),Z4486,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1651,Z5514,Z1651,Z1651⟩,⟨(R Z2423 u43 43),Z6807,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3386⟩,⟨⟨Z833,Z4686,Z833,Z833⟩,⟨Z1827,Z5633,Z1827,Z1827⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7051 u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3644⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z3987 u76 76) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1182,(R Z5317 u90 90),Z1182,Z1182⟩,⟨(R u104 Z2078 104),Z5831,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z2951 121),(R Z7588 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4339,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1470 u30 30),Z5426,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2269 107),(R Z6526 u116 116),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z691 78),Z4526,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1703 65),Z5541,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,(R Z6847 u28 28),Z2454,Z2454⟩,Z3441⟩,⟨⟨(R u20 Z921 20),(R (R Z4789 u76 76) u90 90),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R Z1868 u116 116),Z5664,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2657,(R Z7131 u28 28),Z2657,Z2657⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z986 20),(R Z4826 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1946 u40 40),Z5707,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u117 Z2761 117),(R Z7225 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u86 (R u78 Z293 78) 86),(R Z4027 u76 76),(R u86 (R u78 Z293 78) 86),(R u86 (R u78 Z293 78) 86)⟩,⟨(R u121 Z1277 121),(R Z5347 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2159,Z5982,Z2159,Z2159⟩,⟨(R u57 Z3020 57),(R Z7693 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z493,Z4415,Z493,Z493⟩,⟨Z1585,Z5457,Z1585,Z1585⟩,⟨Z2332,Z6740,Z2332,Z2332⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u71 Z736 71),Z4583,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1755,Z5586,Z1755,Z1755⟩,⟨(R u104 Z2498 104),(R Z6922 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3837,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1105 86),(R Z4849 u76 76),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u7 Z1993 7),Z5738,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7409 u116 116),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4267 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1369,(R Z5372 u90 90),Z1369,Z1369⟩,⟨(R u107 Z2219 107),(R Z6162 u116 116),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R Z3092 u64 64),(R Z7763 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z553,Z4462,Z553,Z553⟩,⟨Z1605,Z5492,Z1605,Z1605⟩,⟨(R u126 Z2380 126),Z6780,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3352⟩,⟨⟨(R u78 Z787 78),Z4650,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u107 Z1793 107),Z5609,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2560,Z7016,Z2560,Z2560⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3878,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),(R Z4882 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2061 104),Z5778,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z2938 57),(R Z7472 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4308 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1393,(R Z5403 u90 90),Z1393,Z1393⟩,⟨Z2253,(R Z6410 u28 28),Z2253,Z2253⟩,⟨(R u62 Z3188 62),Z7831,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u78 Z632 78),Z4495,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1656 u94 94),Z5521,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2431,Z6814,Z2431,Z2431⟩,Z3413⟩,⟨⟨(R u65 Z847 65),Z4702,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1834,Z5641,Z1834,Z1834⟩,⟨Z2613,Z7074,Z2613,Z2613⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3995 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u86 Z1210 86),(R Z5322 u90 90),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R u57 Z2102 57),Z5842,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2956 121),(R Z7593 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4351,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1485,Z5433,Z1485,Z1485⟩,⟨(R u107 Z2274 107),(R (R Z6562 u28 28) u116 116),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3246⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4546,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1723,Z5549,Z1723,Z1723⟩,⟨Z2467,Z6856,Z2467,Z2467⟩,Z3469⟩,⟨⟨Z943,(R (R Z4794 u76 76) u90 90),Z943,Z943⟩,⟨Z1893,Z5670,Z1893,Z1893⟩,⟨(R Z2661 u116 116),(R Z7150 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),(R Z4807 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1903 117),Z5685,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2669,(R Z7168 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4004 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 (R u86 Z1224 86) 120),(R Z5330 u90 90),(R u120 (R u86 Z1224 86) 120),(R u120 (R u86 Z1224 86) 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5856,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7603 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4374,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5441,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2285,(R Z6621 u116 116),Z2285,Z2285⟩,(R Z3258 u125 125)⟩,⟨⟨(R u7 Z707 7),Z4559,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1736,Z5564,Z1736,Z1736⟩,⟨(R (R Z2480 u40 40) u64 64),Z6866,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z4832 u76 76),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u104 Z1952 104),Z5715,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z7255 u28 28) u116 116),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4043 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5356 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2166,Z6002,Z2166,Z2166⟩,⟨(R u121 Z3045 121),(R Z7733 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4427,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1591,Z5466,Z1591,Z1591⟩,⟨(R Z2344 u125 125),(R Z6746 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3319⟩,⟨⟨(R u71 Z746 71),Z4623,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1760,Z5592,Z1760,Z1760⟩,⟨(R u57 Z2509 57),Z6929,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R u86 Z1126 86) u94 94) u118 118),(R Z4857 u76 76),(R (R (R u86 Z1126 86) u94 94) u118 118),(R (R (R u86 Z1126 86) u94 94) u118 118)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5752,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u120 Z2860 120),(R Z7421 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4282 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1375,(R Z5380 u90 90),Z1375,Z1375⟩,⟨(R u107 Z2224 107),Z6270,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3116,(R Z7780 u116 116),Z3116,Z3116⟩⟩,⟨⟨Z564,Z4472,Z564,Z564⟩,⟨(R (R Z1631 u28 28) u64 64),Z5501,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6790,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3373⟩,⟨⟨Z804,Z4666,Z804,Z804⟩,⟨(R u107 Z1808 107),Z5616,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2579,Z7038,Z2579,Z2579⟩,Z3619⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨(R u71 Z1165 71),(R Z4889 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2069 104),Z5818,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u57 Z2943 57),(R Z7512 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4315,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5417 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2258,Z6478,Z2258,Z2258⟩,(R u126 Z3205 126)⟩,⟨⟨(R u78 Z679 78),Z4511,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u1 Z1672 1),Z5530,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2438 107),Z6831,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3425⟩,⟨⟨(R u65 Z856 65),Z4730,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1848,Z5653,Z1848,Z1848⟩,⟨Z2632,(R Z7097 u28 28),Z2632,Z2632⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3752,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z973 20),(R Z4816 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u117 Z1914 117),Z5691,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u20 Z2676 20),(R Z7192 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4010 u76 76),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u57 Z1242 57),(R Z5338 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z5954,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7615,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z456,Z4383,Z456,Z456⟩,⟨Z1560,Z5447,Z1560,Z1560⟩,⟨Z2310,(R Z6694 u116 116),Z2310,Z2310⟩,(R u126 Z3291 126)⟩,⟨⟨(R u7 Z716 7),Z4566,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,Z5570,Z1744,Z1744⟩,⟨(R u104 Z2488 104),(R Z6879 u116 116),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3818,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4839 u76 76),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1959,Z5727,Z1959,Z1959⟩,⟨Z2842,(R Z7276 u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z317 7),(R Z4254 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,(R Z5362 u90 90),Z1341,Z1341⟩,⟨Z2180,Z6038,Z2180,Z2180⟩,⟨(R u121 Z3055 121),(R Z7741 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4439,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1597,Z5472,Z1597,Z1597⟩,⟨(R u62 Z2351 62),(R Z6754 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3326⟩,⟨⟨Z754,Z4631,Z754,Z754⟩,⟨Z1764,Z5598,Z1764,Z1764⟩,⟨(R u121 Z2541 121),Z6965,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R Z4862 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z5767,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2865 117),(R Z7449 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4288 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1381,(R Z5392 u90 90),Z1381,Z1381⟩,⟨(R u107 Z2236 107),(R Z6342 u116 116),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3121 u116 116),Z7812,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z620 u14 14),Z4482,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1640,Z5510,Z1640,Z1640⟩,⟨Z2401,(R Z6796 u28 28),Z2401,Z2401⟩,Z3382⟩,⟨⟨(R u1 Z823 1),Z4674,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,Z5630,Z1821,Z1821⟩,⟨Z2585,Z7045,Z2585,Z2585⟩,Z3635⟩⟩,⟨⟨⟨Z163,Z3955,Z163,Z163⟩,⟨(R u71 Z1172 71),(R Z4897 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2074 104),Z5826,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z2947 57),(R Z7568 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,Z4330,Z387,Z387⟩,⟨Z1459,Z5423,Z1459,Z1459⟩,⟨Z2262,Z6506,Z2262,Z2262⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z685 78),Z4522,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1695 65),Z5535,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2444 107),(R Z6841 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3433⟩,⟨⟨(R u86 Z909 86),(R (R Z4786 u76 76) u90 90),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u104 Z1857 104),Z5658,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2652,Z7104,Z2652,Z2652⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z980 20),(R Z4821 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1931,Z5697,Z1931,Z1931⟩,⟨(R u20 Z2686 20),(R Z7217 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u86 Z289 86),(R Z4022 u76 76),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u57 Z1254 57),(R Z5344 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2149,Z5970,Z2149,Z2149⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7631,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z473 78),Z4399,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1582,Z5453,Z1582,Z1582⟩,⟨Z2320,Z6735,Z2320,Z2320⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u7 Z723 7),Z4571,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1752,Z5576,Z1752,Z1752⟩,⟨Z2493,Z6911,Z2493,Z2493⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1064 117),(R Z4844 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1975 u118 118),Z5733,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2850 u56 56),(R (R Z7360 u28 28) u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4262 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),(R Z5367 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2187,Z6114,Z2187,Z2187⟩,⟨(R u121 Z3059 121),(R (R Z7752 u28 28) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z548,Z4447,Z548,Z548⟩,⟨Z1602,Z5487,Z1602,Z1602⟩,⟨(R u62 Z2362 62),Z6761,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3339⟩,⟨⟨Z778,Z4647,Z778,Z778⟩,⟨(R Z1789 u43 43),Z5603,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2548 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R Z4876 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),Z5773,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7461,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4295 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1390,(R Z5398 u90 90),Z1390,Z1390⟩,⟨(R u107 Z2240 107),(R Z6394 u116 116),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7827,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u78 Z628 78),Z4490,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1652,Z5515,Z1652,Z1652⟩,⟨(R u107 Z2428 107),(R Z6808 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3388⟩,⟨⟨(R u65 Z840 65),Z4687,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1828,Z5636,Z1828,Z1828⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7058 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z3988 u76 76) u90 90),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u20 Z1187 20),(R Z5319 u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2083,Z5837,Z2083,Z2083⟩,⟨(R u121 Z2952 121),(R Z7589 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4342,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1471 u30 30),Z5429,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2270 107),(R Z6534 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3242⟩,⟨⟨(R u78 Z693 78),Z4527,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1704 65),Z5543,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2455,Z6852,Z2455,Z2455⟩,Z3443⟩,⟨⟨(R u20 Z922 20),(R (R Z4791 u76 76) u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1871,Z5665,Z1871,Z1871⟩,⟨Z2658,(R Z7133 u28 28),Z2658,Z2658⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3775,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z989 20),(R Z4827 u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1948 u40 40),Z5709,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u117 Z2764 117),(R Z7248 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4030 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1279 121),(R Z5350 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2160,Z5986,Z2160,Z2160⟩,⟨(R u57 Z3022 57),(R (R Z7695 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z496,Z4416,Z496,Z496⟩,⟨Z1586,Z5458,Z1586,Z1586⟩,⟨Z2334,Z6741,Z2334,Z2334⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u71 Z739 71),Z4584,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1756,Z5587,Z1756,Z1756⟩,⟨Z2499,Z6923,Z2499,Z2499⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1108 86),(R Z4851 u76 76),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u7 Z1995 7),Z5741,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7412,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4270 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1370,(R Z5374 u90 90),Z1370,Z1370⟩,⟨(R u107 Z2220 107),(R Z6194 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7764 u28 28) u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z555,Z4463,Z555,Z555⟩,⟨Z1606,Z5493,Z1606,Z1606⟩,⟨(R u126 Z2382 126),Z6782,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3353⟩,⟨⟨(R u78 Z788 78),Z4651,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u107 Z1796 107),Z5610,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2566,Z7024,Z2566,Z2566⟩,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3879,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1149 7),(R Z4883 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5781,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u57 Z2939 57),(R Z7484 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4310 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1427,(R Z5406 u90 90),Z1427,Z1427⟩,⟨Z2254,(R Z6411 u28 28),Z2254,Z2254⟩,⟨(R u62 Z3191 62),(R Z7838 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u78 Z635 78),Z4506,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1658 u94 94),Z5522,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u107 Z2432 107),Z6815,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3415⟩,⟨⟨(R u65 Z849 65),Z4703,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1838,Z5642,Z1838,Z1838⟩,⟨Z2619,Z7078,Z2619,Z2619⟩,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3996 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 (R u86 Z1212 86) 120),(R Z5325 u90 90),(R u120 (R u86 Z1212 86) 120),(R u120 (R u86 Z1212 86) 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5845,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2957 121),(R Z7594 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4362,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1487,Z5435,Z1487,Z1487⟩,⟨(R u107 Z2276 107),Z6586,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3247⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4547,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1724,Z5550,Z1724,Z1724⟩,⟨(R (R Z2475 u40 40) u64 64),Z6859,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3470⟩,⟨⟨Z958,(R (R Z4797 u76 76) u90 90),Z958,Z958⟩,⟨(R Z1894 u53 53),Z5671,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2663 u116 116),Z7154,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3729⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34180 ok34180)
